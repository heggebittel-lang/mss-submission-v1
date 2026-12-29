import Kodd.Closure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin

set_option autoImplicit false

namespace Kodd

open scoped BigOperators Matrix

def castVec {n : Nat} (x : Row n ℚ) : Row n ℝ := fun i => (x i : ℝ)

def castMatrix {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)

@[simp] theorem castMatrix_mul {l m n : Nat}
    (A : Matrix (Fin l) (Fin m) ℚ) (B : Matrix (Fin m) (Fin n) ℚ) :
    castMatrix (A*B) = castMatrix A * castMatrix B := by
  ext i j
  simp [castMatrix, Matrix.mul_apply]

@[simp] theorem castVec_sub {n : Nat} (x y : Row n ℚ) :
    castVec (x-y) = castVec x - castVec y := by ext i; simp [castVec]

@[simp] theorem castVec_zero {n : Nat} : castVec (0 : Row n ℚ) = 0 := by
  ext i; simp [castVec]

@[simp] theorem castVec_mulVec {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) (x : Row n ℚ) :
    castVec (A *ᵥ x) = castMatrix A *ᵥ castVec x := by
  ext i
  exact RingHom.map_mulVec (Rat.castHom ℝ) A x i

@[simp] theorem rowEval_cast {n : Nat} (r x : Row n ℚ) :
    rowEval (castVec r) (castVec x) = ((rowEval r x : ℚ) : ℝ) := by
  simp [rowEval, castVec]

theorem matrix_generalized_inverse {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ B : Matrix (Fin n) (Fin m) ℚ, A * B * A = A := by
  let f := Matrix.toLin' A
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' b, ?_⟩
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  change (f.comp b).comp f = f
  apply LinearMap.ext
  intro x
  change f (b (f x)) = f x
  calc
    f (b (f x)) = f (g (f.rangeRestrict x)) := by
      exact congrArg f (LinearMap.congr_fun hb (f.rangeRestrict x))
    _ = f x := by
      exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

theorem generalized_projection_kernel {m n : Nat}
    (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin m) ℚ)
    (hB : A * B * A = A) (q : Row n ℚ) :
    A *ᵥ (q-B *ᵥ (A *ᵥ q)) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB, sub_self]

/-- Every real point in the kernel of a rational matrix is in the closure of
    its rational kernel points. A rational generalized inverse supplies a
    continuous rational projection; no approximation of active equalities is
    permitted. -/
theorem rational_kernel_dense {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ)
    (x : Row n ℝ) (hx : castMatrix A *ᵥ x = 0) :
    x ∈ closure {y : Row n ℝ | ∃ q : Row n ℚ, A *ᵥ q = 0 ∧ castVec q = y} := by
  obtain ⟨B, hB⟩ := matrix_generalized_inverse A
  let P : Row n ℝ → Row n ℝ := fun y => y - castMatrix B *ᵥ (castMatrix A *ᵥ y)
  have hc : Continuous P := by
    apply continuous_pi
    intro i
    change Continuous (fun y : Row n ℝ => y i -
      ∑ j, castMatrix B i j * (∑ k, castMatrix A j k * y k))
    fun_prop
  have hd : DenseRange (castVec (n := n)) := by
    exact DenseRange.piMap (fun _ : Fin n => Rat.denseRange_cast)
  have hmaps : Set.MapsTo P (Set.range (castVec (n := n)))
      {y : Row n ℝ | ∃ q : Row n ℚ, A *ᵥ q = 0 ∧ castVec q = y} := by
    rintro _ ⟨q, rfl⟩
    refine ⟨q-B *ᵥ (A *ᵥ q), generalized_projection_kernel A B hB q, ?_⟩
    simp [P]
  have h := map_mem_closure hc (hd x) hmaps
  have hpx : P x = x := by
    change x - castMatrix B *ᵥ (castMatrix A *ᵥ x) = x
    rw [hx, Matrix.mulVec_zero, sub_zero]
  rwa [hpx] at h

def listMatrix {n : Nat} (rs : List (Row n ℚ)) : Matrix (Fin rs.length) (Fin n) ℚ :=
  fun i => rs[i]

theorem listMatrix_kernel_iff {n : Nat} (rs : List (Row n ℚ)) (q : Row n ℚ) :
    listMatrix rs *ᵥ q = 0 ↔ ∀ r ∈ rs, rowEval r q = 0 := by
  constructor
  · intro h r hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    change rs[i.val] = r at hi
    have hc : rowEval rs[i.val] q = 0 := congrFun h i
    simpa only [hi] using hc
  · intro h
    ext i
    exact h rs[i] (List.getElem_mem _)

theorem cast_listMatrix_kernel_iff {n : Nat} (rs : List (Row n ℚ)) (x : Row n ℝ) :
    castMatrix (listMatrix rs) *ᵥ x = 0 ↔ ∀ r ∈ rs, rowEval (castVec r) x = 0 := by
  constructor
  · intro h r hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    change rs[i.val] = r at hi
    have hc : rowEval (castVec rs[i.val]) x = 0 := congrFun h i
    simpa only [hi] using hc
  · intro h
    ext i
    exact h rs[i] (List.getElem_mem _)

theorem rational_kernel_approx {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ)
    (x : Row n ℝ) (hx : castMatrix A *ᵥ x = 0)
    (U : Set (Row n ℝ)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ q : Row n ℚ, A *ᵥ q = 0 ∧ castVec q ∈ U := by
  obtain ⟨y, hyU, q, hq, hqy⟩ :=
    (mem_closure_iff_nhds.mp (rational_kernel_dense A x hx)) U (hU.mem_nhds hxU)
  exact ⟨q, hq, hqy ▸ hyU⟩

theorem isOpen_positive_rows {n : Nat} (rs : List (Row n ℝ)) :
    IsOpen {x : Row n ℝ | ∀ r ∈ rs, 0 < rowEval r x} := by
  induction rs with
  | nil => simpa using isOpen_univ (α := Row n ℝ)
  | cons r rs ih =>
    simp only [List.forall_mem_cons, Set.setOf_and]
    exact (isOpen_lt continuous_const (continuous_rowEval r)).inter ih

/-- Every real point of a rational mixed strict/weak homogeneous cell can be
    approximated INSIDE that cell by rational points. Active weak rows are
    added to the rational kernel before taking a nearby rational point. -/
theorem rational_strictCone_approx {n : Nat} (hs ms gs : List (Row n ℚ))
    (x : Row n ℝ)
    (hx : x ∈ strictCone (hs.map castVec) (ms.map castVec) (gs.map castVec))
    (U : Set (Row n ℝ)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ q : Row n ℚ, q ∈ strictCone hs ms gs ∧ castVec q ∈ U := by
  classical
  rcases hx with ⟨hp, hH, hM, hG⟩
  have hH' : ∀ r ∈ hs, rowEval (castVec r) x = 0 :=
    fun r hr => hH _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hM' : ∀ r ∈ ms, 0 < rowEval (castVec r) x :=
    fun r hr => hM _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hG' : ∀ r ∈ gs, 0 ≤ rowEval (castVec r) x :=
    fun r hr => hG _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  let active := gs.filter (fun r => rowEval (castVec r) x = 0)
  let inactive := gs.filter (fun r => rowEval (castVec r) x ≠ 0)
  let eqs := hs ++ active
  let V : Set (Row n ℝ) := {y | (∀ i, 0 < y i) ∧
    (∀ r ∈ ms, 0 < rowEval (castVec r) y) ∧
    (∀ r ∈ inactive, 0 < rowEval (castVec r) y)}
  have hV : IsOpen V := by
    have hpOpen : IsOpen {y : Row n ℝ | ∀ i, 0 < y i} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
    have hmOpen : IsOpen {y : Row n ℝ | ∀ r ∈ ms, 0 < rowEval (castVec r) y} := by
      simpa only [List.forall_mem_map] using isOpen_positive_rows (ms.map castVec)
    have hgOpen : IsOpen {y : Row n ℝ | ∀ r ∈ inactive, 0 < rowEval (castVec r) y} := by
      simpa only [List.forall_mem_map] using isOpen_positive_rows (inactive.map castVec)
    exact hpOpen.inter (hmOpen.inter hgOpen)
  have hxV : x ∈ V := by
    refine ⟨hp, hM', ?_⟩
    intro r hr
    have hr' := List.mem_filter.mp hr
    exact lt_of_le_of_ne (hG' r hr'.1) (Ne.symm (of_decide_eq_true hr'.2))
  have hxEq : castMatrix (listMatrix eqs) *ᵥ x = 0 := by
    apply (cast_listMatrix_kernel_iff eqs x).mpr
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hH' r hr
    · exact of_decide_eq_true (List.mem_filter.mp hr).2
  obtain ⟨q, hqEq, hqU, hqV⟩ := rational_kernel_approx (listMatrix eqs) x hxEq
    (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩
  have hqEq' := (listMatrix_kernel_iff eqs q).mp hqEq
  refine ⟨q, ⟨?_, ?_, ?_, ?_⟩, hqU⟩
  · intro i
    have h := hqV.1 i
    change 0 < (q i : ℝ) at h
    exact_mod_cast h
  · intro r hr
    exact hqEq' r (List.mem_append_left _ hr)
  · intro r hr
    have h := hqV.2.1 r hr
    rw [rowEval_cast] at h
    exact_mod_cast h
  · intro r hr
    by_cases hz : rowEval (castVec r) x = 0
    · have hm : r ∈ active := List.mem_filter.mpr ⟨hr, by simpa using hz⟩
      exact le_of_eq (hqEq' r (List.mem_append_right _ hm)).symm
    · have hm : r ∈ inactive := List.mem_filter.mpr ⟨hr, by simpa using hz⟩
      have h := hqV.2.2 r hm
      rw [rowEval_cast] at h
      have hq : 0 < rowEval r q := by exact_mod_cast h
      exact hq.le

theorem strictCone_real_nonempty_iff_rat {n : Nat} (hs ms gs : List (Row n ℚ)) :
    (strictCone (hs.map castVec) (ms.map castVec) (gs.map castVec)).Nonempty ↔
      (strictCone hs ms gs).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨q, hq, _⟩ := rational_strictCone_approx hs ms gs x hx Set.univ isOpen_univ (Set.mem_univ x)
    exact ⟨q, hq⟩
  · rintro ⟨q, hp, hH, hM, hG⟩
    refine ⟨castVec q, ?_, ?_, ?_, ?_⟩
    · intro i
      change 0 < (q i : ℝ)
      exact_mod_cast hp i
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      rw [rowEval_cast, hH s hs]
      simp
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      rw [rowEval_cast]
      exact_mod_cast hM s hs
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      rw [rowEval_cast]
      exact_mod_cast hG s hs

theorem rational_strictCone_dense {n : Nat} (hs ms gs : List (Row n ℚ))
    (x : Row n ℝ)
    (hx : x ∈ strictCone (hs.map castVec) (ms.map castVec) (gs.map castVec)) :
    x ∈ closure {y : Row n ℝ | ∃ q : Row n ℚ, q ∈ strictCone hs ms gs ∧ castVec q = y} := by
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨q, hq, hqU⟩ := rational_strictCone_approx hs ms gs x hx U hU hxU
  exact ⟨castVec q, hqU, q, hq, rfl⟩

end Kodd
