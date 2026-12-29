import MSSBundleRays
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
namespace MSS.BundleCone
open Finset
variable {m : ℕ}
noncomputable section
theorem strictSufficiency {D C : (Fin m → ℝ) → Prop}
    (closed : ∀ g h, C g → D h → ∀ c : ℝ, 0 ≤ c → C (fun j => g j + c*h j))
    (base : ∃ g, C g ∧ ∀ i, 0 < g i) (rays : Rays D)
    (w : Fin m → ℝ) (positive : ∀ i, 0 < w i) : Feasible C w := by
  have inductionStep (n : ℕ) :
      ∃ g, C g ∧ (∀ i, 0 < g i) ∧
        ∀ i j : Fin m, m ≤ i.val+n → i < j → g j/w j ≤ g i/w i := by
    induction n with
    | zero =>
      obtain ⟨g,c,p⟩ := base
      exact ⟨g,c,p,fun i _ h _ => (by omega : False).elim⟩
    | succ n ih =>
      obtain ⟨g,c,p,tail⟩ := ih
      by_cases b : m ≤ n
      · exact ⟨g,c,p,fun i j _ lt => tail i j (by omega) lt⟩
      let i : Fin m := ⟨m-(n+1),by omega⟩
      obtain ⟨d,h,nonneg,di,dz⟩ := rays i
      let c' := ((∑ j, g j / w j) * w i) / d i
      have cp : 0 ≤ c' := div_nonneg
        (mul_nonneg (Finset.sum_nonneg (fun j _ => (div_pos (p j) (positive j)).le))
          (positive i).le) di.le
      have id : c'*d i = (∑ j, g j/w j) * w i := div_mul_cancel₀ _ di.ne'
      refine ⟨_,closed g d c h c' cp,fun j => add_pos_of_pos_of_nonneg (p j) (mul_nonneg cp (nonneg j)),?_⟩
      intro a j lo lt
      have ai : i ≤ a := by change m-(n+1) ≤ a.val; omega
      rcases ai.eq_or_lt with eq|lt'
      · subst a
        rw [dz j lt,mul_zero,add_zero]
        have k := Finset.single_le_sum (f := fun j => g j/w j)
          (fun j _ => (div_pos (p j) (positive j)).le) (Finset.mem_univ j)
        apply le_trans k
        apply (le_div_iff₀ (positive i)).mpr
        rw [id]
        linarith [p i]
      have gt : i < j := lt'.trans lt
      simp only [dz a lt',dz j gt,mul_zero,add_zero]
      exact tail a j (by change m-(n+1) < a.val at lt'; omega) lt
  obtain ⟨g,h,p,o⟩ := inductionStep m
  exact ⟨g,h,p,fun i j lt => o i j (by omega) lt⟩


variable {ι : Type} [DecidableEq ι]

def width (t : Fin m → ℝ) (i : Fin m) :=
  t i - (if h : 0 < i.val then t ⟨i.val-1,by omega⟩ else 0)

def stretch (w : Fin m → ℝ) (k : ℕ) := if h : k < m then w ⟨k,h⟩ else 1

theorem widthOnto (w : Fin m → ℝ) : ∃ t, width t = w := by
  refine ⟨fun i => ∑ j ∈ range (i.val+1), stretch w j,?_⟩
  funext i
  unfold width
  dsimp only
  rw [sum_range_succ]
  split
  next h =>
    simp only [Nat.sub_add_cancel h,add_sub_cancel_left]
    simp [stretch,i.isLt]
  next h =>
    have e : i.val = 0 := by omega
    rw [show (∑ j ∈ range i.val, stretch w j) = 0 by simp [e]]
    simp [stretch,i.isLt]

theorem widthCont (i : Fin m) : Continuous (fun t => width t i) := by
  unfold width
  split <;> fun_prop

def Excluded (P : (Fin m → ℝ) → Prop) :=
  ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U.Nonempty ∧
    ∀ t ∈ U, (∀ i, 0 < width t i) ∧ ¬ P (width t)

theorem region {P : (Fin m → ℝ) → Prop} (f g : (Fin m → ℝ) → ℝ)
    (cf : Continuous (fun t => f (width t))) (cg : Continuous (fun t => g (width t)))
    (w : Fin m → ℝ) (p : ∀ i, 0 < w i) (e : f w < g w)
    (bad : ∀ v, (∀ i, 0 < v i) → f v < g v → ¬ P v) : Excluded P := by
  obtain ⟨t,rfl⟩ := widthOnto w
  let U := ⋂ i : Fin m, {u | 0 < width u i}
  have o : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (widthCont i)
  refine ⟨U ∩ {u | f (width u) < g (width u)},o.inter (isOpen_lt cf cg),
    ⟨t,Set.mem_iInter.mpr p,e⟩,?_⟩
  rintro u ⟨a,b⟩
  exact ⟨Set.mem_iInter.mp a,bad _ (Set.mem_iInter.mp a) b⟩

variable [Fintype ι]

omit [Fintype ι] [DecidableEq ι] in
theorem relaxed {S : ℕ → Finset ι} {w : Fin m → ℝ}
    (h : Feasible (interiorGain S) w) : Feasible (cone S) w := by
  obtain ⟨g,⟨a,p,e⟩,q,r⟩ := h
  exact ⟨g,⟨fun i => (q i).le,a,fun j => (p j).le,e⟩,q,r⟩

theorem concaveOpen (S : ℕ → Finset ι) (fail : ¬ Rays (m := m) (cone S)) :
    Excluded (m := m) (Feasible (interiorGain S)) := by
  unfold Rays at fail
  obtain ⟨i,n⟩ := not_forall.mp fail
  obtain ⟨s,mem,generated⟩ := generators S m
  obtain ⟨δ,h,g⟩ := generated_obstruction s mem generated n
  classical
  let w : Fin m → ℝ := fun j => if j = i then 1 else δ/(m+1)
  have p : ∀ j, 0 < w j := by
    intro j
    unfold w
    split
    · exact zero_lt_one
    exact div_pos h (by positivity)
  have e : Tail i w ≤ (m : ℝ)*(δ/(m+1)) := by
    unfold Tail
    calc
      _ = ∑ _j ∈ univ.filter (fun j : Fin m => i < j), δ/(m+1) := by
        apply Finset.sum_congr rfl
        intro j e
        have ne := (Finset.mem_filter.mp e).2.ne'
        simp [w,ne]
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul ]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg h.le (by positivity))
        exact_mod_cast (show (Finset.univ.filter (fun j : Fin m => i < j)).card ≤ m by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => i < j))
  have l : (m : ℝ)*(δ/(m+1)) < δ := by
    have k : (m : ℝ) / (m+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc
      _ = (m : ℝ)/(m+1)*δ := by ring
      _ < 1*δ := mul_lt_mul_of_pos_right k h
      _ = δ := one_mul _
  apply region (fun u => Tail i u) (fun u => δ*u i) _ _ w p (by simpa [w] using e.trans_lt l)
  · exact fun v q r f => g v q r (relaxed f)
  · unfold Tail
    exact continuous_finsetSum _ (fun j _ => widthCont j)
  · exact continuous_const.mul (widthCont i)

theorem orderedConcave (S : ℕ → Finset ι)
    (base : ∃ g : Fin m → ℝ, interiorGain S g ∧ ∀ i, 0 < g i) :
    (∀ w : Fin m → ℝ, (∀ i, 0 < w i) → Feasible (interiorGain S) w) ↔ Rays (m := m) (cone S) := by
  constructor
  · intro h
    by_contra n
    obtain ⟨U,_,⟨t,a⟩,b⟩ := concaveOpen S n
    exact (b t a).2 (h _ (b t a).1)
  · intro rays
    apply strictSufficiency _ base rays
    rintro _ _ ⟨a,p,rfl⟩ ⟨_,b,q,rfl⟩ c cp
    exact ⟨fun j => a j+c*b j,fun j => add_pos_of_pos_of_nonneg (p j) (mul_nonneg cp (q j)),
      funext (inc_add S a b c)⟩

omit [Fintype ι] in
theorem convexOpen (S : ℕ → Finset ι) (s : S 0 = ∅) (fail : ¬ Fresh S m) :
    Excluded (m := m) (fun w => ConvexFeasible S m (stretch w)) := by
  unfold Fresh at fail
  obtain ⟨k,n⟩ := not_forall.mp fail
  have hk : k < m := by by_contra h; exact n (fun e => (h e).elim)
  have c : S (k+1) ⊆ prior S k := by
    intro x hx
    rw [memPrior]
    by_contra h
    apply n
    intro _
    refine ⟨x,hx,fun j hj e => h ?_⟩
    cases j with
    | zero => simp [s] at e
    | succ i => exact ⟨i,by omega,e⟩
  let w : Fin m → ℝ := fun j => if j.val = k then (k : ℝ)*k+1 else 1
  have p (j : Fin m) : 0 < w j := by unfold w; split <;> positivity
  have e : (∑ j ∈ range k,stretch w j) = (k : ℝ) := by
    calc
      _ = ∑ _j ∈ range k,(1:ℝ) := sum_congr rfl (fun j h => by
        have l := mem_range.mp h
        simp [stretch,w,l.trans hk,l.ne])
      _ = _ := by simp
  have ct (j : ℕ) : Continuous (fun t : Fin m → ℝ => stretch (width t) j) := by
    unfold stretch
    split
    · exact widthCont _
    · exact continuous_const
  refine region (fun v => (k:ℝ)*(∑ j ∈ range k,stretch v j)) (fun v => stretch v k)
    (continuous_const.mul (continuous_finsetSum _ (fun j _ => ct j))) (ct k) w p ?_ ?_
  · rw [e]; simp [stretch,hk,w]
  · intro v q r
    exact convexObstruction S m k hk s c _ (by intro i; unfold stretch; split; exact q _; exact zero_lt_one) r
end
end MSS.BundleCone
#check MSS.BundleCone.generators
#print axioms MSS.BundleCone.generators
#check MSS.BundleCone.orderedConcave
#print axioms MSS.BundleCone.orderedConcave
#check MSS.BundleCone.concaveOpen
#print axioms MSS.BundleCone.concaveOpen
#check MSS.BundleCone.convexOpen
#print axioms MSS.BundleCone.convexOpen
