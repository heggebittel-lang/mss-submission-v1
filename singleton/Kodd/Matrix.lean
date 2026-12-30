import Kodd.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Kodd

open scoped BigOperators

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

abbrev Row (n : Nat) (F : Type*) := Fin n → F

def rowEval (r α : Row n F) : F := ∑ i, r i * α i

def basisRow (j : Fin n) : Row n F := fun i => if i = j then 1 else 0

def scaleRow (t : F) (r : Row n F) : Row n F := fun i => t * r i

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem rowEval_zero (α : Row n F) : rowEval 0 α = 0 := by
  simp [rowEval]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem rowEval_sub (r s α : Row n F) :
    rowEval (r-s) α = rowEval r α - rowEval s α := by
  simp [rowEval, sub_mul, Finset.sum_sub_distrib]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem rowEval_basis (j : Fin n) (α : Row n F) :
    rowEval (basisRow j) α = α j := by
  simp [rowEval, basisRow]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem rowEval_scale (t : F) (r α : Row n F) :
    rowEval (scaleRow t r) α = t * rowEval r α := by
  simp [rowEval, scaleRow, Finset.mul_sum, mul_assoc]

/-- A finite knot records every physical source coefficient row. Legality of
    thresholds or source dictionaries is imposed separately when needed. -/
structure Knot (n : Nat) (F : Type*) where
  threshold : F
  rep : Row n F
  sources : List (Row n F)

structure Star (n : Nat) (F : Type*) where
  target : Fin n
  knots : List (Knot n F)

structure Data (n : Nat) (F : Type*) where
  stars : List (Star n F)

def gainValues (st : Star n F) (α : Row n F) : List F :=
  st.knots.map fun k => rowEval k.rep α

def increasingFrom (a : F) : List F → Prop
  | [] => True
  | x :: xs => a < x ∧ increasingFrom x xs

def ties (st : Star n F) (α : Row n F) : Prop :=
  ∀ k ∈ st.knots, ∀ c ∈ k.sources, rowEval c α = rowEval k.rep α

def base (D : Data n F) (α : Row n F) : Prop :=
  (∀ i, 0 < α i) ∧
  ∀ st ∈ D.stars, ties st α ∧ increasingFrom 0 (gainValues st α)

def secantsFrom (α : Row n F) (b x : F) : List (Knot n F) → List F
  | [] => []
  | k :: ks =>
      ((rowEval k.rep α-x)/(k.threshold-b)) ::
      secantsFrom α k.threshold (rowEval k.rep α) ks

def differences (x : F) : List F → List F
  | [] => []
  | y :: ys => (y-x) :: differences y ys

def curvature (st : Star n F) (α : Row n F) : List F :=
  differences (α st.target) (secantsFrom α 0 0 st.knots)

def incrementRowsFrom (c : Row n F) : List (Knot n F) → List (Row n F)
  | [] => []
  | k :: ks => (k.rep-c) :: incrementRowsFrom k.rep ks

def secantRowsFrom (b : F) (c : Row n F) : List (Knot n F) → List (Row n F)
  | [] => []
  | k :: ks => scaleRow (1/(k.threshold-b)) (k.rep-c) ::
      secantRowsFrom k.threshold k.rep ks

def differenceRows (c : Row n F) : List (Row n F) → List (Row n F)
  | [] => []
  | r :: rs => (r-c) :: differenceRows r rs

def curvatureRows (st : Star n F) : List (Row n F) :=
  differenceRows (basisRow st.target) (secantRowsFrom 0 0 st.knots)

def H (D : Data n F) : List (Row n F) :=
  D.stars.flatMap fun st => st.knots.flatMap fun k =>
    k.sources.map fun c => c-k.rep

def M (D : Data n F) : List (Row n F) :=
  D.stars.flatMap fun st => incrementRowsFrom 0 st.knots

def signedRow (τ : Ori) (r : Row n F) : Row n F :=
  match τ with
  | .plus => r
  | .minus => scaleRow (-1) r

def signedRows : List (Row n F) → List Ori → List (Row n F)
  | r :: rs, τ :: σ => signedRow τ r :: signedRows rs σ
  | _, _ => []

def G : List (Star n F) → List (List Ori) → List (Row n F)
  | st :: sts, σ :: σs => signedRows (curvatureRows st) σ ++ G sts σs
  | _, _ => []

def admissible (τ : Ori) (K : Nat) (stars : List (Star n F))
    (patterns : List (List Ori)) : Prop :=
  List.Forall₂ (fun st σ =>
    σ.length = st.knots.length ∧ startsWith τ σ ∧ switchCount σ ≤ K) stars patterns

def matrixCell (D : Data n F) (patterns : List (List Ori)) (α : Row n F) : Prop :=
  (∀ i, 0 < α i) ∧ (∀ r ∈ H D, rowEval r α = 0) ∧
  (∀ r ∈ M D, 0 < rowEval r α) ∧
  patterns.length = D.stars.length ∧ (∀ r ∈ G D.stars patterns, 0 ≤ rowEval r α)

def fixedAt (D : Data n F) (τ : Ori) (K : Nat) (α : Row n F) : Prop :=
  base D α ∧ ∀ st ∈ D.stars, reversalAtMost τ K (curvature st α)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem eval_secantRowsFrom (α : Row n F) (b : F) (c : Row n F)
    (ks : List (Knot n F)) :
    (secantRowsFrom b c ks).map (fun r => rowEval r α) =
      secantsFrom α b (rowEval c α) ks := by
  induction ks generalizing b c with
  | nil => rfl
  | cons k ks ih =>
    simp [secantRowsFrom, secantsFrom, ih, div_eq_mul_inv, mul_comm]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem eval_differenceRows (α : Row n F) (c : Row n F)
    (rs : List (Row n F)) :
    (differenceRows c rs).map (fun r => rowEval r α) =
      differences (rowEval c α) (rs.map fun r => rowEval r α) := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih => simp [differenceRows, differences, ih]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem eval_curvatureRows (st : Star n F) (α : Row n F) :
    (curvatureRows st).map (fun r => rowEval r α) = curvature st α := by
  simp [curvatureRows, eval_differenceRows, eval_secantRowsFrom, curvature]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem secantsFrom_length (α : Row n F) (b x : F) (ks : List (Knot n F)) :
    (secantsFrom α b x ks).length = ks.length := by
  induction ks generalizing b x with
  | nil => rfl
  | cons k ks ih => simp [secantsFrom, ih]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem differences_length (x : F) (xs : List F) :
    (differences x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [differences, ih]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem curvature_length (st : Star n F) (α : Row n F) :
    (curvature st α).length = st.knots.length := by
  simp [curvature]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem curvatureRows_length (st : Star n F) :
    (curvatureRows st).length = st.knots.length := by
  have h := congrArg List.length (eval_curvatureRows st (0 : Row n F))
  simpa using h

theorem incrementRows_positive_iff (α c : Row n F) (ks : List (Knot n F)) :
    (∀ r ∈ incrementRowsFrom c ks, 0 < rowEval r α) ↔
      increasingFrom (rowEval c α) (ks.map fun k => rowEval k.rep α) := by
  induction ks generalizing c with
  | nil => simp [incrementRowsFrom, increasingFrom]
  | cons k ks ih =>
    simp [incrementRowsFrom, increasingFrom, ih, sub_pos]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem H_zero_iff (D : Data n F) (α : Row n F) :
    (∀ r ∈ H D, rowEval r α = 0) ↔ ∀ st ∈ D.stars, ties st α := by
  constructor
  · intro h st hs k hk c hc
    have hm : c-k.rep ∈ H D := List.mem_flatMap.mpr
      ⟨st, hs, List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩
    simpa only [rowEval_sub, sub_eq_zero] using h _ hm
  · intro h r hr
    obtain ⟨st, hs, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    simpa only [rowEval_sub, sub_eq_zero] using h st hs k hk c hc

theorem M_positive_iff (D : Data n F) (α : Row n F) :
    (∀ r ∈ M D, 0 < rowEval r α) ↔
      ∀ st ∈ D.stars, increasingFrom 0 (gainValues st α) := by
  constructor
  · intro h st hs
    have hp : ∀ r ∈ incrementRowsFrom 0 st.knots, 0 < rowEval r α :=
      fun r hr => h r (List.mem_flatMap.mpr ⟨st, hs, hr⟩)
    simpa [gainValues] using (incrementRows_positive_iff α 0 st.knots).mp hp
  · intro h r hr
    obtain ⟨st, hs, hr⟩ := List.mem_flatMap.mp hr
    exact (incrementRows_positive_iff α 0 st.knots).mpr
      (by simpa [gainValues] using h st hs) r hr

theorem base_matrix_iff (D : Data n F) (α : Row n F) :
    base D α ↔ (∀ i, 0 < α i) ∧ (∀ r ∈ H D, rowEval r α = 0) ∧
      (∀ r ∈ M D, 0 < rowEval r α) := by
  rw [H_zero_iff, M_positive_iff]
  simp only [base, forall_and]

theorem signedRow_nonneg_iff (τ : Ori) (r α : Row n F) :
    0 ≤ rowEval (signedRow τ r) α ↔ compatibleEntry (rowEval r α) τ := by
  cases τ <;> simp [signedRow, compatibleEntry]

theorem signedRows_nonneg_iff (rs : List (Row n F)) (σ : List Ori) (α : Row n F)
    (hlen : rs.length = σ.length) :
    (∀ r ∈ signedRows rs σ, 0 ≤ rowEval r α) ↔
      compatibleCompletion (rs.map fun r => rowEval r α) σ := by
  induction rs generalizing σ with
  | nil => cases σ <;> simp_all [signedRows, compatibleCompletion]
  | cons r rs ih =>
    cases σ with
    | nil => simp at hlen
    | cons τ σ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [signedRows, compatibleCompletion, signedRow_nonneg_iff, ih σ hlen]

omit [IsStrictOrderedRing F] in
theorem G_nonneg_iff (stars : List (Star n F)) (patterns : List (List Ori))
    (α : Row n F) (hlen : stars.length = patterns.length) :
    (∀ r ∈ G stars patterns, 0 ≤ rowEval r α) ↔
      List.Forall₂ (fun st σ => ∀ r ∈ signedRows (curvatureRows st) σ,
        0 ≤ rowEval r α) stars patterns := by
  induction stars generalizing patterns with
  | nil => cases patterns <;> simp_all [G]
  | cons st sts ih =>
    cases patterns with
    | nil => simp at hlen
    | cons σ σs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      change (∀ r ∈ signedRows (curvatureRows st) σ ++ G sts σs, 0 ≤ rowEval r α) ↔ _
      constructor
      · intro h
        exact List.Forall₂.cons
          (fun r hr => h r (List.mem_append_left _ hr))
          ((ih σs hlen).mp (fun r hr => h r (List.mem_append_right _ hr)))
      · intro h
        cases h with
        | cons hhead htail =>
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hhead r hr
          · exact (ih σs hlen).mpr htail r hr

theorem list_choice {A B : Type*} (P : A → B → Prop) (xs : List A) :
    (∀ x ∈ xs, ∃ y, P x y) ↔ ∃ ys, List.Forall₂ P xs ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    constructor
    · intro h
      obtain ⟨y, hy⟩ := h x (by simp)
      obtain ⟨ys, hys⟩ := ih.mp (fun a ha => h a (by simp [ha]))
      exact ⟨y :: ys, List.Forall₂.cons hy hys⟩
    · rintro ⟨ys, hys⟩
      cases hys with
      | cons hy htail =>
        have ht := ih.mpr ⟨_, htail⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact ⟨_, hy⟩
        · exact ht a ha

theorem forall₂_and {A B : Type*} (P Q : A → B → Prop) (xs : List A) (ys : List B) :
    List.Forall₂ (fun x y => P x y ∧ Q x y) xs ys ↔
      List.Forall₂ P xs ys ∧ List.Forall₂ Q xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih, and_assoc, and_left_comm]

theorem shape_relation_iff (st : Star n F) (σ : List Ori) (τ : Ori) (K : Nat)
    (α : Row n F) :
    (compatibleCompletion (curvature st α) σ ∧ startsWith τ σ ∧ switchCount σ ≤ K) ↔
    ((σ.length = st.knots.length ∧ startsWith τ σ ∧ switchCount σ ≤ K) ∧
      ∀ r ∈ signedRows (curvatureRows st) σ, 0 ≤ rowEval r α) := by
  constructor
  · rintro ⟨hc, hs, hb⟩
    have hlen : σ.length = st.knots.length := by
      simpa using hc.length_eq.symm
    refine ⟨⟨hlen, hs, hb⟩, ?_⟩
    rw [signedRows_nonneg_iff _ _ _ (by simpa using hlen.symm), eval_curvatureRows]
    exact hc
  · rintro ⟨⟨hlen, hs, hb⟩, hG⟩
    refine ⟨?_, hs, hb⟩
    rw [signedRows_nonneg_iff _ _ _ (by simpa using hlen.symm), eval_curvatureRows] at hG
    exact hG

theorem shape_representation (stars : List (Star n F)) (τ : Ori) (K : Nat)
    (α : Row n F) :
    (∀ st ∈ stars, reversalAtMost τ K (curvature st α)) ↔
    ∃ patterns, admissible τ K stars patterns ∧
      List.Forall₂ (fun st σ => ∀ r ∈ signedRows (curvatureRows st) σ,
        0 ≤ rowEval r α) stars patterns := by
  change (∀ st ∈ stars, ∃ σ,
    compatibleCompletion (curvature st α) σ ∧ startsWith τ σ ∧ switchCount σ ≤ K) ↔ _
  rw [list_choice]
  constructor
  · rintro ⟨patterns, hp⟩
    have h := hp.imp (fun st σ h => (shape_relation_iff st σ τ K α).mp h)
    exact ⟨patterns, (forall₂_and _ _ _ _).mp h⟩
  · rintro ⟨patterns, ha, hg⟩
    have h := (forall₂_and _ _ _ _).mpr ⟨ha, hg⟩
    exact ⟨patterns, h.imp (fun st σ h => (shape_relation_iff st σ τ K α).mpr h)⟩

/-- The paper's H/M/G representation, for one and the same gain vector.
    All curvature constraints are weak inequalities; positive coordinates and
    the M rows are strict. Empty stars are covered by the same statement. -/
theorem fixed_matrix_representation (D : Data n F) (τ : Ori) (K : Nat) (α : Row n F) :
    fixedAt D τ K α ↔
      ∃ patterns, admissible τ K D.stars patterns ∧ matrixCell D patterns α := by
  constructor
  · rintro ⟨hbase, hshape⟩
    obtain ⟨patterns, ha, hg⟩ := (shape_representation D.stars τ K α).mp hshape
    obtain ⟨hp, hH, hM⟩ := (base_matrix_iff D α).mp hbase
    have hlen := ha.length_eq
    exact ⟨patterns, ha, hp, hH, hM, hlen.symm,
      (G_nonneg_iff _ _ _ hlen).mpr hg⟩
  · rintro ⟨patterns, ha, hp, hH, hM, hlen, hG⟩
    refine ⟨(base_matrix_iff D α).mpr ⟨hp, hH, hM⟩, ?_⟩
    exact (shape_representation D.stars τ K α).mpr
      ⟨patterns, ha, (G_nonneg_iff _ _ _ hlen.symm).mp hG⟩

def signWords : Nat → List (List Ori)
  | 0 => [[]]
  | m+1 => (signWords m).flatMap fun σ => [.plus :: σ, .minus :: σ]

theorem mem_signWords (m : Nat) (σ : List Ori) : σ ∈ signWords m ↔ σ.length = m := by
  induction m generalizing σ with
  | zero => simp [signWords]
  | succ m ih =>
    cases σ with
    | nil => simp [signWords]
    | cons τ σ =>
      cases τ <;> simp [signWords, ih]

def patternWords : List (Star n F) → List (List (List Ori))
  | [] => [[]]
  | st :: sts => (signWords st.knots.length).flatMap fun σ =>
      (patternWords sts).map fun σs => σ :: σs

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem mem_patternWords (stars : List (Star n F)) (patterns : List (List Ori)) :
    patterns ∈ patternWords stars ↔
      List.Forall₂ (fun st σ => σ.length = st.knots.length) stars patterns := by
  induction stars generalizing patterns with
  | nil => simp [patternWords]
  | cons st sts ih =>
    cases patterns with
    | nil => simp [patternWords]
    | cons σ σs => simp [patternWords, mem_signWords, ih]

noncomputable def allowedPatterns (D : Data n F) (τ : Ori) (K : Nat) :
    List (List (List Ori)) := by
  classical
  exact (patternWords D.stars).filter (admissible τ K D.stars)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem mem_allowedPatterns (D : Data n F) (τ : Ori) (K : Nat) (patterns : List (List Ori)) :
    patterns ∈ allowedPatterns D τ K ↔ admissible τ K D.stars patterns := by
  classical
  simp only [allowedPatterns, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro ha
    exact ⟨(mem_patternWords _ _).mpr (ha.imp (fun _ _ h => h.1)), ha⟩

/-- The representation is an explicitly finite disjunction, with no arbitrary
    selection of a different gain vector for different stars. -/
theorem finite_matrix_representation (D : Data n F) (τ : Ori) (K : Nat) (α : Row n F) :
    fixedAt D τ K α ↔
      ∃ patterns ∈ allowedPatterns D τ K, matrixCell D patterns α := by
  simp only [mem_allowedPatterns]
  exact fixed_matrix_representation D τ K α

end Kodd
