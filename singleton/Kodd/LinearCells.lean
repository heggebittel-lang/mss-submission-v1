import Kodd.Matrix

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

def strictCone (hs ms gs : List (Row n F)) : Set (Row n F) :=
  {α | (∀ i, 0 < α i) ∧ (∀ r ∈ hs, rowEval r α = 0) ∧
    (∀ r ∈ ms, 0 < rowEval r α) ∧ (∀ r ∈ gs, 0 ≤ rowEval r α)}

def weakCone (hs ms gs : List (Row n F)) : Set (Row n F) :=
  {α | (∀ i, 0 ≤ α i) ∧ (∀ r ∈ hs, rowEval r α = 0) ∧
    (∀ r ∈ ms, 0 ≤ rowEval r α) ∧ (∀ r ∈ gs, 0 ≤ rowEval r α)}

def unitCone (hs ms gs : List (Row n F)) : Set (Row n F) :=
  {α | (∀ i, 1 ≤ α i) ∧ (∀ r ∈ hs, rowEval r α = 0) ∧
    (∀ r ∈ ms, 1 ≤ rowEval r α) ∧ (∀ r ∈ gs, 0 ≤ rowEval r α)}

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem rowEval_scale_assignment (r α : Row n F) (t : F) :
    rowEval r (fun i => t * α i) = t * rowEval r α := by
  simp [rowEval, Finset.mul_sum, mul_left_comm]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem rowEval_add_assignment (r α β : Row n F) :
    rowEval r (fun i => α i + β i) = rowEval r α + rowEval r β := by
  simp [rowEval, mul_add, Finset.sum_add_distrib]

theorem scale_positive_list (xs : List F) (hxs : ∀ x ∈ xs, 0 < x) :
    ∃ t : F, 0 < t ∧ ∀ x ∈ xs, 1 ≤ t * x := by
  induction xs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons a xs ih =>
    have ha := hxs a (by simp)
    obtain ⟨t, ht, hb⟩ := ih (fun x hx => hxs x (by simp [hx]))
    refine ⟨max t (1/a), ht.trans_le (le_max_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hx
    · subst x
      exact (div_le_iff₀ ha).mp (le_max_right t (1/a))
    · exact (hb x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (le_of_lt (hxs x (by simp [hx]))))

theorem unitCone_subset_strictCone (hs ms gs : List (Row n F)) :
    unitCone hs ms gs ⊆ strictCone hs ms gs := by
  rintro α ⟨hp, hH, hM, hG⟩
  exact ⟨fun i => zero_lt_one.trans_le (hp i), hH,
    fun r hr => zero_lt_one.trans_le (hM r hr), hG⟩

/-- Homogeneity eliminates every strict positive constraint by one common
    positive scaling. Curvature rows remain weak, including equality-only
    feasible branches. This statement also covers dimension zero. -/
theorem strictCone_nonempty_iff_unitCone (hs ms gs : List (Row n F)) :
    (strictCone hs ms gs).Nonempty ↔ (unitCone hs ms gs).Nonempty := by
  constructor
  · rintro ⟨α, hp, hH, hM, hG⟩
    let vals := (List.finRange n).map α ++ ms.map (fun r => rowEval r α)
    have hv : ∀ x ∈ vals, 0 < x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact hp i
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hM r hr
    obtain ⟨t, ht, hb⟩ := scale_positive_list vals hv
    refine ⟨fun i => t*α i, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hb _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, rfl⟩))
    · intro r hr
      simp [hH r hr]
    · intro r hr
      rw [rowEval_scale_assignment]
      exact hb _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    · intro r hr
      rw [rowEval_scale_assignment]
      exact mul_nonneg ht.le (hG r hr)
  · rintro ⟨α, hα⟩
    exact ⟨α, unitCone_subset_strictCone hs ms gs hα⟩

omit [IsStrictOrderedRing F] in
theorem matrixCell_iff_strictCone (D : Data n F) (patterns : List (List Ori)) (α : Row n F) :
    matrixCell D patterns α ↔
      patterns.length = D.stars.length ∧ α ∈ strictCone (H D) (M D) (G D.stars patterns) := by
  simp only [matrixCell, strictCone, Set.mem_ofPred_eq]
  tauto

theorem matrixCell_nonempty_iff_unit (D : Data n F) (patterns : List (List Ori)) :
    (∃ α, matrixCell D patterns α) ↔
      patterns.length = D.stars.length ∧ (unitCone (H D) (M D) (G D.stars patterns)).Nonempty := by
  simp only [matrixCell_iff_strictCone, exists_and_left]
  exact and_congr_right (fun _ => strictCone_nonempty_iff_unitCone _ _ _)

/-- Exact finite LP interface: one shared gain assignment has all positive
    coordinates and M rows bounded below by one. No strict G row is used. -/
theorem finite_unit_LP_representation (D : Data n F) (τ : Ori) (K : Nat) :
    (∃ α, fixedAt D τ K α) ↔
      ∃ patterns ∈ allowedPatterns D τ K,
        (unitCone (H D) (M D) (G D.stars patterns)).Nonempty := by
  constructor
  · rintro ⟨α, ha⟩
    obtain ⟨patterns, hp, hc⟩ := (finite_matrix_representation D τ K α).mp ha
    exact ⟨patterns, hp, ((matrixCell_nonempty_iff_unit D patterns).mp ⟨α, hc⟩).2⟩
  · rintro ⟨patterns, hp, hu⟩
    have hlen := ((mem_allowedPatterns D τ K patterns).mp hp).length_eq.symm
    obtain ⟨α, hc⟩ := (matrixCell_nonempty_iff_unit D patterns).mpr ⟨hlen, hu⟩
    exact ⟨α, (finite_matrix_representation D τ K α).mpr ⟨patterns, hp, hc⟩⟩

omit [IsStrictOrderedRing F] in
theorem strictCone_subset_weakCone (hs ms gs : List (Row n F)) :
    strictCone hs ms gs ⊆ weakCone hs ms gs := by
  rintro α ⟨hp, hH, hM, hG⟩
  exact ⟨fun i => (hp i).le, hH, fun r hr => (hM r hr).le, hG⟩

theorem positive_perturbation (hs ms gs : List (Row n F))
    (z x : Row n F) (hz : z ∈ weakCone hs ms gs) (hx : x ∈ strictCone hs ms gs)
    (t : F) (ht : 0 < t) : (fun i => z i + t*x i) ∈ strictCone hs ms gs := by
  rcases hz with ⟨hzp, hzH, hzM, hzG⟩
  rcases hx with ⟨hxp, hxH, hxM, hxG⟩
  refine ⟨fun i => add_pos_of_nonneg_of_pos (hzp i) (mul_pos ht (hxp i)), ?_, ?_, ?_⟩
  · intro r hr
    simp [hzH r hr, hxH r hr]
  · intro r hr
    rw [rowEval_add_assignment, rowEval_scale_assignment]
    exact add_pos_of_nonneg_of_pos (hzM r hr) (mul_pos ht (hxM r hr))
  · intro r hr
    rw [rowEval_add_assignment, rowEval_scale_assignment]
    exact add_nonneg (hzG r hr) (mul_nonneg ht.le (hxG r hr))

end Kodd
