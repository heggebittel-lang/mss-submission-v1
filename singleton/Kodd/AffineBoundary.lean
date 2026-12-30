import Kodd.Smoothing

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def affineAt (t a b : F) : F := (1-t)*a+t*b

theorem affineAt_nonnegative_before (a b s t : F)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 ≤ affineAt t a b) : 0 ≤ affineAt s a b := by
  unfold affineAt at *
  by_cases hba : a ≤ b
  · have hprod := mul_nonneg hs (sub_nonneg.mpr hba)
    nlinarith
  · have hprod := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr (le_of_not_ge hba))
    nlinarith

theorem affineAt_positive (t a b : F) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < affineAt t a b := by
  unfold affineAt
  by_cases hzero : t = 0
  · simp [hzero, ha]
  · have h1 := mul_nonneg (sub_nonneg.mpr ht1) ha.le
    have h2 := mul_pos (lt_of_le_of_ne ht (Ne.symm hzero)) hb
    linarith

/-- Along any finite family of affine inequalities initially strict, one can
    reach the proposed endpoint or a first zero while keeping every inequality
    weakly valid. The parameter stays in the original ordered field. -/
theorem finite_affine_boundary {I : Type*} (S : Finset I) (a b : I → F)
    (ha : ∀ i ∈ S, 0 < a i) :
    ∃ t : F, 0 < t ∧ t ≤ 1 ∧ (∀ i ∈ S, 0 ≤ affineAt t (a i) (b i)) ∧
      (t = 1 ∨ ∃ i ∈ S, affineAt t (a i) (b i) = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_refl _, by simp, Or.inl rfl⟩
  | @insert i S hi ih =>
    have hai := ha i (Finset.mem_insert_self _ _)
    have haS : ∀ j ∈ S, 0 < a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    obtain ⟨t, ht, ht1, hclosed, hend⟩ := ih haS
    by_cases hgood : 0 ≤ affineAt t (a i) (b i)
    · refine ⟨t, ht, ht1, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hgood
        · exact hclosed j hj
      · rcases hend with h1 | ⟨j, hj, hz⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, hz⟩
    · have hbad : affineAt t (a i) (b i) < 0 := lt_of_not_ge hgood
      have hden : 0 < a i-b i := by
        by_contra hn
        have hab : a i ≤ b i := by linarith
        have hp := mul_nonneg ht.le (sub_nonneg.mpr hab)
        unfold affineAt at hbad
        nlinarith
      let s := a i/(a i-b i)
      have hs : 0 < s := div_pos hai hden
      have hst : s < t := by
        apply (div_lt_iff₀ hden).mpr
        unfold affineAt at hbad
        nlinarith
      have hzero : affineAt s (a i) (b i) = 0 := by
        dsimp [affineAt, s]
        field_simp [hden.ne']
        ring
      refine ⟨s, hs, hst.le.trans ht1, ?_, Or.inr ⟨i, Finset.mem_insert_self _ _, hzero⟩⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hzero]
      · exact affineAt_nonnegative_before (a j) (b j) s t (haS j hj).le hs.le hst.le
          (hclosed j hj)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem rowEval_affineAt {n : Nat} (r α β : Row n F) (t : F) :
    rowEval r (fun i => affineAt t (α i) (β i)) = affineAt t (rowEval r α) (rowEval r β) := by
  simp only [rowEval, affineAt, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

end Kodd
