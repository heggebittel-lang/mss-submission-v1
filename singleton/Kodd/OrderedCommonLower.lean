import Kodd.OrderedZeroLower
import Kodd.OrderedEvenEscape
import Kodd.OrderedSingletonEscape

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The critical-budget reduction over the actual report field. This
    proof uses the older affine-segment construction over that field. -/
theorem critical_common_escape (D : Dataset n F) (τ : Ori) (K : ℕ)
    (hK : 1 ≤ K) (hQ : D.queryCount ≤ fixedBudget K) (hh : D.FixedFits τ (K+1)) :
    D.CommonFits K := by
  classical
  by_cases hl : D.FixedFits τ K
  · apply (commonFits_iff D K).mpr
    cases τ
    · exact Or.inl hl
    · exact Or.inr hl
  have he := le_antisymm hQ (fixed_lower D τ K hh hl)
  obtain ⟨N⟩ := ordered_normal_form_exists D τ hK hh hl he
  rcases (show K%2 = 0 ∨ K%2 = 1 by omega) with hp | hp
  · exact ordered_even_targets_escape N hK (N.even_case hp).1
  · rcases N.odd_case hp with ⟨_,hall⟩ | ⟨htargets,_⟩
    · exact ordered_singleton_escape N hK hall
    · exact ordered_even_targets_escape N hK htargets

/-- Theorem 3.1, unknown common initial direction. The new direction is
    existentially chosen once, with one gain vector for all the stars. -/
theorem common_lower (D : Dataset n F) (K : ℕ)
    (hQ : D.queryCount ≤ fixedBudget K) (hh : D.CommonFits (K+1)) :
    D.CommonFits K := by
  by_cases hK : K = 0
  · subst K
    exact common_zero_lower D hQ hh
  rcases (commonFits_iff D (K+1)).mp hh with hp | hm
  · exact critical_common_escape D .plus K (by omega) hQ hp
  · exact critical_common_escape D .minus K (by omega) hQ hm

theorem common_budget_lower (D : Dataset n F) (K : ℕ)
    (hh : D.CommonFits (K+1)) (hl : ¬D.CommonFits K) :
    fixedBudget K+1 ≤ D.queryCount := by
  by_contra hQ
  exact hl (common_lower D K (by omega) hh)

end Kodd.OrderedReport
