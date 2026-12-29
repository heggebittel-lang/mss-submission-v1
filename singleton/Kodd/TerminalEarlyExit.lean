import Kodd.SharpSmoothing

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

/-- The last mean is read from the current gain vector. Crossing it in the
    safe direction already rules out a sharp (K+1)-reversal focal star. -/
theorem terminal_feedback_early_exit (st : Star n F) (α : Row n F) (τ : Ori) (K r : Nat)
    (pre : List (Knot n F)) (a p k : Knot n F)
    (hknots : st.knots = pre ++ [a,p,k]) (hpre : pre.length = 2*r)
    (hdepth : st.knots.length = K+2) (hap : a.threshold < p.threshold) (hpk : p.threshold < k.threshold)
    (hhigh : reversalAtMost τ (K+1) (curvature st α))
    (hc : directionNonnegative τ
      (terminalMean (rowEval a.rep α) (rowEval p.rep α)
        (p.threshold-a.threshold) (k.threshold-p.threshold)-rowEval k.rep α)) :
    reversalAtMost τ K (curvature st α) := by
  by_contra hn
  have hs := sharp_terminal_sign_at_odd st α τ K r pre a p k hknots hpre hdepth hhigh hn
  have he := terminalMean_difference (rowEval a.rep α) (rowEval p.rep α) (rowEval k.rep α)
    (p.threshold-a.threshold) (k.threshold-p.threshold) (sub_pos.mpr hap) (sub_pos.mpr hpk)
  cases τ with
  | plus =>
    have hp := (forcedSign_plus_iff _).mp hs
    have hc' : 0 ≤ terminalMean (rowEval a.rep α) (rowEval p.rep α)
      (p.threshold-a.threshold) (k.threshold-p.threshold)-rowEval k.rep α := hc
    nlinarith [sub_pos.mpr hpk]
  | minus =>
    have hm := (forcedSign_minus_iff _).mp hs
    have hc' : terminalMean (rowEval a.rep α) (rowEval p.rep α)
      (p.threshold-a.threshold) (k.threshold-p.threshold)-rowEval k.rep α ≤ 0 := hc
    nlinarith [sub_pos.mpr hpk]

theorem dataset_terminal_early_exit (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K r : Nat) (pre : List (Knot n F)) (a p k : Knot n F)
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α)
    (hknots : st.knots = pre ++ [a,p,k]) (hpre : pre.length = 2*r)
    (hdepth : st.knots.length = K+2) (hap : a.threshold < p.threshold) (hpk : p.threshold < k.threshold)
    (houtside : ∀ u ∈ D.stars, u ≠ st → u.knots.length ≤ K+1)
    (hc : directionNonnegative τ
      (terminalMean (rowEval a.rep α) (rowEval p.rep α)
        (p.threshold-a.threshold) (k.threshold-p.threshold)-rowEval k.rep α)) :
    fixedAt D τ K α := by
  refine ⟨hhigh.1,?_⟩
  intro u hu
  by_cases heq : u = st
  · subst u
    exact terminal_feedback_early_exit st α τ K r pre a p k hknots hpre hdepth hap hpk (hhigh.2 st hst) hc
  · exact tighten_of_length_le τ K _ (hhigh.2 u hu) (by simpa using houtside u hu heq)

end Kodd
