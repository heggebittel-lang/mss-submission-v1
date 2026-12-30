import Kodd.SharpSmoothing

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

omit [IsStrictOrderedRing F] in
theorem focal_not_lower_of_global_failure (D : Data n F) (st : Star n F)
    (α : Row n F) (τ : Ori) (K : Nat) (hhigh : fixedAt D τ (K+1) α)
    (hnot : ¬∃ β, fixedAt D τ K β)
    (houtside : ∀ s ∈ D.stars, s ≠ st → s.knots.length ≤ K+1) :
    ¬reversalAtMost τ K (curvature st α) := by
  intro hfocal
  apply hnot
  refine ⟨α, hhigh.1, ?_⟩
  intro s hs
  by_cases heq : s = st
  · exact heq ▸ hfocal
  · exact tighten_of_length_le τ K _ (hhigh.2 s hs) (by simpa using houtside s hs heq)

/-- Every internal odd focal source after the first must actually occur as
    an outside physical-query source. Mere target incidence is insufficient. -/
theorem odd_internal_source_forced (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K r : Nat) (i : Fin n) (pre post : List (Knot n F)) (a k c : Knot n F)
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α) (hnot : ¬∃ β, fixedAt D τ K β)
    (hrecorded : ∀ s ∈ D.stars, ∀ q ∈ s.knots, q.rep ∈ q.sources)
    (hknots : st.knots = pre ++ a::k::c::post) (hpre : pre.length = 2*r+1)
    (hkrep : k.rep = basisRow i) (hkeep : ∀ q ∈ pre ++ a::c::post, q.rep i = 0)
    (htarget : st.target ≠ i) (hties : ∀ q ∈ st.knots, ∀ s ∈ q.sources, s i = q.rep i)
    (hab : a.threshold < k.threshold) (hbc : k.threshold < c.threshold)
    (hdepth : st.knots.length = K+2)
    (houtside : ∀ s ∈ D.stars, s ≠ st → s.knots.length ≤ K+1) :
    ∃ s ∈ D.stars, s ≠ st ∧ ∃ q ∈ s.knots, ∃ source ∈ q.sources, source i ≠ 0 := by
  have hfnot := focal_not_lower_of_global_failure D st α τ K hhigh hnot houtside
  have hsign := sharp_chord_sign_at_odd st α τ K r pre post a k c hknots hpre hdepth
    (hhigh.2 st hst) hfnot
  rw [hkrep, rowEval_basis] at hsign
  have hmove := sharp_chord_direction τ (rowEval a.rep α) (α i) (rowEval c.rep α)
    (k.threshold-a.threshold) (c.threshold-k.threshold) (sub_pos.mpr hab) (sub_pos.mpr hbc) hsign
  apply external_source_forcing D st i τ K hrecorded hnot
  intro hunused
  exact ⟨_, internal_chord_escape D st α τ K i pre post a k c hst hhigh hknots hkrep hkeep
    htarget hties hab hbc hdepth.le houtside hunused hmove⟩

/-- The odd terminal source is covered with the dynamically recomputed mean,
    including depth three (K=1). -/
theorem odd_terminal_source_forced (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K r : Nat) (i : Fin n) (pre : List (Knot n F)) (a p k : Knot n F)
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α) (hnot : ¬∃ β, fixedAt D τ K β)
    (hrecorded : ∀ s ∈ D.stars, ∀ q ∈ s.knots, q.rep ∈ q.sources)
    (hknots : st.knots = pre ++ [a,p,k]) (hpre : pre.length = 2*r)
    (hkrep : k.rep = basisRow i) (hkeep : ∀ q ∈ pre ++ [a,p], q.rep i = 0)
    (htarget : st.target ≠ i) (hties : ∀ q ∈ st.knots, ∀ s ∈ q.sources, s i = q.rep i)
    (hap : a.threshold < p.threshold) (hpk : p.threshold < k.threshold)
    (hdepth : st.knots.length = K+2)
    (houtside : ∀ s ∈ D.stars, s ≠ st → s.knots.length ≤ K+1) :
    ∃ s ∈ D.stars, s ≠ st ∧ ∃ q ∈ s.knots, ∃ source ∈ q.sources, source i ≠ 0 := by
  have hfnot := focal_not_lower_of_global_failure D st α τ K hhigh hnot houtside
  have hsign := sharp_terminal_sign_at_odd st α τ K r pre a p k hknots hpre hdepth
    (hhigh.2 st hst) hfnot
  rw [hkrep, rowEval_basis] at hsign
  have hmove := sharp_terminal_direction τ (rowEval a.rep α) (rowEval p.rep α) (α i)
    (p.threshold-a.threshold) (k.threshold-p.threshold) (sub_pos.mpr hap) (sub_pos.mpr hpk) hsign
  apply external_source_forcing D st i τ K hrecorded hnot
  intro hunused
  exact ⟨_, terminal_mean_escape D st α τ K i pre a p k hst hhigh hknots hkrep hkeep
    htarget hties hap hpk hdepth.le houtside hunused hmove⟩

end Kodd
