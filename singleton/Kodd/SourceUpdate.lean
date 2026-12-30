import Kodd.ReversalGeometry

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

def unusedSourceOutside (D : Data n F) (focal : Star n F) (i : Fin n) : Prop :=
  ∀ st ∈ D.stars, st ≠ focal → ∀ k ∈ st.knots, k.rep i = 0 ∧
    ∀ c ∈ k.sources, c i = 0

omit [IsStrictOrderedRing F] in
theorem star_base_same_gains (st : Star n F) (α β : Row n F)
    (hb : ties st α ∧ increasingFrom 0 (gainValues st α))
    (hrep : ∀ k ∈ st.knots, rowEval k.rep β = rowEval k.rep α)
    (hsource : ∀ k ∈ st.knots, ∀ c ∈ k.sources, rowEval c β = rowEval c α) :
    ties st β ∧ increasingFrom 0 (gainValues st β) := by
  constructor
  · intro k hk c hc
    rw [hsource k hk c hc, hrep k hk]
    exact hb.1 k hk c hc
  · have heq : gainValues st β = gainValues st α := by
      apply List.map_congr_left
      intro k hk
      exact hrep k hk
    rw [heq]
    exact hb.2

omit [IsStrictOrderedRing F] in
theorem base_update_outside (D : Data n F) (focal : Star n F) (α : Row n F)
    (i : Fin n) (v : F) (hbase : base D α) (hv : 0 < v)
    (hunused : unusedSourceOutside D focal i)
    (hfocal : ties focal (Function.update α i v) ∧
      increasingFrom 0 (gainValues focal (Function.update α i v))) :
    base D (Function.update α i v) := by
  classical
  refine ⟨?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simpa using hv
    · simpa [Function.update_of_ne hji] using hbase.1 j
  · intro st hst
    by_cases heq : st = focal
    · exact heq ▸ hfocal
    · apply star_base_same_gains st α _ (hbase.2 st hst)
      · intro k hk
        exact rowEval_update_of_unused k.rep α i v (hunused st hst heq k hk).1
      · intro k hk c hc
        exact rowEval_update_of_unused c α i v ((hunused st hst heq k hk).2 c hc)

theorem outside_reversal_update (D : Data n F) (focal st : Star n F)
    (α : Row n F) (i : Fin n) (v : F) (τ : Ori) (K : Nat)
    (hst : st ∈ D.stars) (hne : st ≠ focal)
    (hunused : unusedSourceOutside D focal i)
    (hmove : directionNonnegative τ (α i-v))
    (hrev : reversalAtMost τ K (curvature st α)) :
    reversalAtMost τ K (curvature st (Function.update α i v)) := by
  classical
  apply target_monotone_reversal st α _ τ K _ _ hrev
  · intro k hk
    exact rowEval_update_of_unused k.rep α i v (hunused st hst hne k hk).1
  · by_cases heq : st.target = i
    · simpa [heq] using hmove
    · simp only [Function.update_of_ne heq, sub_self]
      cases τ <;> exact le_rfl

/-- A safe same-direction focal smoothing is a global lower-order witness
    whenever the changed coordinate is absent from all outside sources. An
    attribute may still occur as an outside target. -/
theorem unused_source_smoothing_escape (D : Data n F) (focal : Star n F)
    (α : Row n F) (i : Fin n) (v : F) (τ : Ori) (K : Nat)
    (hhigh : fixedAt D τ (K+1) α) (hv : 0 < v)
    (hunused : unusedSourceOutside D focal i)
    (hmove : directionNonnegative τ (α i-v))
    (hdepth : ∀ st ∈ D.stars, st ≠ focal → st.knots.length ≤ K+1)
    (hfocalbase : ties focal (Function.update α i v) ∧
      increasingFrom 0 (gainValues focal (Function.update α i v)))
    (hfocal : reversalAtMost τ K (curvature focal (Function.update α i v))) :
    fixedAt D τ K (Function.update α i v) := by
  refine ⟨base_update_outside D focal α i v hhigh.1 hv hunused hfocalbase, ?_⟩
  intro st hst
  by_cases heq : st = focal
  · exact heq ▸ hfocal
  · apply outside_reversal_update D focal st α i v τ K hst heq hunused hmove
    exact tighten_of_length_le τ K _ (hhigh.2 st hst) (by simpa using hdepth st hst heq)

omit [IsStrictOrderedRing F] in
/-- Source-role protection, as opposed to mere source-or-target incidence.
    Recorded representatives guarantee the resulting role is a physical query. -/
theorem external_source_forcing (D : Data n F) (focal : Star n F) (i : Fin n)
    (τ : Ori) (K : Nat)
    (hrep : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ k.sources)
    (hnot : ¬∃ α, fixedAt D τ K α)
    (hescape : unusedSourceOutside D focal i → ∃ α, fixedAt D τ K α) :
    ∃ st ∈ D.stars, st ≠ focal ∧ ∃ k ∈ st.knots, ∃ c ∈ k.sources, c i ≠ 0 := by
  classical
  by_contra hn
  apply hnot
  apply hescape
  intro st hst hne k hk
  have hzero : ∀ c ∈ k.sources, c i = 0 := by
    intro c hc
    by_contra hci
    exact hn ⟨st, hst, hne, k, hk, c, hc, hci⟩
  exact ⟨hzero k.rep (hrep st hst k hk), hzero⟩

end Kodd
