import Kodd.ReversalGeometry

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

def zeroHead (ds : List F) : Prop := ds = [] ∨ ∃ xs, ds = 0::xs

omit [IsStrictOrderedRing F] in
theorem zeroHead_short (τ : Ori) (K : Nat) (ds : List F)
    (hz : zeroHead ds) (hlen : ds.length ≤ K+1) : reversalAtMost τ K ds := by
  rcases hz with rfl | ⟨xs, rfl⟩
  · exact reversal_nil τ K
  · apply (saturated_cons τ K 0 xs (by simpa using hlen)).mpr
    cases τ <;> simp [compatibleEntry]

omit [IsStrictOrderedRing F] in
/-- A single common direction works for the focal star and every outside
    star. The direction is chosen once, after fixing the same gain vector. -/
theorem common_zero_heads (D : Data n F) (K : Nat) (α : Row n F)
    (hK : 1 ≤ K) (hbase : base D α) (focal : Star n F) (_hfocal : focal ∈ D.stars)
    (hfzero : zeroHead (curvature focal α)) (hflen : focal.knots.length ≤ K+2)
    (houtside : ∀ st ∈ D.stars, st ≠ focal → st.knots.length ≤ 2 ∧ zeroHead (curvature st α)) :
    commonAt D K α := by
  have hf : ∃ τ : Ori, reversalAtMost τ K (curvature focal α) := by
    rcases hfzero with hnil | ⟨xs, hxs⟩
    · exact ⟨.plus, hnil ▸ reversal_nil .plus K⟩
    · rw [hxs]
      apply zero_head_direction
      have hl : (curvature focal α).length = focal.knots.length := by simp
      rw [hxs] at hl
      simp only [List.length_cons] at hl
      omega
  obtain ⟨τ, hτ⟩ := hf
  have hfixed : fixedAt D τ K α := by
    refine ⟨hbase, ?_⟩
    intro st hst
    by_cases heq : st = focal
    · exact heq ▸ hτ
    · obtain ⟨hlen, hz⟩ := houtside st hst heq
      apply zeroHead_short τ K _ hz
      have hl : (curvature st α).length = st.knots.length := by simp
      omega
  cases τ with
  | plus => exact Or.inl hfixed
  | minus => exact Or.inr hfixed

end Kodd
