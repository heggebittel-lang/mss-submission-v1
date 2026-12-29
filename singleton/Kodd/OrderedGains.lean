import Kodd.Matrix

set_option autoImplicit false

namespace Kodd

theorem increasingFrom_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a : F) (xs : List F) :
    increasingFrom a xs ↔ (∀ x ∈ xs, a < x) ∧ xs.Pairwise (· < ·) := by
  induction xs generalizing a with
  | nil => simp [increasingFrom]
  | cons x xs ih =>
    rw [increasingFrom, ih, List.pairwise_cons]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨hax, hx, hp⟩
      exact ⟨⟨hax, fun y hy => hax.trans (hx y hy)⟩, hx, hp⟩
    · rintro ⟨⟨hax, _⟩, hx, hp⟩
      exact ⟨hax, hx, hp⟩

end Kodd
