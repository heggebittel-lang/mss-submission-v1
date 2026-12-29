import Kodd.AffineData

set_option autoImplicit false

namespace Kodd

variable {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem directionNonnegative_add (τ : Ori) (x y : F)
    (hx : directionNonnegative τ x) (hy : directionNonnegative τ y) :
    directionNonnegative τ (x+y) := by
  cases τ with
  | plus => exact add_nonneg hx hy
  | minus => exact add_nonpos hx hy

/-- Positive exact neutralization of a network with at most one dependency
    edge. Both initial directions are handled by the same field algebra. -/
theorem one_edge_neutral_endpoint (τ : Ori) (dep : I → Option I) (A w x : I → F)
    (hA : ∀ i, 0 < A i) (hw : ∀ i, 0 < w i)
    (hsingle : ∀ i j, dep i = some j → ∀ k, k ≠ i → dep k = none)
    (hnoloop : ∀ i, dep i ≠ some i)
    (hinitial : ∀ i, directionNonnegative τ
      (x i - match dep i with | none => A i | some j => w i*x j)) :
    ∃ y : I → F, (∀ i, 0 < y i) ∧
      (∀ i, y i = match dep i with | none => A i | some j => w i*y j) ∧
      (∀ i, directionNonnegative τ (x i-y i)) := by
  classical
  by_cases hedge : ∃ i j, dep i = some j
  · obtain ⟨i, j, hij⟩ := hedge
    have hji : j ≠ i := by intro heq; subst j; exact hnoloop i hij
    have hjnone := hsingle i j hij j hji
    let y := Function.update A i (w i*A j)
    have hyi : y i = w i*A j := by simp [y]
    have hyother : ∀ k, k ≠ i → y k = A k := by intro k hk; simp [y, hk]
    refine ⟨y, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k; rw [hyi]; exact mul_pos (hw i) (hA j)
      · rw [hyother k hk]; exact hA k
    · intro k
      by_cases hk : k = i
      · subst k; simp only [hij, hyi, hyother j hji]
      · rw [hsingle i j hij k hk, hyother k hk]
    · intro k
      by_cases hk : k = i
      · subst k
        have hfirst : directionNonnegative τ (x i-w i*x j) := by
          simpa only [hij] using hinitial i
        have hsecond : directionNonnegative τ (x j-A j) := by
          simpa only [hjnone] using hinitial j
        have hm := directionNonnegative_mul τ (w i) _ (hw i).le hsecond
        have ha := directionNonnegative_add τ _ _ hfirst hm
        have heq : x i-y i = (x i-w i*x j)+w i*(x j-A j) := by rw [hyi]; ring
        exact heq ▸ ha
      · rw [hyother k hk]
        simpa only [hsingle i j hij k hk] using hinitial k
  · have hnone : ∀ i, dep i = none := by
      intro i
      cases hi : dep i with
      | none => rfl
      | some j => exact (hedge ⟨i, j, hi⟩).elim
    exact ⟨A, hA, by simp [hnone], fun i => by simpa only [hnone i] using hinitial i⟩

end Kodd
