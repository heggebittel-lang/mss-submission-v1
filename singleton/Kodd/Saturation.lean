import Kodd.Matrix
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

def headCompatible (τ : Ori) : List F → Prop
  | [] => True
  | x :: _ => compatibleEntry x τ

def commonAt (D : Data n F) (K : Nat) (α : Row n F) : Prop :=
  fixedAt D .plus K α ∨ fixedAt D .minus K α

def freeAt (D : Data n F) (K : Nat) (α : Row n F) : Prop :=
  base D α ∧ ∀ st ∈ D.stars, ∃ τ : Ori, reversalAtMost τ K (curvature st α)

def maxDepth (D : Data n F) : Nat := (D.stars.map fun st => st.knots.length).foldr max 0

def saturationBudget (D : Data n F) : Nat := maxDepth D - 1

theorem member_le_foldr_max (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with hxa | hxa
    · subst x
      exact le_max_left _ _
    · exact (ih hxa).trans (le_max_right _ _)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem depth_le_maxDepth (D : Data n F) (st : Star n F) (hst : st ∈ D.stars) :
    st.knots.length ≤ maxDepth D :=
  member_le_foldr_max _ _ (List.mem_map.mpr ⟨st, hst, rfl⟩)

omit [IsStrictOrderedRing F] in
theorem saturated_reversal (τ : Ori) (K : Nat) (ds : List F) (hlen : ds.length ≤ K+1) :
    reversalAtMost τ K ds ↔ headCompatible τ ds := by
  cases ds with
  | nil => simp [headCompatible, reversal_nil]
  | cons x xs =>
    exact saturated_cons τ K x xs (Nat.le_of_succ_le_succ hlen)

omit [IsStrictOrderedRing F] in
/-- Saturation is pointwise in the original gain vector. -/
theorem fixedAt_saturation (D : Data n F) (τ : Ori) (K : Nat) (α : Row n F)
    (hK : saturationBudget D ≤ K) :
    fixedAt D τ K α ↔
      base D α ∧ ∀ st ∈ D.stars, headCompatible τ (curvature st α) := by
  have hlen : ∀ st ∈ D.stars, (curvature st α).length ≤ K+1 := by
    intro st hst
    rw [curvature_length]
    have hd := depth_le_maxDepth D st hst
    unfold saturationBudget at hK
    omega
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun st hst => (saturated_reversal τ K _ (hlen st hst)).mp (h st hst)⟩
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun st hst => (saturated_reversal τ K _ (hlen st hst)).mpr (h st hst)⟩

omit [IsStrictOrderedRing F] in
theorem commonAt_saturation (D : Data n F) (K : Nat) (α : Row n F)
    (hK : saturationBudget D ≤ K) :
    commonAt D K α ↔ base D α ∧
      ((∀ st ∈ D.stars, headCompatible .plus (curvature st α)) ∨
       (∀ st ∈ D.stars, headCompatible .minus (curvature st α))) := by
  unfold commonAt
  rw [fixedAt_saturation D .plus K α hK, fixedAt_saturation D .minus K α hK]
  exact and_or_left.symm

omit [IsStrictOrderedRing F] in
theorem freeAt_saturation (D : Data n F) (K : Nat) (α : Row n F)
    (hK : saturationBudget D ≤ K) : freeAt D K α ↔ base D α := by
  constructor
  · exact And.left
  · intro hb
    refine ⟨hb, ?_⟩
    intro st hst
    have hd := depth_le_maxDepth D st hst
    have hlen : (curvature st α).length ≤ K+1 := by
      rw [curvature_length]
      unfold saturationBudget at hK
      omega
    cases hds : curvature st α with
    | nil => exact ⟨.plus, hds ▸ reversal_nil .plus K⟩
    | cons x xs =>
      refine ⟨chooseSign x, ?_⟩
      apply (saturated_cons (chooseSign x) K x xs ?_).mpr (chooseSign_compatible x)
      rw [hds] at hlen
      exact Nat.le_of_succ_le_succ hlen

omit [IsStrictOrderedRing F] in
theorem fixedAt_tighten_same_witness (D : Data n F) (τ : Ori) (K : Nat) (α : Row n F)
    (hdepth : ∀ st ∈ D.stars, st.knots.length ≤ K+1)
    (h : fixedAt D τ (K+1) α) : fixedAt D τ K α := by
  refine ⟨h.1, ?_⟩
  intro st hst
  exact tighten_of_length_le τ K _ (h.2 st hst) (by simpa using hdepth st hst)

omit [IsStrictOrderedRing F] in
theorem commonAt_tighten_same_witness (D : Data n F) (K : Nat) (α : Row n F)
    (hdepth : ∀ st ∈ D.stars, st.knots.length ≤ K+1)
    (h : commonAt D (K+1) α) : commonAt D K α := by
  rcases h with h | h
  · exact Or.inl (fixedAt_tighten_same_witness D .plus K α hdepth h)
  · exact Or.inr (fixedAt_tighten_same_witness D .minus K α hdepth h)

omit [IsStrictOrderedRing F] in
theorem freeAt_tighten_same_witness (D : Data n F) (K : Nat) (α : Row n F)
    (hdepth : ∀ st ∈ D.stars, st.knots.length ≤ K+1)
    (h : freeAt D (K+1) α) : freeAt D K α := by
  refine ⟨h.1, ?_⟩
  intro st hst
  obtain ⟨τ, ht⟩ := h.2 st hst
  exact ⟨τ, tighten_of_length_le τ K _ ht (by simpa using hdepth st hst)⟩

omit [IsStrictOrderedRing F] in
theorem fixed_separator_has_deep_star (D : Data n F) (τ : Ori) (K : Nat)
    (hh : ∃ α, fixedAt D τ (K+1) α) (hl : ¬∃ α, fixedAt D τ K α) :
    ∃ st ∈ D.stars, K+2 ≤ st.knots.length := by
  classical
  by_contra h
  push Not at h
  obtain ⟨α, ha⟩ := hh
  exact hl ⟨α, fixedAt_tighten_same_witness D τ K α
    (fun st hst => by have ht := h st hst; omega) ha⟩

omit [IsStrictOrderedRing F] in
theorem common_separator_has_deep_star (D : Data n F) (K : Nat)
    (hh : ∃ α, commonAt D (K+1) α) (hl : ¬∃ α, commonAt D K α) :
    ∃ st ∈ D.stars, K+2 ≤ st.knots.length := by
  classical
  by_contra h
  push Not at h
  obtain ⟨α, ha⟩ := hh
  exact hl ⟨α, commonAt_tighten_same_witness D K α
    (fun st hst => by have ht := h st hst; omega) ha⟩

omit [IsStrictOrderedRing F] in
theorem free_separator_has_deep_star (D : Data n F) (K : Nat)
    (hh : ∃ α, freeAt D (K+1) α) (hl : ¬∃ α, freeAt D K α) :
    ∃ st ∈ D.stars, K+2 ≤ st.knots.length := by
  classical
  by_contra h
  push Not at h
  obtain ⟨α, ha⟩ := hh
  exact hl ⟨α, freeAt_tighten_same_witness D K α
    (fun st hst => by have ht := h st hst; omega) ha⟩

end Kodd
