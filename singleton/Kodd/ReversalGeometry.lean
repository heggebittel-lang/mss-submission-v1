import Kodd.Saturation
import Kodd.LinearCells
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

def shiftHead (δ : F) : List F → List F
  | [] => []
  | x :: xs => (x+δ) :: xs

def directionNonnegative (τ : Ori) (δ : F) : Prop :=
  match τ with
  | .plus => 0 ≤ δ
  | .minus => δ ≤ 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem differences_change_start (x y : F) (ss : List F) :
    differences y ss = shiftHead (x-y) (differences x ss) := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [differences, shiftHead, List.cons.injEq, and_true]
    ring

theorem reversal_shift_head (τ : Ori) (K : Nat) (δ : F) (ds : List F)
    (hδ : directionNonnegative τ δ) (hrev : reversalAtMost τ K ds) :
    reversalAtMost τ K (shiftHead δ ds) := by
  cases ds with
  | nil => exact hrev
  | cons x xs =>
    obtain ⟨σ, hc, hs, hb⟩ := hrev
    cases σ with
    | nil => cases hc
    | cons a as =>
      have ha : a = τ := hs
      subst a
      obtain ⟨hx, htail⟩ := List.forall₂_cons.mp hc
      refine ⟨τ :: as, List.Forall₂.cons ?_ htail, rfl, hb⟩
      cases τ with
      | plus => exact add_nonneg hx hδ
      | minus => exact add_nonpos hx hδ

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem secantsFrom_same_representatives (α β : Row n F) (b x : F) (ks : List (Knot n F))
    (h : ∀ k ∈ ks, rowEval k.rep β = rowEval k.rep α) :
    secantsFrom β b x ks = secantsFrom α b x ks := by
  induction ks generalizing b x with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k (by simp)
    have ht := ih k.threshold (rowEval k.rep α) (fun c hc => h c (by simp [hc]))
    simp only [secantsFrom, hk, ht]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem curvature_same_gains_target_change (st : Star n F) (α β : Row n F)
    (h : ∀ k ∈ st.knots, rowEval k.rep β = rowEval k.rep α) :
    curvature st β = shiftHead (α st.target-β st.target) (curvature st α) := by
  unfold curvature
  rw [secantsFrom_same_representatives α β 0 0 st.knots h]
  exact differences_change_start _ _ _

/-- All internal curvature differences are unchanged when only the target
    gain changes; the first difference moves by alpha_target-beta_target. -/
theorem target_monotone_reversal (st : Star n F) (α β : Row n F) (τ : Ori) (K : Nat)
    (hg : ∀ k ∈ st.knots, rowEval k.rep β = rowEval k.rep α)
    (ht : directionNonnegative τ (α st.target-β st.target))
    (hr : reversalAtMost τ K (curvature st α)) : reversalAtMost τ K (curvature st β) := by
  rw [curvature_same_gains_target_change st α β hg]
  exact reversal_shift_head τ K _ _ ht hr

omit [IsStrictOrderedRing F] in
theorem nonzeroSigns_length_lt_of_zero (xs : List F) (hz : (0 : F) ∈ xs) :
    (nonzeroSigns xs).length < xs.length := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    rcases List.mem_cons.mp hz with hx | hx
    · subst x
      have hb := List.length_filterMap_le (forcedSign (F := F)) xs
      simpa [nonzeroSigns, forcedSign] using Nat.lt_succ_of_le hb
    · have ht := ih hx
      cases hf : forcedSign x with
      | none => simpa [nonzeroSigns, hf] using Nat.lt_succ_of_lt ht
      | some η => simpa [nonzeroSigns, hf] using Nat.succ_lt_succ ht

/-- One internal zero removes one of the maximum possible switching slots,
    while the original fixed first sign is retained. -/
theorem reversal_of_internal_zero (τ : Ori) (K : Nat) (x : F) (xs : List F)
    (hx : compatibleEntry x τ) (hz : (0 : F) ∈ xs) (hlen : xs.length ≤ K+1) :
    reversalAtMost τ K (x :: xs) := by
  have hn := nonzeroSigns_length_lt_of_zero xs hz
  have hb := switchCount_go_le_length τ (nonzeroSigns xs)
  obtain ⟨σ, hc, hs⟩ := (tail_completion_iff τ K xs).mpr (by omega)
  exact ⟨τ :: σ, List.Forall₂.cons hx hc, rfl, hs⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem rowEval_update (r α : Row n F) (i : Fin n) (v : F) :
    rowEval r (Function.update α i v) = rowEval r α + r i*(v-α i) := by
  classical
  have heq : Function.update α i v = fun j => α j + if j = i then v-α i else 0 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  rw [heq, rowEval_add_assignment]
  simp [rowEval, mul_ite]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem rowEval_update_of_unused (r α : Row n F) (i : Fin n) (v : F) (hi : r i = 0) :
    rowEval r (Function.update α i v) = rowEval r α := by simp [rowEval_update, hi]

end Kodd
