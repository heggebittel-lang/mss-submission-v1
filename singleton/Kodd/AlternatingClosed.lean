import Kodd.AlternatingOrder

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

def alternatingClosed (τ : Ori) : List F → Prop
  | [] => True
  | x::xs => compatibleEntry x τ ∧ alternatingClosed τ.flip xs

omit [IsStrictOrderedRing F] in
theorem forcedSign_compatible (x : F) (τ : Ori) (h : forcedSign x = some τ) :
    compatibleEntry x τ := by
  cases τ with
  | plus => exact ((forcedSign_plus_iff x).mp h).le
  | minus => exact ((forcedSign_minus_iff x).mp h).le

omit [IsStrictOrderedRing F] in
theorem strictAlternatingFrom_closed (τ : Ori) (xs : List F)
    (h : strictAlternatingFrom τ xs) : alternatingClosed τ.flip xs := by
  induction xs generalizing τ with
  | nil => trivial
  | cons x xs ih => exact ⟨forcedSign_compatible x τ.flip h.1, ih τ.flip h.2⟩

omit [IsStrictOrderedRing F] in
theorem oddClosedFrom_of_alternatingClosed (τ : Ori) (β : Row n F)
    (pb px b x : F) (ks : List (Knot n F))
    (h : alternatingClosed τ
      (differences ((x-px)/(b-pb)) (secantsFrom β b x ks))) :
    oddClosedFrom τ β pb px b x ks := by
  cases ks with
  | nil => trivial
  | cons k rest =>
    cases rest with
    | nil => exact h.1
    | cons c tail =>
      refine ⟨h.2.1, ?_⟩
      apply oddClosedFrom_of_alternatingClosed τ β k.threshold (rowEval k.rep β)
        c.threshold (rowEval c.rep β) tail
      simpa only [Ori.flip_flip] using h.2.2
termination_by ks.length

omit [IsStrictOrderedRing F] in
theorem oddClosedFrom_of_alternating_tail (τ : Ori) (β : Row n F)
    (start pb px b x : F) (k c : Knot n F) (ks : List (Knot n F))
    (h : alternatingClosed τ.flip
      (differences start (secantsFrom β b x (k::c::ks))).tail) :
    oddClosedFrom τ β pb px b x (k::c::ks) := by
  refine ⟨h.1, ?_⟩
  apply oddClosedFrom_of_alternatingClosed τ β k.threshold (rowEval k.rep β)
    c.threshold (rowEval c.rep β) ks
  simpa only [Ori.flip_flip] using h.2

def alternatingRows (τ : Ori) : List (Row n F) → List (Row n F)
  | [] => []
  | r::rs => signedRow τ r :: alternatingRows τ.flip rs

theorem alternatingRows_nonnegative_iff (τ : Ori) (rs : List (Row n F)) (α : Row n F) :
    (∀ r ∈ alternatingRows τ rs, 0 ≤ rowEval r α) ↔
      alternatingClosed τ (rs.map fun r => rowEval r α) := by
  induction rs generalizing τ with
  | nil => simp [alternatingRows, alternatingClosed]
  | cons r rs ih =>
    simp only [alternatingRows, List.forall_mem_cons, List.map_cons, alternatingClosed, ih]
    have hrow : (0 ≤ rowEval (signedRow τ r) α) ↔ compatibleEntry (rowEval r α) τ := by
      cases τ <;> simp [signedRow, compatibleEntry]
    exact and_congr_left (fun _ => hrow)

theorem alternatingRows_strict (τ : Ori) (rs : List (Row n F)) (α : Row n F)
    (h : ∀ (i : Nat) (hi : i < rs.length),
      forcedSign (rowEval rs[i] α) = some (alternatingSign τ.flip i)) :
    ∀ r ∈ alternatingRows τ rs, 0 < rowEval r α := by
  induction rs generalizing τ with
  | nil => simp [alternatingRows]
  | cons r rs ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · have hfirst := h 0 (by simp)
      simp only [List.getElem_cons_zero, alternatingSign, Ori.flip_flip] at hfirst
      cases τ with
      | plus => simpa [signedRow] using (forcedSign_plus_iff _).mp hfirst
      | minus => simpa [signedRow] using (forcedSign_minus_iff _).mp hfirst
    · apply ih τ.flip ?_ s hs
      intro i hi
      have ht := h (i+1) (by simpa using Nat.succ_lt_succ hi)
      simpa only [List.getElem_cons_succ, alternatingSign_shift] using ht

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem alternatingRows_zero (τ : Ori) (rs : List (Row n F)) (α : Row n F)
    (r : Row n F) (hr : r ∈ alternatingRows τ rs) (hz : rowEval r α = 0) :
    (0 : F) ∈ rs.map (fun s => rowEval s α) := by
  induction rs generalizing τ with
  | nil => simp [alternatingRows] at hr
  | cons s rs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · have hs : rowEval s α = 0 := by
        cases τ <;> simpa [signedRow] using hz
      simp [hs]
    · exact List.mem_cons_of_mem _ (ih τ.flip hr)

end Kodd
