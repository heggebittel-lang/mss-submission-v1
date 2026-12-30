import Kodd.Matrix
import Kodd.DictionaryDimension
import Mathlib.Algebra.Order.Field.Basic

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

theorem switchCount_go_zero_entries (a : Ori) (σ : List Ori)
    (h : switchCount.go a σ = 0) : ∀ b ∈ σ, b = a := by
  induction σ generalizing a with
  | nil => simp
  | cons b bs ih =>
    have hab : a = b := by
      by_contra hn
      simp [switchCount.go, hn] at h
    subst b
    have ht : switchCount.go a bs = 0 := by simpa [switchCount.go] using h
    intro c hc
    rcases List.mem_cons.mp hc with hc | hc
    · exact hc
    · exact ih a ht c hc

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem switchCount_constant (a : Ori) (xs : List F) :
    switchCount (xs.map (fun _ => a)) = 0 := by
  have hgo : ∀ ys : List F, switchCount.go a (ys.map (fun _ => a)) = 0 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [switchCount.go] using ih
  cases xs with
  | nil => rfl
  | cons x xs => exact hgo xs

omit [IsStrictOrderedRing F] in
theorem compatibleCompletion_constant (τ : Ori) (ds : List F) (σ : List Ori)
    (hc : compatibleCompletion ds σ) (hall : ∀ b ∈ σ, b = τ) :
    ∀ d ∈ ds, compatibleEntry d τ := by
  induction ds generalizing σ with
  | nil => simp
  | cons d ds ih =>
    cases σ with
    | nil => cases hc
    | cons b bs =>
      obtain ⟨hd, ht⟩ := List.forall₂_cons.mp hc
      have hb := hall b (by simp)
      rw [List.forall_mem_cons]
      exact ⟨hb ▸ hd, ih bs ht (fun a ha => hall a (by simp [ha]))⟩

omit [IsStrictOrderedRing F] in
theorem reversal_zero_iff (τ : Ori) (ds : List F) :
    reversalAtMost τ 0 ds ↔ ∀ d ∈ ds, compatibleEntry d τ := by
  constructor
  · rintro ⟨σ, hc, hs, hb⟩
    have hall : ∀ b ∈ σ, b = τ := by
      cases σ with
      | nil => simp
      | cons a as =>
        have ha : a = τ := hs
        subst a
        have hgo : switchCount.go τ as = 0 := Nat.eq_zero_of_le_zero hb
        intro b hmem
        rcases List.mem_cons.mp hmem with hmem | hmem
        · exact hmem
        · exact switchCount_go_zero_entries τ as hgo b hmem
    exact compatibleCompletion_constant τ ds σ hc hall
  · intro hall
    have hc : compatibleCompletion ds (ds.map (fun _ => τ)) := by
      induction ds with
      | nil => exact List.Forall₂.nil
      | cons d ds ih =>
        exact List.Forall₂.cons (hall d (by simp))
          (ih (fun x hx => hall x (by simp [hx])))
    refine ⟨ds.map (fun _ => τ), hc, ?_, ?_⟩
    · cases ds <;> simp [startsWith]
    · rw [switchCount_constant]

def nondecreasingFrom (a : F) : List F → Prop
  | [] => True
  | x::xs => a ≤ x ∧ nondecreasingFrom x xs

omit [Field F] [IsStrictOrderedRing F] in
theorem nondecreasingFrom_lower (a : F) (xs : List F) (h : nondecreasingFrom a xs) :
    ∀ x ∈ xs, a ≤ x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · simpa [hy] using h.1
    · exact h.1.trans (ih x h.2 y hy)

theorem differences_nonnegative (a : F) (xs : List F) :
    (∀ d ∈ differences a xs, 0 ≤ d) ↔ nondecreasingFrom a xs := by
  induction xs generalizing a with
  | nil => simp [differences, nondecreasingFrom]
  | cons x xs ih => simp [differences, nondecreasingFrom, sub_nonneg, ih]

theorem plus_zero_secants (st : Star n F) (α : Row n F) :
    reversalAtMost .plus 0 (curvature st α) ↔
      nondecreasingFrom (α st.target) (secantsFrom α 0 0 st.knots) := by
  rw [reversal_zero_iff]
  exact differences_nonnegative _ _

theorem secantsFrom_positive_iff (α : Row n F) (b x : F) (ks : List (Knot n F))
    (hb : increasingFrom b (ks.map Knot.threshold)) :
    (∀ s ∈ secantsFrom α b x ks, 0 < s) ↔
      increasingFrom x (ks.map (fun k => rowEval k.rep α)) := by
  induction ks generalizing b x with
  | nil => simp [secantsFrom, increasingFrom]
  | cons k ks ih =>
    have hd : 0 < k.threshold-b := sub_pos.mpr hb.1
    have heq : 0 < (rowEval k.rep α-x)/(k.threshold-b) ↔ x < rowEval k.rep α := by
      exact (div_pos_iff_of_pos_right hd).trans sub_pos
    simpa only [secantsFrom, List.forall_mem_cons, increasingFrom, List.map_cons, heq] using
      and_congr_right (fun _ => ih k.threshold (rowEval k.rep α) hb.2)

/-- In the zero-reversal plus branch, positive initial slope and ordered
    thresholds make every M constraint redundant. Exact ties are still kept. -/
theorem plus_zero_without_M (D : Data n F) (α : Row n F)
    (hord : ∀ st ∈ D.stars, increasingFrom 0 (st.knots.map Knot.threshold)) :
    fixedAt D .plus 0 α ↔ (∀ i, 0 < α i) ∧
      (∀ st ∈ D.stars, ties st α) ∧
      ∀ st ∈ D.stars, nondecreasingFrom (α st.target) (secantsFrom α 0 0 st.knots) := by
  constructor
  · rintro ⟨hb, hs⟩
    exact ⟨hb.1, fun st hst => (hb.2 st hst).1,
      fun st hst => (plus_zero_secants st α).mp (hs st hst)⟩
  · rintro ⟨hp, ht, hs⟩
    refine ⟨⟨hp, ?_⟩, fun st hst => (plus_zero_secants st α).mpr (hs st hst)⟩
    intro st hst
    refine ⟨ht st hst, ?_⟩
    apply (secantsFrom_positive_iff α 0 0 st.knots (hord st hst)).mp
    intro s hs'
    exact (hp st.target).trans_le (nondecreasingFrom_lower _ _ (hs st hst) s hs')

end Kodd
