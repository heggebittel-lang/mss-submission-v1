import Kodd.ReversalGeometry
import Kodd.PatternCounting

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def strictAlternatingFrom (previous : Ori) : List F → Prop
  | [] => True
  | x::xs => forcedSign x = some previous.flip ∧ strictAlternatingFrom previous.flip xs

theorem reversal_cons_tail_iff (τ : Ori) (K : Nat) (x : F) (xs : List F) :
    reversalAtMost τ K (x::xs) ↔ compatibleEntry x τ ∧
      switchCount.go τ (nonzeroSigns xs) ≤ K := by
  constructor
  · rintro ⟨σ, hc, hs, hb⟩
    cases σ with
    | nil => cases hc
    | cons a as =>
      have ha : a = τ := hs
      subst a
      obtain ⟨hx, ht⟩ := List.forall₂_cons.mp hc
      exact ⟨hx, (tail_completion_iff τ K xs).mp ⟨as, ht, hb⟩⟩
  · rintro ⟨hx, ht⟩
    obtain ⟨σ, hc, hb⟩ := (tail_completion_iff τ K xs).mpr ht
    exact ⟨τ::σ, List.Forall₂.cons hx hc, rfl, hb⟩

omit [IsStrictOrderedRing F] in
theorem maximal_go_iff_strictAlternating (τ : Ori) (xs : List F) :
    switchCount.go τ (nonzeroSigns xs) = xs.length ↔ strictAlternatingFrom τ xs := by
  induction xs generalizing τ with
  | nil => simp [nonzeroSigns, switchCount.go, strictAlternatingFrom]
  | cons x xs ih =>
    have hbound := (switchCount_go_le_length τ (nonzeroSigns xs)).trans
      (List.length_filterMap_le forcedSign xs)
    simp only [nonzeroSigns] at hbound
    cases hx : forcedSign x with
    | none =>
      simp only [nonzeroSigns, List.filterMap_cons, hx, List.length_cons,
        strictAlternatingFrom, reduceCtorEq, false_and]
      constructor
      · intro h
        omega
      · intro h
        cases h
    | some a =>
      by_cases ha : a = τ
      · subst a
        simp only [nonzeroSigns, List.filterMap_cons, hx, switchCount.go, ↓reduceIte,
          zero_add, List.length_cons, strictAlternatingFrom]
        have hne : some τ ≠ some τ.flip := by simp
        simp only [hne, false_and]
        constructor
        · intro h
          omega
        · intro h
          cases h
      · have haf : a = τ.flip := (Ori.eq_or_flip a τ).resolve_left ha
        subst a
        have hgo : switchCount.go τ (nonzeroSigns (x::xs)) =
            1 + switchCount.go τ.flip (nonzeroSigns xs) := by
          simp [nonzeroSigns, hx, switchCount.go]
        rw [hgo]
        simp only [List.length_cons, strictAlternatingFrom, hx, true_and]
        have harith : (1 + switchCount.go τ.flip (nonzeroSigns xs) = xs.length+1) ↔
            switchCount.go τ.flip (nonzeroSigns xs) = xs.length := by omega
        rw [harith, ih]

/-- Failure at one below the maximum possible switching count forces every
    internal entry to be nonzero and strictly alternating. The first may be zero. -/
theorem sharp_reversal_normal_form (τ : Ori) (K : Nat) (x : F) (xs : List F)
    (hlen : xs.length = K+1) (hhigh : reversalAtMost τ (K+1) (x::xs))
    (hlow : ¬reversalAtMost τ K (x::xs)) :
    compatibleEntry x τ ∧ strictAlternatingFrom τ xs := by
  obtain ⟨hx, hcount⟩ := (reversal_cons_tail_iff τ (K+1) x xs).mp hhigh
  have hgt : K < switchCount.go τ (nonzeroSigns xs) := by
    by_contra hn
    exact hlow ((reversal_cons_tail_iff τ K x xs).mpr ⟨hx, by omega⟩)
  exact ⟨hx, (maximal_go_iff_strictAlternating τ xs).mp (by omega)⟩

omit [IsStrictOrderedRing F] in
theorem strictAlternatingFrom_nonzero (τ : Ori) (xs : List F)
    (h : strictAlternatingFrom τ xs) : ∀ x ∈ xs, x ≠ 0 := by
  induction xs generalizing τ with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · subst y
      intro hx
      simpa [hx, forcedSign] using h.1
    · exact ih τ.flip h.2 y hy

omit [IsStrictOrderedRing F] in
theorem zero_head_flip_of_failure (τ : Ori) (K : Nat) (xs : List F)
    (hlen : xs.length ≤ K+1) (hnot : ¬reversalAtMost τ K (0::xs)) :
    reversalAtMost τ.flip K (0::xs) := by
  obtain ⟨η, hη⟩ := zero_head_direction K xs hlen
  rcases Ori.eq_or_flip η τ with heq | heq
  · exact (hnot (heq ▸ hη)).elim
  · exact heq ▸ hη

def alternatingSign (τ : Ori) : Nat → Ori
  | 0 => τ.flip
  | i+1 => (alternatingSign τ i).flip

theorem alternatingSign_shift (τ : Ori) (i : Nat) :
    alternatingSign τ.flip i = alternatingSign τ (i+1) := by
  induction i with
  | zero => simp [alternatingSign]
  | succ i ih => simpa only [alternatingSign] using congrArg Ori.flip ih

theorem alternatingSign_even (τ : Ori) (r : Nat) : alternatingSign τ (2*r) = τ.flip := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have heq : 2*(r+1) = (2*r+1)+1 := by omega
    rw [heq, alternatingSign, alternatingSign, Ori.flip_flip, ih]

theorem alternatingSign_odd (τ : Ori) (r : Nat) : alternatingSign τ (2*r+1) = τ := by
  rw [alternatingSign, alternatingSign_even, Ori.flip_flip]

omit [IsStrictOrderedRing F] in
theorem strictAlternatingFrom_get (τ : Ori) (xs : List F) (h : strictAlternatingFrom τ xs)
    (i : Nat) (hi : i < xs.length) : forcedSign xs[i] = some (alternatingSign τ i) := by
  induction xs generalizing τ i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa only [List.getElem_cons_succ, alternatingSign_shift] using ih τ.flip h.2 i hi'

omit [IsStrictOrderedRing F] in
theorem forcedSign_plus_iff (x : F) : forcedSign x = some .plus ↔ 0 < x := by
  by_cases hp : 0 < x
  · simp [forcedSign, hp]
  · simp only [forcedSign, if_neg hp]
    split_ifs <;> simp [hp]

omit [IsStrictOrderedRing F] in
theorem forcedSign_minus_iff (x : F) : forcedSign x = some .minus ↔ x < 0 := by
  by_cases hp : 0 < x
  · have hn : ¬x < 0 := not_lt_of_ge hp.le
    simp [forcedSign, hp, hn]
  · simp [forcedSign, hp]

end Kodd
