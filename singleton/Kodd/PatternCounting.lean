import Kodd.Matrix
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

set_option autoImplicit false

namespace Kodd

open scoped BigOperators

@[simp] theorem Ori.flip_flip (τ : Ori) : τ.flip.flip = τ := by cases τ <;> rfl
@[simp] theorem Ori.flip_ne (τ : Ori) : τ.flip ≠ τ := by cases τ <;> decide
@[simp] theorem Ori.ne_flip (τ : Ori) : τ ≠ τ.flip := (Ori.flip_ne τ).symm

theorem Ori.eq_or_flip (a τ : Ori) : a = τ ∨ a = τ.flip := by
  cases a <;> cases τ <;> simp [Ori.flip]

/-- Tail strings with exactly q changes relative to the prescribed first sign. -/
def exactSignTails : Ori → Nat → Nat → List (List Ori)
  | _, 0, 0 => [[]]
  | _, 0, _+1 => []
  | τ, m+1, 0 => (exactSignTails τ m 0).map (τ :: ·)
  | τ, m+1, q+1 => (exactSignTails τ m (q+1)).map (τ :: ·) ++
      (exactSignTails τ.flip m q).map (τ.flip :: ·)

theorem mem_exactSignTails (τ : Ori) (m q : Nat) (σ : List Ori) :
    σ ∈ exactSignTails τ m q ↔ σ.length = m ∧ switchCount.go τ σ = q := by
  induction m generalizing τ q σ with
  | zero => cases q <;> cases σ <;> simp [exactSignTails, switchCount.go]
  | succ m ih =>
    cases σ with
    | nil => cases q <;> simp [exactSignTails]
    | cons a as =>
      rcases Ori.eq_or_flip a τ with rfl | rfl
      · cases q <;> simp [exactSignTails, switchCount.go, ih]
      · cases q <;> simp [exactSignTails, switchCount.go, ih]
        omega

theorem exactSignTails_length (τ : Ori) (m q : Nat) :
    (exactSignTails τ m q).length = m.choose q := by
  induction m generalizing τ q with
  | zero => cases q <;> simp [exactSignTails]
  | succ m ih => cases q <;> simp [exactSignTails, ih, Nat.choose_succ_succ, Nat.add_comm]

theorem exactSignTails_nodup (τ : Ori) (m q : Nat) : (exactSignTails τ m q).Nodup := by
  have hcons (a : Ori) : Function.Injective (fun σ : List Ori => a::σ) := by
    intro xs ys h
    exact (List.cons.inj h).2
  induction m generalizing τ q with
  | zero => cases q <;> simp [exactSignTails]
  | succ m ih =>
    cases q with
    | zero => exact List.Nodup.map (hcons τ) (ih τ 0)
    | succ q =>
      apply List.Nodup.append
      · exact List.Nodup.map (hcons τ) (ih τ (q+1))
      · exact List.Nodup.map (hcons τ.flip) (ih τ.flip q)
      · apply List.disjoint_left.mpr
        intro σ hσ hσ'
        obtain ⟨xs, _, hxs⟩ := List.mem_map.mp hσ
        obtain ⟨ys, _, hys⟩ := List.mem_map.mp hσ'
        have heq := (List.cons.inj (hxs.trans hys.symm)).1
        exact (Ori.ne_flip τ) heq

def boundedSignTails (τ : Ori) (m K : Nat) : List (List Ori) :=
  (List.range (min K m + 1)).flatMap (exactSignTails τ m)

theorem mem_boundedSignTails (τ : Ori) (m K : Nat) (σ : List Ori) :
    σ ∈ boundedSignTails τ m K ↔ σ.length = m ∧ switchCount.go τ σ ≤ K := by
  simp only [boundedSignTails, List.mem_flatMap, List.mem_range, mem_exactSignTails]
  constructor
  · rintro ⟨q, hq, hlen, hswitch⟩
    exact ⟨hlen, by omega⟩
  · rintro ⟨hlen, hswitch⟩
    refine ⟨switchCount.go τ σ, ?_, hlen, rfl⟩
    have hb := switchCount_go_le_length τ σ
    omega

theorem boundedSignTails_nodup (τ : Ori) (m K : Nat) : (boundedSignTails τ m K).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => exactSignTails_nodup τ m q, ?_⟩
  apply (List.nodup_range : (List.range (min K m + 1)).Nodup).imp
  intro p q hpq
  change List.Disjoint (exactSignTails τ m p) (exactSignTails τ m q)
  apply List.disjoint_left.mpr
  intro σ hp hq
  have hsp := ((mem_exactSignTails τ m p σ).mp hp).2
  have hsq := ((mem_exactSignTails τ m q σ).mp hq).2
  exact hpq (hsp.symm.trans hsq)

theorem boundedSignTails_length (τ : Ori) (m K : Nat) :
    (boundedSignTails τ m K).length = ∑ q ∈ Finset.range (min K m + 1), m.choose q := by
  simp only [boundedSignTails, List.length_flatMap, exactSignTails_length]
  have heq : (List.range (min K m + 1)).toFinset = Finset.range (min K m + 1) := by
    ext q
    simp
  rw [← heq]
  exact (List.sum_toFinset (f := fun q => m.choose q)
    (List.nodup_range : (List.range (min K m + 1)).Nodup)).symm

/-- The paper's binomial pattern count, including m=1 and budgets above m-1. -/
theorem sign_pattern_count (τ : Ori) (m K : Nat) :
    ((boundedSignTails τ m K).map (τ :: ·)).toFinset.card =
      ∑ q ∈ Finset.range (min K m + 1), m.choose q := by
  have hcons : Function.Injective (fun σ : List Ori => τ::σ) := by
    intro xs ys h
    exact (List.cons.inj h).2
  rw [List.toFinset_card_of_nodup (List.Nodup.map hcons (boundedSignTails_nodup τ m K)),
    List.length_map, boundedSignTails_length]

theorem mem_sign_patterns (τ : Ori) (m K : Nat) (σ : List Ori) :
    σ ∈ (boundedSignTails τ m K).map (τ :: ·) ↔
      σ.length = m+1 ∧ startsWith τ σ ∧ switchCount σ ≤ K := by
  cases σ with
  | nil => simp
  | cons a as =>
    by_cases ha : a = τ
    · subst a
      simp [mem_boundedSignTails, startsWith, switchCount]
    · simp [ha, Ne.symm ha, mem_boundedSignTails, startsWith]

end Kodd
