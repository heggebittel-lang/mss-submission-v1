import Mathlib.Data.List.Forall2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
Parametric version of the supplied S01 finite sign-completion proof.
The original proof is generalized from rational entries to an arbitrary
ordered field. The sign alphabet and switch counter have the same definitions.
No mathematical statement is added as an axiom.
-/

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

inductive Ori where
  | plus
  | minus
deriving DecidableEq, Repr

def Ori.flip : Ori → Ori
  | .plus => .minus
  | .minus => .plus

def compatibleEntry (x : F) : Ori → Prop
  | .plus  => 0 ≤ x
  | .minus => x ≤ 0

def compatibleCompletion (d : List F) (σ : List Ori) : Prop :=
  List.Forall₂ compatibleEntry d σ

def startsWith (τ : Ori) : List Ori → Prop
  | [] => True
  | σ :: _ => σ = τ

def switchCount : List Ori → Nat
  | [] => 0
  | a :: xs => go a xs
where
  go (prev : Ori) : List Ori → Nat
    | [] => 0
    | b :: xs =>
        (if prev = b then 0 else 1) + go b xs

/-- `reversalAtMost τ K d` is the Lean-friendly form of `V_τ(d) ≤ K`.
Zeros may receive either sign; the first completed sign is fixed to `τ`. -/
def reversalAtMost (τ : Ori) (K : Nat) (d : List F) : Prop :=
  ∃ σ : List Ori,
    compatibleCompletion d σ ∧
    startsWith τ σ ∧
    switchCount σ ≤ K

def forcedSign (x : F) : Option Ori :=
  if 0 < x then some .plus
  else if x < 0 then some .minus
  else none

def nonzeroSigns (d : List F) : List Ori :=
  d.filterMap forcedSign

/-- Closed-form predicate corresponding to the paper's sign-completion formula.
This avoids introducing `∞` into the computational core. -/
def closedReversalAtMost (τ : Ori) (K : Nat) (d : List F) : Prop :=
  match d with
  | [] => True
  | x :: _ =>
      match forcedSign x with
      | some η =>
          η = τ ∧ switchCount (nonzeroSigns d) ≤ K
      | none =>
          match nonzeroSigns d with
          | [] => True
          | η :: _ =>
              switchCount (nonzeroSigns d) +
                (if η = τ then 0 else 1) ≤ K

private theorem switchCount_go_triangle
    (a b : Ori) (xs : List Ori) :
    switchCount.go a xs ≤
      (if a = b then 0 else 1) + switchCount.go b xs := by
  cases xs with
  | nil =>
      simp [switchCount.go]
  | cons c cs =>
      cases a <;> cases b <;> cases c <;>
        simp [switchCount.go] <;> omega

theorem nonzeroSigns_go_le
    {d : List F} {σ : List Ori}
    (τ : Ori)
    (h : compatibleCompletion d σ) :
    switchCount.go τ (nonzeroSigns d) ≤
      switchCount.go τ σ := by
  induction d generalizing σ τ with
  | nil =>
      unfold compatibleCompletion at h
      cases σ with
      | nil =>
          simp [nonzeroSigns, switchCount.go]
      | cons s ss =>
          cases h

  | cons x xs ih =>
      cases σ with
      | nil =>
          unfold compatibleCompletion at h
          cases h

      | cons s ss =>
          unfold compatibleCompletion at h
          cases h with
          | cons hx htail =>
              have htail' : compatibleCompletion xs ss := by
                simpa [compatibleCompletion] using htail

              rcases lt_trichotomy x 0 with hneg | hzero | hpos

              · have hnotpos : ¬ 0 < x := by
                  linarith
                cases s with
                | plus =>
                    simp [compatibleEntry] at hx
                    linarith
                | minus =>
                    have hih :=
                      ih (τ := Ori.minus) htail'
                    simpa [nonzeroSigns, forcedSign,
                      hneg, hnotpos, switchCount.go] using
                      Nat.add_le_add_left hih
                        (if τ = Ori.minus then 0 else 1)

              · subst x
                have hih := ih (τ := s) htail'
                have htri :=
                  switchCount_go_triangle
                    τ s (nonzeroSigns xs)
                simp [nonzeroSigns, forcedSign,
                  switchCount.go] at *
                omega

              · have hnotneg : ¬ x < 0 := by
                  linarith
                cases s with
                | plus =>
                    have hih :=
                      ih (τ := Ori.plus) htail'
                    simpa [nonzeroSigns, forcedSign,
                      hpos, hnotneg, switchCount.go] using
                      Nat.add_le_add_left hih
                        (if τ = Ori.plus then 0 else 1)
                | minus =>
                    simp [compatibleEntry] at hx
                    linarith

private theorem exists_completion_go_eq
    (τ : Ori) (d : List F) :
    ∃ σ : List Ori,
      compatibleCompletion d σ ∧
      switchCount.go τ σ =
        switchCount.go τ (nonzeroSigns d) := by
  induction d generalizing τ with
  | nil =>
      refine ⟨[], ?_, ?_⟩
      · simp [compatibleCompletion]
      · simp [nonzeroSigns, switchCount.go]

  | cons x xs ih =>
      rcases lt_trichotomy x 0 with hneg | hzero | hpos

      · have hnotpos : ¬ 0 < x := by
          linarith
        rcases ih Ori.minus with ⟨ss, hcomp, heq⟩
        refine ⟨Ori.minus :: ss, ?_, ?_⟩
        · unfold compatibleCompletion
          apply List.Forall₂.cons
          · simpa [compatibleEntry] using (le_of_lt hneg)
          · simpa [compatibleCompletion] using hcomp
        · simp [nonzeroSigns, forcedSign,
            hneg, hnotpos, switchCount.go, heq]

      · subst x
        rcases ih τ with ⟨ss, hcomp, heq⟩
        refine ⟨τ :: ss, ?_, ?_⟩
        · unfold compatibleCompletion
          apply List.Forall₂.cons
          · cases τ <;> simp [compatibleEntry]
          · simpa [compatibleCompletion] using hcomp
        · simp [nonzeroSigns, forcedSign,
            switchCount.go, heq]

      · have hnotneg : ¬ x < 0 := by
          linarith
        rcases ih Ori.plus with ⟨ss, hcomp, heq⟩
        refine ⟨Ori.plus :: ss, ?_, ?_⟩
        · unfold compatibleCompletion
          apply List.Forall₂.cons
          · simpa [compatibleEntry] using (le_of_lt hpos)
          · simpa [compatibleCompletion] using hcomp
        ·simp [nonzeroSigns, forcedSign,
  hpos, switchCount.go, heq]

theorem tail_completion_iff
    (τ : Ori) (K : Nat) (d : List F) :
    (∃ σ : List Ori,
      compatibleCompletion d σ ∧
      switchCount.go τ σ ≤ K) ↔
      switchCount.go τ (nonzeroSigns d) ≤ K := by
  constructor
  · rintro ⟨σ, hcomp, hK⟩
    exact le_trans (nonzeroSigns_go_le τ hcomp) hK
  · intro hK
    rcases exists_completion_go_eq τ d with ⟨σ, hcomp, heq⟩
    refine ⟨σ, hcomp, ?_⟩
    simpa only [heq] using hK
/-- P1: exact sign-completion reduction. -/
theorem P1_sign_completion
    (τ : Ori) (K : Nat) (d : List F) :
    reversalAtMost τ K d ↔ closedReversalAtMost τ K d := by
  cases d with
  | nil =>
      simp [reversalAtMost, closedReversalAtMost,
        compatibleCompletion, startsWith, switchCount]

  | cons x xs =>
      have hrev :
          reversalAtMost τ K (x :: xs) ↔
            compatibleEntry x τ ∧
              switchCount.go τ (nonzeroSigns xs) ≤ K := by
        constructor
        · rintro ⟨σ, hcomp, hstart, hK⟩
          unfold compatibleCompletion at hcomp
          cases σ with
          | nil =>
              cases hcomp
          | cons s ss =>
              cases hcomp with
              | cons hx htail =>
                  have hs : s = τ := by
                    simpa [startsWith] using hstart
                  subst s
                  have htail' : compatibleCompletion xs ss := by
                    simpa [compatibleCompletion] using htail
                  have hgo : switchCount.go τ ss ≤ K := by
                    simpa [switchCount] using hK
                  exact ⟨hx,
                    (tail_completion_iff τ K xs).mp
                      ⟨ss, htail', hgo⟩⟩

        · rintro ⟨hx, hK⟩
          rcases (tail_completion_iff τ K xs).mpr hK with
            ⟨ss, htail, hgo⟩
          refine ⟨τ :: ss, ?_, ?_, ?_⟩
          · unfold compatibleCompletion
            exact List.Forall₂.cons hx htail
          · rfl
          · simpa [switchCount] using hgo

      rw [hrev]

      rcases lt_trichotomy x 0 with hneg | hzero | hpos

      · have hnotpos : ¬ 0 < x := by
          linarith
        have hxle : x ≤ 0 := le_of_lt hneg
        have hnge : ¬ 0 ≤ x := by
          linarith
        have hnz :
            nonzeroSigns (x :: xs) =
              Ori.minus :: nonzeroSigns xs := by
          simp [nonzeroSigns, forcedSign, hneg, hnotpos]

        cases τ <;>
          simp [closedReversalAtMost, forcedSign,
            compatibleEntry, hneg, hnotpos,
            hxle, hnge, hnz, switchCount]

      · subst x
        have hnz :
            nonzeroSigns ((0 : F) :: xs) =
              nonzeroSigns xs := by
          simp [nonzeroSigns, forcedSign]

        cases hxs : nonzeroSigns xs with
        | nil =>
            cases τ <;>
              simp [closedReversalAtMost, forcedSign,
                compatibleEntry, hnz, hxs,
                switchCount.go]

        | cons η ys =>
            cases τ <;> cases η <;>
              simp [closedReversalAtMost, forcedSign,
                compatibleEntry, hnz, hxs,
                switchCount, switchCount.go,
                Nat.add_comm]

      · have hxge : 0 ≤ x := le_of_lt hpos
        have hnle : ¬ x ≤ 0 := by
          linarith
        have hnz :
            nonzeroSigns (x :: xs) =
              Ori.plus :: nonzeroSigns xs := by
          simp [nonzeroSigns, forcedSign, hpos]

        cases τ <;>
          simp [closedReversalAtMost, forcedSign,
            compatibleEntry, hpos,
            hxge, hnle, hnz, switchCount]



theorem switchCount_go_le_length (a : Ori) (xs : List Ori) :
    switchCount.go a xs ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [switchCount.go]
  | cons b bs ih =>
    simp only [switchCount.go, List.length_cons]
    have h := ih b
    split <;> omega

theorem switchCount_lt_length_of_ne_nil {σ : List Ori} (hσ : σ ≠ []) :
    switchCount σ < σ.length := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons a xs =>
    have h := switchCount_go_le_length a xs
    change switchCount.go a xs < xs.length+1
    omega

def chooseSign (x : F) : Ori := if 0 ≤ x then .plus else .minus

omit [IsStrictOrderedRing F] in
theorem chooseSign_compatible (x : F) : compatibleEntry x (chooseSign x) := by
  unfold chooseSign
  split_ifs with h
  · exact h
  · exact le_of_lt (lt_of_not_ge h)

omit [IsStrictOrderedRing F] in
theorem map_chooseSign_compatible (xs : List F) :
    compatibleCompletion xs (xs.map chooseSign) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih => exact List.Forall₂.cons (chooseSign_compatible x) ih

omit [IsStrictOrderedRing F] in
theorem reversal_mono {τ : Ori} {K L : Nat} {xs : List F}
    (hKL : K ≤ L) (h : reversalAtMost τ K xs) : reversalAtMost τ L xs := by
  obtain ⟨σ, hc, hs, hb⟩ := h
  exact ⟨σ, hc, hs, hb.trans hKL⟩

omit [IsStrictOrderedRing F] in
theorem reversal_nil (τ : Ori) (K : Nat) : reversalAtMost τ K ([] : List F) := by
  exact ⟨[], List.Forall₂.nil, trivial, Nat.zero_le K⟩

omit [IsStrictOrderedRing F] in
theorem saturated_cons (τ : Ori) (K : Nat) (x : F) (xs : List F)
    (hK : xs.length ≤ K) :
    reversalAtMost τ K (x :: xs) ↔ compatibleEntry x τ := by
  constructor
  · rintro ⟨σ, hc, hs, _⟩
    cases σ with
    | nil => cases hc
    | cons a as =>
      have ha : a = τ := hs
      subst a
      exact (List.forall₂_cons.mp hc).1
  · intro hx
    refine ⟨τ :: xs.map chooseSign, List.Forall₂.cons hx
      (map_chooseSign_compatible xs), rfl, ?_⟩
    have hb := switchCount_go_le_length τ (xs.map chooseSign)
    simpa only [switchCount, List.length_map] using hb.trans (by simpa using hK)

omit [IsStrictOrderedRing F] in
theorem tighten_of_length_le (τ : Ori) (K : Nat) (xs : List F)
    (h : reversalAtMost τ (K+1) xs) (hlen : xs.length ≤ K+1) :
    reversalAtMost τ K xs := by
  obtain ⟨σ, hc, hs, _⟩ := h
  refine ⟨σ, hc, hs, ?_⟩
  have heq := hc.length_eq
  by_cases hn : σ = []
  · simp [hn, switchCount]
  · have hb := switchCount_lt_length_of_ne_nil hn
    omega

omit [IsStrictOrderedRing F] in
theorem zero_head_direction (K : Nat) (xs : List F) (hlen : xs.length ≤ K+1) :
    ∃ τ : Ori, reversalAtMost τ K (0 :: xs) := by
  cases xs with
  | nil =>
    exact ⟨.plus, ⟨[.plus], List.Forall₂.cons le_rfl List.Forall₂.nil,
      rfl, Nat.zero_le K⟩⟩
  | cons x xs =>
    let τ := chooseSign x
    refine ⟨τ, τ :: τ :: xs.map chooseSign,
      List.Forall₂.cons ?_ (List.Forall₂.cons (chooseSign_compatible x)
        (map_chooseSign_compatible xs)), rfl, ?_⟩
    · cases hτ : τ <;> simp [compatibleEntry]
    · have hsmall : xs.length ≤ K := Nat.le_of_succ_le_succ hlen
      have hb := (switchCount_go_le_length τ (xs.map chooseSign)).trans
        (by simpa using hsmall)
      simpa [switchCount, switchCount.go] using hb

end Kodd
