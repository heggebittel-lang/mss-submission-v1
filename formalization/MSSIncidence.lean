import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic

namespace MSS.Incidence
open Fintype

abbrev Even (t : ℕ) := Bool × Equiv.Perm (Fin (t+1))

/-- A single extra row is specified by its source, the rank of its target
among the permitted extra targets, and the matching of remaining sources to
even targets. Each matching uses increasing source and target labels. -/
abbrev Single (t ell : ℕ) := Fin (t+1) × Fin (t+ell) × Equiv.Perm (Fin t)
/-- With head J and extra target different from 1, a later odd target allows t sources, an unused target allows t+1. -/
abbrev Other (t ell : ℕ) := ((Fin t × Fin t) ⊕ (Fin ell × Fin (t+1))) × Equiv.Perm (Fin t)
abbrev Feedback (t : ℕ) := Fin (t+1) × Equiv.Perm (Fin t)

/-- A pair of sources sharing a target is contracted to its lower label before
matching to the even targets. With head J, distinguish pairs containing J. -/
abbrev Double (t r : ℕ) := {s : Finset (Fin r) // s.card = 2} × Equiv.Perm (Fin t)
abbrev WithJ (t : ℕ) := Fin t × Equiv.Perm (Fin t)
abbrev Odd (t ell : ℕ) :=
  (Single t ell ⊕ Double t (t+1)) ⊕ (Other t ell ⊕ Feedback t ⊕ Double t t ⊕ WithJ t)

theorem evenCount (t : ℕ) : card (Even t) = 2*Nat.factorial (t+1) := by
  simp [Even,card_perm]

theorem oddRows (t ell : ℕ) :
    card (Single t ell) = (t+1)*(t+ell)*Nat.factorial t ∧
    card (Other t ell) = (t*t+ell*(t+1))*Nat.factorial t ∧
    card (Feedback t) = (t+1)*Nat.factorial t ∧
    card (Double t (t+1)) = (t+1).choose 2 * Nat.factorial t ∧
    card (Double t t) = t.choose 2 * Nat.factorial t ∧
    card (WithJ t) = t*Nat.factorial t := by
  simp [Single,Other,Feedback,Double,WithJ,card_perm,card_finset_len,mul_assoc]

theorem oddCount (t ell : ℕ) :
    card (Odd t ell) = (3*t^2+3*t+1+2*ell*(t+1))*Nat.factorial t := by
  have f : (t+1).choose 2 + t.choose 2 = t*t := by
    induction t with
    | zero => decide
    | succ t ih =>
      have k : (t+1+1).choose 2 = (t+1) + (t+1).choose 2 := by
        rw [Nat.choose_succ_succ,Nat.choose_one_right]
      have l : (t+1).choose 2 = t + t.choose 2 := by
        rw [Nat.choose_succ_succ,Nat.choose_one_right]
      rw [k]
      nlinarith
  obtain ⟨a,r,b,c,d,e⟩ := oddRows t ell
  unfold Odd
  simp only [card_sum,a,r,b,c,d,e]
  have g := congrArg (fun x => x * Nat.factorial t) f
  linarith
end MSS.Incidence
#check MSS.Incidence.evenCount
#print axioms MSS.Incidence.evenCount
#check MSS.Incidence.oddRows
#print axioms MSS.Incidence.oddRows
#check MSS.Incidence.oddCount
#print axioms MSS.Incidence.oddCount
