import MSSGenerators
import Mathlib.Tactic.Ring
namespace MSS.BundleCone
open Finset
variable {m : ℕ}

theorem concaveCriterion {C : (Fin m → ℝ) → Prop}
    (closed : ∀ g h, C g → C h → ∀ c : ℝ, 0 ≤ c → C (fun j => g j+c*h j))
    (base : ∃ g, C g ∧ ∀ i, 0 < g i)
    (s : List (Fin m → ℝ)) (mem : ∀ g ∈ s, C g ∧ ∀ j, 0 ≤ g j)
    (generated : ∀ g, C g → ∃ l : List (ℝ × (Fin m → ℝ)), genSum l = g ∧
      ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ s) :
    (∀ w, (∀ i, 0 < w i) → Feasible C w) ↔ Rays C := by
  refine ⟨?_,sufficiency closed base⟩
  intro all i
  by_contra n
  obtain ⟨δ,h,g⟩ := generated_obstruction s mem generated n
  classical
  let w : Fin m → ℝ := fun j => if j = i then 1 else δ/(m+1)
  have p : ∀ j, 0 < w j := by
    intro j
    unfold w
    split
    · exact zero_lt_one
    exact div_pos h (by positivity)
  have e : Tail i w ≤ (m : ℝ)*(δ/(m+1)) := by
    unfold Tail
    calc
      _ = ∑ _j ∈ univ.filter (fun j : Fin m => i < j), δ/(m+1) := by
        apply Finset.sum_congr rfl
        intro j e
        have ne := (Finset.mem_filter.mp e).2.ne'
        simp [w,ne]
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul ]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg h.le (by positivity))
        exact_mod_cast (show (Finset.univ.filter (fun j : Fin m => i < j)).card ≤ m by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => i < j))
  have l : (m : ℝ)*(δ/(m+1)) < δ := by
    have k : (m : ℝ) / (m+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc
      _ = (m : ℝ)/(m+1)*δ := by ring
      _ < 1*δ := mul_lt_mul_of_pos_right k h
      _ = δ := one_mul _
  exact g w p (by simpa [w] using e.trans_lt l) (all w p)
end MSS.BundleCone
#check MSS.BundleCone.concaveCriterion
#print axioms MSS.BundleCone.concaveCriterion


