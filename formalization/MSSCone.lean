import MSSBox
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace MSS.BundleCone
open Finset
variable {m : ℕ}

def Feasible (C : (Fin m → ℝ) → Prop) (w : Fin m → ℝ) :=
  ∃ g, C g ∧ (∀ i, 0 < g i) ∧ ∀ i j, i < j → g j/w j ≤ g i/w i

def Rays (C : (Fin m → ℝ) → Prop) :=
  ∀ i, ∃ g, C g ∧ (∀ j, 0 ≤ g j) ∧ 0 < g i ∧ ∀ j, i < j → g j = 0

theorem sufficiency {C : (Fin m → ℝ) → Prop}
    (closed : ∀ g h, C g → C h → ∀ c : ℝ, 0 ≤ c → C (fun j => g j + c*h j))
    (base : ∃ g, C g ∧ ∀ i, 0 < g i) (rays : Rays C)
    (w : Fin m → ℝ) (positive : ∀ i, 0 < w i) : Feasible C w := by
  have inductionStep (n : ℕ) :
      ∃ g, C g ∧ (∀ i, 0 < g i) ∧
        ∀ i j : Fin m, m ≤ i.val+n → i < j → g j/w j ≤ g i/w i := by
    induction n with
    | zero =>
      obtain ⟨g,c,p⟩ := base
      exact ⟨g,c,p,fun i _ h _ => (by omega : False).elim⟩
    | succ n ih =>
      obtain ⟨g,c,p,tail⟩ := ih
      by_cases b : m ≤ n
      · exact ⟨g,c,p,fun i j _ lt => tail i j (by omega) lt⟩
      let i : Fin m := ⟨m-(n+1),by omega⟩
      obtain ⟨d,h,nonneg,di,dz⟩ := rays i
      let c' := ((∑ j, g j / w j) * w i) / d i
      have cp : 0 ≤ c' := div_nonneg
        (mul_nonneg (Finset.sum_nonneg (fun j _ => (div_pos (p j) (positive j)).le))
          (positive i).le) di.le
      have id : c'*d i = (∑ j, g j/w j) * w i := div_mul_cancel₀ _ di.ne'
      refine ⟨_,closed g d c h c' cp,fun j => add_pos_of_pos_of_nonneg (p j) (mul_nonneg cp (nonneg j)),?_⟩
      intro a j lo lt
      have ai : i ≤ a := by change m-(n+1) ≤ a.val; omega
      rcases ai.eq_or_lt with eq|lt'
      · subst a
        rw [dz j lt,mul_zero,add_zero]
        have k := Finset.single_le_sum (f := fun j => g j/w j)
          (fun j _ => (div_pos (p j) (positive j)).le) (Finset.mem_univ j)
        apply le_trans k
        apply (le_div_iff₀ (positive i)).mpr
        rw [id]
        linarith [p i]
      have gt : i < j := lt'.trans lt
      simp only [dz a lt',dz j gt,mul_zero,add_zero]
      exact tail a j (by change m-(n+1) < a.val at lt'; omega) lt
  obtain ⟨g,h,p,o⟩ := inductionStep m
  exact ⟨g,h,p,fun i j lt => o i j (by omega) lt⟩

def Tail (i : Fin m) (g : Fin m → ℝ) := ∑ j ∈ Finset.univ.filter (fun j => i < j), g j

theorem obstruction {C : (Fin m → ℝ) → Prop} {i : Fin m} {δ : ℝ}
    (b : ∀ g, C g → δ * g i ≤ Tail i g)
    (w : Fin m → ℝ) (positive : ∀ j, 0 < w j)
    (narrow : Tail i w < δ*w i) : ¬ Feasible C w := by
  rintro ⟨g,h,pos,s⟩
  have le : Tail i g ≤ (g i / w i) * Tail i w := by
    unfold Tail
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact (div_le_iff₀ (positive j)).mp (s i j (Finset.mem_filter.mp hj).2)
  have lt := mul_lt_mul_of_pos_left narrow (div_pos (pos i) (positive i))
  have wi := div_mul_cancel₀ (g i) (positive i).ne'
  have e : (g i/w i)*(δ*w i) = δ*g i := by rw [mul_left_comm,wi]
  exact (b g h).not_gt (le.trans_lt (lt.trans_eq e))
end MSS.BundleCone
#check MSS.BundleCone.sufficiency
#print axioms MSS.BundleCone.sufficiency
#check MSS.BundleCone.obstruction
#print axioms MSS.BundleCone.obstruction

