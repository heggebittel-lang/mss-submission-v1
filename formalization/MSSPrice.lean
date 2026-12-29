import MSSPosted
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace MSS.Posted
variable {T γ u w h k : ℝ}

noncomputable def share (T u w h k : ℝ) :=
  12 * (T-k) * (w-u)^2 * (h-w+(w-u)/3) / T^4

noncomputable def scale (γ : ℝ) := 2 + 1/γ - 1/3

private theorem product {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+a+b+c ≤ T) : a^2*b*c ≤ (T/4)^4 := by
  have h₁ : b*c ≤ ((b+c)/2)^2 := by nlinarith [sq_nonneg (b-c)]
  have h₂ : a*((b+c)/2) ≤ (T/4)^2 := by
    have hh : (a+(b+c)/2)/2 ≤ T/4 := by linarith
    nlinarith [sq_nonneg (a-(b+c)/2),mul_self_le_mul_self (by positivity) hh]
  calc
    _ = a^2*(b*c) := by ring
    _ ≤ a^2*((b+c)/2)^2 := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = (a*((b+c)/2))*(a*((b+c)/2)) := by ring
    _ ≤ (T/4)^2*(T/4)^2 := mul_self_le_mul_self (by positivity) h₂
    _ = _ := by ring

theorem upper (hg : 0 < γ) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (ht : k < T) (x : w-u ≤ k-h) (y : w-u ≤ γ*u) :
    share T u w h k ≤ 3/(16*(scale γ)^2) := by
  have d : 0 < scale γ := by unfold scale; linarith [one_div_pos.mpr hg]
  have tp := (((hu.trans hw).trans hh).trans hk).trans ht
  have e : (1/γ)*(w-u) ≤ u := by
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ hg).mpr (by linarith)
  have z := product (T := T) (a := scale γ*(w-u)/2) (b := h-w+(w-u)/3) (c := T-k)
    (div_pos (mul_pos d (sub_pos.mpr hw)) (by norm_num)) (by linarith) (by linarith)
    (by unfold scale; linarith)
  unfold share
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [z]

theorem optimal (hg : 0 < γ) (ht : 0 < T) :
    let x := T/(2*scale γ)
    let u := x/γ
    let w := u+x
    let k := 3*T/4
    let h := k-x
    0 < u ∧ u < w ∧ w < h ∧ h < k ∧ k < T ∧ w-u ≤ k-h ∧ w-u ≤ γ*u ∧
      share T u w h k = 3/(16*(scale γ)^2) := by
  intro x u w k h
  have d : 1 < scale γ := by unfold scale; linarith [one_div_pos.mpr hg]
  have dp : 0 < scale γ := by linarith
  have xp : 0 < x := div_pos ht (by positivity)
  have up : 0 < u := div_pos xp hg
  have e : x*(2*scale γ) = T := div_mul_cancel₀ _ (by positivity)
  have j : γ*u = x := mul_div_cancel₀ _ hg.ne'
  have b : h-w+x/3 = T/4 := by
    unfold h w k u
    unfold scale at e
    rw [div_eq_mul_one_div x γ]
    linarith
  have g : x < T/2 := by nlinarith
  refine ⟨up,by unfold w; linarith,by linarith,by unfold h; linarith,
    by unfold k; linarith,by unfold h w; linarith,by unfold w; linarith,?_⟩
  unfold share
  rw [show w-u = x by unfold w; ring,b,show T-k = T/4 by unfold k; ring]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have r := congrArg (fun y : ℝ => y^2*T^2) e
  linarith only [r]

theorem table :
    (3/(16*(scale 1)^2))/(1/(2+1/(1:ℝ))) = 81/1024 ∧
    (3/(16*(scale (1/2))^2))/(1/(2+1/(1/2:ℝ))) = 27/484 := by
  norm_num [scale]

end MSS.Posted
#check MSS.Posted.upper
#print axioms MSS.Posted.upper
#check MSS.Posted.optimal
#print axioms MSS.Posted.optimal
#check MSS.Posted.table
#print axioms MSS.Posted.table
