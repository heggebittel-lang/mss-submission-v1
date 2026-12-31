import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Areas of the two profiles plotted in Figure 4, in units of the
   ordered simplex volume. The manuscript derives the slice coordinates.
   The raw four-dimensional volume statements are in MSS.Volume. -/
open MeasureTheory Set
namespace MSS.FigureProfiles

private theorem clip {d k b : ℝ} (hd : 0 ≤ d) (hk : 0 < k) (hb : 0 ≤ b)
    {n : ℕ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..b, max (d - k*x) 0 ^ n) =
      ∫ x in (0 : ℝ)..min b (d/k), (d - k*x) ^ n := by
  let f : ℝ → ℝ := fun x => max (d - k*x) 0 ^ n
  have hc : Continuous f := by unfold f; fun_prop
  have he (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ d/k) :
      (∫ x in (0 : ℝ)..r, f x) = ∫ x in (0 : ℝ)..r, (d - k*x)^n := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr] at hx
    have h := (le_div_iff₀ hk).mp (hx.2.trans hr')
    unfold f
    rw [max_eq_left (show 0 ≤ d - k*x by linarith)]
  rcases le_total b (d/k) with h | h
  · rw [min_eq_left h]
    exact he b hb h
  · rw [min_eq_right h]
    change (∫ x in (0 : ℝ)..b, f x) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (d/k)) (hc.intervalIntegrable (d/k) b)]
    have hz : (∫ x in d/k..b, f x) = ∫ _x in d/k..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le h] at hx
      have h' := (div_le_iff₀ hk).mp hx.1
      unfold f
      rw [max_eq_right (show d - k*x ≤ 0 by linarith), zero_pow hn]
    rw [hz, intervalIntegral.integral_zero, add_zero]
    exact he (d/k) (div_nonneg hd hk.le) le_rfl

/-- Integrating the triangular cross-section over the gap z. -/
theorem section_area {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    12 * (∫ z in (0 : ℝ)..s/2, max (1-s-z) 0 ^ 2) =
      4 * ((1-s)^3 - max (1-3*s/2) 0 ^ 3) := by
  have h := clip (d := 1-s) (k := 1) (b := s/2) (n := 2)
    (by linarith) (by norm_num) (by linarith) (by decide)
  simp only [one_mul, div_one] at h
  rw [h]
  let r := min (s/2) (1-s)
  have hd (x : ℝ) : HasDerivAt (fun t => -(1-s-t)^3 / 3) ((1-s-x)^2) x := by
    convert ((((hasDerivAt_id' x).const_sub (1-s)).pow 3).neg.div_const (3 : ℝ)) using 1 <;>
      first | rfl | norm_num
  have hi : Continuous (fun x : ℝ => (1-s-x)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hi.intervalIntegrable 0 r)]
  dsimp [r]
  rcases le_total (s/2) (1-s) with hx | hx
  · rw [min_eq_left hx, max_eq_left (by linarith : 0 ≤ 1-3*s/2)]
    ring
  · rw [min_eq_right hx, max_eq_right (by linarith : 1-3*s/2 ≤ 0)]
    ring

/-- Total area under the exact-answer curve. -/
theorem exact_area :
    (∫ s in (0 : ℝ)..1, 4 * ((1-s)^3 - max (1-3/2*s) 0 ^ 3)) = 1/3 := by
  have ha : Continuous (fun s : ℝ => (1-s)^3) := by fun_prop
  have hb : Continuous (fun s : ℝ => max (1-3/2*s) 0 ^ 3) := by fun_prop
  have da (x : ℝ) : HasDerivAt (fun s => -(1-s)^4/4) ((1-x)^3) x := by
    convert ((((hasDerivAt_id' x).const_sub 1).pow 4).neg.div_const (4 : ℝ)) using 1 <;>
      first | rfl | norm_num
  have db (x : ℝ) : HasDerivAt (fun s => -(1-3/2*s)^4/6) ((1-3/2*x)^3) x := by
    convert (((((hasDerivAt_id' x).const_mul (3/2 : ℝ)).const_sub 1).pow 4).neg.div_const (6 : ℝ)) using 1 <;>
      first | rfl | (norm_num; ring)
  have hc : Continuous (fun s : ℝ => (1-3/2*s)^3) := by fun_prop
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ha.intervalIntegrable 0 1) (hb.intervalIntegrable 0 1),
    clip (d := 1) (k := 3/2) (b := 1) (n := 3) (by norm_num) (by norm_num)
      (by norm_num) (by decide),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => da x) (ha.intervalIntegrable 0 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => db x) (hc.intervalIntegrable 0 _)]
  norm_num

/-- Only the support [3/16, 6/16] contributes to the increasing-price area. -/
theorem price_area :
    (∫ s in (3/16 : ℝ)..6/16, 6 * (s - 3/16) * (9/16 - s)) = 27/1024 := by
  have hc : Continuous (fun s : ℝ => 6 * (s - 3/16) * (9/16 - s)) := by fun_prop
  have hd (x : ℝ) :
      HasDerivAt (fun s => -2*s^3 + 9/4*s^2 - 81/128*s) (6*(x-3/16)*(9/16-x)) x := by
    have d := hasDerivAt_id' x
    convert ((((d.pow 3).const_mul (-2 : ℝ)).add ((d.pow 2).const_mul (9/4 : ℝ))).sub
      (d.const_mul (81/128 : ℝ))) using 1 <;>
      first | rfl | (norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable (3/16) (6/16))]
  norm_num

theorem coverage :
    (∫ s in (3/16 : ℝ)..6/16, 6 * (s - 3/16) * (9/16 - s)) /
      (∫ s in (0 : ℝ)..1, 4 * ((1-s)^3 - max (1-3/2*s) 0 ^ 3)) = 81/1024 := by
  rw [price_area, exact_area]
  norm_num

end MSS.FigureProfiles

#check MSS.FigureProfiles.section_area
#print axioms MSS.FigureProfiles.section_area
#check MSS.FigureProfiles.exact_area
#print axioms MSS.FigureProfiles.exact_area
#check MSS.FigureProfiles.price_area
#print axioms MSS.FigureProfiles.price_area
#check MSS.FigureProfiles.coverage
#print axioms MSS.FigureProfiles.coverage
