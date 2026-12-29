import JetLegacy.FinitePrecision
set_option maxHeartbeats 800000

open Set

namespace FinitePrecision

/-- The secant inequality is derived from genuine function convexity. -/
theorem convex_secant_cross {L : ℝ → ℝ} (hL : ConvexOn ℝ univ L)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    (L y-L x)*(z-y) ≤ (L z-L y)*(y-x) := by
  have hden : 0 < z-x := by linarith
  have hab : (z-y)/(z-x) + (y-x)/(z-x) = 1 := by
    rw [← add_div]
    have hnum : z-y+(y-x) = z-x := by ring
    rw [hnum,div_self hden.ne']
  have heq : (z-y)/(z-x)*x + (y-x)/(z-x)*z = y := by
    field_simp [hden.ne']
    ring
  have hh := hL.2 (Set.mem_univ x) (Set.mem_univ z)
    (show 0 ≤ (z-y)/(z-x) by positivity)
    (show 0 ≤ (y-x)/(z-x) by positivity) hab
  simp only [smul_eq_mul] at hh
  rw [heq] at hh
  have hr : (z-y)/(z-x)*L x + (y-x)/(z-x)*L z =
      ((z-y)*L x+(y-x)*L z)/(z-x) := by ring
  rw [hr] at hh
  have hm := (le_div_iff₀ hden).mp hh
  nlinarith

theorem protected_ordered_bound {L : ℝ → ℝ}
    (hc : ConvexOn ℝ univ L) (hm : Monotone L)
    {u v w e gap M : ℝ} (huv : u ≤ v) (hvw : v < w)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hwidth : v-u ≤ 2*e)
    (hgap : gap-2*e ≤ w-v) (hLv : 0 ≤ L v) (hLw : L w ≤ M) :
    (L v-L u)*(gap-2*e) ≤ 2*e*M := by
  rcases huv.eq_or_lt with huv | huv
  · subst v
    simp only [sub_self,zero_mul]
    positivity
  have hval : 0 ≤ L v-L u := sub_nonneg.mpr (hm huv.le)
  have hslope := convex_secant_cross hc huv hvw
  calc
    (L v-L u)*(gap-2*e) ≤ (L v-L u)*(w-v) :=
      mul_le_mul_of_nonneg_left hgap hval
    _ ≤ (L w-L v)*(v-u) := hslope
    _ ≤ M*(v-u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ M*(2*e) := mul_le_mul_of_nonneg_left hwidth hM
    _ = 2*e*M := by ring

/-- Actual threshold locations, not just nominal rows, give the protected-tie estimate. -/
theorem protected_interval_bound {L : ℝ → ℝ}
    (hc : ConvexOn ℝ univ L) (hm : Monotone L)
    {u v w b e gap M : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M)
    (hg : 2*e < gap)
    (hu : b-e ≤ u ∧ u ≤ b+e) (hv : b-e ≤ v ∧ v ≤ b+e)
    (hw : b+gap-e ≤ w) (hLu : 0 ≤ L u) (hLv : 0 ≤ L v) (hLw : L w ≤ M) :
    |L u-L v| * (gap-2*e) ≤ 2*e*M := by
  rcases le_total u v with huv | hvu
  · have hab : L u-L v ≤ 0 := sub_nonpos.mpr (hm huv)
    rw [abs_of_nonpos hab]
    have hh := protected_ordered_bound (gap := gap) (w := w) hc hm huv (by linarith [hv.2]) he hM
      (by linarith [hu.1,hv.2]) (by linarith [hv.2]) hLv hLw
    nlinarith
  · have hab : 0 ≤ L u-L v := sub_nonneg.mpr (hm hvu)
    rw [abs_of_nonneg hab]
    exact protected_ordered_bound (gap := gap) (w := w) hc hm hvu (by linarith [hu.2]) he hM
      (by linarith [hv.1,hu.2]) (by linarith [hu.2]) hLu hLw

end FinitePrecision
