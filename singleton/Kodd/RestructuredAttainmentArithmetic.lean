import Kodd.RestructuredCapacity

set_option autoImplicit false

namespace Kodd.Restructured

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The paper's two-sided induction uses normalized first gain x₁ = 1.
    The same bounds hold when the outside thresholds are increased. -/
theorem attainment_bracket (h : ℕ) (_hh : 1 ≤ h) (x : ℕ → F) (hx : x 1 = 1)
    (hpair : ∀ u, 1 ≤ u → u ≤ h → x (2*u-1) < x (2*u))
    (hnext : ∀ u, 1 ≤ u → u < h → 3*x (2*u) ≤ x (2*u+1))
    (hcap : (3/(4*(3 : F)^(h-1)))*x (2*h) ≤ 1) :
    ∀ u, 1 ≤ u → u ≤ h →
      (3 : F)^(u-1) ≤ x (2*u-1) ∧ x (2*u-1) < x (2*u) ∧
        x (2*u) ≤ 4*(3 : F)^(u-1)/3 := by
  have hlo (u : ℕ) (hu : 1 ≤ u) (hh' : u ≤ h) : (3 : F)^(u-1) ≤ x (2*u-1) := by
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases hu0 : u = 0
      · subst u
        simp [hx]
      · have hu1 : 1 ≤ u := by omega
        have he : (u+1)-1 = (u-1)+1 := by omega
        change (3 : F)^((u+1)-1) ≤ x (2*(u+1)-1)
        rw [he,pow_succ,show 2*(u+1)-1 = 2*u+1 by omega,mul_comm]
        exact (mul_le_mul_of_nonneg_left ((ih (by omega) (by omega)).trans
          (hpair u hu1 (by omega)).le) (by norm_num)).trans (hnext u hu1 (by omega))
  have hc : x (2*h) ≤ 4*(3 : F)^(h-1)/3 := by
    have hp : 0 < (4 : F)*(3 : F)^(h-1) := mul_pos (by norm_num) (pow_pos (by norm_num) _)
    have hq := (div_le_iff₀ hp).mp (show (3*x (2*h))/(4*(3 : F)^(h-1)) ≤ 1 by
      rw [div_mul_eq_mul_div] at hcap
      exact hcap)
    apply (le_div_iff₀ (by norm_num : (0 : F) < 3)).mpr
    simpa only [mul_comm (x (2*h)) 3,one_mul] using hq
  have hup (d : ℕ) :
      ∀ u, 1 ≤ u → u+d = h → x (2*u) ≤ 4*(3 : F)^(u-1)/3 := by
    induction d with
    | zero =>
      intro u _ he
      have he' : u = h := by omega
      simpa only [he'] using hc
    | succ d ih =>
      intro u hu he
      have he' : u+1+d = h := by omega
      have hhi := ih (u+1) (by omega) he'
      have hinc := hnext u hu (by omega)
      have hmono := (hpair (u+1) (by omega) (by omega)).le
      rw [show 2*(u+1)-1 = 2*u+1 by omega] at hmono
      have hp : (3 : F)^((u+1)-1) = (3 : F)^(u-1)*3 := by
        rw [← pow_succ]; congr 1; omega
      rw [hp,← mul_assoc, mul_div_cancel_right₀ _ (by norm_num : (3 : F) ≠ 0)] at hhi
      have hh' := hinc.trans (hmono.trans hhi)
      apply (le_div_iff₀ (by norm_num : (0 : F) < 3)).mpr
      simpa only [mul_comm (x (2*u)) 3] using hh'
  intro u hu hu'
  exact ⟨hlo u hu hu',hpair u hu hu',hup (h-u) u hu (by omega)⟩

theorem attainment_even_bound {A l x y : F} (hA : 0 < A) (hL : 3/4 < l)
    (hx : A ≤ x) (hy : y ≤ 4*A/3) :
    (y-x)/l < 4*A/9 := by
  have hl : 0 < l := by linarith
  apply (div_lt_iff₀ hl).mpr
  have h := mul_lt_mul_of_pos_left hL (show 0 < 4*A/9 by positivity)
  linarith

theorem attainment_odd_bound {A l x y : F} (hA : 0 < A) (hL : 0 < l)
    (hU : l < 5/4) (hx : A < x) (hy : 3*x ≤ y) :
    8*A/5 < (y-x)/l := by
  apply (lt_div_iff₀ hL).mpr
  have h := mul_lt_mul_of_pos_left hU (show 0 < 8*A/5 by positivity)
  linarith

theorem attainment_terminal_bound {A l x y z : F} (hA : 0 < A) (hL : 0 < l)
    (hU : l < 5/4) (hx : A ≤ x) (hy : y ≤ 4*A/3) (hz : 2*x ≤ z) :
    8*A/15 < (z-y)/l := by
  apply (lt_div_iff₀ hL).mpr
  have h := mul_lt_mul_of_pos_left hU (show 0 < 8*A/15 by positivity)
  linarith

theorem reciprocal_negative_obstruction {x y c d : F}
    (hx : 0 < x) (hc : 0 < c) (hcd : c*d < 1)
    (hxy : x ≤ c*y) (hyx : y ≤ d*x) : False := by
  have h := hxy.trans (mul_le_mul_of_nonneg_left hyx hc.le)
  rw [← mul_assoc] at h
  have hlt := mul_lt_mul_of_pos_right hcd hx
  exact (not_lt_of_ge h) (by simpa only [one_mul] using hlt)

end Kodd.Restructured
