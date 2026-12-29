import Kodd.OrderedWitnessBridge
import Kodd.HeadSmoothingExplicit

set_option autoImplicit false

namespace Kodd
open OrderedReport

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem head_feedback_capacity (τ : Ori) (b c x H T : F)
    (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hT : 0 < T)
    (hhead : compatibleEntry (x/b-H) τ) (hquery : compatibleEntry (H/c-x) τ)
    (hmove : directionNonnegative τ (x-b*T)) :
    compatibleEntry (neutralHeadTarget τ H T/c-b*T) τ := by
  have hf := singleton_direction_inequality τ x H b hb hhead
  have ho := singleton_direction_inequality τ H x c hc hquery
  cases τ with
  | plus =>
    have hfx : b*H ≤ x := by have hh : 0 ≤ x-b*H := hf; linarith
    have hox : c*x ≤ H := by have hh : 0 ≤ H-c*x := ho; linarith
    have hmx : b*T ≤ x := by have hh : 0 ≤ x-b*T := hmove; linarith
    have hmul := mul_le_mul_of_nonneg_left hox hb.le
    have hcb : c*b ≤ 1 := (mul_le_mul_iff_left₀ hx).mp (by nlinarith : c*b*x ≤ 1*x)
    have hH : c*(b*T) ≤ H := (mul_le_mul_of_nonneg_left hmx hc.le).trans hox
    have hTc := mul_le_mul_of_nonneg_right hcb hT.le
    have hTbound : c*(b*T) ≤ T := by nlinarith
    have hmin : (b*T)*c ≤ min H T := by nlinarith [le_min hH hTbound]
    change 0 ≤ min H T/c-b*T
    exact sub_nonneg.mpr ((le_div_iff₀ hc).mpr hmin)
  | minus =>
    have hfx : x ≤ b*H := by have hh : x-b*H ≤ 0 := hf; linarith
    have hox : H ≤ c*x := by have hh : H-c*x ≤ 0 := ho; linarith
    have hmx : x ≤ b*T := by have hh : x-b*T ≤ 0 := hmove; linarith
    have hmul := mul_le_mul_of_nonneg_left hox hb.le
    have hcb : 1 ≤ c*b := (mul_le_mul_iff_left₀ hx).mp (by nlinarith : 1*x ≤ c*b*x)
    have hH : H ≤ c*(b*T) := hox.trans (mul_le_mul_of_nonneg_left hmx hc.le)
    have hTc := mul_le_mul_of_nonneg_right hcb hT.le
    have hTbound : T ≤ c*(b*T) := by nlinarith
    have hmax : max H T ≤ (b*T)*c := by nlinarith [max_le hH hTbound]
    change max H T/c-b*T ≤ 0
    exact sub_nonpos.mpr ((div_le_iff₀ hc).mpr hmax)

end Kodd
