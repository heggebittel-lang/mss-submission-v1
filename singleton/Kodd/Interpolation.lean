import Kodd.Closure
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Kodd

def strictPoints (b x : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | p :: ps => b < p.1 ∧ x < p.2 ∧ strictPoints p.1 p.2 ps

def affinePiece (b x slope t : ℝ) : ℝ := x + slope*(t-b)

noncomputable def spliceAt (b : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ b then f t else g t

noncomputable def interpolate (b x slope : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [] => affinePiece b x slope
  | p :: ps =>
    let s := (p.2-x)/(p.1-b)
    spliceAt p.1 (affinePiece b x s) (interpolate p.1 p.2 s ps)

theorem strictPoints_all_gt (b x : ℝ) (ps : List (ℝ × ℝ)) (h : strictPoints b x ps) :
    ∀ p ∈ ps, b < p.1 ∧ x < p.2 := by
  induction ps generalizing b x with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    rcases List.mem_cons.mp hq with hqp | hq
    · subst q
      exact ⟨h.1, h.2.1⟩
    · have ht := ih p.1 p.2 h.2.2 q hq
      exact ⟨h.1.trans ht.1, h.2.1.trans ht.2⟩

theorem affinePiece_strictMono (b x s : ℝ) (hs : 0 < s) :
    StrictMono (affinePiece b x s) := by
  intro u v huv
  simpa only [affinePiece, add_comm] using
    add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right huv b) hs) x

theorem affinePiece_continuous (b x s : ℝ) : Continuous (affinePiece b x s) := by
  unfold affinePiece
  fun_prop

theorem affinePiece_right (b x c y : ℝ) (hbc : b < c) :
    affinePiece b x ((y-x)/(c-b)) c = y := by
  have hne : c-b ≠ 0 := (sub_pos.mpr hbc).ne'
  simp only [affinePiece, div_mul_cancel₀ _ hne]
  ring

theorem spliceAt_continuous (b : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfg : f b = g b) :
    Continuous (spliceAt b f g) := by
  exact hf.if_le hg continuous_id continuous_const (fun t ht => by simpa [ht] using hfg)

theorem spliceAt_strictMono (b : ℝ) (f g : ℝ → ℝ)
    (hf : StrictMono f) (hg : StrictMono g) (hfg : f b = g b) :
    StrictMono (spliceAt b f g) := by
  intro u v huv
  by_cases hu : u ≤ b
  · by_cases hv : v ≤ b
    · simpa [spliceAt, hu, hv] using hf huv
    · have hcross : f u < g v := calc
        f u ≤ f b := hf.monotone hu
        _ = g b := hfg
        _ < g v := hg (lt_of_not_ge hv)
      simpa [spliceAt, hu, hv] using hcross
  · have hv : ¬v ≤ b := by intro h; exact hu (huv.le.trans h)
    simpa [spliceAt, hu, hv] using hg huv

/-- Explicit finite interpolation, with constant positive slope after the
    last knot. The same function works on the entire real line. -/
theorem interpolate_spec (b x s : ℝ) (ps : List (ℝ × ℝ))
    (hs : 0 < s) (hps : strictPoints b x ps) :
    Continuous (interpolate b x s ps) ∧ StrictMono (interpolate b x s ps) ∧
      interpolate b x s ps b = x ∧
      ∀ p ∈ ps, interpolate b x s ps p.1 = p.2 := by
  induction ps generalizing b x s with
  | nil =>
    exact ⟨affinePiece_continuous b x s, affinePiece_strictMono b x s hs,
      by simp [interpolate, affinePiece], by simp⟩
  | cons p ps ih =>
    let slope := (p.2-x)/(p.1-b)
    have hSlope : 0 < slope := div_pos (sub_pos.mpr hps.2.1) (sub_pos.mpr hps.1)
    obtain ⟨hc, hm, hstart, hvalues⟩ := ih p.1 p.2 slope hSlope hps.2.2
    have hright : affinePiece b x slope p.1 = p.2 := affinePiece_right b x p.1 p.2 hps.1
    have hfg : affinePiece b x slope p.1 = interpolate p.1 p.2 slope ps p.1 :=
      hright.trans hstart.symm
    refine ⟨spliceAt_continuous _ _ _ (affinePiece_continuous b x slope) hc hfg,
      spliceAt_strictMono _ _ _ (affinePiece_strictMono b x slope hSlope) hm hfg, ?_, ?_⟩
    · simp [interpolate, spliceAt, hps.1.le, affinePiece]
    · intro q hq
      rcases List.mem_cons.mp hq with hqp | hq
      · subst q
        simpa only [interpolate, spliceAt, le_refl, if_true] using hright
      · have hgt := (strictPoints_all_gt p.1 p.2 ps hps.2.2 q hq).1
        simpa only [interpolate, spliceAt, if_neg (not_le_of_gt hgt)] using hvalues q hq

noncomputable def utilityFromLoss (α : ℝ) (L : ℝ → ℝ) : ℝ → ℝ :=
  spliceAt 0 (fun z => -L (-z)) (fun z => α*z)

theorem utilityFromLoss_spec (α : ℝ) (hα : 0 < α) (L : ℝ → ℝ)
    (hc : Continuous L) (hm : StrictMono L) (hzero : L 0 = 0) :
    Continuous (utilityFromLoss α L) ∧ StrictMono (utilityFromLoss α L) ∧
      utilityFromLoss α L 0 = 0 ∧ utilityFromLoss α L 1 = α ∧
      ∀ t : ℝ, 0 ≤ t → utilityFromLoss α L (-t) = -L t := by
  have hleft : StrictMono (fun z : ℝ => -L (-z)) := by
    intro x y hxy
    exact neg_lt_neg (hm (neg_lt_neg hxy))
  have hright : StrictMono (fun z : ℝ => α*z) := by
    intro x y hxy
    exact mul_lt_mul_of_pos_left hxy hα
  have heq : -L (-(0 : ℝ)) = α*0 := by simp [hzero]
  refine ⟨spliceAt_continuous 0 _ _ (by fun_prop) (by fun_prop) heq,
    spliceAt_strictMono 0 _ _ hleft hright heq, ?_, ?_, ?_⟩
  · simp [utilityFromLoss, spliceAt, hzero]
  · norm_num [utilityFromLoss, spliceAt]
  · intro t ht
    simp [utilityFromLoss, spliceAt, neg_nonpos.mpr ht]

end Kodd
