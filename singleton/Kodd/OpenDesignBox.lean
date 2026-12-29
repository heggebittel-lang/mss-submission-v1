import Kodd.OpenDesignSupport
import Kodd.OpenDesignHeights

set_option autoImplicit false

namespace Kodd.OpenDesign

open OrderedReport

def thresholdBox {ι : Type*} (l u : ι → ℝ) : Set (ι → ℝ) :=
  {a | ∀ e, l e < a e ∧ a e < u e}

theorem thresholdBox_open {ι : Type*} [Finite ι] (l u : ι → ℝ) :
    IsOpen (thresholdBox l u) := by
  have he : thresholdBox l u = ⋂ e : ι, (fun a : ι → ℝ => a e) ⁻¹' Set.Ioo (l e) (u e) := by
    ext a
    simp [thresholdBox]
  rw [he]
  exact isOpen_iInter_of_finite fun e => isOpen_Ioo.preimage (continuous_apply e)

theorem thresholdBox_nonempty {ι : Type*} (l u : ι → ℝ) (h : ∀ e, l e < u e) :
    (thresholdBox l u).Nonempty :=
  ⟨fun e => (l e+u e)/2,fun e => ⟨by linarith only [h e],by linarith only [h e]⟩⟩

noncomputable def outsideFloor (m e : ℕ) : ℝ :=
  if e = 0 then endpointRate (m/2) else if e < m/2 then 3
    else if e = m/2 ∧ m%2 = 1 then 2
    else if m = 3 then 0 else 3/4

noncomputable def outsideCeiling (m : ℕ) (scale : ℝ) (e : ℕ) : ℝ :=
  if e = outsideCount m ∧ m ≠ 3 then 1
  else scaledHeight scale (outsidePair m e).1 / scaledHeight scale (outsidePair m e).2

theorem outsideFloor_nonneg (m e : ℕ) : 0 ≤ outsideFloor m e := by
  unfold outsideFloor
  split_ifs <;> first | exact (endpointRate_pos _).le | norm_num

theorem outsideFloor_head (m : ℕ) : outsideFloor m 0 = endpointRate (m/2) := by simp [outsideFloor]

theorem outsideFloor_chain {m u : ℕ} (hu : 1 ≤ u) (huh : u < m/2) : outsideFloor m u = 3 := by
  simp [outsideFloor,show u ≠ 0 by omega,huh]

theorem outsideFloor_terminal {m : ℕ} (hm : 2 ≤ m) (ho : m%2 = 1) :
    outsideFloor m (m/2) = 2 := by
  simp [outsideFloor,show m/2 ≠ 0 by omega,ho]

theorem outsideFloor_return {m : ℕ} (hm : 2 ≤ m) :
    outsideFloor m (outsideCount m) = if m = 3 then 0 else 3/4 := by
  unfold outsideCount outsideFloor
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem outside_nonempty_interval {m e : ℕ} (hm : 2 ≤ m) (he : e < outsideCount m+1)
    {scale : ℝ} (hscale : 1 < scale)
    (hh : endpointRate (m/2)*scaledHeight scale (2*(m/2)) < scaledHeight scale 1) :
    outsideFloor m e < outsideCeiling m scale e := by
  have hb := outside_bounds hm he
  have hden := scaledHeight_pos hscale hb.2.2.1
  by_cases hret : e = outsideCount m
  · subst e
    rw [outsideFloor_return hm]
    by_cases hm3 : m = 3
    · rw [if_pos hm3,outsideCeiling,if_neg (fun h => h.2 hm3)]
      exact div_pos (scaledHeight_pos hscale hb.1) hden
    · rw [if_neg hm3,outsideCeiling,if_pos ⟨rfl,hm3⟩]
      norm_num
  have he' : e < outsideCount m := by omega
  unfold outsideCeiling
  rw [if_neg (fun hp => hret hp.1)]
  apply (lt_div_iff₀ hden).mpr
  by_cases hz : e = 0
  · subst e
    simpa only [outsideFloor_head,outsidePair_head] using hh
  · by_cases hchain : e < m/2
    · have hepos : 1 ≤ e := by omega
      rw [outsidePair_chain hepos hchain,outsideFloor_chain hepos hchain]
      exact scaledHeight_chain hscale e hepos
    · have heh : e = m/2 := by unfold outsideCount at he'; omega
      have ho : m%2 = 1 := by unfold outsideCount at he'; omega
      have hN : m = 2*(m/2)+1 := by omega
      rw [heh,outsidePair_terminal hm ho,outsideFloor_terminal hm ho]
      have hlt := scaledHeight_strictMono hscale (show 2*(m/2)-1 < 2*(m/2) by omega)
      have hpos := scaledHeight_pos hscale (i := 2*(m/2)) (by omega)
      have hchain' := scaledHeight_chain hscale (m/2) (by omega)
      rw [← hN] at hchain'
      linarith only [hlt,hpos,hchain']

noncomputable def lower (m q : ℕ) : Slot m q → ℝ
  | .inl i => (i.val:ℝ)+1-1/8
  | .inr e => outsideFloor m e.val

noncomputable def upper (m q : ℕ) (scale : ℝ) : Slot m q → ℝ
  | .inl i => (i.val:ℝ)+1+1/8
  | .inr e => outsideCeiling m scale e.val

abbrev box (m q : ℕ) (scale : ℝ) := thresholdBox (lower m q) (upper m q scale)

theorem box_nonempty {m q : ℕ} (hm : 2 ≤ m) (hq : q ≤ outsideCount m+1) {scale : ℝ}
    (hscale : 1 < scale) (hh : endpointRate (m/2)*scaledHeight scale (2*(m/2)) < scaledHeight scale 1) :
    (box m q scale).Nonempty := by
  apply thresholdBox_nonempty
  intro e
  cases e with
  | inl i =>
    change (i.val:ℝ)+1-1/8 < (i.val:ℝ)+1+1/8
    linarith
  | inr e => exact outside_nonempty_interval hm (e.isLt.trans_le hq) hscale hh

theorem box_positive {m q : ℕ} {scale : ℝ} {a : Slot m q → ℝ} (ha : a ∈ box m q scale) (e : Slot m q) :
    0 < a e := by
  have h : 0 ≤ lower m q e := by
    cases e with
    | inl i =>
      change 0 ≤ (i.val:ℝ)+1-1/8
      linarith only [Nat.cast_nonneg (α := ℝ) i.val]
    | inr i => exact outsideFloor_nonneg m i.val
  exact h.trans_lt (ha e).1

theorem box_outside_positive {m q : ℕ} (hm : 2 ≤ m) (hq : q ≤ outsideCount m+1)
    {scale : ℝ} (hscale : 1 < scale) {a : Slot m q → ℝ} (ha : a ∈ box m q scale) (e : Fin q) :
    a (.inr e)*scaledHeight scale (outsidePair m e.val).2 < scaledHeight scale (outsidePair m e.val).1 := by
  have hden := scaledHeight_pos hscale (outside_bounds hm (e.isLt.trans_le hq)).2.2.1
  have ht : a (.inr e) < outsideCeiling m scale e.val := (ha (.inr e)).2
  by_cases h : e.val = outsideCount m ∧ m ≠ 3
  · rw [outsideCeiling,if_pos h] at ht
    rw [h.1,outsidePair_return hm,if_neg h.2]
    have ht' := mul_lt_mul_of_pos_right ht (scaledHeight_pos hscale (i := 1) (by omega))
    rw [one_mul] at ht'
    exact ht'.trans (scaledHeight_strictMono hscale (show 1 < 2 by omega))
  · rw [outsideCeiling,if_neg h] at ht
    exact (lt_div_iff₀ hden).mp ht

theorem box_focal_strict {m q : ℕ} {scale : ℝ} {a : Slot m q → ℝ} (ha : a ∈ box m q scale) :
    StrictMono (fun i : Fin m => a (.inl i)) := by
  intro i j hij
  have hi : a (.inl i) < (i.val:ℝ)+1+1/8 := (ha (.inl i)).2
  have hj : (j.val:ℝ)+1-1/8 < a (.inl j) := (ha (.inl j)).1
  have h : ((i.val+1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val+1 ≤ j.val from hij)
  push_cast at h
  linarith only [hi,hj,h]

theorem box_focal_gaps {m q : ℕ} {scale : ℝ} {a : Slot m q → ℝ} (ha : a ∈ box m q scale) :
    (fun i : Fin m => a (.inl i)) ∈ Restructured.focalGapBox m := by
  intro i
  have hi : (i.val:ℝ)+1-1/8 < a (.inl i) ∧
      a (.inl i) < (i.val:ℝ)+1+1/8 := ha (.inl i)
  change 3/4 < Restructured.focalGap (fun j : Fin m => a (.inl j)) i ∧
    Restructured.focalGap (fun j : Fin m => a (.inl j)) i < 5/4
  by_cases h0 : i.val = 0
  · simp only [h0,Nat.cast_zero] at hi
    simp only [Restructured.focalGap,if_pos h0,sub_zero]
    constructor <;> linarith only [hi.1,hi.2]
  · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : (j.val:ℝ)+1-1/8 < a (.inl j) ∧
        a (.inl j) < (j.val:ℝ)+1+1/8 := ha (.inl j)
    have hji : (j.val:ℝ)+1 = (i.val:ℝ) := by
      have h : j.val+1 = i.val := by dsimp [j]; omega
      exact_mod_cast h
    change 3/4 < a (.inl i) - (if i.val = 0 then 0 else a (.inl j)) ∧
      a (.inl i) - (if i.val = 0 then 0 else a (.inl j)) < 5/4
    simp only [if_neg h0]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,hji]

end Kodd.OpenDesign
