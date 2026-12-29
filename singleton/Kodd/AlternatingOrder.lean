import Kodd.AffineBoundary
import Kodd.SharpSigns

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

def oddMovement (τ : Ori) (α β : Row n F) : List (Knot n F) → Prop
  | [] => True
  | [k] => directionNonnegative τ (rowEval k.rep α-rowEval k.rep β)
  | k::c::ks => directionNonnegative τ (rowEval k.rep α-rowEval k.rep β) ∧
      rowEval c.rep β = rowEval c.rep α ∧ oddMovement τ α β ks

def oddClosedFrom (τ : Ori) (β : Row n F) (pb px b x : F) : List (Knot n F) → Prop
  | [] => True
  | [k] => compatibleEntry
      ((rowEval k.rep β-x)/(k.threshold-b)-(x-px)/(b-pb)) τ
  | k::c::ks => compatibleEntry
      ((rowEval c.rep β-rowEval k.rep β)/(c.threshold-k.threshold)-
        (rowEval k.rep β-x)/(k.threshold-b)) τ.flip ∧
      oddClosedFrom τ β k.threshold (rowEval k.rep β) c.threshold (rowEval c.rep β) ks

theorem chord_closed_bounds (τ : Ori) (l x r h k : F) (hh : 0 < h) (hk : 0 < k)
    (hc : compatibleEntry ((r-x)/k-(x-l)/h) τ.flip) :
    directionNonnegative τ (x-chordMean l r h k) := by
  have hd := chordMean_difference l x r h k hh hk
  have hp : 0 < h*k/(h+k) := div_pos (mul_pos hh hk) (add_pos hh hk)
  cases τ with
  | plus =>
    have hs : (r-x)/k-(x-l)/h ≤ 0 := hc
    have hm := mul_nonpos_of_nonneg_of_nonpos hp.le hs
    dsimp [directionNonnegative]
    linarith
  | minus =>
    have hs : 0 ≤ (r-x)/k-(x-l)/h := hc
    have hm := mul_nonneg hp.le hs
    dsimp [directionNonnegative]
    linarith

/-- Weak sharp-tail signs and directional movement preserve STRICT gain
    order, including the final odd knot. This supplies the boundary invariant
    for a simultaneous affine deformation of all odd gains. -/
theorem increasingFrom_of_odd_movement (τ : Ori) (α β : Row n F)
    (pb px b x : F) (ks : List (Knot n F))
    (horder : increasingFrom x (ks.map fun k => rowEval k.rep α))
    (hthresholds : increasingFrom b (ks.map Knot.threshold))
    (hmove : oddMovement τ α β ks) (hclosed : oddClosedFrom τ β pb px b x ks)
    (hprev : ks.length = 1 → pb < b ∧ px < x) :
    increasingFrom x (ks.map fun k => rowEval k.rep β) := by
  cases ks with
  | nil => trivial
  | cons k rest =>
    cases rest with
    | nil =>
      change x < rowEval k.rep β ∧ True
      refine ⟨?_, trivial⟩
      have hgap : 0 < k.threshold-b := sub_pos.mpr hthresholds.1
      cases τ with
      | minus =>
        have hm : rowEval k.rep α ≤ rowEval k.rep β := by
          have hh : rowEval k.rep α-rowEval k.rep β ≤ 0 := hmove
          linarith
        exact horder.1.trans_le hm
      | plus =>
        obtain ⟨hpb, hpx⟩ := hprev rfl
        have hp : 0 < (x-px)/(b-pb) := div_pos (sub_pos.mpr hpx) (sub_pos.mpr hpb)
        have hc : 0 ≤ (rowEval k.rep β-x)/(k.threshold-b)-(x-px)/(b-pb) := hclosed
        have hs : 0 < (rowEval k.rep β-x)/(k.threshold-b) := by linarith
        have hh := (lt_div_iff₀ hgap).mp hs
        linarith
    | cons c tail =>
      obtain ⟨hm, heven, htailmove⟩ := hmove
      obtain ⟨hc, htailclosed⟩ := hclosed
      have hg1 : 0 < k.threshold-b := sub_pos.mpr hthresholds.1
      have hg2 : 0 < c.threshold-k.threshold := sub_pos.mpr hthresholds.2.1
      have hxright : x < rowEval c.rep α := horder.1.trans horder.2.1
      have hbetween := chordMean_between x (rowEval c.rep α)
        (k.threshold-b) (c.threshold-k.threshold) hxright hg1 hg2
      rw [heven] at hc
      have hmean := chord_closed_bounds τ x (rowEval k.rep β) (rowEval c.rep α)
        (k.threshold-b) (c.threshold-k.threshold) hg1 hg2 hc
      have hleft : x < rowEval k.rep β := by
        cases τ with
        | plus =>
          have hh : 0 ≤ rowEval k.rep β-chordMean x (rowEval c.rep α)
            (k.threshold-b) (c.threshold-k.threshold) := hmean
          linarith [hbetween.1]
        | minus =>
          have hh : rowEval k.rep α-rowEval k.rep β ≤ 0 := hm
          linarith [horder.1]
      have hright : rowEval k.rep β < rowEval c.rep α := by
        cases τ with
        | plus =>
          have hh : 0 ≤ rowEval k.rep α-rowEval k.rep β := hm
          linarith [horder.2.1]
        | minus =>
          have hh : rowEval k.rep β-chordMean x (rowEval c.rep α)
            (k.threshold-b) (c.threshold-k.threshold) ≤ 0 := hmean
          linarith [hbetween.2]
      have ht := increasingFrom_of_odd_movement τ α β k.threshold (rowEval k.rep β)
        c.threshold (rowEval c.rep α) tail horder.2.2 hthresholds.2.2 htailmove
        (by simpa only [heven] using htailclosed)
        (fun _ => ⟨hthresholds.2.1, hright⟩)
      refine ⟨hleft, ?_⟩
      change rowEval k.rep β < rowEval c.rep β ∧
        increasingFrom (rowEval c.rep β) (tail.map fun q => rowEval q.rep β)
      rw [heven]
      exact ⟨hright, ht⟩
termination_by ks.length

end Kodd
