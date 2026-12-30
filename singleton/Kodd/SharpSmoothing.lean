import Kodd.SharpSigns
import Kodd.TerminalUpdate

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

theorem sharp_chord_direction (τ : Ori) (l x r h k : F) (hh : 0 < h) (hk : 0 < k)
    (hsign : forcedSign ((r-x)/k-(x-l)/h) = some τ.flip) :
    directionNonnegative τ (x-chordMean l r h k) := by
  have hdiff := chordMean_difference l x r h k hh hk
  have hfactor : 0 < h*k/(h+k) := div_pos (mul_pos hh hk) (add_pos hh hk)
  cases τ with
  | plus =>
    have hs : (r-x)/k-(x-l)/h < 0 := (forcedSign_minus_iff _).mp hsign
    have hm := mul_neg_of_pos_of_neg hfactor hs
    dsimp [directionNonnegative]
    linarith
  | minus =>
    have hs : 0 < (r-x)/k-(x-l)/h := (forcedSign_plus_iff _).mp hsign
    have hm := mul_pos hfactor hs
    dsimp [directionNonnegative]
    linarith

theorem sharp_terminal_direction (τ : Ori) (a b x h k : F) (hh : 0 < h) (hk : 0 < k)
    (hsign : forcedSign ((x-b)/k-(b-a)/h) = some τ) :
    directionNonnegative τ (x-terminalMean a b h k) := by
  have hdiff := terminalMean_difference a b x h k hh hk
  cases τ with
  | plus =>
    have hs := (forcedSign_plus_iff _).mp hsign
    have hm := mul_neg_of_neg_of_pos (neg_neg_of_pos hk) hs
    dsimp [directionNonnegative]
    linarith
  | minus =>
    have hs := (forcedSign_minus_iff _).mp hsign
    have hm := mul_pos_of_neg_of_neg (neg_neg_of_pos hk) hs
    dsimp [directionNonnegative]
    linarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem curvature_get_chord (α : Row n F) (start b x : F)
    (pre post : List (Knot n F)) (a k c : Knot n F) :
    (differences start (secantsFrom α b x (pre ++ a::k::c::post)))[pre.length+2]'(by simp) =
      (rowEval c.rep α-rowEval k.rep α)/(c.threshold-k.threshold) -
      (rowEval k.rep α-rowEval a.rep α)/(k.threshold-a.threshold) := by
  induction pre generalizing start b x with
  | nil => rfl
  | cons p ps ih =>
    simpa only [List.cons_append, secantsFrom, differences, List.length_cons,
      Nat.add_assoc, List.getElem_cons_succ] using
      ih ((rowEval p.rep α-x)/(p.threshold-b)) p.threshold (rowEval p.rep α)

theorem sharp_chord_sign_at_odd (st : Star n F) (α : Row n F) (τ : Ori) (K r : Nat)
    (pre post : List (Knot n F)) (a k c : Knot n F)
    (hknots : st.knots = pre ++ a::k::c::post) (hpre : pre.length = 2*r+1)
    (hdepth : st.knots.length = K+2)
    (hhigh : reversalAtMost τ (K+1) (curvature st α))
    (hnot : ¬reversalAtMost τ K (curvature st α)) :
    forcedSign ((rowEval c.rep α-rowEval k.rep α)/(c.threshold-k.threshold) -
      (rowEval k.rep α-rowEval a.rep α)/(k.threshold-a.threshold)) = some τ.flip := by
  cases hc : curvature st α with
  | nil => have hl := curvature_length st α; rw [hc, hdepth] at hl; simp at hl
  | cons d ds =>
    have hl := curvature_length st α
    rw [hc, hdepth] at hl
    have hlen : ds.length = K+1 := by simp only [List.length_cons] at hl; omega
    have hnormal := (sharp_reversal_normal_form τ K d ds hlen (hc ▸ hhigh) (hc ▸ hnot)).2
    have hi : pre.length+1 < ds.length := by
      have hlenk : st.knots.length = pre.length+3+post.length := by simp [hknots]; omega
      omega
    have hs := strictAlternatingFrom_get τ ds hnormal (pre.length+1) hi
    have hget : (curvature st α)[pre.length+2]'(by simp [hknots]) =
        (rowEval c.rep α-rowEval k.rep α)/(c.threshold-k.threshold) -
        (rowEval k.rep α-rowEval a.rep α)/(k.threshold-a.threshold) := by
      simpa only [curvature, hknots] using curvature_get_chord α (α st.target) 0 0 pre post a k c
    simp only [hc, List.getElem_cons_succ] at hget
    rw [hget] at hs
    have hindex : pre.length+1 = 2*(r+1) := by omega
    simpa only [hindex, alternatingSign_even] using hs

theorem sharp_terminal_sign_at_odd (st : Star n F) (α : Row n F) (τ : Ori) (K r : Nat)
    (pre : List (Knot n F)) (a p k : Knot n F)
    (hknots : st.knots = pre ++ [a,p,k]) (hpre : pre.length = 2*r)
    (hdepth : st.knots.length = K+2)
    (hhigh : reversalAtMost τ (K+1) (curvature st α))
    (hnot : ¬reversalAtMost τ K (curvature st α)) :
    forcedSign ((rowEval k.rep α-rowEval p.rep α)/(k.threshold-p.threshold) -
      (rowEval p.rep α-rowEval a.rep α)/(p.threshold-a.threshold)) = some τ := by
  cases hc : curvature st α with
  | nil => have hl := curvature_length st α; rw [hc, hdepth] at hl; simp at hl
  | cons d ds =>
    have hl := curvature_length st α
    rw [hc, hdepth] at hl
    have hlen : ds.length = K+1 := by simp only [List.length_cons] at hl; omega
    have hnormal := (sharp_reversal_normal_form τ K d ds hlen (hc ▸ hhigh) (hc ▸ hnot)).2
    have hi : pre.length+1 < ds.length := by
      have hlenk : st.knots.length = pre.length+3 := by simp [hknots]
      omega
    have hs := strictAlternatingFrom_get τ ds hnormal (pre.length+1) hi
    have hget : (curvature st α)[pre.length+2]'(by simp [hknots]) =
        (rowEval k.rep α-rowEval p.rep α)/(k.threshold-p.threshold) -
        (rowEval p.rep α-rowEval a.rep α)/(p.threshold-a.threshold) := by
      simpa only [curvature, hknots] using curvature_get_chord α (α st.target) 0 0 pre [] a p k
    simp only [hc, List.getElem_cons_succ] at hget
    rw [hget] at hs
    simpa only [hpre, alternatingSign_odd] using hs

end Kodd
