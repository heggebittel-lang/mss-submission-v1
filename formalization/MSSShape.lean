import MSSInterp
namespace MSS.PL
open Set

def Run (σ b x s : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | p :: ps => σ*s ≤ σ*((p.2-x)/(p.1-b)) ∧ Run σ p.1 p.2 ((p.2-x)/(p.1-b)) ps

noncomputable def start (b x : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 1
  | p :: _ => (p.2-x)/(p.1-b)

theorem affine_conv (σ b x s : ℝ) :
    ConvexOn ℝ univ (fun t => σ * affinePiece b x s t) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a c _ _ h
  simp only [smul_eq_mul,affinePiece]
  rw [show c = 1-a by linarith]
  exact le_of_eq (by ring)

theorem envelope (σ b x s : ℝ) (ps : List (ℝ × ℝ)) (h : strictPoints b x ps)
    (r : Run σ b x s ps) :
    ConvexOn ℝ univ (fun t => σ * interpolate b x s ps t) ∧
    (∀ t ≤ b, σ * interpolate b x s ps t ≤ σ * affinePiece b x s t) ∧
    (∀ t ≥ b, σ * affinePiece b x s t ≤ σ * interpolate b x s ps t) := by
  induction ps generalizing b x s with
  | nil => exact ⟨affine_conv _ _ _ _, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  | cons p ps ih =>
    let k := (p.2-x)/(p.1-b)
    have e : affinePiece b x k p.1 = p.2 := affinePiece_right _ _ _ _ h.1
    have line (t : ℝ) : affinePiece p.1 p.2 k t = affinePiece b x k t := by
      unfold affinePiece at *
      linarith
    obtain ⟨c,l,u⟩ := ih p.1 p.2 k h.2.2 r.2
    have eq : (fun t => σ * interpolate b x s (p::ps) t) =
        (fun t => σ * affinePiece b x k t) ⊔ (fun t => σ * interpolate p.1 p.2 k ps t) := by
      funext t
      change σ * spliceAt p.1 (affinePiece b x k) (interpolate p.1 p.2 k ps) t = max _ _
      by_cases ht : t ≤ p.1
      · have z := l t ht
        rw [line] at z
        rw [spliceAt,if_pos ht,max_eq_left z]
      · have z := u t (le_of_not_ge ht)
        rw [line] at z
        rw [spliceAt,if_neg ht,max_eq_right z]
    have w : σ*s ≤ σ*k := r.1
    refine ⟨eq.symm ▸ ((affine_conv σ b x k).sup c),?_,?_⟩
    · intro t ht
      change σ * spliceAt p.1 (affinePiece b x k) _ t ≤ _
      rw [spliceAt,if_pos (ht.trans h.1.le)]
      unfold affinePiece
      nlinarith [mul_le_mul_of_nonpos_right w (sub_nonpos.mpr ht)]
    · intro t ht
      have a : σ * affinePiece b x s t ≤ σ * affinePiece b x k t := by
        unfold affinePiece
        nlinarith [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr ht)]
      exact a.trans ((le_max_left _ _).trans_eq (congrFun eq t).symm)

theorem unbounded (b x s : ℝ) (ps : List (ℝ × ℝ)) (hs : 0 < s)
    (h : strictPoints b x ps) (M : ℝ) :
    ∃ t, b < t ∧ M < interpolate b x s ps t := by
  induction ps generalizing b x s with
  | nil =>
    let d := max 1 ((M-x)/s+1)
    have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have e := (div_lt_iff₀ hs).mp (show (M-x)/s < d by
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _))
    refine ⟨b+d,by linarith,?_⟩
    simp only [interpolate,affinePiece,add_sub_cancel_left]
    linarith
  | cons p ps ih =>
    obtain ⟨t,ht,e⟩ := ih p.1 p.2 _ (div_pos (sub_pos.mpr h.2.1) (sub_pos.mpr h.1)) h.2.2
    exact ⟨t,h.1.trans ht,by simpa only [interpolate,spliceAt,if_neg ht.not_ge] using e⟩
end MSS.PL
