import MSSShape
namespace MSS.PL
open Set

def Loss (L : ℝ → ℝ) : Prop :=
  ContinuousOn L (Ici 0) ∧ StrictMonoOn L (Ici 0) ∧ L 0 = 0 ∧ ∀ M : ℝ, ∃ t > 0, M < L t

def Fits (L : ℝ → ℝ) (ps : List (ℝ × ℝ)) := ∀ p ∈ ps, L p.1 = p.2

def Test (σ : ℝ) (ps : List (ℝ × ℝ)) :=
  strictPoints 0 0 ps ∧ Run σ 0 0 (start 0 0 ps) ps

theorem construct {σ : ℝ} {ps : List (ℝ × ℝ)} (h : Test σ ps) :
    ∃ L, Loss L ∧ Fits L ps ∧ ConvexOn ℝ (Ici 0) (fun t => σ * L t) := by
  have pos : 0 < start 0 0 ps := by
    cases ps with
    | nil => exact zero_lt_one
    | cons p ps => exact div_pos (sub_pos.mpr h.1.2.1) (sub_pos.mpr h.1.1)
  obtain ⟨c,m,z,v⟩ := interpolate_spec _ _ _ _ pos h.1
  exact ⟨_,⟨c.continuousOn,m.strictMonoOn _,z,unbounded _ _ _ _ pos h.1⟩,v,
    (envelope _ _ _ _ _ h.1 h.2).1.subset (subset_univ _) (convex_Ici _)⟩

def Times (b : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | p::ps => b < p.1 ∧ Times p.1 ps

theorem run_of_convex {L : ℝ → ℝ} {σ : ℝ}
    (c : ConvexOn ℝ (Ici 0) (fun t => σ * L t))
    (a b x y : ℝ) (ha : 0 ≤ a) (ab : a < b) (ea : L a = x) (eb : L b = y)
    (ps : List (ℝ × ℝ)) (ts : Times b ps) (v : Fits L ps) :
    Run σ b y ((y-x)/(b-a)) ps := by
  induction ps generalizing a b x y with
  | nil => trivial
  | cons p ps ih =>
    have ep := v p (by simp)
    have r := c.slope_mono_adjacent ha (show 0 ≤ p.1 from ha.trans (ab.trans ts.1).le) ab ts.1
    simp only [ea,eb,ep,← mul_sub,mul_div_assoc] at r
    exact ⟨r,ih b p.1 y p.2 (ha.trans ab.le) ts.1 eb ep ts.2 (fun q h => v q (by simp [h]))⟩

theorem strict_of_loss {L : ℝ → ℝ} (h : Loss L) (b x : ℝ) (hb : 0 ≤ b)
    (e : L b = x) (ps : List (ℝ × ℝ)) (ts : Times b ps) (v : Fits L ps) :
    strictPoints b x ps := by
  induction ps generalizing b x with
  | nil => trivial
  | cons p ps ih =>
    have ep := v p (by simp)
    have hp := hb.trans ts.1.le
    have m := h.2.1 hb hp ts.1
    rw [e,ep] at m
    exact ⟨ts.1,m,ih _ _ hp ep ts.2 (fun q h => v q (by simp [h]))⟩

theorem finite_test {ps : List (ℝ × ℝ)} (ts : Times 0 ps) (σ : ℝ) :
    Test σ ps ↔ ∃ L, Loss L ∧ Fits L ps ∧ ConvexOn ℝ (Ici 0) (fun t => σ * L t) := by
  refine ⟨construct,?_⟩
  rintro ⟨L,h,v,c⟩
  refine ⟨strict_of_loss h 0 0 le_rfl h.2.2.1 ps ts v,?_⟩
  cases ps with
  | nil => trivial
  | cons p ps =>
    exact ⟨le_rfl,run_of_convex c 0 p.1 0 p.2 le_rfl ts.1 h.2.2.1
      (v p (by simp)) ps ts.2 (fun q k => v q (by simp [k]))⟩

theorem directions (L : ℝ → ℝ) :
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ConvexOn ℝ (Ici 0) (fun t => σ * L t)) ↔
    ConvexOn ℝ (Ici 0) L ∨ ConcaveOn ℝ (Ici 0) L := by
  constructor
  · rintro ⟨σ,rfl|rfl,h⟩
    · left; simpa using h
    · right
      have e : ConvexOn ℝ (Ici 0) (-L) := by simpa [Pi.neg_def] using h
      simpa using e.neg
  · rintro (h|h)
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa [Pi.neg_def] using h.neg⟩
end MSS.PL
