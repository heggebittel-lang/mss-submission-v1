import JetLegacy.LocalGeometry
set_option maxHeartbeats 800000

open Set

noncomputable section

namespace FinitePrecision

/-- A global loss curve with a slope floor and an affine nonpositive branch. -/
structure LossCurve (a : ℝ) where
  val : ℝ → ℝ
  continuous : Continuous val
  convex : ConvexOn ℝ univ val
  lower : ∀ x y, x ≤ y → a * (y-x) ≤ val y-val x
  affine_neg : ∀ t, t ≤ 0 → val t = a*t

def affineLoss (a : ℝ) : LossCurve a where
  val := fun t => a*t
  continuous := continuous_const.mul continuous_id
  convex := by simpa using convex_affine a 0
  lower := by intro x y hxy; linarith
  affine_neg := by intros; rfl

def hinge (b : ℝ) (t : ℝ) : ℝ := max (t-b) 0

theorem hinge_continuous (b : ℝ) : Continuous (hinge b) :=
  (continuous_id.sub continuous_const).max continuous_const

theorem hinge_convex (b : ℝ) : ConvexOn ℝ univ (hinge b) := by
  change ConvexOn ℝ univ (fun t : ℝ => max (t-b) 0)
  apply convex_max
  · simpa only [one_mul, sub_eq_add_neg] using convex_affine 1 (-b)
  · simpa only [zero_mul, add_zero] using convex_affine 0 0

theorem hinge_monotone (b : ℝ) : Monotone (hinge b) := by
  intro x y hxy
  exact max_le_max (sub_le_sub_right hxy b) le_rfl

theorem hinge_zero {b t : ℝ} (ht : t ≤ b) : hinge b t = 0 := by
  exact max_eq_right (sub_nonpos.mpr ht)

theorem hinge_above {b t : ℝ} (ht : b ≤ t) : hinge b t = t-b := by
  exact max_eq_left (sub_nonneg.mpr ht)

/-- Adding a nonnegative hinge preserves all old values to the left of its knot. -/
def addHinge {a : ℝ} (F : LossCurve a) (b d : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) : LossCurve a where
  val := fun t => F.val t + d * hinge b t
  continuous := F.continuous.add (continuous_const.mul (hinge_continuous b))
  convex := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy p q hp hq hpq
    have hf := F.convex.2 hx hy hp hq hpq
    have hh := (hinge_convex b).2 hx hy hp hq hpq
    simp only [smul_eq_mul] at *
    have hm := mul_le_mul_of_nonneg_left hh hd
    nlinarith
  lower := by
    intro x y hxy
    have hf := F.lower x y hxy
    have hh := mul_le_mul_of_nonneg_left (hinge_monotone b hxy) hd
    linarith
  affine_neg := by
    intro t ht
    rw [F.affine_neg t ht, hinge_zero (ht.trans hb), mul_zero, add_zero]

theorem addHinge_preserves {a b d : ℝ} (F : LossCurve a)
    (hb : 0 ≤ b) (hd : 0 ≤ d) {t : ℝ} (ht : t ≤ b) :
    (addHinge F b d hb hd).val t = F.val t := by
  change F.val t + d * hinge b t = F.val t
  rw [hinge_zero ht, mul_zero, add_zero]

def TailAt {a : ℝ} (F : LossCurve a) (b v s : ℝ) : Prop :=
  ∀ t, b ≤ t → F.val t = v+s*(t-b)

/-- Finite endpoint rows: strict knot order, but only weak slope order. -/
def RowsFrom (b v s : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (c,w) :: rest => b < c ∧ s*(c-b) ≤ w-v ∧
      RowsFrom c w ((w-v)/(c-b)) rest

theorem extend_one_knot {a b v s c w : ℝ} (F : LossCurve a)
    (hb : 0 ≤ b) (htail : TailAt F b v s) (hbc : b < c)
    (hrow : s*(c-b) ≤ w-v) :
    ∃ G : LossCurve a, (∀ t, t ≤ b → G.val t = F.val t) ∧
      TailAt G c w ((w-v)/(c-b)) := by
  let m := (w-v)/(c-b)
  have hden : 0 < c-b := sub_pos.mpr hbc
  have hsm : s ≤ m := (le_div_iff₀ hden).mpr hrow
  have hd : 0 ≤ m-s := sub_nonneg.mpr hsm
  have hm : m*(c-b) = w-v := div_mul_cancel₀ _ hden.ne'
  refine ⟨addHinge F b (m-s) hb hd, ?_, ?_⟩
  · intro t ht
    exact addHinge_preserves F hb hd ht
  · intro t ht
    have hbt : b ≤ t := hbc.le.trans ht
    change F.val t + (m-s)*hinge b t = w+m*(t-c)
    rw [htail t hbt, hinge_above hbt]
    nlinarith

theorem extend_finite_rows {a b v s : ℝ} (F : LossCurve a)
    (hb : 0 ≤ b) (htail : TailAt F b v s)
    (ks : List (ℝ × ℝ)) (hrows : RowsFrom b v s ks) :
    ∃ G : LossCurve a, (∀ t, t ≤ b → G.val t = F.val t) ∧
      ∀ p ∈ ks, G.val p.1 = p.2 := by
  induction ks generalizing b v s F with
  | nil => exact ⟨F, by intros; rfl, by simp⟩
  | cons p ks ih =>
    rcases p with ⟨c,w⟩
    rcases hrows with ⟨hbc,hrow,hrest⟩
    obtain ⟨G,hpres,htailG⟩ := extend_one_knot F hb htail hbc hrow
    obtain ⟨H,hpresH,hknots⟩ := ih G (hb.trans hbc.le) htailG hrest
    refine ⟨H, ?_, ?_⟩
    · intro t ht
      exact (hpresH t (ht.trans hbc.le)).trans (hpres t ht)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hpresH c le_rfl, htailG c le_rfl]
        simp
      · exact hknots p hp

/-- No positive values or strictly positive slope increments are assumed. -/
theorem finite_rows_interpolant {a : ℝ} {ks : List (ℝ × ℝ)}
    (hrows : RowsFrom 0 0 a ks) :
    ∃ F : LossCurve a, ∀ p ∈ ks, F.val p.1 = p.2 := by
  have ht : TailAt (affineLoss a) 0 0 a := by
    intro t ht
    simp [affineLoss]
  obtain ⟨F,hpres,hknots⟩ := extend_finite_rows (affineLoss a) le_rfl ht ks hrows
  exact ⟨F,hknots⟩

theorem lossCurve_zero {a : ℝ} (F : LossCurve a) : F.val 0 = 0 := by
  simpa using F.affine_neg 0 le_rfl

theorem lossCurve_monotone {a : ℝ} (F : LossCurve a) (ha : 0 ≤ a) :
    Monotone F.val := by
  intro x y hxy
  have h := F.lower x y hxy
  have hn := mul_nonneg ha (sub_nonneg.mpr hxy)
  linarith

theorem lossCurve_strictMono {a : ℝ} (F : LossCurve a) (ha : 0 < a) :
    StrictMono F.val := by
  intro x y hxy
  have h := F.lower x y hxy.le
  have hp := mul_pos ha (sub_pos.mpr hxy)
  linarith

theorem lossCurve_component {a : ℝ} (F : LossCurve a) (ha : 0 < a) :
    StrictMono (fun x => -F.val (-x)) ∧
    ConcaveOn ℝ univ (fun x => -F.val (-x)) ∧
    -F.val (-(0:ℝ)) = 0 ∧ -F.val (-(1:ℝ)) = a := by
  refine ⟨reflected_strictMono (lossCurve_strictMono F ha),
    reflected_concave F.convex, ?_, ?_⟩
  · simp [lossCurve_zero F]
  · rw [F.affine_neg (-1) (by norm_num)]
    ring

end FinitePrecision
