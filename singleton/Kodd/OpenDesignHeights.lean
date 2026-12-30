import Kodd.RestructuredOpenGaps
import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option autoImplicit false

namespace Kodd.OpenDesign

noncomputable def evenHeight (u : ℕ) : ℝ :=
  (15 * 3^(u-1) - 1)/2

/-- The unperturbed focal heights in A.2, with zero height at the origin. -/
noncomputable def height (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = 1 then 6
    else if i % 2 = 0 then evenHeight (i/2) else 3 * evenHeight (i/2)

@[simp] theorem height_zero : height 0 = 0 := by simp [height]
@[simp] theorem height_one : height 1 = 6 := by simp [height]

theorem height_even (u : ℕ) (hu : 1 ≤ u) : height (2*u) = evenHeight u := by
  simp only [height,if_neg (show 2*u ≠ 0 by omega),if_neg (show 2*u ≠ 1 by omega),
    if_pos (show (2*u)%2 = 0 by omega),show (2*u)/2 = u by omega]

theorem height_odd (u : ℕ) (hu : 1 ≤ u) : height (2*u+1) = 3*evenHeight u := by
  simp only [height,if_neg (show 2*u+1 ≠ 0 by omega),if_neg (show 2*u+1 ≠ 1 by omega),
    if_neg (show (2*u+1)%2 ≠ 0 by omega),show (2*u+1)/2 = u by omega]

theorem evenHeight_pos (u : ℕ) : 0 < evenHeight u := by
  have h : (1 : ℝ) ≤ 3^(u-1) := one_le_pow₀ (by norm_num)
  unfold evenHeight
  linarith only [h]

theorem evenHeight_next (u : ℕ) (hu : 1 ≤ u) : evenHeight (u+1) = 3*evenHeight u+1 := by
  unfold evenHeight
  rw [show u+1-1 = (u-1)+1 by omega,pow_succ]
  ring

theorem height_strictMono : StrictMono height := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hi0 : i = 0
  · subst i
    norm_num
  by_cases hi1 : i = 1
  · subst i
    rw [height_one,show 1+1 = 2*1 by decide,height_even 1 (by decide)]
    norm_num [evenHeight]
  have hi : 2 ≤ i := by omega
  by_cases he : i%2 = 0
  · let u := i/2
    have hi' : i = 2*u := by dsimp [u]; omega
    have hu : 1 ≤ u := by omega
    rw [hi',height_even u hu,height_odd u hu]
    linarith only [evenHeight_pos u]
  · let u := i/2
    have hi' : i = 2*u+1 := by dsimp [u]; omega
    have hu : 1 ≤ u := by omega
    rw [hi',height_odd u hu,show 2*u+1+1 = 2*(u+1) by omega,
      height_even (u+1) (by omega),evenHeight_next u hu]
    linarith

theorem height_nonneg (i : ℕ) : 0 ≤ height i := by
  simpa only [height_zero] using height_strictMono.monotone (Nat.zero_le i)

theorem height_pos {i : ℕ} (hi : 0 < i) : 0 < height i := by
  simpa only [height_zero] using height_strictMono hi

noncomputable def scaledHeight (scale : ℝ) (i : ℕ) : ℝ := scale^i * height i

theorem scaledHeight_strictMono {scale : ℝ} (hscale : 1 < scale) : StrictMono (scaledHeight scale) := by
  intro i j hij
  have hscalep : 0 < scale := zero_lt_one.trans hscale
  exact (mul_lt_mul_of_pos_left (height_strictMono hij) (pow_pos hscalep _)).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hscale.le hij.le) (height_nonneg _))

theorem scaledHeight_pos {scale : ℝ} (hscale : 1 < scale) {i : ℕ} (hi : 0 < i) :
    0 < scaledHeight scale i := mul_pos (pow_pos (zero_lt_one.trans hscale) _) (height_pos hi)

theorem scaledHeight_chain {scale : ℝ} (hscale : 1 < scale) (u : ℕ) (hu : 1 ≤ u) :
    3*scaledHeight scale (2*u) < scaledHeight scale (2*u+1) := by
  have hp := scaledHeight_pos hscale (i := 2*u) (by omega)
  have he : scaledHeight scale (2*u+1) = scale*(3*scaledHeight scale (2*u)) := by
    unfold scaledHeight
    rw [height_even u hu,height_odd u hu,pow_succ]
    ring
  rw [he]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hscale (show 0 < 3*scaledHeight scale (2*u) by positivity)

noncomputable def endpointRate (h : ℕ) : ℝ := 3/(4*3^(h-1))

theorem endpointRate_pos (h : ℕ) : 0 < endpointRate h := by
  unfold endpointRate
  positivity

theorem endpoint_margin (h : ℕ) (hh : 1 ≤ h) :
    endpointRate h * height (2*h) < height 1 := by
  rw [height_even h hh,height_one]
  let A : ℝ := 3^(h-1)
  have hp : 0 < A := by dsimp [A]; positivity
  change (3/(4*A))*((15*A-1)/2) < 6
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (show 0 < 4*A by positivity)).mpr
  linarith only [hp]

/-- The strict endpoint margin persists for a scale just above one. This is
    the same condition as the power bound in A.2. -/
theorem open_scale (h : ℕ) (hh : 1 ≤ h) :
    ∃ scale : ℝ, 1 < scale ∧ endpointRate h*scaledHeight scale (2*h) < scaledHeight scale 1 := by
  let f : ℝ → ℝ := fun scale => endpointRate h*scaledHeight scale (2*h) - scaledHeight scale 1
  have hc : Continuous f := by
    dsimp [f,scaledHeight]
    fun_prop
  have ho : IsOpen {x | f x < 0} := isOpen_lt hc continuous_const
  have h₁ : (1 : ℝ) ∈ {x | f x < 0} := by
    simpa only [Set.mem_ofPred_eq,f,scaledHeight,one_pow,one_mul,sub_neg] using endpoint_margin h hh
  obtain ⟨ε,hε,hεb⟩ := Metric.isOpen_iff.mp ho 1 h₁
  let scale := 1+ε/2
  have hl : (1 : ℝ) < scale := by dsimp [scale]; linarith
  have hm : scale ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]
    dsimp [scale]
    linarith
  exact ⟨scale,hl,sub_neg.mp (hεb hm)⟩

end Kodd.OpenDesign
