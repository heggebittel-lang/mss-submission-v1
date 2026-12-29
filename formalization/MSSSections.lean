import MSSVolume
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
open scoped ENNReal
namespace MSS.Volume

theorem bySlices {X : Type} [MeasureSpace X] [SFinite (volume : Measure X)]
    {S : Set (ℝ × X)} (ms : MeasurableSet S) {a b : ℝ} (ab : a ≤ b)
    (f : ℝ → ℝ) (cf : Continuous f)
    (inside : ∀ x ∈ Ioo a b, volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal (f x) ∧ 0 ≤ f x)
    (outside : ∀ x, x < a ∨ b ≤ x → Prod.mk x ⁻¹' S = ∅) :
    volume S = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply ms,intervalIntegral.integral_of_le ab,
    integral_Ioc_eq_integral_Ioo,ofReal_integral_eq_lintegral_ofReal
      (cf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x h => (inside x h).2),
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  have nz : ∀ᵐ x : ℝ ∂volume, x ≠ a := by simp [ae_iff]
  filter_upwards [nz] with x hx
  by_cases h : x ∈ Ioo a b
  · rw [indicator_of_mem h]; exact (inside x h).1
  · rw [indicator_of_notMem h,outside x (by simp [mem_Ioo] at h; grind),measure_empty]

def tail2 (strict : Bool) (l g u : ℝ) : Set (ℝ × ℝ) :=
  {x | l < x.1 ∧ (if strict then x.1+g < x.2 else x.1+g ≤ x.2) ∧ x.2 < u}

theorem area (s : Bool) (l g u : ℝ) (h : l ≤ u-g) :
    volume (tail2 s l g u) = ENNReal.ofReal ((u-g-l)^2/2) := by
  have ms : MeasurableSet (tail2 s l g u) := by
    cases s <;> simp [tail2] <;> measurability
  have e : (∫ x in l..(u-g), u-g-x) = (u-g-l)^2/2 := by
    let F := fun x : ℝ => (-1/2:ℝ)*(u-g-x)^2
    have der (x : ℝ) : HasDerivAt F (u-g-x) x := by
      apply ((((hasDerivAt_id' x).const_sub (u-g)).pow 2).const_mul (-1/2:ℝ)).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => der x)
      ((show Continuous (fun x : ℝ => u-g-x) by fun_prop).intervalIntegrable _ _)]
    unfold F; ring
  rw [← e]
  apply bySlices ms h _ (by fun_prop)
  · intro x hx
    refine ⟨?_,sub_nonneg.mpr hx.2.le⟩
    cases s
    · rw [show Prod.mk x ⁻¹' tail2 false l g u = Ico (x+g) u by ext; simp [tail2,hx.1],Real.volume_Ico]
      congr 1; ring
    · rw [show Prod.mk x ⁻¹' tail2 true l g u = Ioo (x+g) u by ext; simp [tail2,hx.1],Real.volume_Ioo]
      congr 1; ring
  · intro x hx
    ext y
    cases s <;> simp [tail2] <;> grind

def tail3 (s : Bool) (l r g u : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | (if s then l < x.1 else l ≤ x.1) ∧ x.2 ∈ tail2 s (x.1+r) g u}

theorem cube (s : Bool) (l r g u : ℝ) (h : l ≤ u-g-r) :
    volume (tail3 s l r g u) = ENNReal.ofReal ((u-g-r-l)^3/6) := by
  have ms : MeasurableSet (tail3 s l r g u) := by
    cases s <;> simp [tail3,tail2] <;> measurability
  have e : (∫ x in l..(u-g-r), (u-g-r-x)^2/2) = (u-g-r-l)^3/6 := by
    let F := fun x : ℝ => (-1/6:ℝ)*(u-g-r-x)^3
    have der (x : ℝ) : HasDerivAt F ((u-g-r-x)^2/2) x := by
      apply ((((hasDerivAt_id' x).const_sub (u-g-r)).pow 3).const_mul (-1/6:ℝ)).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => der x)
      ((show Continuous (fun x : ℝ => (u-g-r-x)^2/2) by fun_prop).intervalIntegrable _ _)]
    unfold F; ring
  rw [← e]
  apply bySlices ms h _ (by fun_prop)
  · intro x hx
    refine ⟨?_,by positivity⟩
    have j : Prod.mk x ⁻¹' tail3 s l r g u = tail2 s (x+r) g u := by
      ext; cases s <;> simp [tail3,hx.1,hx.1.le]
    rw [j,area s _ _ _ (by linarith [hx.2]),show u-g-(x+r) = u-g-r-x by ring]
  · intro x hx
    ext y
    cases s <;> simp [tail3,tail2] <;> grind

abbrev Quad := ℝ × ℝ × ℝ × ℝ

theorem firstPair {f : ℝ × ℝ → ℝ × ℝ} (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (fun x : Quad => ((f (x.1,x.2.1)).1,(f (x.1,x.2.1)).2,x.2.2))
      volume volume := by
  have a := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure (ℝ × ℝ))
  exact a.comp ((hf.prod (MeasurePreserving.id _)).comp (MeasurePreserving.symm _ a))

def omegaSet (T : ℝ) : Set Quad :=
  {x | 0 < x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧ x.2.2.2 < T}

theorem denominator {T : ℝ} (ht : 0 < T) :
    volume (omegaSet T) = ENNReal.ofReal (T^4/24) := by
  have ms : MeasurableSet (omegaSet T) := by unfold omegaSet; measurability
  have v := Posted.slice (show (0:ℝ) < 1 by norm_num) T
  simp only [one_mul,div_one,mul_one] at v
  rw [← v]
  apply bySlices ms ht.le _ (by fun_prop)
  · intro x hx
    have eq : Prod.mk x ⁻¹' omegaSet T = tail3 true x 0 0 T := by
      ext; simp [omegaSet,tail3,tail2,hx.1]
    rw [eq,cube true _ _ _ _ (by linarith [hx.2]),sub_zero,sub_zero]
    exact ⟨rfl,by have := sub_pos.mpr hx.2; positivity⟩
  · intro x hx
    ext y; simp [omegaSet]; grind

end MSS.Volume
#check MSS.Volume.denominator
#print axioms MSS.Volume.denominator

