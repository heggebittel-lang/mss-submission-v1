import Kodd.RestructuredOpenSam
import Kodd.RestructuredAttainmentExclusion

set_option autoImplicit false

namespace Kodd.Restructured

noncomputable def focalGap {m : ℕ} (b : Fin m → ℝ) (i : Fin m) : ℝ :=
  b i - if i.val = 0 then 0 else b ⟨i.val-1,by have := i.isLt; omega⟩

def focalGapBox (m : ℕ) : Set (Fin m → ℝ) :=
  {b | ∀ i, 3/4 < focalGap b i ∧ focalGap b i < 5/4}

theorem focalGap_continuous {m : ℕ} (i : Fin m) :
    Continuous (fun b : Fin m → ℝ => focalGap b i) := by
  by_cases hi : i.val = 0
  · simpa only [focalGap,if_pos hi,sub_zero] using (continuous_apply i :
      Continuous (fun b : Fin m → ℝ => b i))
  · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
    have he : (fun b : Fin m → ℝ => focalGap b i) = (fun b => b i) - (fun b => b j) := by
      funext b
      simp only [focalGap,if_neg hi,Pi.sub_apply,j]
    rw [he]
    exact (continuous_apply i).sub (continuous_apply j)

theorem focalGapBox_open (m : ℕ) : IsOpen (focalGapBox m) := by
  have he : focalGapBox m = ⋂ i : Fin m, (fun b : Fin m → ℝ => focalGap b i) ⁻¹'
      Set.Ioo (3/4) (5/4) := by
    ext b
    simp [focalGapBox]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (focalGap_continuous i))

theorem focalGapBox_nonempty (m : ℕ) : (focalGapBox m).Nonempty := by
  let b (i : Fin m) : ℝ := (i.val : ℝ)+1
  refine ⟨b,fun i => ?_⟩
  have he : focalGap b i = 1 := by
    by_cases hi : i.val = 0
    · simp [b,focalGap,hi]
    · have h := Nat.cast_sub (R := ℝ) (show 1 ≤ i.val by omega)
      simp only [focalGap,if_neg hi,b]
      rw [h]
      norm_num
  rw [he]
  norm_num

def outsideThresholdBox {r : ℕ} (l u : Fin r → ℝ) : Set (Fin r → ℝ) :=
  {a | ∀ i, l i < a i ∧ a i < u i}

theorem attainment_threshold_box {m r : ℕ} (l u : Fin r → ℝ) (hw : ∀ i, l i < u i) :
    IsOpen ((focalGapBox m).prod (outsideThresholdBox l u)) ∧
      ((focalGapBox m).prod (outsideThresholdBox l u)).Nonempty := by
  have he : outsideThresholdBox l u = ⋂ i : Fin r,
      (fun a : Fin r → ℝ => a i) ⁻¹' Set.Ioo (l i) (u i) := by
    ext a
    simp [outsideThresholdBox]
  refine ⟨(focalGapBox_open m).prod (?_),?_⟩
  · rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  · obtain ⟨b,hb⟩ := focalGapBox_nonempty m
    refine ⟨(b,fun i => (l i+u i)/2),hb,fun i => ⟨?_,?_⟩⟩
    · linarith only [hw i]
    · linarith only [hw i]

noncomputable def focalGapSequence {m : ℕ} (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ m then focalGap b ⟨i-1,by omega⟩ else 1

/-- The exclusion calculation applies to every focal threshold vector in
    the real cumulative-gap box, under the normalized outside first bounds. -/
theorem attainment_gap_box_exclusion {m : ℕ} (h : ℕ) (hh : 1 ≤ h)
    (hm : m = 2*h ∨ m = 2*h+1) (b : Fin m → ℝ) (hb : b ∈ focalGapBox m)
    (x : ℕ → ℝ) (hx0 : x 0 = 0) (hx1 : x 1 = 1)
    (hpair : ∀ u, 1 ≤ u → u ≤ h → x (2*u-1) < x (2*u))
    (hnext : ∀ u, 1 ≤ u → u < h → 3*x (2*u) ≤ x (2*u+1))
    (hcap : (3/(4*(3 : ℝ)^(h-1)))*x (2*h) ≤ 1)
    (hterminal : m = 2*h+1 → 2*x (2*h-1) ≤ x m) (d₁ : ℝ) :
    let s := fun i => (x i-x (i-1))/focalGapSequence b i
    ¬reversalAtMost .plus (m-2) (d₁::((List.range' 2 (m-1)).map fun i => s i-s (i-1))) := by
  apply attainment_excludes_low m (by rcases hm <;> omega)
  refine attainment_secant_alternation h m hh hm x (focalGapSequence b) hx0 hx1 ?_
    hpair hnext hcap hterminal
  intro i hi him
  have hi' : 1 ≤ i ∧ i ≤ m := ⟨hi,him⟩
  simpa only [focalGapSequence,dif_pos hi'] using hb ⟨i-1,by omega⟩

end Kodd.Restructured
