import Kodd.OpenDesignGrid

set_option autoImplicit false

namespace Kodd.OpenDesign

open OrderedReport

variable {m n q : ℕ} (hm : 2 ≤ m) (hn : m+1 ≤ n) (hq : q ≤ outsideCount m+1)
variable {scale : ℝ} {a : Slot m q → ℝ} (ha : a ∈ box m q scale)

noncomputable def witnessGain (n : ℕ) (scale : ℝ) : Row n ℝ :=
  fun i => if i.val = 0 then 1 else scaledHeight scale i.val

theorem witnessGain_pos (hscale : 1 < scale) (i : Fin n) : 0 < witnessGain n scale i := by
  unfold witnessGain
  split_ifs with h
  · exact zero_lt_one
  · exact scaledHeight_pos hscale (Nat.pos_of_ne_zero h)

theorem witnessGain_zero : witnessGain n scale (focalGood hn 0) = 1 := by
  simp [witnessGain,focalGood,label_val (by omega : 0 < n)]

theorem witnessGain_at {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    witnessGain n scale (focalGood hn i) = scaledHeight scale i := by
  simp only [witnessGain,focalGood,label_val (by omega : i < n),if_neg (show i ≠ 0 by omega)]

theorem fitted_focal_order {τ : Ori} {K : ℕ} {α : Row n ℝ}
    (h : fixedAt ((support hm hn hq).normalize a (box_positive ha)).toData τ K α) :
    ∀ {i j : ℕ}, 1 ≤ i → i < j → j ≤ m → α (focalGood hn i) < α (focalGood hn j) := by
  have H := ((support hm hn hq).fixed_grid_iff a (box_positive ha) (starSlots hm hn hq)
    (starSlots_cover hm hn hq) (starSlots_threshold_order hm hn hq ha) α τ K).mp h
  have hj := (H.2 (focalGood hn 0)).1
  rw [starSlots_focal,List.map_map,← List.ofFn_eq_map] at hj
  have hs : StrictMono (fun i : Fin m => α (focalGood hn (i.val+1))) := strictMono_of_increasing_ofFn hj
  intro i j hi hij hjm
  have hh := hs (show (⟨i-1,by omega⟩ : Fin m) < (⟨j-1,by omega⟩ : Fin m) by
    change i-1 < j-1
    omega)
  simpa only [Nat.sub_add_cancel hi,Nat.sub_add_cancel (show 1 ≤ j by omega)] using hh

theorem fitted_outside_sign {τ : Ori} {K : ℕ} {α : Row n ℝ}
    (h : fixedAt ((support hm hn hq).normalize a (box_positive ha)).toData τ K α) (e : Fin q) :
    directionNonnegative τ (α (focalGood hn (outsidePair m e.val).1) -
      a (.inr e)*α (focalGood hn (outsidePair m e.val).2)) := by
  have H := ((support hm hn hq).fixed_grid_iff a (box_positive ha) (starSlots hm hn hq)
    (starSlots_cover hm hn hq) (starSlots_threshold_order hm hn hq ha) α τ K).mp h
  have he := (H.2 ((support hm hn hq).target (.inr e))).2
  rw [starSlots_outside] at he
  exact (singleSlot_sign τ K (box_positive ha (.inr e))).mp he

theorem fitted_outside_positive_bound {K : ℕ} {α : Row n ℝ}
    (h : fixedAt ((support hm hn hq).normalize a (box_positive ha)).toData .plus K α) (e : Fin q) :
    outsideFloor m e.val*α (focalGood hn (outsidePair m e.val).2) ≤
      α (focalGood hn (outsidePair m e.val).1) := by
  have hh := sub_nonneg.mp (fitted_outside_sign hm hn hq ha h e)
  have hpos := h.1.1 (focalGood hn (outsidePair m e.val).2)
  exact (mul_le_mul_of_nonneg_right (ha (.inr e)).1.le hpos.le).trans hh

/-- One fixed gain vector works on every report of the Cartesian box. -/
theorem box_uniform_high (hscale : 1 < scale) :
    fixedAt ((support hm hn hq).normalize a (box_positive ha)).toData .plus (m-1)
      (witnessGain n scale) := by
  classical
  apply ((support hm hn hq).fixed_grid_iff a (box_positive ha) (starSlots hm hn hq)
    (starSlots_cover hm hn hq) (starSlots_threshold_order hm hn hq ha)
    (witnessGain n scale) .plus (m-1)).mpr
  refine ⟨witnessGain_pos hscale,?_⟩
  intro j
  by_cases hj : j = focalGood hn 0
  · subst j
    constructor
    · rw [starSlots_focal,List.map_map,← List.ofFn_eq_map]
      apply increasing_ofFn_of_strictMono (fun i => witnessGain_pos hscale _)
      intro i j hij
      change witnessGain n scale (focalGood hn (i.val+1)) <
        witnessGain n scale (focalGood hn (j.val+1))
      rw [witnessGain_at hn (by omega : 1 ≤ i.val+1) (by omega : i.val+1 ≤ m),
        witnessGain_at hn (by omega : 1 ≤ j.val+1) (by omega : j.val+1 ≤ m)]
      exact scaledHeight_strictMono hscale (Nat.succ_lt_succ hij)
    · rw [focal_differences hm hn hq]
      apply (saturated_cons .plus (m-1) _ _ (by simp)).mpr
      change 0 ≤ slopeAt hn a (witnessGain n scale) 1-witnessGain n scale (focalGood hn 0)
      rw [witnessGain_zero hn]
      let i : Fin m := ⟨0,by omega⟩
      have hS : slopeAt hn a (witnessGain n scale) 1 =
          witnessGain n scale (focalGood hn 1)/a (.inl i) := by
        simp [slopeAt,heightAt,Restructured.focalGapSequence,Restructured.focalGap,
          show 1 ≤ m by omega,i]
      rw [hS]
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (box_positive ha (.inl i))).mpr
      rw [one_mul,witnessGain_at hn (by omega : 1 ≤ 1) (by omega : 1 ≤ m)]
      have h : a (.inl i) < 9/8 := by
        have h := (ha (.inl i)).2
        change a (.inl i) < (i.val:ℝ)+1+1/8 at h
        rw [show i.val = 0 by rfl,Nat.cast_zero] at h
        linarith only [h]
      simp only [scaledHeight,height_one,pow_one]
      linarith only [h,hscale]
  · by_cases he : ∃ e : Fin q, (support hm hn hq).target (.inr e) = j
    · obtain ⟨e,rfl⟩ := he
      rw [starSlots_outside]
      refine ⟨⟨witnessGain_pos hscale _,trivial⟩,?_⟩
      apply (singleSlot_sign .plus (m-1) (box_positive ha (.inr e))).mpr
      have hb := outside_bounds hm (e.isLt.trans_le hq)
      change 0 ≤ witnessGain n scale (focalGood hn (outsidePair m e.val).1) -
        a (.inr e)*witnessGain n scale (focalGood hn (outsidePair m e.val).2)
      rw [witnessGain_at hn hb.1 hb.2.1,witnessGain_at hn hb.2.2.1 hb.2.2.2.1]
      exact sub_nonneg.mpr (box_outside_positive hm hq hscale ha e).le
    · rw [starSlots,if_neg hj,dif_neg he]
      exact ⟨trivial,reversal_nil .plus (m-1)⟩

theorem box_no_low_positive (hq' : outsideCount m ≤ q) :
    ¬ ((support hm hn hq).normalize a (box_positive ha)).FixedFits .plus (m-2) := by
  rintro ⟨β,hβ⟩
  let D := ((support hm hn hq).normalize a (box_positive ha)).toData
  let α : Row n ℝ := fun i => (β (focalGood hn 1))⁻¹*β i
  have h : fixedAt D .plus (m-2) α :=
    rescale_fixedAt D .plus (m-2) β (inv_pos.mpr (hβ.1.1 _)) hβ
  have hord : ∀ {i j : ℕ}, 1 ≤ i → i < j → j ≤ m →
      α (focalGood hn i) < α (focalGood hn j) := fitted_focal_order hm hn hq ha h
  let x := heightAt hn α
  have hx0 : x 0 = 0 := by simp [x,heightAt]
  have hx1 : x 1 = 1 := by
    simp [x,heightAt,α,(hβ.1.1 (focalGood hn 1)).ne']
  have re (i : ℕ) (hi : 1 ≤ i) : x i = α (focalGood hn i) := by simp [x,heightAt,show i ≠ 0 by omega]
  let p := m/2
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hmode : m = 2*p ∨ m = 2*p+1 := by dsimp [p]; omega
  have hpair (u : ℕ) (hu : 1 ≤ u) (hup : u ≤ p) : x (2*u-1) < x (2*u) := by
    rw [re _ (by omega),re _ (by omega)]
    exact hord (by omega) (by omega) (by rcases hmode <;> omega)
  have hnext (u : ℕ) (hu : 1 ≤ u) (hup : u < p) : 3*x (2*u) ≤ x (2*u+1) := by
    let e : Fin q := ⟨u,by unfold outsideCount at hq'; dsimp [p] at hup; omega⟩
    have hb := fitted_outside_positive_bound hm hn hq ha h e
    change outsideFloor m u*α (focalGood hn (outsidePair m u).2) ≤
      α (focalGood hn (outsidePair m u).1) at hb
    rw [outsideFloor_chain hu hup,outsidePair_chain hu hup] at hb
    simpa only [re _ (by omega : 1 ≤ 2*u),re _ (by omega : 1 ≤ 2*u+1)] using hb
  have hcap : endpointRate p*x (2*p) ≤ 1 := by
    let e : Fin q := ⟨0,by unfold outsideCount at hq'; omega⟩
    have hb := fitted_outside_positive_bound hm hn hq ha h e
    change outsideFloor m 0*α (focalGood hn (outsidePair m 0).2) ≤
      α (focalGood hn (outsidePair m 0).1) at hb
    rw [outsideFloor_head,outsidePair_head] at hb
    have hx : α (focalGood hn 1) = 1 := (re 1 (by omega)).symm.trans hx1
    rw [re _ (by omega : 1 ≤ 2*p)]
    simpa only [hx] using hb
  have hterm (hm' : m = 2*p+1) : 2*x (2*p-1) ≤ x m := by
    have ho : m%2 = 1 := by omega
    let e : Fin q := ⟨p,by unfold outsideCount at hq'; omega⟩
    have hb := fitted_outside_positive_bound hm hn hq ha h e
    change outsideFloor m (m/2)*α (focalGood hn (outsidePair m (m/2)).2) ≤
      α (focalGood hn (outsidePair m (m/2)).1) at hb
    rw [outsideFloor_terminal hm ho,outsidePair_terminal hm ho] at hb
    simpa only [re _ (by omega : 1 ≤ 2*p-1),re _ (by omega : 1 ≤ m)] using hb
  have hno := Restructured.attainment_gap_box_exclusion p hp hmode (fun i : Fin m => a (.inl i))
    (box_focal_gaps ha) x hx0 hx1 hpair hnext hcap hterm (slopeAt hn a α 1-α (focalGood hn 0))
  have H := ((support hm hn hq).fixed_grid_iff a (box_positive ha) (starSlots hm hn hq)
    (starSlots_cover hm hn hq) (starSlots_threshold_order hm hn hq ha) α .plus (m-2)).mp h
  have hs := (H.2 (focalGood hn 0)).2
  rw [focal_differences hm hn hq] at hs
  exact hno hs

theorem box_no_minus_with_return (hqr : q = outsideCount m+1) (hscale : 1 < scale) (K : ℕ) :
    ¬ ((support hm hn hq).normalize a (box_positive ha)).FixedFits .minus K := by
  rintro ⟨α,h⟩
  let e : Fin q := ⟨outsideCount m,by omega⟩
  have hret := sub_nonpos.mp (fitted_outside_sign hm hn hq ha h e)
  have hret' : a (.inr e) < outsideCeiling m scale (outsideCount m) := (ha (.inr e)).2
  by_cases hm3 : m = 3
  · have hm2 : m%2 = 1 := by omega
    let f : Fin q := ⟨m/2,by unfold outsideCount at hqr; omega⟩
    have hterminal := sub_nonpos.mp (fitted_outside_sign hm hn hq ha h f)
    change α (focalGood hn (outsidePair m (m/2)).1) ≤
      a (.inr f)*α (focalGood hn (outsidePair m (m/2)).2) at hterminal
    rw [outsidePair_terminal hm hm2,show 2*(m/2)-1 = 1 by omega] at hterminal
    change α (focalGood hn (outsidePair m (outsideCount m)).1) ≤
      a (.inr e)*α (focalGood hn (outsidePair m (outsideCount m)).2) at hret
    rw [outsidePair_return hm,if_pos hm3] at hret
    have hc : a (.inr f) < outsideCeiling m scale (m/2) := (ha (.inr f)).2
    have he' : a (.inr e) < scaledHeight scale 1/scaledHeight scale 3 := by
      simpa only [outsideCeiling,hm3,ne_self_iff_false,and_false,ite_false,if_pos rfl,
        show outsidePair 3 (outsideCount 3) = (1,3) by decide] using hret'
    have hf' : a (.inr f) < scaledHeight scale 3/scaledHeight scale 1 := by
      rw [outsideCeiling,if_neg (fun hh => hh.2 hm3),outsidePair_terminal hm hm2,
        show 2*(m/2)-1 = 1 by omega] at hc
      have hnum : scaledHeight scale m = scaledHeight scale 3 := congrArg (scaledHeight scale) hm3
      simpa only [Prod.fst,Prod.snd,hnum] using hc
    have hprod : a (.inr f)*a (.inr e) < 1 := by
      calc
        _ < (scaledHeight scale 3/scaledHeight scale 1)*a (.inr e) :=
          mul_lt_mul_of_pos_right hf' (box_positive ha _)
        _ < (scaledHeight scale 3/scaledHeight scale 1)*(scaledHeight scale 1/scaledHeight scale 3) :=
          mul_lt_mul_of_pos_left he' (div_pos (scaledHeight_pos hscale (by decide)) (scaledHeight_pos hscale (by decide)))
        _ = 1 := by
          field_simp [(scaledHeight_pos hscale (i := 1) (by decide)).ne',
            (scaledHeight_pos hscale (i := 3) (by decide)).ne']
    have hf'' : α (focalGood hn 3) ≤ a (.inr f)*α (focalGood hn 1) := by
      have hidx : focalGood hn m = focalGood hn 3 := congrArg (focalGood hn) hm3
      simpa only [Prod.fst,Prod.snd,hidx] using hterminal
    exact Restructured.reciprocal_negative_obstruction (h.1.1 _) (box_positive ha _) hprod hf'' hret
  · change α (focalGood hn (outsidePair m (outsideCount m)).1) ≤
      a (.inr e)*α (focalGood hn (outsidePair m (outsideCount m)).2) at hret
    rw [outsidePair_return hm,if_neg hm3] at hret
    rw [outsideCeiling,if_pos ⟨rfl,hm3⟩] at hret'
    have hstrict := fitted_focal_order hm hn hq ha h (i := 1) (j := 2) (by omega) (by omega) hm
    have hsmall := mul_lt_mul_of_pos_right hret' (h.1.1 (focalGood hn 1))
    rw [one_mul] at hsmall
    exact (not_lt_of_ge hret) (hsmall.trans hstrict)

end Kodd.OpenDesign
