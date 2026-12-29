import Kodd.BehaviorBudgetWitnesses

set_option autoImplicit false

open FinitePrecision

namespace Kodd.Restructured

noncomputable def samCenter (i : Fin 4) : ℝ := if i = 1 then 2 else if i = 2 then 3/4 else 1

def samThresholdBox : Set (Fin 4 → ℝ) :=
  {t | ∀ i, samCenter i-1/20 < t i ∧ t i < samCenter i+1/20}

theorem samThresholdBox_open : IsOpen samThresholdBox := by
  have he : samThresholdBox = ⋂ i : Fin 4, (fun t : Fin 4 → ℝ => t i) ⁻¹'
      Set.Ioo (samCenter i-1/20) (samCenter i+1/20) := by
    ext t
    simp [samThresholdBox]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))

theorem samThresholdBox_nonempty : samThresholdBox.Nonempty :=
  ⟨samCenter,fun i => ⟨by linarith,by linarith⟩⟩

theorem real_common_zero_lower {n : ℕ} (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (hn : ∀ τ : Ori, ¬∃ α, fixedAt (singletonData E a ha) τ 0 α) :
    4 ≤ E.card := by
  by_contra h
  have he : E.card ≤ 3 := by omega
  obtain ⟨τ,hfit⟩ := three_singleton_reports_zero E a ha he
  exact hn τ hfit

/-- All four thresholds vary independently on the same physical support.
    The one-switch gains are the paper's (1,6,7) throughout the box. -/
theorem sam_box_separates {n : ℕ} (hn : 3 ≤ n) :
    ∃ (p q r w : CompensationArc n),
      ({p,q,r,w} : Finset (CompensationArc n)).card = 4 ∧
      ∀ t ∈ samThresholdBox, ∃ a : CompensationArc n → ℝ,
        a p = t 0 ∧ a q = t 1 ∧ a r = t 2 ∧ a w = t 3 ∧
        ∃ ha : ∀ e ∈ ({p,q,r,w} : Finset (CompensationArc n)), 0 < a e,
          (∃ α, fixedAt (singletonData {p,q,r,w} a ha) .plus 1 α) ∧
          (∀ τ : Ori, ¬∃ α, fixedAt (singletonData {p,q,r,w} a ha) τ 0 α) := by
  classical
  let o : Fin n := ⟨0,by omega⟩
  let g : Fin n := ⟨1,by omega⟩
  let s : Fin n := ⟨2,by omega⟩
  have hgo : g ≠ o := by intro h; have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  have hso : s ≠ o := by intro h; have hv : (2 : ℕ) = 0 := congrArg Fin.val h; omega
  have hgs : g ≠ s := by intro h; have hv : (1 : ℕ) = 2 := congrArg Fin.val h; omega
  let p : CompensationArc n := ⟨(g,o),hgo⟩
  let q : CompensationArc n := ⟨(s,o),hso⟩
  let r : CompensationArc n := ⟨(g,s),hgs⟩
  let w : CompensationArc n := ⟨(s,g),hgs.symm⟩
  have pq : p ≠ q := fun he => hgs (congrArg arcSource he)
  have pr : p ≠ r := fun he => hso (congrArg arcTarget he).symm
  have pw : p ≠ w := fun he => hgs (congrArg arcSource he)
  have qr : q ≠ r := fun he => hgs (congrArg arcSource he).symm
  have qw : q ≠ w := fun he => hgo (congrArg arcTarget he).symm
  have rw' : r ≠ w := fun he => hgs (congrArg arcSource he)
  refine ⟨p,q,r,w,by simp [pq,pr,pw,qr,qw,rw'],?_⟩
  intro t ht
  have h₀ : 19/20 < t 0 ∧ t 0 < 21/20 := by
    have h := ht 0
    norm_num [samCenter,show (0 : Fin 4) ≠ 2 by decide] at h ⊢
    exact h
  have h₁ : 39/20 < t 1 ∧ t 1 < 41/20 := by
    have h := ht 1
    norm_num [samCenter] at h ⊢
    exact h
  have h₂ : 7/10 < t 2 ∧ t 2 < 4/5 := by
    have h := ht 2
    norm_num [samCenter,show (2 : Fin 4) ≠ 1 by decide] at h ⊢
    exact h
  have h₃ : 19/20 < t 3 ∧ t 3 < 21/20 := by
    have h := ht 3
    norm_num [samCenter,show (3 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 2 by decide] at h ⊢
    exact h
  have hp0 : 0 < t 0 := by linarith only [h₀.1]
  have hq0 : t 0 < t 1 := by linarith only [h₀.2,h₁.1]
  have hr0 : 0 < t 2 := by linarith only [h₂.1]
  have hw0 : 0 < t 3 := by linarith only [h₃.1]
  let E : Finset (CompensationArc n) := {p,q,r,w}
  let a (e : CompensationArc n) : ℝ := if e = p then t 0 else if e = q then t 1
    else if e = r then t 2 else t 3
  have ap : a p = t 0 := by simp [a]
  have aq : a q = t 1 := by simp [a,pq.symm]
  have ar : a r = t 2 := by simp [a,pr.symm,qr.symm]
  have aw : a w = t 3 := by simp [a,pw.symm,qw.symm,rw'.symm]
  have ha (e : CompensationArc n) (_ : e ∈ E) : 0 < a e := by
    dsimp [a]
    split_ifs <;> first | exact hp0 | exact hp0.trans hq0 | exact hr0 | exact hw0
  refine ⟨a,ap,aq,ar,aw,ha,?_⟩
  have hp : p ∈ E := by simp [E]
  have hq : q ∈ E := by simp [E]
  have hr : r ∈ E := by simp [E]
  have hw : w ∈ E := by simp [E]
  let es (j : Fin n) := if j = o then [p,q] else if j = s then [r] else if j = g then [w] else []
  have hcov (j : Fin n) (e : CompensationArc n) :
      e ∈ es j ↔ e ∈ E ∧ arcTarget e = j := by
    constructor
    · intro h
      unfold es at h
      split_ifs at h with ho hs hg
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl | rfl
        · exact ⟨hp,ho.symm⟩
        · exact ⟨hq,ho.symm⟩
      · rw [List.mem_singleton] at h
        subst e
        exact ⟨hr,hs.symm⟩
      · rw [List.mem_singleton] at h
        subst e
        exact ⟨hw,hg.symm⟩
      · simp at h
    · rintro ⟨hE,hj⟩
      simp only [E,Finset.mem_insert,Finset.mem_singleton] at hE
      subst j
      rcases hE with rfl | rfl | rfl | rfl
      · change p ∈ es o
        simp [es]
      · change q ∈ es o
        simp [es]
      · change r ∈ es s
        simp [es,hso]
      · change w ∈ es g
        simp [es,hgs,hgo]
  let α (j : Fin n) : ℝ := if j = g then 6 else if j = s then 7 else 1
  have xg : α g = 6 := by simp [α]
  have xs : α s = 7 := by simp [α,hgs.symm]
  have xo : α o = 1 := by simp [α,hgo.symm,hso.symm]
  have hp₁ : α (arcSource p) = 6 := xg
  have hq₁ : α (arcSource q) = 7 := xs
  have hr₁ : α (arcSource r) = 6 := xg
  have hw₁ : α (arcSource w) = 7 := xs
  refine ⟨⟨α,?_⟩,?_⟩
  · apply fixed_singleton_grids ha α (fun j => by dsimp [α]; split_ifs <;> norm_num)
      .plus 1 es hcov
    · intro j
      by_cases ho : j = o
      · simpa [es,ho,ap,aq,increasingFrom] using And.intro hp0 hq0
      · by_cases hs : j = s
        · simpa [es,hs,hso,ar,increasingFrom] using hr0
        · by_cases hg : j = g
          · simpa [es,hg,hgo,hgs,aw,increasingFrom] using hw0
          · simp [es,ho,hs,hg,increasingFrom]
    · intro j
      by_cases ho : j = o
      · subst j
        refine ⟨by norm_num [es,hp₁,hq₁,increasingFrom],?_⟩
        simp only [es,if_pos rfl,ap,aq,hp₁,hq₁,xo,List.map_cons,List.map_nil,pointSlopes,differences,sub_zero]
        apply (saturated_cons .plus 1 _ _ (by simp)).mpr
        apply sub_nonneg.mpr
        apply (le_div_iff₀ hp0).mpr
        linarith only [h₀.2]
      · by_cases hs : j = s
        · subst j
          refine ⟨by norm_num [es,hso,hr₁,increasingFrom],?_⟩
          rw [show es s = [r] by simp [es,hso]]
          change reversalAtMost .plus 1 [((α (arcSource r)-0)/(a r-0))-α s]
          simp only [ar,hr₁,xs,sub_zero]
          apply (saturated_cons .plus 1 _ [] (by simp)).mpr
          apply sub_nonneg.mpr
          apply (le_div_iff₀ hr0).mpr
          linarith only [h₂.2]
        · by_cases hg : j = g
          · subst j
            refine ⟨by norm_num [es,hgo,hgs,hw₁,increasingFrom],?_⟩
            rw [show es g = [w] by simp [es,hgo,hgs]]
            change reversalAtMost .plus 1 [((α (arcSource w)-0)/(a w-0))-α g]
            simp only [aw,hw₁,xg,sub_zero]
            apply (saturated_cons .plus 1 _ [] (by simp)).mpr
            apply sub_nonneg.mpr
            apply (le_div_iff₀ hw0).mpr
            linarith only [h₃.2]
          · simpa [es,ho,hs,hg,pointSlopes,differences,increasingFrom] using (reversal_nil (F := ℝ) .plus 1)
  · intro τ
    rintro ⟨x,hx⟩
    cases τ
    · obtain ⟨L,hL⟩ := singleton_zero_signed_curves hx
      have hP := hL p hp
      have hQ := hL q hq
      rw [ap] at hP
      rw [aq] at hQ
      change (L o).val (t 0) = 1*x g at hP
      change (L o).val (t 1) = 1*x s at hQ
      simp only [one_mul] at hP hQ
      have hcross := convex_secant_cross (L o).convex hp0 hq0
      rw [hP,hQ,lossCurve_zero] at hcross
      have hc := singleton_plus_zero_arc hx hr
      rw [ar] at hc
      change x s*t 2 ≤ x g at hc
      have hbct : t 0 < t 1*t 2 := by
        have h := mul_lt_mul_of_pos_right h₁.1 hr0
        linarith only [h,h₀.2,h₂.1]
      have he := mul_le_mul_of_nonneg_right hcross hr0.le
      have ha0 := mul_le_mul_of_nonneg_left hc hp0.le
      have hh := mul_lt_mul_of_pos_right hbct (hx.1.1 g)
      nlinarith only [he,ha0,hh]
    · have hR := singleton_minus_zero_arc hx hr
      have hW := singleton_minus_zero_arc hx hw
      rw [ar] at hR
      rw [aw] at hW
      change x g ≤ x s*t 2 at hR
      change x s ≤ x g*t 3 at hW
      have hcd : t 2*t 3 < 1 := by
        have he := mul_lt_mul_of_pos_right h₂.2 hw0
        linarith only [he,h₃.2]
      have h := hR.trans (mul_le_mul_of_nonneg_right hW hr0.le)
      have he := mul_lt_mul_of_pos_right hcd (hx.1.1 g)
      nlinarith only [h,he]

end Kodd.Restructured
