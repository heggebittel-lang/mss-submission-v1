import Kodd.BehaviorStarGrids
import Kodd.BehaviorSmallSupports

set_option autoImplicit false

open FinitePrecision

namespace Kodd

variable {n : ℕ}

theorem sam_projected_four (hn : 3 ≤ n) :
    ∃ E : Finset (CompensationArc n), ∃ a : CompensationArc n → ℝ,
      E.card = 4 ∧ projectsComplete E a .plus 1 ∧ ¬∃ τ, projectsComplete E a τ 0 := by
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
  let E : Finset (CompensationArc n) := {p,q,r,w}
  let a (e : CompensationArc n) : ℝ := if e = q then 2 else if e = r then 3/4 else 1
  have ha (e : CompensationArc n) (_ : e ∈ E) : 0 < a e := by
    dsimp [a]
    split_ifs <;> norm_num
  have ap : a p = 1 := by simp [a,pq,pr]
  have aq : a q = 2 := by simp [a]
  have ar : a r = 3/4 := by simp [a,qr.symm]
  have aw : a w = 1 := by simp [a,qw.symm,rw'.symm]
  have hp : p ∈ E := by simp [E]
  have hq : q ∈ E := by simp [E]
  have hr : r ∈ E := by simp [E]
  have hw : w ∈ E := by simp [E]
  let es (j : Fin n) := if j = o then [p,q] else if j = s then [r] else if j = g then [w] else []
  let α (j : Fin n) : ℝ := if j = g then 6 else if j = s then 7 else 1
  have xg : α g = 6 := by simp [α]
  have xs : α s = 7 := by simp [α,hgs.symm]
  have xo : α o = 1 := by simp [α,hgo.symm,hso.symm]
  have hp₁ : α (arcSource p) = 6 := xg
  have hq₁ : α (arcSource q) = 7 := xs
  have hr₁ : α (arcSource r) = 6 := xg
  have hw₁ : α (arcSource w) = 7 := xs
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
  have hshape : fixedAt (singletonData E a ha) .plus 1 α := by
    apply fixed_singleton_grids ha α (fun j => by dsimp [α]; split_ifs <;> norm_num)
      .plus 1 es hcov
    · intro j
      by_cases ho : j = o
      · simp [es,ho,ap,aq,increasingFrom]
      · by_cases hs : j = s
        · norm_num [es,hs,hso,ar,increasingFrom]
        · by_cases hg : j = g
          · simp [es,hg,hgo,hgs,aw,increasingFrom]
          · simp [es,ho,hs,hg,increasingFrom]
    · intro j
      by_cases ho : j = o
      · subst j
        norm_num [es,ap,aq,hp₁,hq₁,xo,increasingFrom,pointSlopes,differences]
        exact (saturated_cons .plus 1 (5 : ℝ) [-5] (by decide)).mpr (by norm_num [compatibleEntry])
      · by_cases hs : j = s
        · subst j
          norm_num [es,ho,ar,hr₁,xs,increasingFrom,pointSlopes,differences]
          exact (saturated_cons .plus 1 (1 : ℝ) [] (by decide)).mpr (by norm_num [compatibleEntry])
        · by_cases hg : j = g
          · subst j
            norm_num [es,ho,hs,aw,hw₁,xg,increasingFrom,pointSlopes,differences]
            exact (saturated_cons .plus 1 (1 : ℝ) [] (by decide)).mpr (by norm_num [compatibleEntry])
          · simpa [es,ho,hs,hg,increasingFrom,pointSlopes,differences] using (reversal_nil (F := ℝ) .plus 1)
  refine ⟨E,a,by simp [E,pq,pr,pw,qr,qw,rw'],singletonFeasible_projectsComplete ⟨α,hshape⟩,?_⟩
  rintro ⟨τ,ht⟩
  obtain ⟨x,hx⟩ := (projected_zero_iff_local (ha := ha)).mp ht
  cases τ
  · obtain ⟨F,hF⟩ := singleton_zero_signed_curves hx
    have h₁ := hF p hp
    have h₂ := hF q hq
    rw [ap] at h₁
    rw [aq] at h₂
    change (F o).val 1 = 1*x g at h₁
    change (F o).val 2 = 1*x s at h₂
    have hc := convex_secant_cross (F o).convex (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 2 by norm_num)
    rw [h₁,h₂,lossCurve_zero] at hc
    have h₃ := singleton_plus_zero_arc hx hr
    rw [ar] at h₃
    change x s*(3/4) ≤ x g at h₃
    linarith only [hc,h₃,hx.1.1 g]
  · have h₁ := singleton_minus_zero_arc hx hw
    rw [aw,mul_one] at h₁
    have h₂ := singleton_gain_lt hx.1 hp hq (rfl : arcTarget p = arcTarget q) (by rw [ap,aq]; norm_num)
    exact (not_lt_of_ge h₁) h₂

theorem singleton_atMost_one_plus_zero (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (hE : E.card ≤ 1) : projectsComplete E a .plus 0 := by
  classical
  apply singletonFeasible_projectsComplete (ha := ha)
  by_cases hn : E.Nonempty
  · have hcard : E.card = 1 := by have := Finset.card_pos.mpr hn; omega
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp hcard
    let x (i : Fin n) := if i = arcSource e then a e else 1
    have hmem : e ∈ E := by rw [he]; simp
    have hx (j : Fin n) : 0 < x j := by
      dsimp [x]
      split_ifs
      · exact ha e hmem
      · exact zero_lt_one
    refine ⟨x,singleton_linear_zero ha x x hx hx ?_ (fun _ => by simp [compatibleEntry])⟩
    intro f hf
    have hf' : f = e := Finset.mem_singleton.mp (he ▸ hf)
    subst f
    simp [x,(arc_nonself e).symm]
  · exact ⟨fun _ => 1,singleton_linear_zero ha _ _ (fun _ => zero_lt_one) (fun _ => zero_lt_one)
      (fun e he => (hn ⟨e,he⟩).elim) (fun _ => by norm_num [compatibleEntry])⟩

theorem reciprocal_projected_plus_two (hn : 3 ≤ n) :
    ∃ E : Finset (CompensationArc n), ∃ a : CompensationArc n → ℝ,
      E.card = 2 ∧ projectsComplete E a .plus 1 ∧ ¬projectsComplete E a .plus 0 := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hij : i ≠ j := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hki : k ≠ i := by intro h; have hv : (2 : ℕ) = 0 := congrArg Fin.val h; omega
  have hkj : k ≠ j := by intro h; have hv : (2 : ℕ) = 1 := congrArg Fin.val h; omega
  let p : CompensationArc n := ⟨(i,j),hij⟩
  let q : CompensationArc n := ⟨(j,i),hij.symm⟩
  have hpq : p ≠ q := fun h => hij (congrArg arcSource h)
  let E : Finset (CompensationArc n) := {p,q}
  let a (_ : CompensationArc n) : ℝ := 2
  let special (r : Fin n) := r = i ∨ r = j
  let x (r : Fin n) : ℝ := if special r then 1 else 1/4
  let b (e : CompensationArc n) : ℝ := if special (arcTarget e) then
    if special (arcSource e) then 2 else 1/8 else 4*x (arcSource e)
  have hx (r : Fin n) : 0 < x r := by dsimp [x]; split_ifs <;> norm_num
  have hxlow (r : Fin n) : (1 : ℝ)/4 ≤ x r := by dsimp [x]; split_ifs <;> norm_num
  have hb (e : CompensationArc n) : 0 < b e := by
    dsimp [b]
    split_ifs <;> first | exact mul_pos (by norm_num) (hx _) | norm_num
  have hp : p ∈ E := by simp [E]
  have hq : q ∈ E := by simp [E]
  have hbP : b p = 2 := by
    change (if special j then if special i then 2 else 1/8 else _) = 2
    simp [special]
  have hbQ : b q = 2 := by
    change (if special i then if special j then 2 else 1/8 else _) = 2
    simp [special]
  let H := spliceAt (1/8) (fun t => 2*t) (fun t => 1/4+(2/5)*(t-1/8))
  have HH : Continuous H ∧ StrictMono H := by
    have hmatch : (2 : ℝ)*(1/8) = 1/4+(2/5)*((1/8)-(1/8)) := by norm_num
    exact ⟨spliceAt_continuous _ _ _ (by fun_prop) (by fun_prop) hmatch,
      spliceAt_strictMono _ _ _ (fun _ _ h => mul_lt_mul_of_pos_left h (by norm_num))
        (fun _ _ h => by linarith) hmatch⟩
  have H₀ : H 0 = 0 := by norm_num [H,spliceAt]
  have H₁ : H (1/8) = 1/4 := by norm_num [H,spliceAt]
  have H₂ : H 2 = 1 := by norm_num [H,spliceAt]
  let L (r : Fin n) := if special r then H else fun t => t/4
  have hL (r : Fin n) : Continuous (L r) ∧ StrictMono (L r) ∧ L r 0 = 0 := by
    by_cases hr : special r
    · simpa [L,hr] using (⟨HH.1,HH.2,H₀⟩ : Continuous H ∧ StrictMono H ∧ H 0 = 0)
    · simp only [L,if_neg hr]
      exact ⟨by fun_prop,fun _ _ h => by linarith,by simp⟩
  have hobs (e : CompensationArc n) (_ : e ∈ (Finset.univ : Finset (CompensationArc n))) :
      L (arcTarget e) (b e) = x (arcSource e) := by
    by_cases ht : special (arcTarget e)
    · by_cases hs : special (arcSource e)
      · simpa [L,b,x,hs,ht] using H₂
      · simpa [L,b,x,hs,ht] using H₁
    · simp [L,b,ht]
  have hbase := singleton_base_of_losses Finset.univ b (fun e _ => hb e) x hx L hL hobs
  have hfirst : FirstSignAt (singletonData Finset.univ b (fun e _ => hb e)) .plus x := by
    intro st hs
    cases hk : st.knots with
    | nil => trivial
    | cons u us =>
      have hu : u ∈ st.knots := by simp [hk]
      obtain ⟨e,_,hj,ht,hrep⟩ := singletonData_source_of_rep _ _ _ st hs u hu
      change 0 ≤ rowEval u.rep x/u.threshold-x st.target
      rw [hrep,rowEval_basis,ht,hj]
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (hb e)).mpr
      by_cases he : special (arcTarget e)
      · have hkt : k ≠ st.target := by
          intro he'
          have hks : special k := he' ▸ (hj.symm ▸ he)
          exact hks.elim hki hkj
        let f : CompensationArc n := ⟨(k,st.target),hkt⟩
        have hbf : b f = 1/8 := by
          change (if special st.target then if special k then 2 else 1/8 else _) = _
          simp [special,show special st.target from hj.symm ▸ he,hki,hkj]
        have hsmall := first_threshold_le hs hk (e := f) (Finset.mem_univ _) rfl
        rw [ht,hbf] at hsmall
        rw [show x (arcTarget e) = 1 by simp [x,he],one_mul]
        exact hsmall.trans ((by norm_num : (1 : ℝ)/8 ≤ 1/4).trans (hxlow _))
      · simp [b,x,he]
  have hfull := (complete_one_iff_first b hb .plus).mpr ⟨x,hbase,hfirst⟩
  refine ⟨E,a,by simp [E,hpq],⟨b,hb,?_,hfull⟩,?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hbP
    · rw [Finset.mem_singleton] at he
      subst e
      exact hbQ
  · intro h
    have ha (e : CompensationArc n) (_ : e ∈ E) : 0 < a e := by norm_num [a]
    obtain ⟨α,hα⟩ := (projected_zero_iff_local (ha := ha)).mp h
    have hp' := singleton_plus_zero_arc hα hp
    have hq' := singleton_plus_zero_arc hα hq
    change α j*2 ≤ α i at hp'
    change α i*2 ≤ α j at hq'
    linarith only [hp',hq',hα.1.1 i]

end Kodd
