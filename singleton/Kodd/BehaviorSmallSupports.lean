import Kodd.BehaviorZero

set_option autoImplicit false

open FinitePrecision

namespace Kodd

variable {n : ℕ}

theorem arc_ext {e f : CompensationArc n} (hs : arcSource e = arcSource f)
    (ht : arcTarget e = arcTarget f) : e = f :=
  Subtype.ext (Prod.ext hs ht)

theorem singleton_linear_zero {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    (ha : ∀ e ∈ E, 0 < a e) {τ : Ori} (α slope : Fin n → ℝ)
    (hα : ∀ j, 0 < α j) (hs : ∀ j, 0 < slope j)
    (hobs : ∀ e ∈ E, α (arcSource e) = a e*slope (arcTarget e))
    (hsgn : ∀ j, compatibleEntry (slope j-α j) τ) :
    fixedAt (singletonData E a ha) τ 0 α := by
  let L (j : Fin n) (t : ℝ) := t*slope j
  refine ⟨singleton_base_of_losses E a ha α hα L (fun j => ⟨by dsimp [L]; fun_prop,
    fun _ _ h => mul_lt_mul_of_pos_right h (hs j),zero_mul _⟩) (fun e he => (hobs e he).symm),?_⟩
  intro st hst
  have ho := normalizedBundleData_ordered (singletonQueries E a ha) st hst
  apply (zeroStar_iff_orientedRows τ α st ho).mpr
  let w := orientationWeight τ
  let F := affineLoss (w*slope st.target)
  have hlow : w*α st.target ≤ w*slope st.target := by
    have h := (orientationWeight_entry τ _).mp (hsgn st.target)
    change 0 ≤ w*(slope st.target-α st.target) at h
    rw [mul_sub,sub_nonneg] at h
    exact h
  have hrows := convex_sample_rows F.convex (s := w*α st.target)
    (orderedFrom_of_increasingFrom ho) (fun t ht =>
      (mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr (increasingFrom_all_lt 0 _ ho t ht).le)).trans
        (F.lower 0 t (increasingFrom_all_lt 0 _ ho t ht).le))
  rw [lossCurve_zero,List.map_map] at hrows
  convert hrows using 1
  apply List.map_congr_left
  intro k hk
  obtain ⟨e,he,hj,ht,hr⟩ := singletonData_source_of_rep E a ha st hst k hk
  change (k.threshold,w*rowEval k.rep α) = (k.threshold,(w*slope st.target)*k.threshold)
  rw [hr,rowEval_basis,ht,hj,hobs e he]
  congr 1
  ring

private theorem oriented_edge_to_slope (τ : Ori) {x a l : ℝ} (ha : 0 < a) :
    compatibleEntry (x-a*l) τ → compatibleEntry (x/a-l) τ := by
  cases τ
  · intro h
    exact sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by linarith only [show 0 ≤ x-a*l from h]))
  · intro h
    exact sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith only [show x-a*l ≤ 0 from h]))

private theorem unique_targets_linear_zero {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} (ha : ∀ e ∈ E, 0 < a e)
    (ht : Set.InjOn arcTarget (E : Set (CompensationArc n))) {τ : Ori}
    {α : Fin n → ℝ} (hα : ∀ j, 0 < α j)
    (H : ∀ e ∈ E, compatibleEntry (α (arcSource e)-a e*α (arcTarget e)) τ) :
    singletonFeasible E a ha τ 0 := by
  classical
  let choice (j : Fin n) := ∃ e ∈ E, arcTarget e = j
  let l (j : Fin n) := if h : choice j then α (arcSource (Classical.choose h))/a (Classical.choose h) else α j
  have hsel (j : Fin n) (h : choice j) := Classical.choose_spec h
  have hp (j : Fin n) : 0 < l j := by
    by_cases hj : choice j
    · simp only [l,dif_pos hj]
      exact div_pos (hα _) (ha _ (hsel j hj).1)
    · simpa [l,hj] using hα j
  refine ⟨α,singleton_linear_zero ha α l hα hp ?_ ?_⟩
  · intro e he
    have h : choice (arcTarget e) := ⟨e,he,rfl⟩
    have H' : Classical.choose h = e := ht (hsel _ h).1 he (hsel _ h).2
    simp only [l,dif_pos h,H',mul_div_cancel₀ _ (ha e he).ne']
  · intro j
    by_cases hj : choice j
    · simp only [l,dif_pos hj]
      have hs := oriented_edge_to_slope τ (ha _ (hsel j hj).1) (H _ (hsel j hj).1)
      rwa [(hsel j hj).2] at hs
    · cases τ <;> simp [l,hj,compatibleEntry]

private theorem support_eq_triple {E : Finset (CompensationArc n)} {e f g : CompensationArc n}
    (hE : E.card ≤ 3) (he : e ∈ E) (hf : f ∈ E) (hg : g ∈ E)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) : E = {e,f,g} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · simpa [Finset.card_insert_of_notMem,hef,heg,hfg] using hE

private theorem single_edge_sign (x : ℝ) : ∃ τ : Ori, compatibleEntry x τ := by
  rcases le_total 0 x with h | h
  · exact ⟨.plus,h⟩
  · exact ⟨.minus,h⟩

private theorem zero_sign (τ : Ori) : compatibleEntry (0 : ℝ) τ := by
  cases τ <;> exact le_rfl

private theorem unique_targets_three_signs (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (hE : E.card ≤ 3) (ha : ∀ e ∈ E, 0 < a e)
    (ht : Set.InjOn arcTarget (E : Set (CompensationArc n))) :
    ∃ τ : Ori, ∃ x : Fin n → ℝ, (∀ j, 0 < x j) ∧
      ∀ e ∈ E, compatibleEntry (x (arcSource e)-a e*x (arcTarget e)) τ := by
  classical
  induction E using Finset.strongInductionOn
  · rename_i E ih
    by_cases hs : ∃ e ∈ E, ∀ f ∈ E, arcSource f ≠ arcTarget e
    · obtain ⟨e,he,hs⟩ := hs
      let D := E.erase e
      have hd : D ⊂ E := Finset.erase_ssubset he
      obtain ⟨τ,x,hx,hineq⟩ := ih D hd ((Finset.card_le_card hd.le).trans hE)
        (fun f hf => ha f (hd.le hf)) (ht.mono hd.le)
      let y := Function.update x (arcTarget e) (x (arcSource e)/a e)
      refine ⟨τ,y,?_,?_⟩
      · intro j
        by_cases hj : j = arcTarget e
        · simp only [y,hj,Function.update_self]
          exact div_pos (hx _) (ha e he)
        · simpa [y,Function.update_of_ne hj] using hx j
      · intro f hf
        have hsrc := hs f hf
        rcases eq_or_ne f e with rfl | hfe
        · simp only [y,Function.update_self,Function.update_of_ne hsrc,mul_div_cancel₀ _ (ha f hf).ne',sub_self]
          exact zero_sign τ
        · have hj : arcTarget f ≠ arcTarget e := fun h => hfe (ht hf he h)
          simpa only [y,Function.update_of_ne hsrc,Function.update_of_ne hj] using
            hineq f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
    · have hout (e : CompensationArc n) (he : e ∈ E) : ∃ f ∈ E, arcSource f = arcTarget e := by
        by_contra hn
        exact hs ⟨e,he,fun f hf h => hn ⟨f,hf,h⟩⟩
      by_cases hne : E.Nonempty
      · obtain ⟨e,he⟩ := hne
        obtain ⟨f,hf,hfS⟩ := hout e he
        have hef : e ≠ f := fun h => arc_nonself e (h ▸ hfS)
        by_cases hret : arcTarget f = arcSource e
        · have hmem (g : CompensationArc n) (hg : g ∈ E) : g = e ∨ g = f := by
            by_contra hn
            push Not at hn
            obtain ⟨p,hp,hpS⟩ := hout g hg
            have hne₁ : p ≠ e := by
              intro h
              have hh : arcTarget g = arcTarget f := (hret.trans (h ▸ hpS)).symm
              exact hn.2 (ht hg hf hh)
            have hne₂ : p ≠ f := by
              intro h
              have hh : arcTarget g = arcTarget e := (h ▸ hpS).symm.trans hfS
              exact hn.1 (ht hg he hh)
            have hne₃ : p ≠ g := fun h => arc_nonself g (h ▸ hpS)
            have hd := support_eq_triple hE he hf hg hef hn.1.symm hn.2.symm
            rw [hd] at hp
            simp [hne₁,hne₂,hne₃] at hp
          let x (j : Fin n) := if j = arcSource e then a e else 1
          have hxj : x (arcTarget e) = 1 := if_neg (arc_nonself e).symm
          have hrow : x (arcSource e)-a e*x (arcTarget e) = 0 := by
            rw [hxj]
            simp [x]
          obtain ⟨τ,hτ⟩ := single_edge_sign (x (arcSource f)-a f*x (arcTarget f))
          refine ⟨τ,x,fun j => by dsimp [x]; split_ifs <;> first | exact ha e he | exact zero_lt_one,?_⟩
          intro g hg
          rcases hmem g hg with rfl | rfl
          · rw [hrow]
            exact zero_sign τ
          · exact hτ
        · obtain ⟨g,hg,hgS⟩ := hout f hf
          have heg : e ≠ g := fun h => hret ((h ▸ hgS).symm)
          have hfg : f ≠ g := fun h => arc_nonself f (h ▸ hgS)
          have hd := support_eq_triple hE he hf hg hef heg hfg
          let x (j : Fin n) := if j = arcSource e then a e else if j = arcTarget f then (a f)⁻¹ else 1
          have hxe : x (arcSource e) = a e := if_pos rfl
          have hxf : x (arcTarget f) = (a f)⁻¹ := by simp [x,hret]
          have hxj : x (arcTarget e) = 1 := by
            have hn : arcTarget e ≠ arcTarget f := fun h => hef (ht he hf h)
            simp [x,(arc_nonself e).symm,hn]
          have hrow₁ : x (arcSource e)-a e*x (arcTarget e) = 0 := by rw [hxe,hxj,mul_one,sub_self]
          have hrow₂ : x (arcSource f)-a f*x (arcTarget f) = 0 := by
            rw [hfS,hxj,hxf,mul_inv_cancel₀ (ha f hf).ne',sub_self]
          obtain ⟨τ,hτ⟩ := single_edge_sign (x (arcSource g)-a g*x (arcTarget g))
          refine ⟨τ,x,fun j => by
            dsimp [x]
            split_ifs
            · exact ha e he
            · exact inv_pos.mpr (ha f hf)
            · exact zero_lt_one,?_⟩
          intro p hp
          rw [hd] at hp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · rw [hrow₁]; exact zero_sign τ
          · rw [hrow₂]; exact zero_sign τ
          · exact hτ
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact ⟨.plus,fun _ => 1,fun _ => zero_lt_one,by simp⟩

/-- Any three positive physical singleton reports have a common direction
    and a zero-switch rationalization. The data may be arbitrary reals. -/
theorem three_singleton_reports_zero (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (hE : E.card ≤ 3) : ∃ τ, singletonFeasible E a ha τ 0 := by
  classical
  by_cases ht : Set.InjOn arcTarget (E : Set (CompensationArc n))
  · obtain ⟨τ,x,hx,hrow⟩ := unique_targets_three_signs E a hE ha ht
    exact ⟨τ,unique_targets_linear_zero ha ht hx hrow⟩
  · have hpair : ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ arcTarget e = arcTarget f := by
      by_contra hn
      apply ht
      intro e he f hf h
      by_contra hne
      exact hn ⟨e,he,f,hf,hne,h⟩
    obtain ⟨e,he,f,hf,hef,hj⟩ := hpair
    let j := arcTarget e
    let uses (i : Fin n) := ∃ q ∈ E, arcTarget q = j ∧ arcSource q = i
    let x (i : Fin n) := if h : uses i then a (Classical.choose h) else 1
    have hx (i : Fin n) : 0 < x i := by
      by_cases h : uses i
      · simp only [x,dif_pos h]
        exact ha _ (Classical.choose_spec h).1
      · simp [x,h]
    have hxj : x j = 1 := by
      have hn : ¬uses j := by
        rintro ⟨q,_,hq,hs⟩
        exact arc_nonself q (hs.trans hq.symm)
      simp [x,hn]
    have hex (q : CompensationArc n) (hq : q ∈ E) (hqj : arcTarget q = j) : x (arcSource q) = a q := by
      have h : uses (arcSource q) := ⟨q,hq,hqj,rfl⟩
      simp only [x,dif_pos h]
      exact congrArg a (arc_ext (Classical.choose_spec h).2.2 ((Classical.choose_spec h).2.1.trans hqj.symm))
    by_cases H : ∃ g ∈ E, arcTarget g ≠ j
    · obtain ⟨g,hg,hgj⟩ := H
      have heg : e ≠ g := fun h => hgj (h ▸ (rfl : arcTarget e = j))
      have hfg : f ≠ g := fun h => hgj (h ▸ hj.symm)
      have hd := support_eq_triple hE he hf hg hef heg hfg
      let l := Function.update x (arcTarget g) (x (arcSource g)/a g)
      obtain ⟨τ,hτ⟩ := single_edge_sign (x (arcSource g)/a g-x (arcTarget g))
      refine ⟨τ,x,singleton_linear_zero ha x l hx ?_ ?_ ?_⟩
      · intro i
        by_cases h : i = arcTarget g
        · simp only [h,l,Function.update_self]
          exact div_pos (hx _) (ha g hg)
        · simpa [l,Function.update_of_ne h] using hx i
      · intro q hq
        rw [hd] at hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        have hlj : l j = 1 := by simpa only [l,Function.update_of_ne hgj.symm] using hxj
        rcases hq with hq | hq | hq <;> subst q
        · rw [hex e he rfl,show arcTarget e = j from rfl,hlj,mul_one]
        · rw [hex f hf hj.symm,hj.symm,hlj,mul_one]
        · simp only [l,Function.update_self,mul_div_cancel₀ _ (ha g hg).ne']
      · intro i
        by_cases h : i = arcTarget g
        · simpa [h,l] using hτ
        · simpa [l,Function.update_of_ne h] using zero_sign τ
    · have hJ (q : CompensationArc n) (hq : q ∈ E) : arcTarget q = j :=
        not_ne_iff.mp (fun h => H ⟨q,hq,h⟩)
      refine ⟨.plus,x,singleton_linear_zero ha x x hx hx ?_ (fun _ => by simp [compatibleEntry])⟩
      intro q hq
      rw [hex q hq (hJ q hq),hJ q hq,hxj,mul_one]

end Kodd
