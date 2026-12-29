import Kodd.BehaviorZero
import Kodd.Saturation

set_option autoImplicit false

namespace Kodd

variable {n : ℕ}

theorem first_threshold_le {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e}
    {st : Star n ℝ} (hs : st ∈ (singletonData E a ha).stars)
    {k : Knot n ℝ} {ks : List (Knot n ℝ)} (hk : st.knots = k::ks)
    {e : CompensationArc n} (he : e ∈ E) (ht : arcTarget e = st.target) :
    k.threshold ≤ a e := by
  obtain ⟨v,hv,p,hp,hj,hp',_⟩ := singletonData_observes E a ha e he
  have huv : v = st := List.inj_on_of_nodup_map (normalizedBundleData_unique _) hv hs (hj.trans ht)
  subst v
  rw [← hp']
  rw [hk] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact le_rfl
  · have ho := normalizedBundleData_ordered (singletonQueries E a ha) st hs
    rw [hk,List.map_cons] at ho
    exact (increasingFrom_all_lt _ _ ho.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).le

/-- An explicit ordered list of the physical arcs at one target determines
    its entire sampled grid when their thresholds are distinct. -/
theorem singleton_star_grid {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    {ha : ∀ e ∈ E, 0 < a e} (st : Star n ℝ) (hs : st ∈ (singletonData E a ha).stars)
    (es : List (CompensationArc n)) (hlist : ∀ e, e ∈ es ↔ e ∈ E ∧ arcTarget e = st.target)
    (ho : increasingFrom 0 (es.map a)) (α : Row n ℝ) :
    st.points α = es.map (fun e => (a e,α (arcSource e))) := by
  classical
  let r (x y : ℝ × ℝ) := x.1 < y.1
  letI : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  letI : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have hl : (st.points α).Pairwise r := by
    have h := ((increasingFrom_iff 0 _).mp
      (normalizedBundleData_ordered (singletonQueries E a ha) st hs)).2
    simpa only [Star.points,List.pairwise_map] using (List.pairwise_map.mp h)
  have hr : (es.map (fun e => (a e,α (arcSource e)))).Pairwise r := by
    have he := ((increasingFrom_iff 0 _).mp ho).2
    simpa only [List.pairwise_map] using (List.pairwise_map.mp he)
  have hnd : (es.map a).Nodup := (((increasingFrom_iff 0 _).mp ho).2).nodup
  apply hl.eq_of_mem_iff hr
  intro p
  constructor
  · intro hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,hj,ht,hrep⟩ := singletonData_source_of_rep E a ha st hs k hk
    exact List.mem_map.mpr ⟨e,(hlist e).mpr ⟨he,hj.symm⟩,by simp [ht,hrep,rowEval_basis]⟩
  · intro hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hE,ht⟩ := (hlist e).mp he
    obtain ⟨v,hv,k,hk,hj,hp,_⟩ := singletonData_observes E a ha e hE
    have heq : v = st := List.inj_on_of_nodup_map (normalizedBundleData_unique _) hv hs (hj.trans ht)
    subst v
    obtain ⟨q,hq,hqj,hqp,hrep⟩ := singletonData_source_of_rep E a ha st hs k hk
    have hqe : q = e := List.inj_on_of_nodup_map hnd ((hlist q).mpr ⟨hq,hqj.symm⟩) he
      (hqp.symm.trans hp)
    subst q
    exact List.mem_map.mpr ⟨k,hk,by simp [hp,hrep,rowEval_basis]⟩

theorem star_grid_base_and_curvature (st : Star n ℝ) (α : Row n ℝ) {ps : List (ℝ × ℝ)}
    (h : st.points α = ps) :
    increasingFrom 0 (gainValues st α) = increasingFrom 0 (ps.map Prod.snd) ∧
      curvature st α = differences (α st.target) (pointSlopes 0 0 ps) := by
  constructor
  · rw [← h]
    simp [Star.points,gainValues,List.map_map,Function.comp_def]
  · rw [← h]
    have hm (ks : List (Knot n ℝ)) (b v : ℝ) :
        secantsFrom α b v ks = pointSlopes b v (ks.map fun k => (k.threshold,rowEval k.rep α)) := by
      induction ks generalizing b v with
      | nil => rfl
      | cons k ks ih => simp [secantsFrom,pointSlopes,ih]
    rw [curvature,hm]
    rfl

theorem singleton_star_no_ties {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    {ha : ∀ e ∈ E, 0 < a e} (st : Star n ℝ) (hs : st ∈ (singletonData E a ha).stars)
    (hi : ∀ e ∈ E, ∀ f ∈ E, arcTarget e = arcTarget f → a e = a f → e = f)
    (α : Row n ℝ) : ties st α := by
  intro k hk c hc
  obtain ⟨e,he,hj,ht,hc'⟩ := singletonData_source_of_row E a ha st hs k hk c hc
  obtain ⟨f,hf,hj',ht',hf'⟩ := singletonData_source_of_rep E a ha st hs k hk
  have hef := hi e he f hf (hj.symm.trans hj') (ht.symm.trans ht')
  rw [hc',hf',hef]

theorem fixed_singleton_grids {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    (ha : ∀ e ∈ E, 0 < a e) (α : Row n ℝ) (hα : ∀ i, 0 < α i) (τ : Ori) (K : ℕ)
    (arcs : Fin n → List (CompensationArc n))
    (hc : ∀ j e, e ∈ arcs j ↔ e ∈ E ∧ arcTarget e = j)
    (ho : ∀ j, increasingFrom 0 ((arcs j).map a))
    (hf : ∀ j, increasingFrom 0 ((arcs j).map (fun e => α (arcSource e))) ∧
      reversalAtMost τ K (differences (α j) (pointSlopes 0 0
        ((arcs j).map (fun e => (a e,α (arcSource e))))))) :
    fixedAt (singletonData E a ha) τ K α := by
  have hi (e : CompensationArc n) (he : e ∈ E) (f : CompensationArc n) (hf : f ∈ E)
      (hj : arcTarget e = arcTarget f) (ht : a e = a f) : e = f := by
    have hnd := (((increasingFrom_iff 0 _).mp (ho (arcTarget e))).2).nodup
    exact List.inj_on_of_nodup_map hnd ((hc _ _).mpr ⟨he,rfl⟩)
      ((hc _ _).mpr ⟨hf,hj.symm⟩) ht
  have hg (st : Star n ℝ) (hs : st ∈ (singletonData E a ha).stars) :=
    star_grid_base_and_curvature st α (singleton_star_grid st hs (arcs st.target) (hc _) (ho _) α)
  refine ⟨⟨hα,?_⟩,?_⟩
  · intro st hs
    refine ⟨singleton_star_no_ties st hs hi α,?_⟩
    rw [(hg st hs).1]
    simpa only [List.map_map,Function.comp_def] using (hf st.target).1
  · intro st hs
    rw [(hg st hs).2]
    exact (hf st.target).2

theorem singleton_gain_lt {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    {ha : ∀ e ∈ E, 0 < a e} {α : Row n ℝ} (h : base (singletonData E a ha) α)
    {e f : CompensationArc n} (he : e ∈ E) (hf : f ∈ E)
    (hj : arcTarget e = arcTarget f) (hlt : a e < a f) : α (arcSource e) < α (arcSource f) := by
  let Q := singletonQueries E a ha
  obtain ⟨L,hL,hobs⟩ := shared_losses_exist _ α h (normalizedBundleData_ordered Q)
    (normalizedBundleData_unique Q)
  have hv := singleton_losses_values h L hobs
  have hh := (hL (arcTarget e)).2.1 hlt
  rw [hv e he,hj,hv f hf] at hh
  exact hh

theorem singleton_small_star_length {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    {ha : ∀ e ∈ E, 0 < a e} (hn : n ≤ 2) (st : Star n ℝ)
    (hs : st ∈ (singletonData E a ha).stars) : st.knots.length ≤ 1 := by
  cases hk : st.knots with
  | nil => simp
  | cons k ks =>
    cases ks with
    | nil => simp
    | cons p ps =>
      have hk' : k ∈ st.knots := by simp [hk]
      have hp' : p ∈ st.knots := by simp [hk]
      obtain ⟨e,_,hj,ht,_⟩ := singletonData_source_of_rep E a ha st hs k hk'
      obtain ⟨f,_,hj',ht',_⟩ := singletonData_source_of_rep E a ha st hs p hp'
      have hJ := hj.symm.trans hj'
      have hS : arcSource e = arcSource f := by
        have he : (arcSource e).val ≠ (arcTarget e).val := fun h => arc_nonself e (Fin.ext h)
        have hf : (arcSource f).val ≠ (arcTarget e).val := fun h => arc_nonself f ((Fin.ext h).trans hJ)
        have hse : (arcSource e).val < n := (arcSource e).isLt
        have hsf : (arcSource f).val < n := (arcSource f).isLt
        have hj' : (arcTarget e).val < n := (arcTarget e).isLt
        apply Fin.ext
        omega
      have hef : e = f := Subtype.ext (Prod.ext hS hJ)
      have hov := normalizedBundleData_ordered (singletonQueries E a ha) st hs
      rw [hk] at hov
      have hlt : k.threshold < p.threshold := hov.2.1
      exact (hlt.ne (ht.trans ((congrArg a hef).trans ht'.symm))).elim

theorem complete_atMostTwo (hn : n ≤ 2) (a : CompensationArc n → ℝ) (ha : ∀ e, 0 < a e)
    (τ : Ori) (K : ℕ) : completeFeasible a ha τ K ↔ completeFeasible a ha τ 0 := by
  constructor
  · rintro ⟨α,h⟩
    have hfirst := fixedAt_firstSign _ _ _ _ h
    refine ⟨α,h.1,?_⟩
    intro st hs
    have hl := singleton_small_star_length hn st hs
    have hh := hfirst st hs
    cases hk : st.knots with
    | nil => simp only [curvature,hk,secantsFrom,differences]; exact reversal_nil τ 0
    | cons p ps =>
      have hn : ps = [] := List.length_eq_zero_iff.mp (by rw [hk,List.length_cons] at hl; omega)
      subst ps
      rw [hk] at hh
      rw [curvature,hk]
      simp only [secantsFrom,differences,sub_zero]
      exact (reversal_zero_iff _ _).mpr (fun _ hx => (List.mem_singleton.mp hx).symm ▸ hh)
  · rintro ⟨α,h⟩
    refine ⟨α,h.1,fun st hs => ?_⟩
    obtain ⟨σ,hσ,h₀,hK⟩ := h.2 st hs
    exact ⟨σ,hσ,h₀,hK.trans (Nat.zero_le K)⟩

theorem complete_gain_comparison (a : CompensationArc n → ℝ) (ha : ∀ e, 0 < a e)
    {τ : Ori} {K : ℕ} {α : Row n ℝ}
    (h : fixedAt (singletonData Finset.univ a (fun e _ => ha e)) τ K α)
    (i k j : Fin n) (hij : i ≠ j) (hkj : k ≠ j) :
    (a ⟨(i,j),hij⟩ ≤ a ⟨(k,j),hkj⟩ ↔ α i ≤ α k) ∧
    (a ⟨(i,j),hij⟩ = a ⟨(k,j),hkj⟩ ↔ α i = α k) := by
  let Q := singletonQueries Finset.univ a (fun e _ => ha e)
  obtain ⟨L,hL,hobs⟩ := shared_losses_exist _ α h.1 (normalizedBundleData_ordered Q)
    (normalizedBundleData_unique Q)
  have hval := singleton_losses_values h.1 L hobs
  have h₁ : L j (a ⟨(i,j),hij⟩) = α i := hval ⟨(i,j),hij⟩ (Finset.mem_univ _)
  have h₂ : L j (a ⟨(k,j),hkj⟩) = α k := hval ⟨(k,j),hkj⟩ (Finset.mem_univ _)
  rw [← h₁,← h₂]
  exact ⟨(hL j).2.1.le_iff_le.symm,(hL j).2.1.injective.eq_iff.symm⟩

end Kodd
