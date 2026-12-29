import Kodd.BehaviorReports
import Kodd.BehaviorSubdivision

set_option autoImplicit false

namespace Kodd

variable {n : ℕ}

theorem groupStar_mem (queries : List (BundleQuery n)) (j : Fin n) :
    groupStar queries j ∈ (normalizedBundleData queries).stars :=
  List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩

theorem eq_groupStar_of_mem (queries : List (BundleQuery n)) (st : Star n ℝ)
    (hst : st ∈ (normalizedBundleData queries).stars) :
    st = groupStar queries st.target :=
  List.inj_on_of_nodup_map (normalizedBundleData_unique queries) hst (groupStar_mem _ _) rfl

private theorem pointSlopes_knots (α : Row n ℝ) (ks : List (Knot n ℝ)) (b v : ℝ) :
    pointSlopes b v (ks.map fun k => (k.threshold,rowEval k.rep α)) = secantsFrom α b v ks := by
  induction ks generalizing b v with
  | nil => rfl
  | cons k ks ih => simp [pointSlopes,secantsFrom,ih]

theorem sampleSlopes_knots (L : ℝ → ℝ) (α : Row n ℝ) (ks : List (Knot n ℝ)) (b v : ℝ)
    (hb : L b = v) (h : ∀ k ∈ ks, L k.threshold = rowEval k.rep α) :
    sampleSlopes L b (ks.map Knot.threshold) = secantsFrom α b v ks := by
  induction ks generalizing b v with
  | nil => rfl
  | cons k ks ih =>
    have he := h k List.mem_cons_self
    simp only [List.map_cons,sampleSlopes,secantsFrom,hb,he]
    exact congrArg _ (ih _ _ he (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem singleton_base_of_losses (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (α : Row n ℝ) (hα : ∀ j, 0 < α j) (L : Fin n → ℝ → ℝ)
    (hL : ∀ j, Continuous (L j) ∧ StrictMono (L j) ∧ L j 0 = 0)
    (hobs : ∀ e ∈ E, L (arcTarget e) (a e) = α (arcSource e)) :
    base (singletonData E a ha) α := by
  let u := fun j => utilityFromLoss (α j) (L j)
  have hspec (j : Fin n) := utilityFromLoss_spec _ (hα j) _ (hL j).1 (hL j).2.1 (hL j).2.2
  have hu : normalizedUtilities u α := fun j =>
    ⟨(hspec j).1,(hspec j).2.1,(hspec j).2.2.1,(hspec j).2.2.2.1⟩
  have hN := bundleNormalization_exists (singletonQueries E a ha)
  refine utilities_imply_base _ _ u hu
    ((normalized_observations_iff_raw _ _ hN _ u hu).mpr ?_) hN.ordered hN.reps
  intro q hq
  obtain ⟨e,he,rfl⟩ := (mem_singletonQueries E a ha q).mp hq
  apply exact_bundle_indifference u α hu
  change u (arcTarget e) (-a e) = -rowEval (gainBundleRow {arcSource e}) α
  unfold u
  rw [(hspec _).2.2.2.2 _ (ha e he).le,hobs e he,gainBundleRow_single,rowEval_basis]

private theorem affine_preimage_rational {b v s t w : ℝ} (hs : 0 < s)
    (hb : RationalValue b) (hv : RationalValue v) (hsq : RationalValue s)
    (hw : RationalValue w) (he : affinePiece b v s t = w) : RationalValue t := by
  have ht : (w-v)/s = t-b := by
    apply (div_eq_iff hs.ne').mpr
    unfold affinePiece at he
    nlinarith only [he]
  have hq := hb.add ((hw.sub hv).div hsq)
  rw [ht,add_sub_cancel] at hq
  exact hq

theorem monotone_interpolant_rational_preimage {b v s t w : ℝ} (ps : List (ℝ × ℝ))
    (hs : 0 < s) (hp : strictPoints b v ps)
    (hb : RationalValue b) (hv : RationalValue v) (hsq : RationalValue s) (hw : RationalValue w)
    (hps : ∀ p ∈ ps, RationalValue p.1 ∧ RationalValue p.2)
    (he : interpolate b v s ps t = w) : RationalValue t := by
  induction ps generalizing b v s with
  | nil => exact affine_preimage_rational hs hb hv hsq hw he
  | cons p ps ih =>
    have hqp := hps p List.mem_cons_self
    let d := (p.2-v)/(p.1-b)
    have hd : 0 < d := div_pos (sub_pos.mpr hp.2.1) (sub_pos.mpr hp.1)
    have hdq : RationalValue d := (hqp.2.sub hv).div (hqp.1.sub hb)
    by_cases ht : t ≤ p.1
    · exact affine_preimage_rational hd hb hv hdq hw
        (by simpa only [interpolate,spliceAt,if_pos ht] using he)
    · exact ih hd hp.2.2 hqp.1 hqp.2 hdq
        (fun p hp => hps p (List.mem_cons_of_mem _ hp))
        (by simpa only [interpolate,spliceAt,if_neg ht] using he)

/-- Every local witness extends to a complete physical questionnaire with
    the same orientation, budget, gains, and recorded thresholds. -/
theorem singleton_complete_extension_with_rational_witness (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e)
    (τ : Ori) (K : ℕ) (α : Row n ℝ) (h : fixedAt (singletonData E a ha) τ K α) :
    ∃ b : CompensationArc n → ℝ, ∃ hb : ∀ e, 0 < b e,
      (∀ e ∈ E, b e = a e) ∧
      fixedAt (singletonData Finset.univ b (fun e _ => hb e)) τ K α ∧
      ((∀ e ∈ E, RationalValue (a e)) → (∀ j, RationalValue (α j)) → ∀ e, RationalValue (b e)) := by
  classical
  let queries := singletonQueries E a ha
  let A := groupStar queries
  let L (j : Fin n) := interpolate 0 0 (α j) ((A j).points α)
  have hA (j : Fin n) : A j ∈ (singletonData E a ha).stars := groupStar_mem queries j
  have hpts (j : Fin n) : strictPoints 0 0 ((A j).points α) :=
    (strictPoints_knots_iff α 0 0 (A j).knots).mpr
      ⟨normalizedBundleData_ordered queries _ (hA j),(h.1.2 (A j) (hA j)).2⟩
  have hL (j : Fin n) : Continuous (L j) ∧ StrictMono (L j) ∧ L j 0 = 0 ∧
      ∀ p ∈ (A j).points α, L j p.1 = p.2 :=
    interpolate_spec 0 0 (α j) ((A j).points α) (h.1.1 j) (hpts j)
  have hroot (e : CompensationArc n) : ∃ t : ℝ, 0 < t ∧ L (arcTarget e) t = α (arcSource e) := by
    obtain ⟨t,ht,he⟩ := interpolate_reaches 0 0 (α (arcTarget e)) ((A (arcTarget e)).points α)
      (h.1.1 _) (hpts _) (α (arcSource e)) (h.1.1 _).le
    change L (arcTarget e) t = α (arcSource e) at he
    refine ⟨t,lt_of_le_of_ne ht ?_,he⟩
    intro ht0
    rw [← ht0,(hL (arcTarget e)).2.2.1] at he
    exact (h.1.1 _).ne' he.symm
  choose b hb using hroot
  have hagree (e : CompensationArc n) (he : e ∈ E) : b e = a e := by
    obtain ⟨st,hs,k,hk,hj,ht,hsr⟩ := singletonData_observes E a ha e he
    have hst : st = A (arcTarget e) := (eq_groupStar_of_mem queries st hs).trans (congrArg A hj)
    have hv := (h.1.2 st hs).1 k hk _ hsr
    rw [rowEval_basis] at hv
    rw [hst] at hk
    have hval := (hL (arcTarget e)).2.2.2 (k.threshold,rowEval k.rep α)
      (List.mem_map.mpr ⟨k,hk,rfl⟩)
    change L (arcTarget e) k.threshold = rowEval k.rep α at hval
    exact (hL (arcTarget e)).2.1.injective ((hb e).2.trans (ht ▸ (hval.trans hv.symm)).symm)
  let hbpos (e : CompensationArc n) := (hb e).1
  let queries' := singletonQueries Finset.univ b (fun e _ => hbpos e)
  let B := groupStar queries'
  have hB (j : Fin n) : B j ∈ (singletonData Finset.univ b (fun e _ => hbpos e)).stars :=
    groupStar_mem queries' j
  have hbrat (hrat : ∀ e ∈ E, RationalValue (a e)) (hα : ∀ j, RationalValue (α j))
      (e : CompensationArc n) : RationalValue (b e) := by
    have hzero : RationalValue 0 := ⟨0,by simp⟩
    apply monotone_interpolant_rational_preimage ((A (arcTarget e)).points α)
      (h.1.1 _) (hpts _) hzero hzero (hα _) (hα (arcSource e)) _ (hb e).2
    intro p hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨f,hf,_,ht,hr⟩ := singletonData_source_of_rep E a ha _ (hA (arcTarget e)) k hk
    change RationalValue k.threshold ∧ RationalValue (rowEval k.rep α)
    rw [ht,hr,rowEval_basis]
    exact ⟨hrat f hf,hα _⟩
  refine ⟨b,hbpos,hagree,⟨singleton_base_of_losses _ _ _ α h.1.1 L
    (fun j => ⟨(hL j).1,(hL j).2.1,(hL j).2.2.1⟩) (fun e _ => (hb e).2),?_⟩,hbrat⟩
  intro st hst
  have heq : st = B st.target := eq_groupStar_of_mem queries' st hst
  suffices ∀ j, reversalAtMost τ K (curvature (B j) α) by
    rw [heq]
    exact this _
  intro j
  have hv (k : Knot n ℝ) (hk : k ∈ (B j).knots) : L j k.threshold = rowEval k.rep α := by
    obtain ⟨e,_,hj,ht,hr⟩ := singletonData_source_of_rep _ _ _ (B j) (hB j) k hk
    change j = arcTarget e at hj
    rw [hj,ht,hr,rowEval_basis]
    exact (hb e).2
  have hmem (p : ℝ × ℝ) (hp : p ∈ (A j).points α) : p.1 ∈ (B j).knots.map Knot.threshold := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,hj,ht,_⟩ := singletonData_source_of_rep E a ha (A j) (hA j) k hk
    change j = arcTarget e at hj
    obtain ⟨st,hs,r,hr,hst,ht',_⟩ := singletonData_observes Finset.univ b
      (fun e _ => hbpos e) e (Finset.mem_univ _)
    have heq' : st = B j := (eq_groupStar_of_mem queries' st hs).trans
      (congrArg B (hst.trans hj.symm))
    rw [heq'] at hr
    exact List.mem_map.mpr ⟨r,hr,ht'.trans ((hagree e he).trans ht.symm)⟩
  have hs := interpolate_subdivision 0 0 (α j) ((A j).points α) (h.1.1 j) (hpts j)
    ((B j).knots.map Knot.threshold) (normalizedBundleData_ordered queries' _ (hB j)) hmem
  change SlopeRefines (α j) (pointSlopes 0 0 ((A j).points α))
    (sampleSlopes (L j) 0 ((B j).knots.map Knot.threshold)) at hs
  rw [sampleSlopes_knots (L j) α _ 0 0 (hL j).2.2.1 hv] at hs
  change SlopeRefines (α j)
    (pointSlopes 0 0 ((A j).knots.map fun k => (k.threshold,rowEval k.rep α))) _ at hs
  rw [pointSlopes_knots] at hs
  exact (hs.reversal_iff τ K).mpr (h.2 (A j) (hA j))

theorem singleton_complete_extension (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e)
    (τ : Ori) (K : ℕ) (α : Row n ℝ) (h : fixedAt (singletonData E a ha) τ K α) :
    ∃ b : CompensationArc n → ℝ, ∃ hb : ∀ e, 0 < b e,
      (∀ e ∈ E, b e = a e) ∧
      fixedAt (singletonData Finset.univ b (fun e _ => hb e)) τ K α := by
  obtain ⟨b,hb,he,hfixed,_⟩ := singleton_complete_extension_with_rational_witness E a ha τ K α h
  exact ⟨b,hb,he,hfixed⟩

theorem singletonFeasible_projectsComplete {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e} {τ : Ori} {K : ℕ}
    (h : singletonFeasible E a ha τ K) : projectsComplete E a τ K := by
  obtain ⟨α,hα⟩ := h
  obtain ⟨b,hb,he,h⟩ := singleton_complete_extension E a ha τ K α hα
  exact ⟨b,hb,he,α,h⟩

end Kodd
