import MSSStopped
import MSSUnconditional

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


section


variable {n K : Nat} {τ : Ori} {D : Dataset n F}

/-- A positive neutral endpoint on every physical singleton query, excluding
    only the separately treated J->first head feedback. -/
theorem path_ordered_neutral_endpoint (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1)
    (hnoJfirst : ∀ u : ActiveQuery D N.focal,
      u.source = N.focal.target → u.val.target ≠ N.first.rep) :
    ∃ β : Row n F, (∀ i, 0 < β i) ∧
      (∀ u ∈ (Dataset.toData D).stars, ties u β) ∧
      oddMovement τ N.initialGain β (StarSpec.toStar N.focal).knots ∧
      zeroHead (curvature (StarSpec.toStar N.focal) β) ∧
      (∀ u ∈ (Dataset.toData D).stars, u ≠ StarSpec.toStar N.focal →
        u.knots.length ≤ 2 ∧ increasingFrom 0 (gainValues u β) ∧ zeroHead (curvature u β)) := by
  classical
  let S := outsideSources (Dataset.toData D) (StarSpec.toStar N.focal)
  let E := evenSourceSet N.second N.tail
  let α := N.initialGain
  let target := fun i : SourceNode N => (sourceOwner N hall i).val.target
  let c := fun i : SourceNode N => (sourceOwner N hall i).knot.threshold
  have hh : N.head ∈ S := normal_head_mem_sources N
  have hb : 0 < N.first.threshold := N.first.threshold_pos
  have hfixed : fixedAt (Dataset.toData D) τ (K+1) α :=
    (ordered_fixedAt D τ (K+1) α).mpr ⟨N.initial_base, N.initial_shape⟩
  have hmem : StarSpec.toStar N.focal ∈ (Dataset.toData D).stars :=
    List.mem_map.mpr ⟨N.focal, N.mem_focal, rfl⟩
  have hfcomp : compatibleEntry (α N.first.rep/N.first.threshold-α N.focal.target) τ := by
    have hs := reversal_headCompatible τ (K+1) _ (hfixed.2 (StarSpec.toStar N.focal) hmem)
    simpa only [curvature, StarSpec.toStar, N.knots_eq, List.map_cons, secantsFrom, differences,
      KnotClass.toKnot, rowEval_basis, sub_zero, headCompatible] using hs
  have hproxy : directionNonnegative τ
      (α N.first.rep-headFactor N.first.threshold N.first.rep N.head*α N.head) := by
    rcases N.head_choice with hfirst | hJ
    · rw [hfirst]
      simp only [headFactor]
      cases τ <;> simp [directionNonnegative]
    · have hne : N.head ≠ N.first.rep := by rw [hJ]; exact Ne.symm (normal_first_ne_target N)
      simpa only [headFactor, hJ, if_neg (Ne.symm (normal_first_ne_target N))] using
        singleton_direction_inequality τ (α N.first.rep) (α N.focal.target) N.first.threshold hb hfcomp
  have hinitial : ∀ i : SourceNode N, directionNonnegative τ (α i-c i*α (target i)) := by
    intro i
    let u := sourceOwner N hall i
    obtain ⟨hu, _, _⟩ := (mem_activeOutside D N.focal u.val).mp u.property
    have hs := reversal_headCompatible τ (K+1) _
      (hfixed.2 (StarSpec.toStar u.val) (List.mem_map.mpr ⟨u.val, hu, rfl⟩))
    have hcomp : compatibleEntry (α u.source/u.knot.threshold-α u.val.target) τ := by
      simpa only [curvature, StarSpec.toStar, u.knots_eq (hall u.val u.property), List.map_cons,
        List.map_nil, secantsFrom, differences, KnotClass.toKnot, rowEval_basis, sub_zero, headCompatible,
        ActiveQuery.source]
        using hs
    have hd := singleton_direction_inequality τ _ _ _ u.knot.threshold_pos hcomp
    simpa only [u, sourceOwner_source, c, target] using hd
  obtain ⟨ν, hνpos, hquery, hmove, hfirstmove⟩ := rankedHead S E N.first.rep N.focal.target
    N.head N.first.threshold α τ hh target c hb N.initial_base.1
    (fun i => (sourceOwner N hall i).knot.threshold_pos) (normal_first_ne_target N) N.head_choice
    (normal_first_source_iff_head N) (normal_J_source_iff_head N) (normal_first_not_even N)
    (normal_even_not_source N) (sourceOwner_at_most_one_extra N hall)
    (sourceOwner_nonself N hall) (sourceOwner_target_not_J N hall)
    (fun i hi => hnoJfirst (sourceOwner N hall i) ((sourceOwner_source N hall i).trans hi)) hproxy hinitial
  let β := headLift S N.first.rep N.focal.target N.head N.first.threshold α ν hh
  have hpositive : ∀ i, 0 < β i := headLift_positive S N.first.rep N.focal.target N.head
    N.first.threshold α ν hh hb N.initial_base.1 hνpos
  have hsource (i : SourceNode N) : β i = ν i := headLift_source S N.first.rep N.focal.target N.head
    N.first.threshold α ν hh hb (normal_first_ne_target N)
    (normal_first_source_iff_head N) (normal_J_source_iff_head N) i
  have heven : ∀ i ∈ E, β i = α i := by
    intro i hi
    have hnfirst : i ≠ N.first.rep := by intro heq; exact normal_first_not_even N (heq ▸ hi)
    have hnJ : i ≠ N.focal.target := by
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      intro hiJ
      exact N.focal.nonself q (by rw [N.knots_eq]; simp [everyOther_mem _ _ hq])
        q.rep q.rep_mem (heq.trans hiJ)
    exact headLift_fixed S N.first.rep N.focal.target N.head N.first.threshold α ν hh i
      hnfirst hnJ (normal_even_not_source N i hi)
  have hmoves : oddMovement τ α β (StarSpec.toStar N.focal).knots := by
    apply oddMovement_of_parts
    · intro q hq
      have hq' : q ∈ (everyOther N.focal.knots).map KnotClass.toKnot := by
        simpa only [StarSpec.toStar, ← everyOther_map] using hq
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq'
      simp only [N.knots_eq, everyOther] at hk
      rcases List.mem_cons.mp hk with rfl | hk
      · simpa only [KnotClass.toKnot, rowEval_basis] using hfirstmove
      · have hi : k.rep ∈ S := by
          dsimp only [S]
          rw [N.sources_eq]
          exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩))
        simpa only [KnotClass.toKnot, rowEval_basis, hsource ⟨k.rep, hi⟩] using hmove ⟨k.rep, hi⟩
    · intro q hq
      have hq' : q ∈ (everyOther (N.second::N.tail)).map KnotClass.toKnot := by
        have hm : q ∈ everyOther ((N.second::N.tail).map KnotClass.toKnot) := by
          simpa only [StarSpec.toStar, N.knots_eq, List.map_cons, List.tail_cons] using hq
        rw [← everyOther_map] at hm
        exact hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq'
      have hi : k.rep ∈ E := List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)
      simpa only [KnotClass.toKnot, rowEval_basis] using heven k.rep hi
  have htied : ∀ u ∈ (Dataset.toData D).stars, ties u β := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    apply ordered_ties_of_singletons
    by_cases hvf : v = N.focal
    · subst v; exact focal_singletons N.focal N.queries_eq
    · by_cases hnil : v.knots = []
      · simp [hnil]
      · have hQ := hall v ((mem_activeOutside D N.focal v).mpr ⟨hv, hvf, hnil⟩)
        obtain ⟨k, hk, hs⟩ := one_query_singleton v hQ
        intro q hq
        have hqk : q = k := by simpa only [hk, List.mem_singleton] using hq
        simpa only [hqk] using hs
  have hfzero : zeroHead (curvature (StarSpec.toStar N.focal) β) := by
    apply zeroHead_of_first_knot (StarSpec.toStar N.focal) β (KnotClass.toKnot N.first)
      ((N.second::N.tail).map KnotClass.toKnot) (by simp only [StarSpec.toStar, N.knots_eq, List.map_cons])
    simpa only [KnotClass.toKnot, rowEval_basis, StarSpec.toStar, β] using headLift_zero_head S N.first.rep N.focal.target
      N.head N.first.threshold α ν hh (normal_first_ne_target N)
  refine ⟨β, hpositive, htied, hmoves, hfzero, ?_⟩
  intro u hu hne
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  have hvf : v ≠ N.focal := fun h => hne (congrArg StarSpec.toStar h)
  by_cases hnil : v.knots = []
  · simp only [StarSpec.toStar, hnil, List.map_nil, List.length_nil, Nat.zero_le, gainValues,
      increasingFrom, curvature, secantsFrom, differences]
    exact ⟨trivial, trivial, Or.inl rfl⟩
  · let q : ActiveQuery D N.focal := ⟨v, (mem_activeOutside D N.focal v).mpr ⟨hv, hvf, hnil⟩⟩
    have hQ := hall v q.property
    have hq : v.knots = [q.knot] := q.knots_eq hQ
    have hz : β q.source = q.knot.threshold*β v.target := by
      have he := hquery ⟨q.source, active_source_mem N q⟩
      simpa only [target, c, sourceOwner_of_query] using he
    refine ⟨by simp only [StarSpec.toStar, hq, List.map_cons, List.map_nil, List.length_cons, List.length_nil]; omega,
      ordered_singleton_gain_order v β hQ hpositive, ?_⟩
    apply zeroHead_of_first_knot (StarSpec.toStar v) β (KnotClass.toKnot q.knot) []
      (by simp only [StarSpec.toStar, hq, List.map_cons, List.map_nil])
    simp only [KnotClass.toKnot, rowEval_basis, StarSpec.toStar]
    change β q.source/q.knot.threshold-β v.target = 0
    exact sub_eq_zero.mpr ((div_eq_iff q.knot.threshold_pos.ne').mpr (by simpa only [mul_comm] using hz))

end

section


theorem path_ordered_singleton_escape_no_feedback {n K : Nat} {D : Dataset n F}
    {τ : Ori} (N : CriticalNormalForm D τ K) (hK : 1 ≤ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1)
    (hnoJfirst : ∀ u : ActiveQuery D N.focal,
      u.source = N.focal.target → u.val.target ≠ N.first.rep) :
    D.CommonFits K := by
  obtain ⟨β, hp, ht, hm, hf, ho⟩ := path_ordered_neutral_endpoint N hall hnoJfirst
  have hh : fixedAt (Dataset.toData D) τ (K+1) N.initialGain :=
    (ordered_fixedAt D τ (K+1) N.initialGain).mpr ⟨N.initial_base, N.initial_shape⟩
  have hn : ¬reversalAtMost τ K (curvature (StarSpec.toStar N.focal) N.initialGain) := by
    intro h
    apply N.focal_bad
    exact (curvature_eq N.focal N.initialGain ▸ h)
  have hd : (StarSpec.toStar N.focal).knots.length = K+2 := by
    simpa only [StarSpec.toStar, List.length_map] using N.depth_eq
  obtain ⟨s, _, _, _, _, _, hγ⟩ := stoppedFit (Dataset.toData D) (StarSpec.toStar N.focal) N.initialGain β τ K hK
    (List.mem_map.mpr ⟨N.focal, N.mem_focal, rfl⟩) hh hn hd (ordered_threshold_order N.focal) hp ht hm hf ho
  exact (ordered_commonClass_iff D K).mpr ⟨affineGains s N.initialGain β, hγ⟩

end

section


theorem path_ordered_feedback_escape {n K : Nat} {D : Dataset n F} {τ : Ori}
    (N : CriticalNormalForm D τ K) (hK : 1 ≤ K)
    (hall : ∀ v ∈ activeOutside D N.focal, v.queryCount = 1)
    (u : ActiveQuery D N.focal) (hsource : u.source = N.focal.target)
    (htarget : u.val.target = N.first.rep) : D.CommonFits K := by
  classical
  let α := N.initialGain
  obtain ⟨hu, hune, _⟩ := (mem_activeOutside D N.focal u.val).mp u.property
  have hQ := hall u.val u.property
  have huk : u.val.knots = [u.knot] := u.knots_eq hQ
  have hrep : u.knot.rep = N.focal.target := hsource
  have hhi : N.head = N.focal.target := (normal_J_source_iff_head N).mp (hsource ▸ active_source_mem N u)
  have hfirstnot : N.first.rep ∉ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) := by
    intro hi
    exact normal_first_ne_target N (((normal_first_source_iff_head N).mp hi).symm.trans hhi)
  have hUneF := ordered_star_ne_of_mem_ne D N.focal u.val N.mem_focal hu hune
  let C : Data n F := ⟨(Dataset.toData D).stars.filter (fun v => decide (v ≠ StarSpec.toStar u.val))⟩
  have hsubset : ∀ v ∈ C.stars, v ∈ (Dataset.toData D).stars := fun _ hv => (List.mem_filter.mp hv).1
  have hnotU : ∀ v ∈ C.stars, v ≠ StarSpec.toStar u.val := by
    intro v hv
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp hv).2
  have hfmem : StarSpec.toStar N.focal ∈ C.stars := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨N.focal, N.mem_focal, rfl⟩, by simpa using Ne.symm hUneF⟩
  have hfull : fixedAt (Dataset.toData D) τ (K+1) α :=
    (ordered_fixedAt D τ (K+1) α).mpr ⟨N.initial_base, N.initial_shape⟩
  have hsmall : fixedAt C τ (K+1) α :=
    ⟨⟨hfull.1.1, fun v hv => hfull.1.2 v (hsubset v hv)⟩, fun v hv => hfull.2 v (hsubset v hv)⟩
  have hunused : ∀ i : Fin n, (i = N.first.rep ∨ i = N.focal.target) →
      unusedSourceOutside C (StarSpec.toStar N.focal) i := by
    intro i hi v hv hne q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hsubset v hv)
    have hwne : w ≠ N.focal := fun h => hne (congrArg StarSpec.toStar h)
    have hno : ∀ k ∈ w.knots, i ∉ k.sources := by
      intro k hk his
      rcases hi with rfl | rfl
      · apply hfirstnot
        exact (actualSourceUsedOutside_iff _ _ _ (ordered_outside_singleton_rows D N.focal)).mp
          ((ordered_source_used_outside_iff D N.focal N.mem_focal _).mpr ⟨w, hw, hwne, k, hk, his⟩)
      · have hJu : N.focal.target ∈ u.knot.sources := hsource ▸ u.knot.rep_mem
        have hwu := ordered_outside_source_unique D N.focal N.mem_focal N.source_rows_nodup
          w u.val hw hu hwne hune k u.knot hk (List.head_mem _) _ his hJu
        exact hnotU _ hv (congrArg StarSpec.toStar hwu)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hrep : i ≠ k.rep := by intro heq; exact hno k hk (heq ▸ k.rep_mem)
    constructor
    · simp [KnotClass.toKnot, basisRow, hrep]
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      have hneq : i ≠ j := by intro heq; exact hno k hk (heq ▸ Finset.mem_toList.mp hj)
      simp [basisRow, hneq]
  have hcan : (StarSpec.toStar N.focal).knots = KnotClass.toKnot N.first::KnotClass.toKnot N.second::N.tail.map KnotClass.toKnot := by
    simp only [StarSpec.toStar, N.knots_eq, List.map_cons]
  have hdepth : (StarSpec.toStar N.focal).knots.length = K+2 := by
    simpa only [StarSpec.toStar, List.length_map] using N.depth_eq
  have hnf : ¬reversalAtMost τ K (curvature (StarSpec.toStar N.focal) α) := by
    intro h
    exact N.focal_bad (curvature_eq N.focal α ▸ h)
  have hsign := sharp_second_sign (StarSpec.toStar N.focal) α τ K (KnotClass.toKnot N.first)
    (KnotClass.toKnot N.second) (N.tail.map KnotClass.toKnot) hcan hdepth
    (hfull.2 _ (List.mem_map.mpr ⟨N.focal, N.mem_focal, rfl⟩)) hnf
  have hbs : N.first.threshold < N.second.threshold :=
    (List.pairwise_cons.mp (N.knots_eq ▸ N.focal.threshold_strict)).1 N.second (by simp)
  have hmove := sharp_chord_direction τ 0 (α N.first.rep) (α N.second.rep) N.first.threshold
    (N.second.threshold-N.first.threshold) N.first.threshold_pos (sub_pos.mpr hbs)
    (by simpa only [KnotClass.toKnot, rowEval_basis, sub_zero] using hsign)
  rw [chordMean_head] at hmove
  let T := α N.second.rep/N.second.threshold
  let U := N.first.threshold*T
  let H := T
  let γ := Function.update (Function.update α N.first.rep U) N.focal.target H
  have hkeep := ordered_keep_selected N.focal [] (N.second::N.tail) N.first N.knots_eq
  have hres := directHead C (StarSpec.toStar N.focal) α τ K N.first.rep
    (KnotClass.toKnot N.first) (KnotClass.toKnot N.second) (N.tail.map KnotClass.toKnot) hfmem hsmall hcan rfl
    (by simpa only [List.nil_append, List.map_cons] using hkeep) (Ne.symm (normal_first_ne_target N))
    (ordered_focal_target_column N.focal) (ordered_focal_tie_columns N.focal N.queries_eq N.first.rep)
    (ordered_focal_tie_columns N.focal N.queries_eq N.focal.target) N.first.threshold_pos hbs hdepth.le
    (fun v hv hne => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hsubset v hv)
      have hwl := N.outside_depth_two w hw (fun h => hne (congrArg StarSpec.toStar h))
      have hlen : (StarSpec.toStar w).knots.length = w.knots.length := by
        simp only [StarSpec.toStar, List.length_map]
      omega)
    (hunused _ (Or.inl rfl)) (hunused _ (Or.inr rfl))
    (by
      intro v hv hn heq
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (hsubset v hv)
      have ew : w = N.focal := List.inj_on_of_nodup_map D.targets_nodup hw N.mem_focal heq
      exact hn (congrArg StarSpec.toStar ew))
    (by simpa only [KnotClass.toKnot, rowEval_basis] using hmove)
  simp only [KnotClass.toKnot, rowEval_basis, StarSpec.toStar] at hres
  change fixedAt C τ K γ at hres
  have hγfirst : γ N.first.rep = U := by simp [γ, normal_first_ne_target N]
  have hγJ : γ N.focal.target = H := by simp [γ]
  have hhead : compatibleEntry (α N.first.rep/N.first.threshold-α N.focal.target) τ := by
    have hh := reversal_headCompatible τ (K+1) _
      (hfull.2 _ (List.mem_map.mpr ⟨N.focal, N.mem_focal, rfl⟩))
    simpa only [curvature, StarSpec.toStar, N.knots_eq, List.map_cons, secantsFrom, differences,
      KnotClass.toKnot, rowEval_basis, sub_zero, headCompatible] using hh
  have hown : compatibleEntry (α N.focal.target/u.knot.threshold-α N.first.rep) τ := by
    have hh := reversal_headCompatible τ (K+1) _ (hfull.2 _ (List.mem_map.mpr ⟨u.val, hu, rfl⟩))
    simpa only [curvature, StarSpec.toStar, huk, List.map_cons, List.map_nil, secantsFrom, differences,
      KnotClass.toKnot, rowEval_basis, sub_zero, headCompatible, hrep, htarget] using hh
  have hTpos : 0 < T := div_pos (N.initial_base.1 N.second.rep) N.second.threshold_pos
  have hcapacity : compatibleEntry (T/u.knot.threshold-N.first.threshold*T) τ := by
    have a := singleton_direction_inequality τ _ _ _ N.first.threshold_pos hhead
    have b := singleton_direction_inequality τ _ _ _ u.knot.threshold_pos hown
    have e := (MSS.Critical.feedback τ N.first.threshold_pos u.knot.threshold_pos
      (N.initial_base.1 N.first.rep) hTpos (H := α N.focal.target)
      (by cases τ <;> exact a) (by cases τ <;> exact b)).1
    cases τ with
    | plus =>
      change 0 ≤ T-u.knot.threshold*(N.first.threshold*T) at e
      exact sub_nonneg.mpr ((le_div_iff₀ u.knot.threshold_pos).mpr (by linarith))
    | minus =>
      change T-u.knot.threshold*(N.first.threshold*T) ≤ 0 at e
      exact sub_nonpos.mpr ((div_le_iff₀ u.knot.threshold_pos).mpr (by linarith))
  have hownhead : headCompatible τ (curvature (StarSpec.toStar u.val) γ) := by
    simpa only [curvature, StarSpec.toStar, huk, List.map_cons, List.map_nil, secantsFrom, differences,
      KnotClass.toKnot, rowEval_basis, sub_zero, headCompatible, hrep, htarget,
      hγJ, hγfirst, H, U] using hcapacity
  have hbase : base (Dataset.toData D) γ := by
    refine ⟨hres.1.1, ?_⟩
    intro v hv
    by_cases heq : v = StarSpec.toStar u.val
    · subst v
      refine ⟨ordered_ties_of_singletons u.val γ ?_, ordered_singleton_gain_order u.val γ hQ hres.1.1⟩
      intro k hk
      have heqk : k = u.knot := by simpa only [huk, List.mem_singleton] using hk
      simpa only [heqk, ActiveQuery.source] using u.sources_eq hQ
    · exact hres.1.2 v (List.mem_filter.mpr ⟨hv, by simpa using heq⟩)
  have hfixed : fixedAt (Dataset.toData D) τ K γ := by
    refine ⟨hbase, ?_⟩
    intro v hv
    by_cases heq : v = StarSpec.toStar u.val
    · subst v
      have hlen : (curvature (StarSpec.toStar u.val) γ).length ≤ K+1 := by
        rw [curvature_length]
        simp only [StarSpec.toStar, huk, List.length_map, List.length_singleton]
        omega
      exact (saturated_reversal τ K _ hlen).mpr hownhead
    · exact hres.2 v (List.mem_filter.mpr ⟨hv, by simpa using heq⟩)
  apply (ordered_commonClass_iff D K).mpr
  refine ⟨γ, ?_⟩
  cases τ with
  | plus => exact Or.inl hfixed
  | minus => exact Or.inr hfixed

end

section


/-- All legal singleton critical graphs, including U/F/Hard and the direct
    J->first feedback, escape to the original common-direction K class. -/
theorem path_ordered_singleton_escape {n K : Nat} {D : Dataset n F} {τ : Ori}
    (N : CriticalNormalForm D τ K) (hK : 1 ≤ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) :
    D.CommonFits K := by
  classical
  by_cases hfeedback : ∃ u : ActiveQuery D N.focal,
      u.source = N.focal.target ∧ u.val.target = N.first.rep
  · obtain ⟨u, hs, ht⟩ := hfeedback
    exact path_ordered_feedback_escape N hK hall u hs ht
  · apply path_ordered_singleton_escape_no_feedback N hK hall
    intro u hs ht
    exact hfeedback ⟨u, hs, ht⟩

end

section
theorem path_ordered_even_targets_escape {n K : Nat} {D : Dataset n F} {τ : Ori}
    (N : CriticalNormalForm D τ K) (hK : 1 ≤ K)
    (htargets : activeTargetSet D N.focal = evenSourceSet N.second N.tail) :
    D.CommonFits K := by
  classical
  let ν := assignedSourceValue N
  let β := canonicalLift N ν
  have hpositive : ∀ i, 0 < β i := canonicalLift_positive N ν (assignedSourceValue_positive N)
  have hm := canonicalLift_odd_movement N ν (assignedSourceValue_movement N)
  have hfzero := canonicalLift_focal_zero N ν
  have hvalues (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal) :
      ∀ k ∈ u.knots, ∀ i ∈ k.sources, β i = physicalSourceValue τ N.initialGain u k i := by
    intro k hk i hi
    let node : SourceNode N := ⟨i, source_mem_of_occurrence N u hu hne k hk i hi⟩
    exact (canonicalLift_source N ν node).trans (assignedSourceValue_occurrence N node u hu hne k hk hi)
  have hstar (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal) :
      ties (StarSpec.toStar u) β ∧ increasingFrom 0 (gainValues (StarSpec.toStar u) β) ∧
        zeroHead (curvature (StarSpec.toStar u) β) := by
    by_cases hnil : u.knots = []
    · simp [ties, StarSpec.toStar, hnil, gainValues, increasingFrom, zeroHead, curvature, secantsFrom, differences]
    · have hmem : u.target ∈ activeTargetSet D N.focal := List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨u, (mem_activeOutside D N.focal u).mpr ⟨hu, hne, hnil⟩, rfl⟩)
      have hE : u.target ∈ evenSourceSet N.second N.tail := htargets ▸ hmem
      exact assigned_outside_star N β u hu hne hpositive (canonicalLift_even N ν u.target hE)
        (hvalues u hu hne)
  have htied : ∀ u ∈ (Dataset.toData D).stars, ties u β := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    by_cases heq : v = N.focal
    · subst v
      exact ordered_ties_of_singletons N.focal β (focal_singletons N.focal N.queries_eq)
    · exact (hstar v hv heq).1
  have hout : ∀ u ∈ (Dataset.toData D).stars, u ≠ StarSpec.toStar N.focal → u.knots.length ≤ 2 ∧
      increasingFrom 0 (gainValues u β) ∧ zeroHead (curvature u β) := by
    intro u hu hne
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hvf : v ≠ N.focal := fun h => hne (congrArg StarSpec.toStar h)
    have hd := N.outside_depth_two v hv hvf
    exact ⟨by simpa only [StarSpec.toStar, List.length_map] using hd,
      (hstar v hv hvf).2⟩
  have hh : fixedAt (Dataset.toData D) τ (K+1) N.initialGain :=
    (ordered_fixedAt D τ (K+1) N.initialGain).mpr ⟨N.initial_base, N.initial_shape⟩
  have hn : ¬reversalAtMost τ K (curvature (StarSpec.toStar N.focal) N.initialGain) := by
    intro h
    exact N.focal_bad (curvature_eq N.focal N.initialGain ▸ h)
  have hd : (StarSpec.toStar N.focal).knots.length = K+2 := by
    simpa only [StarSpec.toStar, List.length_map] using N.depth_eq
  obtain ⟨s, _, _, _, _, _, hγ⟩ := stoppedFit (Dataset.toData D) (StarSpec.toStar N.focal) N.initialGain β τ K hK
    (List.mem_map.mpr ⟨N.focal, N.mem_focal, rfl⟩) hh hn hd (ordered_threshold_order N.focal)
    hpositive htied hm hfzero hout
  exact (ordered_commonClass_iff D K).mpr ⟨affineGains s N.initialGain β, hγ⟩

end

variable {n : ℕ}

theorem path_critical_common_escape (D : Dataset n F) (τ : Ori) (K : ℕ)
    (hK : 1 ≤ K) (hQ : D.queryCount ≤ fixedBudget K) (hh : D.FixedFits τ (K+1)) :
    D.CommonFits K := by
  classical
  by_cases hl : D.FixedFits τ K
  · apply (commonFits_iff D K).mpr
    cases τ
    · exact Or.inl hl
    · exact Or.inr hl
  have he := le_antisymm hQ (fixed_lower D τ K hh hl)
  obtain ⟨N⟩ := ordered_normal_form_exists D τ hK hh hl he
  rcases (show K%2 = 0 ∨ K%2 = 1 by omega) with hp | hp
  · exact path_ordered_even_targets_escape N hK (N.even_case hp).1
  · rcases N.odd_case hp with ⟨_,hall⟩ | ⟨htargets,_⟩
    · exact path_ordered_singleton_escape N hK hall
    · exact path_ordered_even_targets_escape N hK htargets

/-- Theorem 3.1, unknown common initial direction. The new direction is
    existentially chosen once, with one gain vector for all the stars. -/
theorem path_common_lower (D : Dataset n F) (K : ℕ)
    (hQ : D.queryCount ≤ fixedBudget K) (hh : D.CommonFits (K+1)) :
    D.CommonFits K := by
  by_cases hK : K = 0
  · subst K
    exact MSS.ThreeEdges.unconditional D hQ
  rcases (commonFits_iff D (K+1)).mp hh with hp | hm
  · exact path_critical_common_escape D .plus K (by omega) hQ hp
  · exact path_critical_common_escape D .minus K (by omega) hQ hm

theorem path_common_budget_lower (D : Dataset n F) (K : ℕ)
    (hh : D.CommonFits (K+1)) (hl : ¬D.CommonFits K) :
    fixedBudget K+1 ≤ D.queryCount := by
  by_contra hQ
  exact hl (path_common_lower D K (by omega) hh)

end Kodd.OrderedReport

#check Kodd.rankedNetwork
#print axioms Kodd.rankedNetwork
#check Kodd.rankedHead
#print axioms Kodd.rankedHead
#check Kodd.directHead
#print axioms Kodd.directHead
#check Kodd.stoppedFit
#print axioms Kodd.stoppedFit
#check Kodd.OrderedReport.path_ordered_neutral_endpoint
#print axioms Kodd.OrderedReport.path_ordered_neutral_endpoint
#check Kodd.OrderedReport.path_ordered_feedback_escape
#print axioms Kodd.OrderedReport.path_ordered_feedback_escape
#check Kodd.OrderedReport.path_ordered_even_targets_escape
#print axioms Kodd.OrderedReport.path_ordered_even_targets_escape
#check Kodd.OrderedReport.path_ordered_singleton_escape
#print axioms Kodd.OrderedReport.path_ordered_singleton_escape
#check Kodd.OrderedReport.path_critical_common_escape
#print axioms Kodd.OrderedReport.path_critical_common_escape
#check Kodd.OrderedReport.path_common_lower
#print axioms Kodd.OrderedReport.path_common_lower
#check Kodd.OrderedReport.path_common_budget_lower
#print axioms Kodd.OrderedReport.path_common_budget_lower
