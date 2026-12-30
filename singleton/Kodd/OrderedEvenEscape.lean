import Kodd.OrderedWitnessBridge
import Kodd.HeadLift

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


section


variable {n K : Nat} {τ : Ori} {D : Dataset n F}

structure SourceLocation (N : CriticalNormalForm D τ K) (i : Fin n) where
  star : StarSpec n F
  knot : KnotClass n F
  mem_star : star ∈ D.stars
  not_focal : star ≠ N.focal
  mem_knot : knot ∈ star.knots
  mem_source : i ∈ knot.sources

noncomputable def sourceLocation (N : CriticalNormalForm D τ K) (i : SourceNode N) :
    SourceLocation N i := Classical.choice (by
  obtain ⟨u, hu, hne, k, hk, hi⟩ := (ordered_source_used_outside_iff D N.focal N.mem_focal i.val).mp
    ((actualSourceUsedOutside_iff _ _ _ (ordered_outside_singleton_rows D N.focal)).mpr i.property)
  exact ⟨⟨u, k, hu, hne, hk, hi⟩⟩)

theorem sourceLocation_star_eq (N : CriticalNormalForm D τ K) (i : SourceNode N)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots) (hi : i.val ∈ k.sources) :
    (sourceLocation N i).star = u := by
  let L := sourceLocation N i
  exact ordered_outside_source_unique D N.focal N.mem_focal N.source_rows_nodup
    L.star u L.mem_star hu L.not_focal hne L.knot k L.mem_knot hk i.val L.mem_source hi

theorem sourceLocation_knot_eq (N : CriticalNormalForm D τ K) (i : SourceNode N)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots) (hi : i.val ∈ k.sources) :
    (sourceLocation N i).knot = k := by
  have heq := sourceLocation_star_eq N i u hu hne k hk hi
  apply source_attribute_unique_knot u
    (heq ▸ (sourceLocation N i).mem_knot) hk (sourceLocation N i).mem_source hi

noncomputable def physicalSourceValue (τ : Ori) (α : Row n F) (u : StarSpec n F)
    (k : KnotClass n F) (i : Fin n) : F := by
  classical
  let f := u.knots.headD k
  exact if k = f then f.threshold*α u.target else
    match τ with
    | .plus => α i
    | .minus => max (α i) (f.threshold*α u.target)+1

noncomputable def assignedSourceValue (N : CriticalNormalForm D τ K) (i : SourceNode N) : F :=
  physicalSourceValue τ N.initialGain (sourceLocation N i).star (sourceLocation N i).knot i

theorem assignedSourceValue_occurrence (N : CriticalNormalForm D τ K) (i : SourceNode N)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots) (hi : i.val ∈ k.sources) :
    assignedSourceValue N i = physicalSourceValue τ N.initialGain u k i := by
  unfold assignedSourceValue
  rw [sourceLocation_star_eq N i u hu hne k hk hi, sourceLocation_knot_eq N i u hu hne k hk hi]

theorem assignedSourceValue_positive (N : CriticalNormalForm D τ K) (i : SourceNode N) :
    0 < assignedSourceValue N i := by
  classical
  unfold assignedSourceValue physicalSourceValue
  dsimp only
  split_ifs
  · exact mul_pos (KnotClass.threshold_pos _) (N.initial_base.1 _)
  · cases τ with
    | plus => exact N.initial_base.1 _
    | minus =>
      let A := ((sourceLocation N i).star.knots.headD (sourceLocation N i).knot).threshold *
        N.initialGain (sourceLocation N i).star.target
      change 0 < max (N.initialGain i.val) A+1
      have hm := le_max_left (N.initialGain i.val) A
      linarith [N.initial_base.1 i.val]

theorem normal_first_query_inequality (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars)
    (f : KnotClass n F) (ks : List (KnotClass n F))
    (hk : u.knots = f::ks) (i : Fin n) (hi : i ∈ f.sources) :
    directionNonnegative τ (N.initialGain i-f.threshold*N.initialGain u.target) := by
  have hfixed := (ordered_fixedAt D τ (K+1) N.initialGain).mpr ⟨N.initial_base, N.initial_shape⟩
  have hh := reversal_headCompatible τ (K+1) _
    (hfixed.2 (StarSpec.toStar u) (List.mem_map.mpr ⟨u, hu, rfl⟩))
  have hc : compatibleEntry (N.initialGain f.rep/f.threshold-N.initialGain u.target) τ := by
    simpa only [curvature, StarSpec.toStar, hk, List.map_cons, secantsFrom, differences,
      KnotClass.toKnot, rowEval_basis, sub_zero, headCompatible] using hh
  have hgain := N.initial_base.2.1 u hu f (by simp [hk]) i hi
  rw [hgain]
  exact singleton_direction_inequality τ _ _ _ f.threshold_pos hc

theorem assignedSourceValue_movement (N : CriticalNormalForm D τ K) (i : SourceNode N) :
    directionNonnegative τ (N.initialGain i-assignedSourceValue N i) := by
  classical
  let L := sourceLocation N i
  change directionNonnegative τ (N.initialGain i-physicalSourceValue τ N.initialGain L.star L.knot i)
  unfold physicalSourceValue
  dsimp only
  split_ifs with hfirst
  · cases hk : L.star.knots with
    | nil => have hmem := L.mem_knot; simp [hk] at hmem
    | cons f ks =>
      have hLf : L.knot = f := by simpa only [hk, List.headD_cons] using hfirst
      have hi : i.val ∈ f.sources := hLf ▸ L.mem_source
      simpa only [hk, List.headD_cons] using normal_first_query_inequality N L.star L.mem_star f ks hk i hi
  · cases τ with
    | plus => simp [directionNonnegative]
    | minus =>
      change N.initialGain i-(max (N.initialGain i) _+1) ≤ 0
      linarith [le_max_left (N.initialGain i) ((L.star.knots.headD L.knot).threshold*N.initialGain L.star.target)]

theorem source_mem_of_occurrence (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots) (i : Fin n) (hi : i ∈ k.sources) :
    i ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) :=
  (actualSourceUsedOutside_iff _ _ _ (ordered_outside_singleton_rows D N.focal)).mp
    ((ordered_source_used_outside_iff D N.focal N.mem_focal i).mpr ⟨u, hu, hne, k, hk, hi⟩)

omit [IsStrictOrderedRing F] in
theorem normal_outside_queries_le_two (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal) : u.queryCount ≤ 2 := by
  by_cases hnil : u.knots = []
  · simp [StarSpec.queryCount, hnil]
  · have hm := (mem_activeOutside D N.focal u).mpr ⟨hu, hne, hnil⟩
    have hp : K % 2 = 0 ∨ K % 2 = 1 := by omega
    rcases hp with heven | hodd
    · have hQ := (N.even_case heven).2 u hm
      omega
    · rcases N.odd_case hodd with ⟨_, hall⟩ | ⟨_, v, hv, hQ, hothers⟩
      · have hQu := hall u hm
        omega
      · by_cases heq : u = v
        · simpa only [heq, hQ] using (le_refl 2)
        · have hQu := hothers u hm heq
          omega

end

section


variable {n K : Nat} {τ : Ori} {D : Dataset n F}

noncomputable def canonicalLift (N : CriticalNormalForm D τ K) (ν : SourceNode N → F) : Row n F :=
  headLift (outsideSources (Dataset.toData D) (StarSpec.toStar N.focal)) N.first.rep N.focal.target
    N.head N.first.threshold N.initialGain ν (normal_head_mem_sources N)

omit [IsStrictOrderedRing F] in
theorem canonicalLift_source (N : CriticalNormalForm D τ K) (ν : SourceNode N → F) (i : SourceNode N) :
    canonicalLift N ν i = ν i := headLift_source _ _ _ _ _ _ _ _ N.first.threshold_pos
      (normal_first_ne_target N) (normal_first_source_iff_head N) (normal_J_source_iff_head N) i

theorem canonicalLift_positive (N : CriticalNormalForm D τ K) (ν : SourceNode N → F)
    (hν : ∀ i, 0 < ν i) : ∀ i, 0 < canonicalLift N ν i :=
  headLift_positive _ _ _ _ _ _ _ _ N.first.threshold_pos N.initial_base.1 hν

theorem normal_head_proxy (N : CriticalNormalForm D τ K) :
    directionNonnegative τ (N.initialGain N.first.rep-
      headFactor N.first.threshold N.first.rep N.head*N.initialGain N.head) := by
  have hc := normal_first_query_inequality N N.focal N.mem_focal N.first (N.second::N.tail)
    N.knots_eq N.first.rep N.first.rep_mem
  rcases N.head_choice with hfirst | hJ
  · rw [hfirst]
    simp only [headFactor]
    cases τ <;> simp [directionNonnegative]
  · simpa only [headFactor, hJ, if_neg (Ne.symm (normal_first_ne_target N))] using hc

omit [IsStrictOrderedRing F] in
theorem canonicalLift_even (N : CriticalNormalForm D τ K) (ν : SourceNode N → F)
    (i : Fin n) (hi : i ∈ evenSourceSet N.second N.tail) : canonicalLift N ν i = N.initialGain i := by
  have hnfirst : i ≠ N.first.rep := by intro heq; exact normal_first_not_even N (heq ▸ hi)
  have hnJ : i ≠ N.focal.target := by
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    intro hiJ
    exact N.focal.nonself q (by rw [N.knots_eq]; simp [everyOther_mem _ _ hq])
      q.rep q.rep_mem (heq.trans hiJ)
  exact headLift_fixed _ _ _ _ _ _ _ _ i hnfirst hnJ (normal_even_not_source N i hi)

theorem canonicalLift_odd_movement (N : CriticalNormalForm D τ K) (ν : SourceNode N → F)
    (hm : ∀ i : SourceNode N, directionNonnegative τ (N.initialGain i-ν i)) :
    oddMovement τ N.initialGain (canonicalLift N ν) (StarSpec.toStar N.focal).knots := by
  classical
  have hfirstmove := headLift_first_movement (outsideSources (Dataset.toData D) (StarSpec.toStar N.focal))
    N.first.rep N.focal.target N.head N.first.threshold N.initialGain ν (normal_head_mem_sources N) τ
    N.first.threshold_pos (normal_head_proxy N) (hm ⟨N.head, normal_head_mem_sources N⟩)
  apply oddMovement_of_parts
  · intro q hq
    have hq' : q ∈ (everyOther N.focal.knots).map KnotClass.toKnot := by
      simpa only [StarSpec.toStar, ← everyOther_map] using hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq'
    simp only [N.knots_eq, everyOther] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · simpa only [KnotClass.toKnot, rowEval_basis, canonicalLift] using hfirstmove
    · have hi : k.rep ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) := by
        rw [N.sources_eq]
        exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩))
      simpa only [KnotClass.toKnot, rowEval_basis, canonicalLift_source N ν ⟨k.rep, hi⟩] using hm ⟨k.rep, hi⟩
  · intro q hq
    have hq' : q ∈ (everyOther (N.second::N.tail)).map KnotClass.toKnot := by
      have hh : q ∈ everyOther ((N.second::N.tail).map KnotClass.toKnot) := by
        simpa only [StarSpec.toStar, N.knots_eq, List.map_cons, List.tail_cons] using hq
      rw [← everyOther_map] at hh
      exact hh
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq'
    have hi : k.rep ∈ evenSourceSet N.second N.tail :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)
    simpa only [KnotClass.toKnot, rowEval_basis] using canonicalLift_even N ν k.rep hi

theorem canonicalLift_focal_zero (N : CriticalNormalForm D τ K) (ν : SourceNode N → F) :
    zeroHead (curvature (StarSpec.toStar N.focal) (canonicalLift N ν)) := by
  apply zeroHead_of_first_knot (StarSpec.toStar N.focal) _ (KnotClass.toKnot N.first)
    ((N.second::N.tail).map KnotClass.toKnot) (by simp only [StarSpec.toStar, N.knots_eq, List.map_cons])
  simpa only [KnotClass.toKnot, rowEval_basis, StarSpec.toStar, canonicalLift] using
    headLift_zero_head _ _ _ _ _ _ ν (normal_head_mem_sources N) (normal_first_ne_target N)

end

section


variable {n K : Nat} {τ : Ori} {D : Dataset n F}

omit [IsStrictOrderedRing F] in
theorem first_knot_assigned (N : CriticalNormalForm D τ K) (β : Row n F)
    (u : StarSpec n F) (f : KnotClass n F)
    (ks : List (KnotClass n F)) (hk : u.knots = f::ks)
    (hval : ∀ k ∈ u.knots, ∀ i ∈ k.sources, β i = physicalSourceValue τ N.initialGain u k i)
    (i : Fin n) (hi : i ∈ f.sources) : β i = f.threshold*N.initialGain u.target := by
  simpa [physicalSourceValue, hk] using hval f (by simp [hk]) i hi

omit [IsStrictOrderedRing F] in
theorem assigned_single_knot (N : CriticalNormalForm D τ K) (β : Row n F)
    (u : StarSpec n F) (f : KnotClass n F)
    (hk : u.knots = [f]) (hp : ∀ i, 0 < β i) (htarget : β u.target = N.initialGain u.target)
    (hval : ∀ k ∈ u.knots, ∀ i ∈ k.sources, β i = physicalSourceValue τ N.initialGain u k i) :
    ties (StarSpec.toStar u) β ∧ increasingFrom 0 (gainValues (StarSpec.toStar u) β) ∧
      zeroHead (curvature (StarSpec.toStar u) β) := by
  have hrep := first_knot_assigned N β u f [] hk hval f.rep f.rep_mem
  refine ⟨?_, ?_, ?_⟩
  · rw [exact_ties]
    intro k hk' i hi
    have hkeq : k = f := by simpa only [hk, List.mem_singleton] using hk'
    subst k
    exact (first_knot_assigned N β u f [] hk hval i hi).trans hrep.symm
  · simpa only [ordered_gains, hk, List.map_cons, List.map_nil, increasingFrom, and_true] using hp f.rep
  · apply zeroHead_of_first_knot (StarSpec.toStar u) β (KnotClass.toKnot f) []
      (by simp only [StarSpec.toStar, hk, List.map_cons, List.map_nil])
    simp only [KnotClass.toKnot, rowEval_basis, StarSpec.toStar, hrep, htarget]
    field_simp [f.threshold_pos.ne']
    ring

theorem assigned_two_strict_knots (N : CriticalNormalForm D τ K) (β : Row n F)
    (u : StarSpec n F) (hu : u ∈ D.stars)
    (f g : KnotClass n F) (hk : u.knots = [f,g])
    (hsf : f.sources = {f.rep}) (hsg : g.sources = {g.rep})
    (hp : ∀ i, 0 < β i) (htarget : β u.target = N.initialGain u.target)
    (hval : ∀ k ∈ u.knots, ∀ i ∈ k.sources, β i = physicalSourceValue τ N.initialGain u k i) :
    ties (StarSpec.toStar u) β ∧ increasingFrom 0 (gainValues (StarSpec.toStar u) β) ∧
      zeroHead (curvature (StarSpec.toStar u) β) := by
  classical
  have hf := first_knot_assigned N β u f [g] hk hval f.rep f.rep_mem
  have hg := hval g (by simp [hk]) g.rep g.rep_mem
  have hfg : f.threshold < g.threshold :=
    (List.pairwise_cons.mp (hk ▸ u.threshold_strict)).1 g (by simp)
  have hgf : g ≠ f := by intro heq; rw [heq] at hfg; exact lt_irrefl _ hfg
  have horder : β f.rep < β g.rep := by
    cases τ with
    | plus =>
      have hgval : β g.rep = N.initialGain g.rep := by
        simpa only [physicalSourceValue, hk, List.headD_cons, if_neg hgf] using hg
      have hcap := normal_first_query_inequality N u hu f [g] hk f.rep f.rep_mem
      have hc : f.threshold*N.initialGain u.target ≤ N.initialGain f.rep := by
        have hh : 0 ≤ N.initialGain f.rep-f.threshold*N.initialGain u.target := hcap
        linarith
      have hsorted := N.initial_base.2.2 u hu
      have hfgain : N.initialGain f.rep < N.initialGain g.rep := by
        simpa [StrictGainOrder, hk] using hsorted
      rw [hf, hgval]
      exact hc.trans_lt hfgain
    | minus =>
      have hgval : β g.rep = max (N.initialGain g.rep) (f.threshold*N.initialGain u.target)+1 := by
        simpa only [physicalSourceValue, hk, List.headD_cons, if_neg hgf] using hg
      rw [hf, hgval]
      linarith [le_max_right (N.initialGain g.rep) (f.threshold*N.initialGain u.target)]
  refine ⟨ordered_ties_of_singletons u β ?_, ?_, ?_⟩
  · intro k hkmem
    simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hkmem
    rcases hkmem with rfl | rfl
    · exact hsf
    · exact hsg
  · simpa only [ordered_gains, hk, List.map_cons, List.map_nil, increasingFrom, and_true] using
      And.intro (hp f.rep) horder
  · apply zeroHead_of_first_knot (StarSpec.toStar u) β (KnotClass.toKnot f) [KnotClass.toKnot g]
      (by simp only [StarSpec.toStar, hk, List.map_cons, List.map_nil])
    simp only [KnotClass.toKnot, rowEval_basis, StarSpec.toStar, hf, htarget]
    field_simp [f.threshold_pos.ne']
    ring

theorem assigned_outside_star (N : CriticalNormalForm D τ K) (β : Row n F)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (hp : ∀ i, 0 < β i) (htarget : β u.target = N.initialGain u.target)
    (hval : ∀ k ∈ u.knots, ∀ i ∈ k.sources, β i = physicalSourceValue τ N.initialGain u k i) :
    ties (StarSpec.toStar u) β ∧ increasingFrom 0 (gainValues (StarSpec.toStar u) β) ∧
      zeroHead (curvature (StarSpec.toStar u) β) := by
  by_cases hnil : u.knots = []
  · simp [ties, StarSpec.toStar, hnil, gainValues, increasingFrom, zeroHead, curvature, secantsFrom, differences]
  · have hpos := active_positive u hnil
    have hbound := normal_outside_queries_le_two N u hu hne
    have hcases : u.queryCount = 1 ∨ u.queryCount = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨f, hk, _⟩ := one_query_singleton u h1
      exact assigned_single_knot N β u f hk hp htarget hval
    · rcases two_query_shape u h2 with ⟨f,g,hk,hsf,hsg⟩ | ⟨f,hk,_⟩
      · exact assigned_two_strict_knots N β u hu f g hk hsf hsg hp htarget hval
      · exact assigned_single_knot N β u f hk hp htarget hval

end

section


/-- When outside targets are exactly the fixed even anchors, neutralizing
    first knots and preserving/raising strict second sources supplies a single
    endpoint for every singleton, strict-double and exact-tie branch. -/
theorem ordered_even_targets_escape {n K : Nat} {D : Dataset n F} {τ : Ori}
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
  obtain ⟨γ, hγ⟩ := affine_neutral_escape (Dataset.toData D) (StarSpec.toStar N.focal) N.initialGain β τ K hK
    (List.mem_map.mpr ⟨N.focal, N.mem_focal, rfl⟩) hh hn hd (ordered_threshold_order N.focal)
    hpositive htied hm hfzero hout
  exact (ordered_commonClass_iff D K).mpr ⟨γ, hγ⟩

end

end Kodd.OrderedReport
