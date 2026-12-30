import Kodd.OrderedNormalForm

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


section


variable {n K : Nat} {τ : Ori} {D : Dataset n F}

theorem externallyUsed_iff_target_or_source (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars) (i : Fin n) :
    ExternallyUsed D st i ↔
      i ∈ activeTargetSet D st ∨ i ∈ outsideSources (Dataset.toData D) (StarSpec.toStar st) := by
  classical
  constructor
  · rintro ⟨u, hu, hne, huse⟩
    rcases huse with ⟨htarget, hactive⟩ | ⟨k, hk, hi⟩
    · left
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨u, (mem_activeOutside D st u).mpr ⟨hu, hne, hactive⟩,
        htarget.symm⟩
    · right
      exact (actualSourceUsedOutside_iff _ _ i (ordered_outside_singleton_rows D st)).mp
        ((ordered_source_used_outside_iff D st hst i).mpr ⟨u, hu, hne, k, hk, hi⟩)
  · rintro (htarget | hsource)
    · obtain ⟨u, hu, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp htarget)
      obtain ⟨huD, hne, hactive⟩ := (mem_activeOutside D st u).mp hu
      exact ⟨u, huD, hne, Or.inl ⟨heq.symm, hactive⟩⟩
    · obtain ⟨u, hu, hne, k, hk, hi⟩ := (ordered_source_used_outside_iff D st hst i).mp
        ((actualSourceUsedOutside_iff _ _ i (ordered_outside_singleton_rows D st)).mpr hsource)
      exact ⟨u, hu, hne, Or.inr ⟨k, hk, hi⟩⟩

omit [IsStrictOrderedRing F] in
theorem normal_first_not_even (N : CriticalNormalForm D τ K) :
    N.first.rep ∉ evenSourceSet N.second N.tail := by
  intro hmem
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have hqtail := everyOther_mem (N.second::N.tail) q hq
  have hreps := reps_nodup N.focal
  rw [N.knots_eq, List.map_cons] at hreps
  exact (List.nodup_cons.mp hreps).1 (List.mem_map.mpr ⟨q, hqtail, heq⟩)

omit [IsStrictOrderedRing F] in
theorem normal_first_not_odd (N : CriticalNormalForm D τ K) :
    N.first.rep ∉ (everyOther N.tail).map KnotClass.rep := by
  intro hmem
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  have hreps := reps_nodup N.focal
  rw [N.knots_eq, List.map_cons, List.map_cons] at hreps
  exact (List.nodup_cons.mp hreps).1 (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨q, everyOther_mem _ _ hq, heq⟩))

omit [IsStrictOrderedRing F] in
theorem normal_first_ne_target (N : CriticalNormalForm D τ K) :
    N.first.rep ≠ N.focal.target :=
  N.focal.nonself N.first (by rw [N.knots_eq]; simp) N.first.rep N.first.rep_mem

theorem normal_headJ_first_used_iff_target (N : CriticalNormalForm D τ K)
    (hhead : N.head = N.focal.target) :
    ExternallyUsed D N.focal N.first.rep ↔
      N.first.rep ∈ activeTargetSet D N.focal := by
  rw [externallyUsed_iff_target_or_source D N.focal N.mem_focal, N.sources_eq]
  have hn : N.first.rep ∉ insert N.head
      ((everyOther N.tail).map KnotClass.rep).toFinset := by
    simpa only [Finset.mem_insert, List.mem_toFinset, hhead, not_or] using
      And.intro (normal_first_ne_target N) (normal_first_not_odd N)
  exact or_iff_left hn

def RoleU (N : CriticalNormalForm D τ K) : Prop := N.head = N.first.rep

def RoleF (N : CriticalNormalForm D τ K) : Prop :=
  N.head = N.focal.target ∧ ¬ExternallyUsed D N.focal N.first.rep

def RoleHard (N : CriticalNormalForm D τ K) : Prop :=
  N.head = N.focal.target ∧ N.first.rep ∈ activeTargetSet D N.focal

theorem ordered_roles_exhaustive (N : CriticalNormalForm D τ K) :
    RoleU N ∨ RoleF N ∨ RoleHard N := by
  classical
  rcases N.head_choice with hfirst | hJ
  · exact Or.inl hfirst
  · by_cases huse : ExternallyUsed D N.focal N.first.rep
    · exact Or.inr (Or.inr ⟨hJ, (normal_headJ_first_used_iff_target N hJ).mp huse⟩)
    · exact Or.inr (Or.inl ⟨hJ, huse⟩)

theorem ordered_roles_disjoint (N : CriticalNormalForm D τ K) :
    ¬(RoleU N ∧ RoleF N) ∧ ¬(RoleU N ∧ RoleHard N) ∧ ¬(RoleF N ∧ RoleHard N) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hU, hF⟩
    exact normal_first_ne_target N (hU.symm.trans hF.1)
  · rintro ⟨hU, hH⟩
    exact normal_first_ne_target N (hU.symm.trans hH.1)
  · rintro ⟨hF, hH⟩
    exact hF.2 ((normal_headJ_first_used_iff_target N hH.1).mpr hH.2)

omit [IsStrictOrderedRing F] in
theorem normal_noHard_of_exact_even_targets (N : CriticalNormalForm D τ K)
    (htargets : activeTargetSet D N.focal = evenSourceSet N.second N.tail) : ¬RoleHard N := by
  rintro ⟨_, hfirst⟩
  exact normal_first_not_even N (htargets ▸ hfirst)

omit [IsStrictOrderedRing F] in
theorem normal_even_noHard (N : CriticalNormalForm D τ K) (hK : K % 2 = 0) : ¬RoleHard N :=
  normal_noHard_of_exact_even_targets N (N.even_case hK).1

omit [IsStrictOrderedRing F] in
theorem normal_extra_target_Hard_iff (N : CriticalNormalForm D τ K) (e : Fin n)
    (htargets : activeTargetSet D N.focal = insert e (evenSourceSet N.second N.tail)) :
    RoleHard N ↔ N.head = N.focal.target ∧ e = N.first.rep := by
  classical
  unfold RoleHard
  rw [htargets, Finset.mem_insert]
  simp only [normal_first_not_even N, or_false]
  exact and_congr_right (fun _ => eq_comm)

end

section


variable {n K : Nat} {τ : Ori} {D : Dataset n F}

omit [IsStrictOrderedRing F] in
theorem strict_focal_gains_injective (st : StarSpec n F)
    (α : Fin n → F) (horder : StrictGainOrder α st)
    {i j : Fin n} (hi : i ∈ st.knots.map KnotClass.rep)
    (hj : j ∈ st.knots.map KnotClass.rep)
    (heq : α i = α j) : i = j := by
  have hnd : ((st.knots.map KnotClass.rep).map α).Nodup := by
    simpa only [List.map_map, Function.comp_def] using horder.nodup
  exact List.inj_on_of_nodup_map hnd hi hj heq

theorem outside_source_mem_normal_form (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots)
    (i : Fin n) (hi : i ∈ k.sources) :
    i = N.head ∨ i ∈ (everyOther N.tail).map KnotClass.rep := by
  have hused := (ordered_source_used_outside_iff D N.focal N.mem_focal i).mpr
    ⟨u, hu, hne, k, hk, hi⟩
  have hmem := (actualSourceUsedOutside_iff _ _ i
    (ordered_outside_singleton_rows D N.focal)).mp hused
  rw [N.sources_eq] at hmem
  simpa only [Finset.mem_insert, List.mem_toFinset] using hmem

theorem outside_source_is_J_or_focal (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots)
    (i : Fin n) (hi : i ∈ k.sources) :
    i = N.focal.target ∨ i ∈ N.focal.knots.map KnotClass.rep := by
  rcases outside_source_mem_normal_form N u hu hne k hk i hi with hhead | hodd
  · rcases N.head_choice with hfirst | hJ
    · right
      rw [N.knots_eq]
      simp [hhead, hfirst]
    · exact Or.inl (hhead.trans hJ)
  · right
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hodd
    exact List.mem_map.mpr ⟨q, by
      rw [N.knots_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (everyOther_mem _ _ hq)), rfl⟩

/-- Different sources tied at one outside knot cannot both be focal sources:
    their shared gains would violate the focal strict order. -/
theorem outside_distinct_tied_sources_has_J (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots)
    (i j : Fin n) (hi : i ∈ k.sources) (hj : j ∈ k.sources) (hij : i ≠ j) :
    i = N.focal.target ∨ j = N.focal.target := by
  by_contra h
  obtain ⟨hiJ, hjJ⟩ := not_or.mp h
  have hiF := (outside_source_is_J_or_focal N u hu hne k hk i hi).resolve_left hiJ
  have hjF := (outside_source_is_J_or_focal N u hu hne k hk j hj).resolve_left hjJ
  have htie := N.initial_base.2.1 u hu
  exact hij (strict_focal_gains_injective N.focal N.initialGain
    (N.initial_base.2.2 N.focal N.mem_focal) hiF hjF
    ((htie k hk i hi).trans (htie k hk j hj).symm))

theorem outside_J_source_forces_head (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots)
    (hJ : N.focal.target ∈ k.sources) : N.head = N.focal.target := by
  rcases outside_source_mem_normal_form N u hu hne k hk _ hJ with hhead | hodd
  · exact hhead.symm
  · obtain ⟨q, hq, heq⟩ := List.mem_map.mp hodd
    exact (N.focal.nonself q (by
      rw [N.knots_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (everyOther_mem _ _ hq)))
      q.rep q.rep_mem heq).elim

/-- A two-source exact tie has exactly the paper's J/odd-source shape.
    The gain equality is kept explicitly in the resulting certificate. -/
theorem ordered_exact_tie_shape (N : CriticalNormalForm D τ K)
    (u : StarSpec n F) (hu : u ∈ D.stars) (hne : u ≠ N.focal)
    (k : KnotClass n F) (hk : k ∈ u.knots)
    (hcard : k.sources.card = 2) :
    ∃ q ∈ everyOther N.tail, N.head = N.focal.target ∧
      k.sources = {N.focal.target, q.rep} ∧
      N.initialGain N.focal.target = N.initialGain q.rep := by
  classical
  obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp hcard
  have hi : i ∈ k.sources := by simp [heq]
  have hj : j ∈ k.sources := by simp [heq]
  have hJ := outside_distinct_tied_sources_has_J N u hu hne k hk i j hi hj hij
  have hJmem : N.focal.target ∈ k.sources := by
    rcases hJ with rfl | rfl
    · exact hi
    · exact hj
  have hhead := outside_J_source_forces_head N u hu hne k hk hJmem
  have hother : ∃ a : Fin n, a ≠ N.focal.target ∧ a ∈ k.sources ∧
      k.sources = {N.focal.target, a} := by
    rcases hJ with rfl | rfl
    · exact ⟨j, Ne.symm hij, hj, heq⟩
    · exact ⟨i, hij, hi, by rw [heq, Finset.pair_comm]⟩
  obtain ⟨a, haJ, ha, hpair⟩ := hother
  have hodd : a ∈ (everyOther N.tail).map KnotClass.rep := by
    rcases outside_source_mem_normal_form N u hu hne k hk a ha with hh | ho
    · exact (haJ (hh.trans hhead)).elim
    · exact ho
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hodd
  have htie := N.initial_base.2.1 u hu
  exact ⟨q, hq, hhead, hpair,
    (htie k hk _ hJmem).trans (htie k hk _ ha).symm⟩

end

section


variable {n : Nat}

theorem list_pairwise_disjoint_of_mem_ne {A B : Type*} (xs : List A) (f : A → List B)
    (h : xs.Pairwise (fun a b => (f a).Disjoint (f b))) :
    ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → (f a).Disjoint (f b) := by
  let : Std.Symm (fun a b => (f a).Disjoint (f b)) := ⟨fun _ _ hdis => hdis.symm⟩
  intro a ha b hb hab
  exact h.forall ha hb hab

omit [IsStrictOrderedRing F] in
theorem ordered_star_ne_of_mem_ne (D : Dataset n F)
    (st u : StarSpec n F) (hst : st ∈ D.stars) (hu : u ∈ D.stars)
    (hne : u ≠ st) : StarSpec.toStar u ≠ StarSpec.toStar st := by
  intro heq
  exact hne (List.inj_on_of_nodup_map D.targets_nodup hu hst (congrArg Star.target heq))

omit [IsStrictOrderedRing F] in
theorem ordered_outside_source_unique (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars)
    (hnd : (outsideSourceRows (Dataset.toData D) (StarSpec.toStar st)).Nodup)
    (u v : StarSpec n F) (hu : u ∈ D.stars) (hv : v ∈ D.stars)
    (hune : u ≠ st) (hvne : v ≠ st)
    (k l : KnotClass n F) (hk : k ∈ u.knots) (hl : l ∈ v.knots)
    (i : Fin n) (hik : i ∈ k.sources) (hil : i ∈ l.sources) : u = v := by
  classical
  by_contra hne
  have hpair := (List.nodup_flatMap.mp hnd).2
  have hmem (w : StarSpec n F) (hw : w ∈ D.stars) (hwne : w ≠ st) :
      StarSpec.toStar w ∈ outsideStars (Dataset.toData D) (StarSpec.toStar st) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨w, hw, rfl⟩,
      by simpa using ordered_star_ne_of_mem_ne D st w hst hw hwne⟩
  have hdis := list_pairwise_disjoint_of_mem_ne _ (fun s => s.knots.flatMap Knot.sources)
    hpair _ (hmem u hu hune) _ (hmem v hv hvne)
    (ordered_star_ne_of_mem_ne D v u hv hu hne)
  have hrow (w : StarSpec n F) (q : KnotClass n F)
      (hq : q ∈ w.knots) (hi : i ∈ q.sources) :
      basisRow i ∈ (StarSpec.toStar w).knots.flatMap Knot.sources := by
    apply List.mem_flatMap.mpr
    exact ⟨KnotClass.toKnot q, List.mem_map.mpr ⟨q, hq, rfl⟩,
      List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩⟩
  exact List.disjoint_left.mp hdis (hrow u k hk hik) (hrow v l hl hil)

omit [IsStrictOrderedRing F] in
theorem one_query_singleton (u : StarSpec n F) (hQ : u.queryCount = 1) :
    ∃ k : KnotClass n F, u.knots = [k] ∧ k.sources = {k.rep} := by
  have hn : u.knots ≠ [] := by intro h; simp [StarSpec.queryCount, h] at hQ
  have hd := star_depth_le_count u
  have hlen : u.knots.length = 1 := by
    have hp := List.length_pos_iff.mpr hn
    omega
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨k, hk, focal_singletons u
    (by simpa only [hlen] using hQ) k (by simp [hk])⟩

abbrev ActiveQuery (D : Dataset n F) (st : StarSpec n F) :=
  {u : StarSpec n F // u ∈ activeOutside D st}

def ActiveQuery.knot {D : Dataset n F} {st : StarSpec n F}
    (u : ActiveQuery D st) : KnotClass n F :=
  u.val.knots.head ((mem_activeOutside D st u.val).mp u.property).2.2

def ActiveQuery.source {D : Dataset n F} {st : StarSpec n F}
    (u : ActiveQuery D st) : Fin n := u.knot.rep

omit [IsStrictOrderedRing F] in
theorem ActiveQuery.knots_eq {D : Dataset n F} {st : StarSpec n F}
    (u : ActiveQuery D st) (hQ : u.val.queryCount = 1) : u.val.knots = [u.knot] := by
  obtain ⟨k, hk, _⟩ := one_query_singleton u.val hQ
  have hhead : u.knot = k := by simp [ActiveQuery.knot, hk]
  exact hk.trans (by rw [hhead])

omit [IsStrictOrderedRing F] in
theorem ActiveQuery.sources_eq {D : Dataset n F} {st : StarSpec n F}
    (u : ActiveQuery D st) (hQ : u.val.queryCount = 1) : u.knot.sources = {u.source} := by
  obtain ⟨k, hk, hs⟩ := one_query_singleton u.val hQ
  have hhead : u.knot = k := by simp [ActiveQuery.knot, hk]
  simpa only [ActiveQuery.source, hhead] using hs

omit [IsStrictOrderedRing F] in
theorem active_source_injective {K : Nat} {τ : Ori} {D : Dataset n F}
    (N : CriticalNormalForm D τ K) : Function.Injective (ActiveQuery.source (D := D) (st := N.focal)) := by
  intro u v heq
  apply Subtype.ext
  obtain ⟨hu, hune, _⟩ := (mem_activeOutside D N.focal u.val).mp u.property
  obtain ⟨hv, hvne, _⟩ := (mem_activeOutside D N.focal v.val).mp v.property
  apply ordered_outside_source_unique D N.focal N.mem_focal N.source_rows_nodup u.val v.val
    hu hv hune hvne u.knot v.knot (List.head_mem _) (List.head_mem _) u.source u.knot.rep_mem
  exact heq ▸ v.knot.rep_mem

theorem active_source_mem {K : Nat} {τ : Ori} {D : Dataset n F}
    (N : CriticalNormalForm D τ K) (u : ActiveQuery D N.focal) :
    u.source ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) := by
  obtain ⟨hu, hne, _⟩ := (mem_activeOutside D N.focal u.val).mp u.property
  apply (actualSourceUsedOutside_iff _ _ _ (ordered_outside_singleton_rows D N.focal)).mp
  exact (ordered_source_used_outside_iff D N.focal N.mem_focal _).mpr
    ⟨u.val, hu, hne, u.knot, List.head_mem _, u.knot.rep_mem⟩

theorem active_source_surjective {K : Nat} {τ : Ori} {D : Dataset n F}
    (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1)
    (i : Fin n) (hi : i ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal)) :
    ∃ u : ActiveQuery D N.focal, u.source = i := by
  obtain ⟨u, hu, hne, k, hk, his⟩ := (ordered_source_used_outside_iff D N.focal N.mem_focal i).mp
    ((actualSourceUsedOutside_iff _ _ _ (ordered_outside_singleton_rows D N.focal)).mpr hi)
  have hactive : u.knots ≠ [] := by intro h; simp [h] at hk
  let q : ActiveQuery D N.focal := ⟨u, (mem_activeOutside D N.focal u).mpr ⟨hu, hne, hactive⟩⟩
  have hQ := hall u q.property
  have hkq : k = q.knot := by
    have hk' : k ∈ q.val.knots := hk
    rw [q.knots_eq hQ] at hk'
    exact List.mem_singleton.mp hk'
  have hisq : i ∈ q.knot.sources := hkq ▸ his
  have hiq : i = q.source := by simpa only [q.sources_eq hQ, Finset.mem_singleton] using hisq
  exact ⟨q, hiq.symm⟩

end

section


variable {n K : Nat} {τ : Ori} {D : Dataset n F}

abbrev SourceNode (N : CriticalNormalForm D τ K) :=
  {i // i ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal)}

noncomputable def sourceOwner (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1)
    (i : SourceNode N) : ActiveQuery D N.focal :=
  Classical.choose (active_source_surjective N hall i.val i.property)

theorem sourceOwner_source (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) (i : SourceNode N) :
    (sourceOwner N hall i).source = i.val :=
  Classical.choose_spec (active_source_surjective N hall i.val i.property)

theorem sourceOwner_of_query (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) (u : ActiveQuery D N.focal) :
    sourceOwner N hall ⟨u.source, active_source_mem N u⟩ = u :=
  active_source_injective N (sourceOwner_source N hall _)

theorem sourceOwner_target_injective (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) :
    Function.Injective (fun i : SourceNode N => (sourceOwner N hall i).val.target) := by
  intro i j heq
  let u := sourceOwner N hall i
  let v := sourceOwner N hall j
  obtain ⟨hu, _, _⟩ := (mem_activeOutside D N.focal u.val).mp u.property
  obtain ⟨hv, _, _⟩ := (mem_activeOutside D N.focal v.val).mp v.property
  have huv : u = v := Subtype.ext (List.inj_on_of_nodup_map D.targets_nodup hu hv heq)
  apply Subtype.ext
  exact (sourceOwner_source N hall i).symm.trans ((congrArg ActiveQuery.source huv).trans
    (sourceOwner_source N hall j))

theorem sourceOwner_nonself (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) (i : SourceNode N) :
    (sourceOwner N hall i).val.target ≠ i.val := by
  let u := sourceOwner N hall i
  have hn := u.val.nonself u.knot (List.head_mem _) u.source u.knot.rep_mem
  intro heq
  apply hn
  exact (sourceOwner_source N hall i).trans heq.symm

theorem sourceOwner_target_not_J (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) (i : SourceNode N) :
    (sourceOwner N hall i).val.target ≠ N.focal.target := by
  let u := sourceOwner N hall i
  obtain ⟨hu, hne, _⟩ := (mem_activeOutside D N.focal u.val).mp u.property
  intro heq
  exact hne (List.inj_on_of_nodup_map D.targets_nodup hu N.mem_focal heq)

theorem sourceOwner_target_mem (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) (i : SourceNode N) :
    (sourceOwner N hall i).val.target ∈ activeTargetSet D N.focal := by
  classical
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, (sourceOwner N hall i).property, rfl⟩)

omit [IsStrictOrderedRing F] in
theorem singleton_target_set (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) :
    activeTargetSet D N.focal = evenSourceSet N.second N.tail ∨
      ∃ e : Fin n, activeTargetSet D N.focal = insert e (evenSourceSet N.second N.tail) := by
  have hpar : K % 2 = 0 ∨ K % 2 = 1 := by omega
  rcases hpar with heven | hodd
  · exact Or.inl (N.even_case heven).1
  · rcases N.odd_case hodd with ⟨⟨e, _, _, heq⟩, _⟩ | ⟨_, u, hu, hQ, _⟩
    · exact Or.inr ⟨e, heq⟩
    · have hone := hall u hu
      omega

theorem sourceOwner_at_most_one_extra (N : CriticalNormalForm D τ K)
    (hall : ∀ u ∈ activeOutside D N.focal, u.queryCount = 1) (i j : SourceNode N)
    (hi : (sourceOwner N hall i).val.target ∉ evenSourceSet N.second N.tail)
    (hj : (sourceOwner N hall j).val.target ∉ evenSourceSet N.second N.tail) : i = j := by
  classical
  have hit := sourceOwner_target_mem N hall i
  have hjt := sourceOwner_target_mem N hall j
  rcases singleton_target_set N hall with heq | ⟨e, heq⟩
  · exact (hi (heq ▸ hit)).elim
  · rw [heq] at hit hjt
    have hie := (Finset.mem_insert.mp hit).resolve_right hi
    have hje := (Finset.mem_insert.mp hjt).resolve_right hj
    exact sourceOwner_target_injective N hall (hie.trans hje.symm)

omit [IsStrictOrderedRing F] in
theorem normal_J_not_odd (N : CriticalNormalForm D τ K) :
    N.focal.target ∉ (everyOther N.tail).map KnotClass.rep := by
  intro hmem
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  exact N.focal.nonself q (by rw [N.knots_eq]; simp [everyOther_mem _ _ hq]) q.rep q.rep_mem heq

omit [IsStrictOrderedRing F] in
theorem normal_head_mem_sources (N : CriticalNormalForm D τ K) :
    N.head ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) := by
  classical
  rw [N.sources_eq]
  exact Finset.mem_insert_self _ _

omit [IsStrictOrderedRing F] in
theorem normal_first_source_iff_head (N : CriticalNormalForm D τ K) :
    N.first.rep ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) ↔ N.head = N.first.rep := by
  classical
  rw [N.sources_eq, Finset.mem_insert, List.mem_toFinset]
  simpa only [normal_first_not_odd N, or_false] using (eq_comm : N.first.rep = N.head ↔ N.head = N.first.rep)

omit [IsStrictOrderedRing F] in
theorem normal_J_source_iff_head (N : CriticalNormalForm D τ K) :
    N.focal.target ∈ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) ↔ N.head = N.focal.target := by
  classical
  rw [N.sources_eq, Finset.mem_insert, List.mem_toFinset]
  simpa only [normal_J_not_odd N, or_false] using
    (eq_comm : N.focal.target = N.head ↔ N.head = N.focal.target)

omit [IsStrictOrderedRing F] in
theorem normal_even_not_source (N : CriticalNormalForm D τ K) :
    ∀ i ∈ evenSourceSet N.second N.tail,
      i ∉ outsideSources (Dataset.toData D) (StarSpec.toStar N.focal) := by
  classical
  intro i hi hsource
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  have hqall := everyOther_mem (N.second::N.tail) q hq
  have hreps := reps_nodup N.focal
  rw [N.knots_eq, List.map_cons] at hreps
  have hnotfirst : q.rep ≠ N.first.rep := by
    intro heq
    exact (List.nodup_cons.mp hreps).1 (List.mem_map.mpr ⟨q, hqall, heq⟩)
  have hnotJ : q.rep ≠ N.focal.target := N.focal.nonself q
    (by rw [N.knots_eq]; exact List.mem_cons_of_mem _ hqall) q.rep q.rep_mem
  rw [N.sources_eq] at hsource
  rcases Finset.mem_insert.mp hsource with hhead | hodd
  · rcases N.head_choice with hfirst | hJ
    · exact hnotfirst (hhead.trans hfirst)
    · exact hnotJ (hhead.trans hJ)
  · have hdis := everyOther_disjoint_tail
      (N.second.rep::N.tail.map KnotClass.rep) (List.nodup_cons.mp hreps).2
    have heven : q.rep ∈ everyOther (N.second.rep::N.tail.map KnotClass.rep) := by
      simpa only [everyOther_map, List.map_cons] using
        (List.mem_map.mpr ⟨q, hq, rfl⟩ : q.rep ∈ (everyOther (N.second::N.tail)).map KnotClass.rep)
    have hodd' : q.rep ∈ everyOther (N.tail.map KnotClass.rep) := by
      simpa only [everyOther_map] using List.mem_toFinset.mp hodd
    exact List.disjoint_left.mp hdis heven hodd'

end

end Kodd.OrderedReport
