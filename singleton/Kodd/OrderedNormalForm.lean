import Kodd.OrderedUntouched
import Kodd.FiniteWeight

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



/-- Every even focal source must be an outside TARGET. Exact source-slot
    saturation excludes its source role, so endpoint protection leaves only
    the active target alternative. -/
theorem ordered_even_targets (D : Dataset n F)
    (st : StarSpec n F) (τ : Ori) (K : Nat) (hK : 1 ≤ K)
    (f s : KnotClass n F) (tail : List (KnotClass n F))
    (hst : st ∈ D.stars)
    (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K)
    (hknots : st.knots = f::s::tail) (hdepth : st.knots.length = K+2)
    (hqueries : st.queryCount = st.knots.length)
    (houtside : D.queryCount-st.queryCount = (K+3)/2) :
    ∀ q ∈ everyOther (s::tail),
      ∃ u ∈ D.stars, u ≠ st ∧ u.knots ≠ [] ∧ u.target = q.rep := by
  classical
  obtain ⟨head, hhead, hsources, _⟩ := ordered_source_slots_saturated D st τ K f s tail
    hst hhigh hnot hcount hknots hdepth hqueries houtside
  have hreps := reps_nodup st
  rw [hknots, List.map_cons, List.map_cons] at hreps
  have htailnd := (List.nodup_cons.mp hreps).2
  have hdis := everyOther_disjoint_tail (s.rep::tail.map KnotClass.rep) htailnd
  intro q hq
  have hqtail := everyOther_mem (s::tail) q hq
  have hqst : q ∈ st.knots := by simp [hknots, hqtail]
  have heven : q.rep ∈ everyOther (s.rep::tail.map KnotClass.rep) := by
    have hm : q.rep ∈ (everyOther (s::tail)).map KnotClass.rep :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    simpa only [everyOther_map, List.map_cons] using hm
  have hnothead : q.rep ≠ head := by
    rcases hhead with heq | heq
    · intro hqhead
      have hm : f.rep ∈ s.rep::tail.map KnotClass.rep := by
        rw [← heq, ← hqhead]
        exact List.mem_map.mpr ⟨q, hqtail, rfl⟩
      exact (List.nodup_cons.mp hreps).1 hm
    · intro hqhead
      exact st.nonself q hqst q.rep q.rep_mem (hqhead.trans heq)
  have hnotsource : ¬actualSourceUsedOutside (Dataset.toData D) (StarSpec.toStar st) q.rep := by
    intro hused
    have hm := (actualSourceUsedOutside_iff _ _ q.rep (ordered_outside_singleton_rows D st)).mp hused
    rw [hsources] at hm
    rcases Finset.mem_insert.mp hm with hhead' | hodd
    · exact hnothead hhead'
    · have hodd' : q.rep ∈ everyOther (tail.map KnotClass.rep) := by
        simpa only [everyOther_map] using List.mem_toFinset.mp hodd
      exact List.disjoint_left.mp hdis heven hodd'
  have hprotected := critical_nonfirst_protected D st τ K hK f q (s::tail) hst hknots hdepth hqueries hcount hhigh hnot hqtail
  obtain ⟨i, hi, u, hu, hune, huse⟩ := hprotected
  have hiq : i = q.rep := by
    have hsingle := focal_singletons st hqueries q hqst
    simpa only [hsingle, Finset.mem_singleton] using hi
  subst i
  rcases huse with ⟨ht, hactive⟩ | ⟨k, hk, hsource⟩
  · exact ⟨u, hu, hune, hactive, ht.symm⟩
  · exact (hnotsource ((ordered_source_used_outside_iff D st hst q.rep).mpr
      ⟨u, hu, hune, k, hk, hsource⟩)).elim




noncomputable def exteriorStars (D : Dataset n F)
    (st : StarSpec n F) : List (StarSpec n F) := by
  classical
  exact D.stars.filter (fun u => decide (u ≠ st))

noncomputable def activeStars (xs : List (StarSpec n F)) :
    List (StarSpec n F) := by
  classical
  exact xs.filter (fun u => decide (u.knots ≠ []))

noncomputable def activeOutside (D : Dataset n F)
    (st : StarSpec n F) : List (StarSpec n F) :=
  activeStars (exteriorStars D st)

omit [IsStrictOrderedRing F] in
theorem mem_activeOutside (D : Dataset n F)
    (st u : StarSpec n F) :
    u ∈ activeOutside D st ↔ u ∈ D.stars ∧ u ≠ st ∧ u.knots ≠ [] := by
  classical
  simp [activeOutside, exteriorStars, activeStars, and_assoc, and_comm]

omit [IsStrictOrderedRing F] in
theorem active_positive (u : StarSpec n F) (h : u.knots ≠ []) :
    1 ≤ u.queryCount := by
  have hd : 0 < u.knots.length := List.length_pos_iff.mpr h
  have hq := star_depth_le_count u
  omega

omit [IsStrictOrderedRing F] in
theorem active_sum (xs : List (StarSpec n F)) :
    ((activeStars xs).map StarSpec.queryCount).sum =
      (xs.map StarSpec.queryCount).sum := by
  classical
  induction xs with
  | nil => simp [activeStars]
  | cons u us ih =>
    by_cases hu : u.knots = []
    · have hzero : u.queryCount = 0 := by simp [StarSpec.queryCount, hu]
      simpa [activeStars, hu, hzero] using ih
    · simpa [activeStars, hu] using congrArg (fun k => u.queryCount+k) ih

omit [IsStrictOrderedRing F] in
theorem activeOutside_sum (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars) :
    ((activeOutside D st).map StarSpec.queryCount).sum =
      D.queryCount-st.queryCount := by
  classical
  rw [activeOutside, active_sum]
  exact sum_filter_outside D.stars st StarSpec.queryCount
    (List.Nodup.of_map _ D.targets_nodup) hst

omit [IsStrictOrderedRing F] in
theorem activeOutside_targets_nodup (D : Dataset n F)
    (st : StarSpec n F) :
    ((activeOutside D st).map StarSpec.target).Nodup := by
  classical
  have hsub : List.Sublist (activeOutside D st) D.stars :=
    List.filter_sublist.trans List.filter_sublist
  exact D.targets_nodup.sublist (hsub.map _)

omit [IsStrictOrderedRing F] in
theorem activeOutside_length_le (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars) :
    (activeOutside D st).length ≤ D.queryCount-st.queryCount := by
  have hbound := length_le_sum_positive
    ((activeOutside D st).map StarSpec.queryCount) (by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact active_positive u ((mem_activeOutside D st u).mp hu).2.2)
  simpa only [List.length_map, activeOutside_sum D st hst] using hbound

noncomputable def evenSourceSet (s : KnotClass n F)
    (tail : List (KnotClass n F)) : Finset (Fin n) := by
  classical
  exact ((everyOther (s::tail)).map KnotClass.rep).toFinset

noncomputable def activeTargetSet (D : Dataset n F)
    (st : StarSpec n F) : Finset (Fin n) := by
  classical
  exact ((activeOutside D st).map StarSpec.target).toFinset

omit [IsStrictOrderedRing F] in
theorem activeTargetSet_card (D : Dataset n F) (st : StarSpec n F) :
    (activeTargetSet D st).card = (activeOutside D st).length := by
  classical
  rw [activeTargetSet, List.toFinset_card_of_nodup (activeOutside_targets_nodup D st), List.length_map]

omit [IsStrictOrderedRing F] in
theorem evenSourceSet_card (st : StarSpec n F) (K : Nat)
    (f s : KnotClass n F) (tail : List (KnotClass n F))
    (hknots : st.knots = f::s::tail) (hdepth : st.knots.length = K+2) :
    (evenSourceSet s tail).card = (K+2)/2 := by
  classical
  have hreps := reps_nodup st
  rw [hknots, List.map_cons] at hreps
  have hnd := everyOther_nodup _ (List.nodup_cons.mp hreps).2
  have hnd' : ((everyOther (s::tail)).map KnotClass.rep).Nodup := by
    simpa only [everyOther_map, List.map_cons] using hnd
  have hlen : tail.length = K := by
    simp only [hknots, List.length_cons] at hdepth
    omega
  rw [evenSourceSet, List.toFinset_card_of_nodup hnd', List.length_map, everyOther_length]
  simp only [List.length_cons, hlen]

theorem critical_target_set_inclusion (D : Dataset n F)
    (st : StarSpec n F) (τ : Ori) (K : Nat) (hK : 1 ≤ K)
    (f s : KnotClass n F) (tail : List (KnotClass n F))
    (hst : st ∈ D.stars)
    (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K)
    (hknots : st.knots = f::s::tail) (hdepth : st.knots.length = K+2)
    (hqueries : st.queryCount = st.knots.length) (houtside : D.queryCount-st.queryCount = (K+3)/2) :
    evenSourceSet s tail ⊆ activeTargetSet D st := by
  classical
  intro i hi
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  obtain ⟨u, hu, hne, hactive, heq⟩ := ordered_even_targets D st τ K hK f s tail hst
    hhigh hnot hcount hknots hdepth hqueries houtside q hq
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨u, (mem_activeOutside D st u).mpr ⟨hu, hne, hactive⟩, heq⟩)

omit [IsStrictOrderedRing F] in
theorem critical_active_star_bounds (D : Dataset n F)
    (st : StarSpec n F) (K : Nat) (hst : st ∈ D.stars)
    (s : KnotClass n F) (tail : List (KnotClass n F))
    (hE : (evenSourceSet s tail).card = (K+2)/2)
    (hsubset : evenSourceSet s tail ⊆ activeTargetSet D st)
    (houtside : D.queryCount-st.queryCount = (K+3)/2) :
    (K+2)/2 ≤ (activeOutside D st).length ∧
      (activeOutside D st).length ≤ (K+3)/2 := by
  have hl := Finset.card_le_card hsubset
  rw [hE, activeTargetSet_card] at hl
  exact ⟨hl, (activeOutside_length_le D st hst).trans_eq houtside⟩




omit [IsStrictOrderedRing F] in
theorem focal_target_not_active (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars) :
    st.target ∉ activeTargetSet D st := by
  classical
  intro h
  obtain ⟨u, hu, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨huD, hne, _⟩ := (mem_activeOutside D st u).mp hu
  exact hne (List.inj_on_of_nodup_map D.targets_nodup huD hst heq)

theorem one_more_target (E A : Finset (Fin n)) (hsub : E ⊆ A) (hcard : A.card = E.card+1) :
    ∃ e : Fin n, e ∉ E ∧ A = insert e E := by
  classical
  have hdiff : (A \ E).card = 1 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hdiff
  have hemem : e ∈ A \ E := heq.symm ▸ Finset.mem_singleton_self e
  obtain ⟨heA, heE⟩ := Finset.mem_sdiff.mp hemem
  refine ⟨e, heE, Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_cases hxE : x ∈ E
    · exact Finset.mem_insert_of_mem hxE
    · have hm : x ∈ A \ E := Finset.mem_sdiff.mpr ⟨hx, hxE⟩
      rw [heq] at hm
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm))
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact heA
    · exact hsub hx

omit [IsStrictOrderedRing F] in
theorem active_all_singletons_of_count (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars)
    (hcount : D.queryCount-st.queryCount = (activeOutside D st).length) :
    ∀ u ∈ activeOutside D st, u.queryCount = 1 := by
  have hall := all_one_of_sum_eq_length
    ((activeOutside D st).map StarSpec.queryCount) (by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact active_positive u ((mem_activeOutside D st u).mp hu).2.2)
    (by rw [activeOutside_sum D st hst, List.length_map, hcount])
  intro u hu
  exact hall _ (List.mem_map.mpr ⟨u, hu, rfl⟩)

omit [IsStrictOrderedRing F] in
theorem even_critical_stars (D : Dataset n F)
    (st : StarSpec n F) (K : Nat) (hst : st ∈ D.stars)
    (hK : K % 2 = 0) (E : Finset (Fin n))
    (hE : E.card = (K+2)/2) (hsub : E ⊆ activeTargetSet D st)
    (houtside : D.queryCount-st.queryCount = (K+3)/2) :
    activeTargetSet D st = E ∧ ∀ u ∈ activeOutside D st, u.queryCount = 1 := by
  have hlow := Finset.card_le_card hsub
  rw [hE, activeTargetSet_card] at hlow
  have hup := activeOutside_length_le D st hst
  have hlen : (activeOutside D st).length = (K+3)/2 := by omega
  have heq : activeTargetSet D st = E := (Finset.eq_of_subset_of_card_le hsub (by
    rw [activeTargetSet_card, hlen, hE]
    omega)).symm
  exact ⟨heq, active_all_singletons_of_count D st hst (houtside.trans hlen.symm)⟩

omit [IsStrictOrderedRing F] in
theorem odd_critical_stars (D : Dataset n F)
    (st : StarSpec n F) (K : Nat) (hst : st ∈ D.stars)
    (hK : K % 2 = 1) (E : Finset (Fin n))
    (hE : E.card = (K+2)/2) (hsub : E ⊆ activeTargetSet D st)
    (houtside : D.queryCount-st.queryCount = (K+3)/2) :
    ((∃ e : Fin n, e ∉ E ∧ e ≠ st.target ∧ activeTargetSet D st = insert e E) ∧
      ∀ u ∈ activeOutside D st, u.queryCount = 1) ∨
    (activeTargetSet D st = E ∧ ∃ u ∈ activeOutside D st, u.queryCount = 2 ∧
      ∀ v ∈ activeOutside D st, v ≠ u → v.queryCount = 1) := by
  classical
  have hlow := Finset.card_le_card hsub
  rw [hE, activeTargetSet_card] at hlow
  have hup := activeOutside_length_le D st hst
  by_cases hlen : (activeOutside D st).length = (K+3)/2
  · left
    have hcard : (activeTargetSet D st).card = E.card+1 := by rw [activeTargetSet_card, hE, hlen]; omega
    obtain ⟨e, heE, heq⟩ := one_more_target E (activeTargetSet D st) hsub hcard
    have heJ : e ≠ st.target := by
      intro h
      apply focal_target_not_active D st hst
      rw [heq, ← h]
      exact Finset.mem_insert_self _ _
    exact ⟨⟨e, heE, heJ, heq⟩, active_all_singletons_of_count D st hst (houtside.trans hlen.symm)⟩
  · right
    have hlen' : (activeOutside D st).length = E.card := by omega
    have heq : activeTargetSet D st = E := (Finset.eq_of_subset_of_card_le hsub (by
      rw [activeTargetSet_card, hlen'])).symm
    refine ⟨heq, one_extra_weight StarSpec.queryCount (activeOutside D st) ?_ ?_⟩
    · intro u hu
      exact active_positive u ((mem_activeOutside D st u).mp hu).2.2
    · rw [activeOutside_sum D st hst, houtside, hlen', hE]
      omega

omit [IsStrictOrderedRing F] in
theorem two_query_shape (u : StarSpec n F) (hcount : u.queryCount = 2) :
    (∃ a b : KnotClass n F, u.knots = [a,b] ∧
      a.sources = {a.rep} ∧ b.sources = {b.rep}) ∨
    (∃ k : KnotClass n F, u.knots = [k] ∧ k.sources.card = 2) := by
  have hbound := star_depth_le_count u
  have hnonempty : u.knots ≠ [] := by
    intro h
    simp [StarSpec.queryCount, h] at hcount
  have hpositive : 0 < u.knots.length := List.length_pos_iff.mpr hnonempty
  have hcases : u.knots.length = 1 ∨ u.knots.length = 2 := by omega
  rcases hcases with hone | htwo
  · obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp hone
    right
    exact ⟨k, hk, by simpa [StarSpec.queryCount, hk] using hcount⟩
  · obtain ⟨a, b, hab⟩ := List.length_eq_two.mp htwo
    left
    have hsingle := focal_singletons u (by simpa [htwo] using hcount)
    exact ⟨a, b, hab, hsingle a (by simp [hab]), hsingle b (by simp [hab])⟩


structure CriticalNormalForm {n : Nat} (D : Dataset n F) (τ : Ori) (K : Nat) where
  focal : StarSpec n F
  first : KnotClass n F
  second : KnotClass n F
  tail : List (KnotClass n F)
  initialGain : Fin n → F
  initial_base : BaseFeasible D initialGain
  initial_shape : ∀ u ∈ D.stars, reversalAtMost τ (K+1)
    (curvatureDiffs initialGain u)
  focal_bad : ¬reversalAtMost τ K
    (curvatureDiffs initialGain focal)
  mem_focal : focal ∈ D.stars
  knots_eq : focal.knots = first::second::tail
  depth_eq : focal.knots.length = K+2
  queries_eq : focal.queryCount = focal.knots.length
  outside_count : D.queryCount-focal.queryCount = (K+3)/2
  head : Fin n
  head_choice : head = first.rep ∨ head = focal.target
  sources_eq : outsideSources (Dataset.toData D) (StarSpec.toStar focal) =
    insert head ((everyOther tail).map KnotClass.rep).toFinset
  source_rows_nodup : (outsideSourceRows (Dataset.toData D) (StarSpec.toStar focal)).Nodup
  even_targets : evenSourceSet second tail ⊆ activeTargetSet D focal
  even_case : K % 2 = 0 → activeTargetSet D focal = evenSourceSet second tail ∧
    ∀ u ∈ activeOutside D focal, u.queryCount = 1
  odd_case : K % 2 = 1 →
    (((∃ e : Fin n, e ∉ evenSourceSet second tail ∧ e ≠ focal.target ∧
        activeTargetSet D focal = insert e (evenSourceSet second tail)) ∧
      ∀ u ∈ activeOutside D focal, u.queryCount = 1) ∨
    (activeTargetSet D focal = evenSourceSet second tail ∧
      ∃ u ∈ activeOutside D focal, u.queryCount = 2 ∧
        ∀ v ∈ activeOutside D focal, v ≠ u → v.queryCount = 1))
  outside_depth_two : ∀ u ∈ D.stars, u ≠ focal → u.knots.length ≤ 2

/-- Complete source/target/count skeleton of a critical canonical dataset.
    Outside depth <=2 is derived here, after source saturation and target
    counting, and is not assumed by any preceding source-forcing proof. -/
theorem ordered_normal_form_exists {n K : Nat} (D : Dataset n F) (τ : Ori)
    (hK : 1 ≤ K) (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K) :
    Nonempty (CriticalNormalForm D τ K) := by
  classical
  obtain ⟨_,st,hst,hdepth,hq,houtside,_,_⟩ := critical_counts D τ K hhigh hnot hcount.le
  have hhigh' := hhigh
  obtain ⟨α,hα⟩ := hhigh'
  obtain ⟨hbase,hshape⟩ : BaseFeasible D α ∧
      (∀ u ∈ D.stars, reversalAtMost τ (K+1) (curvatureDiffs α u)) := by
    refine ⟨(base_iff D α).mp hα.1,fun u hu => ?_⟩
    rw [← curvature_eq]
    exact hα.2 _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
  have hbad : ¬reversalAtMost τ K (curvatureDiffs α st) := by
    rw [← curvature_eq]
    exact focal_not_lower_of_global_failure D.toData st.toStar α τ K hα hnot
      (ordered_outside_depth D st K hst hdepth hcount)
  have hqueries : st.queryCount = st.knots.length := hq.trans hdepth.symm
  cases hk : st.knots with
  | nil => simp [hk] at hdepth
  | cons first rest =>
    cases rest with
    | nil => simp [hk] at hdepth
    | cons second tail =>
      obtain ⟨head, hhead, hsources, hnd⟩ := ordered_source_slots_saturated D st τ K first second tail
        hst hhigh hnot hcount hk hdepth hqueries houtside
      have hE := evenSourceSet_card st K first second tail hk hdepth
      have hsubset := critical_target_set_inclusion D st τ K hK first second tail hst hhigh hnot
        hcount hk hdepth hqueries houtside
      have heven := even_critical_stars D st K hst
      have hodd := odd_critical_stars D st K hst
      have houtdepth : ∀ u ∈ D.stars, u ≠ st → u.knots.length ≤ 2 := by
        intro u hu hne
        by_cases hactive : u.knots ≠ []
        · have humem := (mem_activeOutside D st u).mpr ⟨hu, hne, hactive⟩
          have hqu : u.queryCount ≤ 2 := by
            have hpar : K % 2 = 0 ∨ K % 2 = 1 := by omega
            rcases hpar with hpar | hpar
            · have hone := (heven hpar _ hE hsubset houtside).2 u humem
              omega
            · rcases hodd hpar _ hE hsubset houtside with ⟨_, hall⟩ | ⟨_, v, hv, hvq, hothers⟩
              · have hone := hall u humem
                omega
              · by_cases huv : u = v
                · simpa only [huv, hvq] using (le_refl 2)
                · have hone := hothers u humem huv
                  omega
          exact (star_depth_le_count u).trans hqu
        · have hnil : u.knots = [] := not_not.mp hactive
          simp [hnil]
      exact ⟨{
        focal := st
        first := first
        second := second
        tail := tail
        initialGain := α
        initial_base := hbase
        initial_shape := hshape
        focal_bad := hbad
        mem_focal := hst
        knots_eq := hk
        depth_eq := hdepth
        queries_eq := hqueries
        outside_count := houtside
        head := head
        head_choice := hhead
        sources_eq := hsources
        source_rows_nodup := hnd
        even_targets := hsubset
        even_case := fun hp => heven hp _ hE hsubset houtside
        odd_case := fun hp => hodd hp _ hE hsubset houtside
        outside_depth_two := houtdepth
      }⟩

omit [IsStrictOrderedRing F] in
theorem normal_focal_unique_high {n K : Nat} {D : Dataset n F} {τ : Ori}
    (N : CriticalNormalForm D τ K) (hK : 1 ≤ K) (u : StarSpec n F)
    (hu : u ∈ D.stars) (hdepth : K+2 ≤ u.knots.length) : u = N.focal := by
  have hout := N.outside_depth_two u hu
  by_cases heq : u = N.focal
  · exact heq
  · have hsmall := hout heq
    omega


end Kodd.OrderedReport
