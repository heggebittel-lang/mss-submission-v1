import Kodd.OrderedSourceForcing
import Kodd.SourceSlotCounting

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem ordered_source_used_outside_iff (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars) (i : Fin n) :
    actualSourceUsedOutside (Dataset.toData D) (StarSpec.toStar st) i ↔
      ∃ u ∈ D.stars, u ≠ st ∧ ∃ k ∈ u.knots, i ∈ k.sources := by
  constructor
  · exact ordered_source_used_outside D st i
  · rintro ⟨u, hu, hne, k, hk, hi⟩
    have hcanne : StarSpec.toStar u ≠ StarSpec.toStar st := by
      intro heq
      have ht := congrArg Star.target heq
      exact hne (List.inj_on_of_nodup_map D.targets_nodup hu hst ht)
    refine ⟨StarSpec.toStar u, List.mem_map.mpr ⟨u, hu, rfl⟩, hcanne,
      KnotClass.toKnot k, List.mem_map.mpr ⟨k, hk, rfl⟩, basisRow i, ?_, by simp [basisRow]⟩
    exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩

omit [IsStrictOrderedRing F] in
theorem ordered_outside_singleton_rows (D : Dataset n F)
    (st : StarSpec n F) :
    ∀ c ∈ outsideSourceRows (Dataset.toData D) (StarSpec.toStar st), ∃ i : Fin n, c = basisRow i := by
  intro c hc
  obtain ⟨s, hs, _, k, hk, hc⟩ := (mem_outsideSourceRows _ _ c).mp hc
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨i, rfl⟩

omit [IsStrictOrderedRing F] in
theorem ordered_stars_nodup (D : Dataset n F) :
    (Dataset.toData D).stars.Nodup := by
  have ht : ((Dataset.toData D).stars.map Star.target).Nodup := by
    simpa [Dataset.toData, StarSpec.toStar, List.map_map, Function.comp_def] using D.targets_nodup
  exact List.Nodup.of_map _ ht

omit [IsStrictOrderedRing F] in
theorem ordered_star_queryCount (st : StarSpec n F) :
    (StarSpec.toStar st).queryCount = st.queryCount := by
  simp [Star.queryCount, StarSpec.toStar, KnotClass.toKnot, StarSpec.queryCount,
     List.map_map, Function.comp_def]

omit [IsStrictOrderedRing F] in
theorem ordered_outside_row_count (D : Dataset n F)
    (st : StarSpec n F) (hst : st ∈ D.stars) :
    (outsideSourceRows (Dataset.toData D) (StarSpec.toStar st)).length = D.queryCount-st.queryCount := by
  rw [outsideSourceRows_length_eq_sub _ _ (ordered_stars_nodup D)
    (List.mem_map.mpr ⟨st, hst, rfl⟩), data_queryCount, ordered_star_queryCount]

/-- Exhaustive source-slot normal form for every critical singleton focal:
    all nonfirst odd sources and exactly one head source, with no duplicate
    physical source query. This theorem is independent of the later scheduler. -/
theorem ordered_source_slots_saturated (D : Dataset n F)
    (st : StarSpec n F) (τ : Ori) (K : Nat)
    (f s : KnotClass n F) (tail : List (KnotClass n F))
    (hst : st ∈ D.stars)
    (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K)
    (hknots : st.knots = f::s::tail) (hdepth : st.knots.length = K+2)
    (hqueries : st.queryCount = st.knots.length)
    (houtside : D.queryCount-st.queryCount = (K+3)/2) :
    ∃ head : Fin n, (head = f.rep ∨ head = st.target) ∧
      outsideSources (Dataset.toData D) (StarSpec.toStar st) =
        insert head ((everyOther tail).map KnotClass.rep).toFinset ∧
      (outsideSourceRows (Dataset.toData D) (StarSpec.toStar st)).Nodup := by
  classical
  let odds := (everyOther tail).map KnotClass.rep
  have hreps := reps_nodup st
  rw [hknots, List.map_cons, List.map_cons] at hreps
  have htailnd := (List.nodup_cons.mp (List.nodup_cons.mp hreps).2).2
  have hoddsnd : odds.Nodup := by
    dsimp only [odds]
    rw [everyOther_map]
    exact everyOther_nodup _ htailnd
  have hfirstnot : f.rep ∉ odds := by
    intro hmem
    have hmem' : f.rep ∈ tail.map KnotClass.rep := by
      dsimp only [odds] at hmem
      rw [everyOther_map] at hmem
      exact everyOther_mem _ _ hmem
    exact (List.nodup_cons.mp hreps).1 (List.mem_cons_of_mem s.rep hmem')
  have hJnot : st.target ∉ odds := by
    intro hmem
    obtain ⟨q, hq, ht⟩ := List.mem_map.mp hmem
    have hq' := everyOther_mem tail q hq
    exact st.nonself q (by simp [hknots, hq']) q.rep q.rep_mem ht
  have hpair := ordered_head_source_pair_forced D st τ K f s tail hst hhigh hnot hcount
    hknots hdepth hqueries
  have hchoose : ∃ head : Fin n, (head = f.rep ∨ head = st.target) ∧
      actualSourceUsedOutside (Dataset.toData D) (StarSpec.toStar st) head ∧ head ∉ odds := by
    rcases hpair with hf | hJ
    · exact ⟨f.rep, Or.inl rfl, (ordered_source_used_outside_iff D st hst f.rep).mpr hf, hfirstnot⟩
    · exact ⟨st.target, Or.inr rfl, (ordered_source_used_outside_iff D st hst st.target).mpr hJ, hJnot⟩
  obtain ⟨head, hhead, hused, hheadnot⟩ := hchoose
  let forced := insert head odds.toFinset
  have hsingle := ordered_outside_singleton_rows D st
  have hforced : forced ⊆ outsideSources (Dataset.toData D) (StarSpec.toStar st) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with heq | hi
    · subst i
      exact (actualSourceUsedOutside_iff _ _ head hsingle).mp hused
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      have hqsource := ordered_everyOther_source_forced D st τ K hst hhigh hnot hcount hdepth
        hqueries tail [] 0 f s hknots rfl q hq
      exact (actualSourceUsedOutside_iff _ _ q.rep hsingle).mp
        ((ordered_source_used_outside_iff D st hst q.rep).mpr hqsource)
  have htailLen : tail.length = K := by
    have hl := hdepth
    simp only [ hknots, List.length_cons] at hl
    omega
  have hforcedCard : forced.card = (K+3)/2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hheadnot),
      List.toFinset_card_of_nodup hoddsnd]
    have hl : odds.length = (K+1)/2 := by
      simp only [odds, List.length_map, everyOther_length, htailLen]
    omega
  have hlen : (outsideSourceRows (Dataset.toData D) (StarSpec.toStar st)).length = forced.card := by
    rw [ordered_outside_row_count D st hst, houtside, hforcedCard]
  obtain ⟨heq, hnd⟩ := source_slots_saturated (Dataset.toData D) (StarSpec.toStar st) forced hsingle hforced hlen
  exact ⟨head, hhead, heq, hnd⟩

end Kodd.OrderedReport
