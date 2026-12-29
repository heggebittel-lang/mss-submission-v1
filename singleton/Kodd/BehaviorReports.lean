import Kodd.BehaviorSaturation
import Kodd.BundleRepresentation
import Kodd.BundleNormalization

set_option autoImplicit false

namespace Kodd

variable {n : ℕ}

/-- One physical single-source compensation question. -/
abbrev CompensationArc (n : ℕ) := {e : Fin n × Fin n // e.1 ≠ e.2}

def arcSource (e : CompensationArc n) : Fin n := e.val.1
def arcTarget (e : CompensationArc n) : Fin n := e.val.2

theorem arc_nonself (e : CompensationArc n) : arcSource e ≠ arcTarget e := e.property

def arcQuery (e : CompensationArc n) (t : ℝ) (ht : 0 < t) : BundleQuery n :=
  ⟨{arcSource e},arcTarget e,t,Finset.singleton_nonempty _,by simpa using (arc_nonself e).symm,ht⟩

noncomputable def singletonQueries (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e) : List (BundleQuery n) :=
  E.attach.toList.map fun e => arcQuery e.val (a e.val) (ha e.val e.property)

noncomputable def singletonData (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e) : Data n ℝ :=
  normalizedBundleData (singletonQueries E a ha)

def singletonFeasible (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (τ : Ori) (K : ℕ) : Prop :=
  ∃ α, fixedAt (singletonData E a ha) τ K α

def completeFeasible (a : CompensationArc n → ℝ) (ha : ∀ e, 0 < a e) (τ : Ori) (K : ℕ) : Prop :=
  singletonFeasible Finset.univ a (fun e _ => ha e) τ K

def projectsComplete (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (τ : Ori) (K : ℕ) : Prop :=
  ∃ b : CompensationArc n → ℝ, ∃ hb : ∀ e, 0 < b e,
    (∀ e ∈ E, b e = a e) ∧ completeFeasible b hb τ K

theorem mem_singletonQueries (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (q : BundleQuery n) :
    q ∈ singletonQueries E a ha ↔ ∃ e, ∃ he : e ∈ E, q = arcQuery e (a e) (ha e he) := by
  classical
  constructor
  · intro hq
    obtain ⟨e,_,he⟩ := List.mem_map.mp hq
    exact ⟨e.val,e.property,he.symm⟩
  · rintro ⟨e,he,rfl⟩
    exact List.mem_map.mpr ⟨⟨e,he⟩,by simp,rfl⟩

@[simp] theorem gainBundleRow_single (i : Fin n) : gainBundleRow ({i} : Finset (Fin n)) =
    (basisRow i : Row n ℝ) := by
  funext j
  simp [gainBundleRow,basisRow]

@[simp] theorem arcQuery_observation (e : CompensationArc n) (t : ℝ) (ht : 0 < t) :
    (arcQuery e t ht).observation = (⟨arcTarget e,t,basisRow (arcSource e)⟩ : Observation n ℝ) := by
  simp [arcQuery,BundleQuery.observation]

theorem singletonObservation_iff (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (o : Observation n ℝ) :
    o ∈ observations (singletonData E a ha) ↔
      ∃ e ∈ E, o = ⟨arcTarget e,a e,basisRow (arcSource e)⟩ := by
  classical
  rw [singletonData,← (normalizedBundleData_retained (singletonQueries E a ha)).mem_iff]
  constructor
  · intro ho
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ho
    obtain ⟨e,he,rfl⟩ := (mem_singletonQueries E a ha q).mp hq
    exact ⟨e,he,arcQuery_observation e (a e) (ha e he)⟩
  · rintro ⟨e,he,rfl⟩
    refine List.mem_map.mpr ⟨arcQuery e (a e) (ha e he),?_,arcQuery_observation _ _ _⟩
    exact (mem_singletonQueries E a ha _).mpr ⟨e,he,rfl⟩

theorem singletonData_source_of_row (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e)
    (st : Star n ℝ) (hs : st ∈ (singletonData E a ha).stars)
    (k : Knot n ℝ) (hk : k ∈ st.knots) (c : Row n ℝ) (hc : c ∈ k.sources) :
    ∃ e ∈ E, st.target = arcTarget e ∧ k.threshold = a e ∧ c = basisRow (arcSource e) := by
  have ho : (⟨st.target,k.threshold,c⟩ : Observation n ℝ) ∈ observations (singletonData E a ha) :=
    List.mem_flatMap.mpr ⟨st,hs,List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩
  obtain ⟨e,he,hh⟩ := (singletonObservation_iff E a ha _).mp ho
  exact ⟨e,he,congrArg Observation.target hh,congrArg Observation.threshold hh,
    congrArg Observation.gain hh⟩

theorem singletonData_source_of_rep (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e)
    (st : Star n ℝ) (hs : st ∈ (singletonData E a ha).stars)
    (k : Knot n ℝ) (hk : k ∈ st.knots) :
    ∃ e ∈ E, st.target = arcTarget e ∧ k.threshold = a e ∧ k.rep = basisRow (arcSource e) :=
  singletonData_source_of_row E a ha st hs k hk k.rep
    (normalizedBundleData_reps (singletonQueries E a ha) st hs k hk)

theorem singletonData_singletonRows (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e) : SingletonRows (singletonData E a ha) := by
  intro st hs k hk
  obtain ⟨e,_,_,_,he⟩ := singletonData_source_of_rep E a ha st hs k hk
  refine ⟨⟨arcSource e,he⟩,?_⟩
  intro c hc
  obtain ⟨f,_,_,_,hf⟩ := singletonData_source_of_row E a ha st hs k hk c hc
  exact ⟨arcSource f,hf⟩

theorem singletonData_observes (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (ha : ∀ e ∈ E, 0 < a e)
    (e : CompensationArc n) (he : e ∈ E) :
    ∃ st ∈ (singletonData E a ha).stars, ∃ k ∈ st.knots, st.target = arcTarget e ∧
      k.threshold = a e ∧ basisRow (arcSource e) ∈ k.sources := by
  have ho := (singletonObservation_iff E a ha ⟨arcTarget e,a e,basisRow (arcSource e)⟩).mpr
    ⟨e,he,rfl⟩
  obtain ⟨st,hs,h⟩ := List.mem_flatMap.mp ho
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,hh⟩ := List.mem_map.mp h
  have hec : c = basisRow (arcSource e) := congrArg Observation.gain hh
  exact ⟨st,hs,k,hk,congrArg Observation.target hh,congrArg Observation.threshold hh,hec ▸ hc⟩

theorem complete_first_sources_bottomTwo (a : CompensationArc n → ℝ) (ha : ∀ e, 0 < a e)
    (α : Row n ℝ) (hbase : base (singletonData Finset.univ a (fun e _ => ha e)) α) :
    BottomTwoHeads (singletonData Finset.univ a (fun e _ => ha e)) α := by
  let D := singletonData Finset.univ a (fun e _ => ha e)
  have hu : uniqueTargets D := normalizedBundleData_unique _
  intro st hs k ks hk
  have hmk : k ∈ st.knots := by rw [hk]; exact List.mem_cons_self
  obtain ⟨e,_,hj,_,he⟩ := singletonData_source_of_rep _ _ _ st hs k hmk
  refine ⟨arcSource e,he,?_⟩
  have hleast : ∀ i, i ≠ st.target → α (arcSource e) ≤ α i := by
    intro i hi
    let f : CompensationArc n := ⟨(i,st.target),hi⟩
    obtain ⟨u,hu',p,hp,huT,_,hsr⟩ := singletonData_observes Finset.univ a (fun e _ => ha e) f (by simp)
    have huEq : u = st := List.inj_on_of_nodup_map hu hu' hs huT
    subst u
    have htie := (hbase.2 st hs).1 p hp (basisRow i) hsr
    rw [rowEval_basis] at htie
    have hmin : rowEval k.rep α ≤ rowEval p.rep α := by
      rw [hk] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact le_rfl
      · have hinc := (hbase.2 st hs).2
        rw [gainValues,hk] at hinc
        exact (increasingFrom_all_lt _ _ hinc.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).le
    rwa [he,rowEval_basis,← htie] at hmin
  intro u v huv hv
  have hvj : v = st.target := by
    by_contra hne
    exact (not_lt_of_ge (hleast v hne)) hv
  have huj : u = st.target := by
    by_contra hne
    exact (not_lt_of_ge (hleast u hne)) (huv.trans hv)
  rw [huj,hvj] at huv
  exact lt_irrefl _ huv

theorem complete_one_iff_first (a : CompensationArc n → ℝ) (ha : ∀ e, 0 < a e) (τ : Ori) :
    completeFeasible a ha τ 1 ↔
      ∃ α, base (singletonData Finset.univ a (fun e _ => ha e)) α ∧
        FirstSignAt (singletonData Finset.univ a (fun e _ => ha e)) τ α := by
  constructor
  · rintro ⟨α,h⟩
    exact ⟨α,h.1,fixedAt_firstSign _ _ _ _ h⟩
  · rintro ⟨α,hbase,hhead⟩
    exact one_switch_of_bottom_two _ τ α (normalizedBundleData_ordered _)
      (singletonData_singletonRows _ _ _) hbase hhead (complete_first_sources_bottomTwo a ha α hbase)

theorem complete_saturation (a : CompensationArc n → ℝ) (ha : ∀ e, 0 < a e)
    (τ : Ori) {K : ℕ} (hK : 1 ≤ K) :
    completeFeasible a ha τ K ↔ completeFeasible a ha τ 1 := by
  constructor
  · rintro ⟨α,h⟩
    exact (complete_one_iff_first a ha τ).mpr ⟨α,h.1,fixedAt_firstSign _ _ _ _ h⟩
  · rintro ⟨α,h⟩
    refine ⟨α,h.1,fun st hs => ?_⟩
    obtain ⟨σ,hc,hτ,hb⟩ := h.2 st hs
    exact ⟨σ,hc,hτ,hb.trans hK⟩

theorem complete_saturation_rational_gains (a : CompensationArc n → ℝ) (ha : ∀ e, 0 < a e)
    (τ : Ori) (K : ℕ) (α : Row n ℝ)
    (h : fixedAt (singletonData Finset.univ a (fun e _ => ha e)) τ K α)
    (hα : ∀ i, RationalValue (α i)) :
    ∃ β, fixedAt (singletonData Finset.univ a (fun e _ => ha e)) τ 1 β ∧
      ∀ i, RationalValue (β i) := by
  obtain ⟨β,hβ,hq⟩ := one_switch_of_bottom_two_with_rational_witness _ τ α
    (normalizedBundleData_ordered _) (singletonData_singletonRows _ _ _) h.1
    (fixedAt_firstSign _ _ _ _ h) (complete_first_sources_bottomTwo a ha α h.1)
  exact ⟨β,hβ,hq hα⟩

theorem complete_projection_saturation (E : Finset (CompensationArc n))
    (a : CompensationArc n → ℝ) (τ : Ori) {K : ℕ} (hK : 1 ≤ K) :
    projectsComplete E a τ K ↔ projectsComplete E a τ 1 := by
  exact exists_congr fun b => exists_congr fun hb =>
    and_congr_right fun _ => complete_saturation b hb τ hK

end Kodd
