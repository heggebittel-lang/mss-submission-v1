import Kodd.Bundles
import Kodd.FinitePartition
import Kodd.OrderedGains
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

namespace Kodd

variable {n : Nat}

def targetQueries (queries : List (BundleQuery n)) (j : Fin n) : List (BundleQuery n) :=
  queries.filter (fun q => decide (q.target = j))

noncomputable def thresholdKeys (queries : List (BundleQuery n)) (j : Fin n) : List ℝ := by
  classical
  exact ((targetQueries queries j).map BundleQuery.threshold).toFinset.sort

noncomputable def queryBucket (queries : List (BundleQuery n)) (j : Fin n) (b : ℝ) :
    List (BundleQuery n) := by
  classical
  exact (targetQueries queries j).filter (fun q => decide (q.threshold = b))

noncomputable def groupRepresentative (queries : List (BundleQuery n)) (j : Fin n) (b : ℝ) :
    Row n ℝ := by
  classical
  exact if h : ∃ q, q ∈ queryBucket queries j b then gainBundleRow (Classical.choose h).sources else 0

noncomputable def groupKnot (queries : List (BundleQuery n)) (j : Fin n) (b : ℝ) : Knot n ℝ :=
  ⟨b, groupRepresentative queries j b, (queryBucket queries j b).map
    (fun q => gainBundleRow q.sources)⟩

noncomputable def groupStar (queries : List (BundleQuery n)) (j : Fin n) : Star n ℝ :=
  ⟨j, (thresholdKeys queries j).map (groupKnot queries j)⟩

noncomputable def normalizedBundleData (queries : List (BundleQuery n)) : Data n ℝ :=
  ⟨(List.finRange n).map (groupStar queries)⟩

theorem thresholdKeys_mem (queries : List (BundleQuery n)) (j : Fin n) (b : ℝ) :
    b ∈ thresholdKeys queries j ↔ ∃ q ∈ targetQueries queries j, q.threshold = b := by
  classical
  simp [thresholdKeys]

theorem queryBucket_nonempty (queries : List (BundleQuery n)) (j : Fin n) (b : ℝ)
    (hb : b ∈ thresholdKeys queries j) : ∃ q, q ∈ queryBucket queries j b := by
  classical
  obtain ⟨q, hq, hqb⟩ := (thresholdKeys_mem queries j b).mp hb
  exact ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hqb⟩⟩

theorem groupStar_thresholds (queries : List (BundleQuery n)) (j : Fin n) :
    (groupStar queries j).knots.map Knot.threshold = thresholdKeys queries j := by
  simp [groupStar, groupKnot, List.map_map, Function.comp_def]

theorem normalizedBundleData_ordered (queries : List (BundleQuery n)) :
    orderedThresholds (normalizedBundleData queries) := by
  classical
  intro st hst
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
  rw [groupStar_thresholds]
  apply (increasingFrom_iff 0 _).mpr
  constructor
  · intro b hb
    obtain ⟨q, hq, rfl⟩ := (thresholdKeys_mem queries j b).mp hb
    exact q.threshold_pos
  · exact List.sortedLT_iff_pairwise.mp
      (((targetQueries queries j).map BundleQuery.threshold).toFinset.sortedLT_sort)

theorem normalizedBundleData_unique (queries : List (BundleQuery n)) :
    uniqueTargets (normalizedBundleData queries) := by
  simpa [uniqueTargets, normalizedBundleData, groupStar, List.map_map, Function.comp_def]
    using List.nodup_finRange n

theorem normalizedBundleData_reps (queries : List (BundleQuery n)) :
    representativesRecorded (normalizedBundleData queries) := by
  classical
  intro st hst k hk
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
  have he := queryBucket_nonempty queries j b hb
  change groupRepresentative queries j b ∈
    (queryBucket queries j b).map (fun q => gainBundleRow q.sources)
  simp only [groupRepresentative, dif_pos he]
  exact List.mem_map.mpr ⟨Classical.choose he, Classical.choose_spec he, rfl⟩

theorem queryBucket_observations (queries : List (BundleQuery n)) (j : Fin n) (b : ℝ) :
    (queryBucket queries j b).map BundleQuery.observation =
      (groupKnot queries j b).sources.map (fun c => (⟨j,b,c⟩ : Observation n ℝ)) := by
  classical
  simp only [groupKnot, List.map_map]
  apply List.map_congr_left
  intro q hq
  have hb : q.threshold = b := of_decide_eq_true (List.mem_filter.mp hq).2
  have hj : q.target = j := of_decide_eq_true
    (List.mem_filter.mp (List.mem_filter.mp hq).1).2
  change (⟨q.target, q.threshold, gainBundleRow q.sources⟩ : Observation n ℝ) = ⟨j,b,gainBundleRow q.sources⟩
  rw [hj, hb]

theorem targetQueries_grouped_perm (queries : List (BundleQuery n)) (j : Fin n) :
    ((targetQueries queries j).map BundleQuery.observation).Perm
      ((thresholdKeys queries j).flatMap fun b =>
        (groupKnot queries j b).sources.map (fun c => (⟨j,b,c⟩ : Observation n ℝ))) := by
  classical
  have hkeys : (thresholdKeys queries j).Nodup := Finset.sort_nodup _ _
  have hcover : ∀ q ∈ targetQueries queries j, q.threshold ∈ thresholdKeys queries j := by
    intro q hq
    exact (thresholdKeys_mem queries j q.threshold).mpr ⟨q, hq, rfl⟩
  have hp := (partition_by_keys_perm BundleQuery.threshold (thresholdKeys queries j)
    (targetQueries queries j) hkeys hcover).map BundleQuery.observation
  simp only [List.map_flatMap] at hp
  apply hp.trans
  apply List.Perm.flatMap_left
  intro b _
  change ((queryBucket queries j b).map BundleQuery.observation).Perm _
  rw [queryBucket_observations]

theorem normalizedBundleData_retained (queries : List (BundleQuery n)) :
    (queries.map BundleQuery.observation).Perm (observations (normalizedBundleData queries)) := by
  classical
  have hcover : ∀ q ∈ queries, q.target ∈ List.finRange n := by simp
  have hp := (partition_by_keys_perm BundleQuery.target (List.finRange n) queries
    (List.nodup_finRange n) hcover).map BundleQuery.observation
  have hp' : (queries.map BundleQuery.observation).Perm
      ((List.finRange n).flatMap fun j => (targetQueries queries j).map BundleQuery.observation) := by
    simpa only [List.map_flatMap, targetQueries] using hp
  have hobs : observations (normalizedBundleData queries) =
      (List.finRange n).flatMap (fun j => (thresholdKeys queries j).flatMap fun b =>
        (groupKnot queries j b).sources.map (fun c => (⟨j,b,c⟩ : Observation n ℝ))) := by
    simp [observations, normalizedBundleData, groupStar, groupKnot, List.flatMap_map,
      Function.comp_def]
  rw [hobs]
  exact hp'.trans (List.Perm.flatMap_left _ (fun j _ => targetQueries_grouped_perm queries j))

/-- Every finite raw bundle record admits the precise grouping used by the
    paper. Repeated queries and exact ties retain every physical query slot. -/
theorem bundleNormalization_exists (queries : List (BundleQuery n)) :
    BundleNormalization queries (normalizedBundleData queries) :=
  ⟨normalizedBundleData_ordered queries, normalizedBundleData_unique queries,
    normalizedBundleData_reps queries, normalizedBundleData_retained queries⟩

end Kodd
