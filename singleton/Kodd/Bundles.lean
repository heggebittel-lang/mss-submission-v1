import Kodd.Utility
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false

namespace Kodd

open scoped BigOperators

variable {n : Nat}

def gainBundleRow {F : Type*} [Zero F] [One F] (S : Finset (Fin n)) : Row n F :=
  fun i => if i ∈ S then 1 else 0

theorem rowEval_gainBundle {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : Finset (Fin n)) (α : Row n F) :
    rowEval (gainBundleRow S) α = ∑ i ∈ S, α i := by
  classical
  simp [rowEval, gainBundleRow, Finset.sum_ite]

structure BundleQuery (n : Nat) where
  sources : Finset (Fin n)
  target : Fin n
  threshold : ℝ
  sources_nonempty : sources.Nonempty
  nonself : target ∉ sources
  threshold_pos : 0 < threshold

noncomputable def BundleQuery.vector (q : BundleQuery n) : Row n ℝ :=
  fun i => if i = q.target then -q.threshold else if i ∈ q.sources then 1 else 0

noncomputable def additiveUtility (u : Fin n → ℝ → ℝ) (z : Row n ℝ) : ℝ := ∑ i, u i (z i)

theorem additiveUtility_zero (u : Fin n → ℝ → ℝ) (α : Row n ℝ) (hu : normalizedUtilities u α) :
    additiveUtility u 0 = 0 := by
  simp [additiveUtility, (fun i => (hu i).2.2.1)]

theorem additiveUtility_query (u : Fin n → ℝ → ℝ) (α : Row n ℝ)
    (hu : normalizedUtilities u α) (q : BundleQuery n) :
    additiveUtility u q.vector = rowEval (gainBundleRow q.sources) α + u q.target (-q.threshold) := by
  classical
  have hi : ∀ i : Fin n, u i (q.vector i) =
      (if i ∈ q.sources then α i else 0) +
      (if i = q.target then u q.target (-q.threshold) else 0) := by
    intro i
    by_cases hit : i = q.target
    · subst i
      simp [BundleQuery.vector, q.nonself]
    · by_cases his : i ∈ q.sources
      · simp [BundleQuery.vector, hit, his, (hu i).2.2.2]
      · simp [BundleQuery.vector, hit, his, (hu i).2.2.1]
  unfold additiveUtility
  simp_rw [hi]
  rw [Finset.sum_add_distrib, rowEval_gainBundle]
  simp [Finset.sum_ite]

theorem exact_bundle_indifference (u : Fin n → ℝ → ℝ) (α : Row n ℝ)
    (hu : normalizedUtilities u α) (q : BundleQuery n)
    (hobs : u q.target (-q.threshold) = -rowEval (gainBundleRow q.sources) α) :
    additiveUtility u q.vector = additiveUtility u 0 := by
  rw [additiveUtility_query u α hu q, hobs, additiveUtility_zero u α hu, add_neg_cancel]

structure Observation (n : Nat) (F : Type*) where
  target : Fin n
  threshold : F
  gain : Row n F

noncomputable def BundleQuery.observation (q : BundleQuery n) : Observation n ℝ :=
  ⟨q.target, q.threshold, gainBundleRow q.sources⟩

def observations {F : Type*} (D : Data n F) : List (Observation n F) :=
  D.stars.flatMap fun st => st.knots.flatMap fun k =>
    k.sources.map fun c => ⟨st.target, k.threshold, c⟩

/-- A grouping must retain the original query LIST with multiplicity. Equal
    thresholds may group sources, but no query slot is silently discarded. -/
structure BundleNormalization (queries : List (BundleQuery n)) (D : Data n ℝ) : Prop where
  ordered : orderedThresholds D
  unique : uniqueTargets D
  reps : representativesRecorded D
  retained : (queries.map BundleQuery.observation).Perm (observations D)

theorem observations_length {F : Type*} (D : Data n F) :
    (observations D).length = D.queryCount := by
  simp [observations, Data.queryCount, Star.queryCount, List.length_flatMap, List.map_map,
    Function.comp_def]
  rfl

theorem normalization_query_count (queries : List (BundleQuery n)) (D : Data n ℝ)
    (hN : BundleNormalization queries D) : queries.length = D.queryCount := by
  have h := hN.retained.length_eq
  simpa only [List.length_map, observations_length] using h

theorem normalized_observations_realize_raw (queries : List (BundleQuery n)) (D : Data n ℝ)
    (hN : BundleNormalization queries D) (α : Row n ℝ) (u : Fin n → ℝ → ℝ)
    (hu : normalizedUtilities u α) (hobs : exactObservations D α u) :
    ∀ q ∈ queries, additiveUtility u q.vector = additiveUtility u 0 := by
  intro q hq
  have hmem : q.observation ∈ observations D := hN.retained.mem_iff.mp
    (List.mem_map.mpr ⟨q, hq, rfl⟩)
  obtain ⟨st, hst, hmem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨k, hk, hmem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
  have ht := congrArg Observation.target heq
  have hb := congrArg Observation.threshold heq
  have hg := congrArg Observation.gain heq
  have h := hobs st hst k hk c hc
  change st.target = q.target at ht
  change k.threshold = q.threshold at hb
  change c = gainBundleRow q.sources at hg
  rw [ht, hb, hg] at h
  exact exact_bundle_indifference u α hu q h

theorem repeated_bundle_different_threshold_impossible (u : Fin n → ℝ → ℝ) (α : Row n ℝ)
    (hu : normalizedUtilities u α) (q r : BundleQuery n)
    (hsource : q.sources = r.sources) (htarget : q.target = r.target)
    (hthreshold : q.threshold ≠ r.threshold)
    (hq : additiveUtility u q.vector = additiveUtility u 0)
    (hr : additiveUtility u r.vector = additiveUtility u 0) : False := by
  rw [additiveUtility_query u α hu q, additiveUtility_zero u α hu] at hq
  rw [additiveUtility_query u α hu r, additiveUtility_zero u α hu] at hr
  rw [hsource, htarget] at hq
  have hval : u r.target (-q.threshold) = u r.target (-r.threshold) := by linarith
  have heq := (hu r.target).2.1.injective hval
  exact hthreshold (neg_injective heq)

end Kodd
