import Kodd.BundleNormalization
import Kodd.LinearCells

set_option autoImplicit false

namespace Kodd

variable {n : Nat}

theorem normalized_observations_iff_raw (queries : List (BundleQuery n)) (D : Data n ℝ)
    (hN : BundleNormalization queries D) (α : Row n ℝ) (u : Fin n → ℝ → ℝ)
    (hu : normalizedUtilities u α) :
    exactObservations D α u ↔
      ∀ q ∈ queries, additiveUtility u q.vector = additiveUtility u 0 := by
  constructor
  · exact normalized_observations_realize_raw queries D hN α u hu
  · intro hraw st hst k hk c hc
    have hmem : (⟨st.target, k.threshold, c⟩ : Observation n ℝ) ∈ observations D :=
      List.mem_flatMap.mpr ⟨st, hst,
        List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp (hN.retained.mem_iff.mpr hmem)
    have ht := congrArg Observation.target heq
    have hb := congrArg Observation.threshold heq
    have hg := congrArg Observation.gain heq
    change q.target = st.target at ht
    change q.threshold = k.threshold at hb
    change gainBundleRow q.sources = c at hg
    have h := hraw q hq
    rw [additiveUtility_query u α hu q, additiveUtility_zero u α hu] at h
    rw [ht, hb, hg] at h
    linarith

/-- Compatibility uses one shared utility component for each attribute and
    every occurrence in the raw physical-query list. Curvature is measured on
    the ordered, grouped finite knots, exactly as in the paper. -/
def rawBundleCompatible (queries : List (BundleQuery n)) (τ : Ori) (K : Nat)
    (α : Row n ℝ) : Prop :=
  ∃ u : Fin n → ℝ → ℝ, normalizedUtilities u α ∧
    (∀ q ∈ queries, additiveUtility u q.vector = additiveUtility u 0) ∧
    ∀ st ∈ (normalizedBundleData queries).stars,
      reversalAtMost τ K (curvature st α)

theorem rawBundleCompatible_iff_fixed (queries : List (BundleQuery n)) (τ : Ori)
    (K : Nat) (α : Row n ℝ) :
    rawBundleCompatible queries τ K α ↔ fixedAt (normalizedBundleData queries) τ K α := by
  let D := normalizedBundleData queries
  have hN := bundleNormalization_exists queries
  constructor
  · rintro ⟨u, hu, hraw, hcurv⟩
    have hobs := (normalized_observations_iff_raw queries D hN α u hu).mpr hraw
    exact ⟨utilities_imply_base D α u hu hobs hN.ordered hN.reps, hcurv⟩
  · intro hfixed
    obtain ⟨u, hu, hobs, _⟩ := shared_utilities_exist D α hfixed.1 hN.ordered hN.unique
    exact ⟨u, hu, (normalized_observations_iff_raw queries D hN α u hu).mp hobs, hfixed.2⟩

/-- All attainable gain vectors, not only existence of an explanation, are
    described by the finite union of mixed strict/weak matrix cells. -/
theorem bundle_finite_matrix_representation (queries : List (BundleQuery n))
    (τ : Ori) (K : Nat) (α : Row n ℝ) :
    rawBundleCompatible queries τ K α ↔
      ∃ patterns ∈ allowedPatterns (normalizedBundleData queries) τ K,
        matrixCell (normalizedBundleData queries) patterns α := by
  rw [rawBundleCompatible_iff_fixed, finite_matrix_representation]

theorem bundle_finite_unit_LP_representation (queries : List (BundleQuery n))
    (τ : Ori) (K : Nat) :
    (∃ α, rawBundleCompatible queries τ K α) ↔
      ∃ patterns ∈ allowedPatterns (normalizedBundleData queries) τ K,
        (unitCone (H (normalizedBundleData queries)) (M (normalizedBundleData queries))
          (G (normalizedBundleData queries).stars patterns)).Nonempty := by
  simp only [rawBundleCompatible_iff_fixed]
  exact finite_unit_LP_representation _ _ _

theorem bundle_interpolated_utilities (queries : List (BundleQuery n)) (τ : Ori)
    (K : Nat) (α : Row n ℝ) (h : rawBundleCompatible queries τ K α) :
    ∃ u : Fin n → ℝ → ℝ, normalizedUtilities u α ∧
      (∀ q ∈ queries, additiveUtility u q.vector = additiveUtility u 0) ∧
      finiteUtilityFormula (normalizedBundleData queries) α u := by
  have hfixed := (rawBundleCompatible_iff_fixed queries τ K α).mp h
  have hN := bundleNormalization_exists queries
  obtain ⟨u, hu, hobs, hformula⟩ := shared_utilities_exist _ α hfixed.1 hN.ordered hN.unique
  exact ⟨u, hu, (normalized_observations_iff_raw queries _ hN α u hu).mp hobs, hformula⟩

end Kodd
