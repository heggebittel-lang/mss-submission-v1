import Kodd.Bundles
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

theorem gainBundleRow_injective : Function.Injective (gainBundleRow (n := n) (F := F)) := by
  intro S T h
  apply Finset.ext
  intro i
  have hi := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [gainBundleRow]

theorem basisRow_injective : Function.Injective (basisRow (n := n) (F := F)) := by
  intro i j h
  by_contra hne
  have hi := congrFun h i
  simpa [basisRow, hne] using hi

noncomputable def singletonDictionary (j : Fin n) : Finset (Row n F) := by
  classical
  exact (Finset.univ.erase j).image basisRow

noncomputable def bundleDictionary (j : Fin n) : Finset (Row n F) := by
  classical
  exact ((Finset.univ.erase j).powerset.erase ∅).image gainBundleRow

theorem singletonDictionary_card (j : Fin n) : (singletonDictionary (F := F) j).card = n-1 := by
  classical
  rw [singletonDictionary, Finset.card_image_of_injective _ basisRow_injective]
  simp

theorem bundleDictionary_card (j : Fin n) : (bundleDictionary (F := F) j).card = 2^(n-1)-1 := by
  classical
  rw [bundleDictionary, Finset.card_image_of_injective _ gainBundleRow_injective,
    Finset.card_erase_of_mem (by simp), Finset.card_powerset]
  simp

theorem singleton_fixed_dimension (D : Data n F) (τ : Ori) (K : Nat)
    (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ singletonDictionary st.target)
    (hne : nonemptyKnots D)
    (hh : ∃ α, fixedAt D τ (K+1) α) (hl : ¬∃ α, fixedAt D τ K α) : K+3 ≤ n := by
  obtain ⟨st, hst, _, hc, _⟩ := fixed_dictionary_dimension D τ K
    (fun st => singletonDictionary st.target) hC hne hh hl
  rw [singletonDictionary_card] at hc
  have ht := st.target.isLt
  omega

theorem singleton_common_dimension (D : Data n F) (K : Nat)
    (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ singletonDictionary st.target)
    (hne : nonemptyKnots D)
    (hh : ∃ α, commonAt D (K+1) α) (hl : ¬∃ α, commonAt D K α) : K+3 ≤ n := by
  obtain ⟨st, hst, _, hc, _⟩ := common_dictionary_dimension D K
    (fun st => singletonDictionary st.target) hC hne hh hl
  rw [singletonDictionary_card] at hc
  have ht := st.target.isLt
  omega

theorem singleton_free_dimension (D : Data n F) (K : Nat)
    (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ singletonDictionary st.target)
    (hne : nonemptyKnots D)
    (hh : ∃ α, freeAt D (K+1) α) (hl : ¬∃ α, freeAt D K α) : K+3 ≤ n := by
  obtain ⟨st, hst, _, hc, _⟩ := free_dictionary_dimension D K
    (fun st => singletonDictionary st.target) hC hne hh hl
  rw [singletonDictionary_card] at hc
  have ht := st.target.isLt
  omega

theorem bundle_common_dimension (D : Data n F) (K : Nat)
    (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ bundleDictionary st.target)
    (hne : nonemptyKnots D)
    (hh : ∃ α, commonAt D (K+1) α) (hl : ¬∃ α, commonAt D K α) :
    K+3 ≤ 2^(n-1) ∧ 1 + Nat.clog 2 (K+3) ≤ n := by
  obtain ⟨st, hst, _, hc, _⟩ := common_dictionary_dimension D K
    (fun st => bundleDictionary st.target) hC hne hh hl
  rw [bundleDictionary_card] at hc
  have ht := st.target.isLt
  have hp : 0 < 2^(n-1) := pow_pos (by decide) _
  have hpow : K+3 ≤ 2^(n-1) := by omega
  have hlog := Nat.clog_le_of_le_pow hpow
  exact ⟨hpow, by omega⟩

theorem bundle_fixed_dimension (D : Data n F) (τ : Ori) (K : Nat)
    (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ bundleDictionary st.target)
    (hne : nonemptyKnots D)
    (hh : ∃ α, fixedAt D τ (K+1) α) (hl : ¬∃ α, fixedAt D τ K α) :
    K+3 ≤ 2^(n-1) ∧ 1 + Nat.clog 2 (K+3) ≤ n := by
  obtain ⟨st, _, _, hc, _⟩ := fixed_dictionary_dimension D τ K
    (fun st => bundleDictionary st.target) hC hne hh hl
  rw [bundleDictionary_card] at hc
  have ht := st.target.isLt
  have hp : 0 < 2^(n-1) := pow_pos (by decide) _
  have hpow : K+3 ≤ 2^(n-1) := by omega
  have hlog := Nat.clog_le_of_le_pow hpow
  exact ⟨hpow, by omega⟩

theorem bundle_free_dimension (D : Data n F) (K : Nat)
    (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ bundleDictionary st.target)
    (hne : nonemptyKnots D)
    (hh : ∃ α, freeAt D (K+1) α) (hl : ¬∃ α, freeAt D K α) :
    K+3 ≤ 2^(n-1) ∧ 1 + Nat.clog 2 (K+3) ≤ n := by
  obtain ⟨st, _, _, hc, _⟩ := free_dictionary_dimension D K
    (fun st => bundleDictionary st.target) hC hne hh hl
  rw [bundleDictionary_card] at hc
  have ht := st.target.isLt
  have hp : 0 < 2^(n-1) := pow_pos (by decide) _
  have hpow : K+3 ≤ 2^(n-1) := by omega
  have hlog := Nat.clog_le_of_le_pow hpow
  exact ⟨hpow, by omega⟩

end Kodd
