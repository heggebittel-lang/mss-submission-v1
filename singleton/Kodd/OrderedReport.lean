import Kodd.DictionaryCounting
import Kodd.Saturation
import Kodd.OrderedGains

set_option autoImplicit false

namespace Kodd.OrderedReport

/-- One observed threshold. The set of physical sources counts all tied
    questions. The representative is used only to read the common height. -/
structure KnotClass (n : ℕ) (F : Type*) [Zero F] [LT F] where
  threshold : F
  sources : Finset (Fin n)
  rep : Fin n
  rep_mem : rep ∈ sources
  threshold_pos : 0 < threshold

structure StarSpec (n : ℕ) (F : Type*) [Zero F] [LT F] where
  target : Fin n
  knots : List (KnotClass n F)
  threshold_strict : knots.Pairwise fun a b => a.threshold < b.threshold
  source_disjoint : knots.Pairwise fun a b => Disjoint a.sources b.sources
  nonself : ∀ k ∈ knots, ∀ i ∈ k.sources, i ≠ target

/-- Legal normalized singleton-source data. In a star equal thresholds are
    already bucketed, since the knot list is strictly increasing. -/
structure Dataset (n : ℕ) (F : Type*) [Zero F] [LT F] where
  stars : List (StarSpec n F)
  targets_nodup : (stars.map StarSpec.target).Nodup

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def StarSpec.queryCount (st : StarSpec n F) : ℕ :=
  (st.knots.map fun k => k.sources.card).sum

def Dataset.queryCount (D : Dataset n F) : ℕ :=
  (D.stars.map StarSpec.queryCount).sum

noncomputable def KnotClass.toKnot (c : KnotClass n F) : Knot n F :=
  ⟨c.threshold, basisRow c.rep, c.sources.toList.map basisRow⟩

noncomputable def StarSpec.toStar (st : StarSpec n F) : Star n F :=
  ⟨st.target, st.knots.map KnotClass.toKnot⟩

noncomputable def Dataset.toData (D : Dataset n F) : Data n F :=
  ⟨D.stars.map StarSpec.toStar⟩

def Dataset.FixedFits (D : Dataset n F) (τ : Ori) (K : ℕ) : Prop :=
  ∃ α : Row n F, fixedAt D.toData τ K α

def Dataset.CommonFits (D : Dataset n F) (K : ℕ) : Prop :=
  ∃ α : Row n F, commonAt D.toData K α

omit [IsStrictOrderedRing F] in
theorem commonFits_iff (D : Dataset n F) (K : ℕ) :
    D.CommonFits K ↔ D.FixedFits .plus K ∨ D.FixedFits .minus K := by
  simp only [Dataset.CommonFits,Dataset.FixedFits,commonAt,exists_or]

omit [IsStrictOrderedRing F] in
@[simp] theorem data_queryCount (D : Dataset n F) :
    D.toData.queryCount = D.queryCount := by
  simp [Dataset.toData,Dataset.queryCount,StarSpec.toStar,
    KnotClass.toKnot,Data.queryCount,Star.queryCount,List.map_map,Function.comp_def]
  rfl

omit [IsStrictOrderedRing F] in
@[simp] theorem ordered_gains (st : StarSpec n F) (α : Row n F) :
    gainValues st.toStar α = st.knots.map (fun k => α k.rep) := by
  simp [gainValues,StarSpec.toStar,KnotClass.toKnot,List.map_map,Function.comp_def]

omit [IsStrictOrderedRing F] in
theorem exact_ties (st : StarSpec n F) (α : Row n F) :
    ties st.toStar α ↔ ∀ k ∈ st.knots, ∀ i ∈ k.sources, α i = α k.rep := by
  simp only [ties,StarSpec.toStar,List.forall_mem_map,KnotClass.toKnot,rowEval_basis,Finset.mem_toList]

omit [IsStrictOrderedRing F] in
theorem singleton_dictionary (D : Dataset n F) :
    ∀ st ∈ D.toData.stars, ∀ k ∈ st.knots, k.rep ∈ singletonDictionary st.target := by
  classical
  intro st hs k hk
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hs
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
  exact Finset.mem_image.mpr
    ⟨c.rep,Finset.mem_erase.mpr ⟨s.nonself c hc c.rep c.rep_mem,Finset.mem_univ _⟩,rfl⟩

theorem low_dimension_fixedAt (D : Dataset n F) (τ : Ori) (K : ℕ) (hn : n ≤ K+2)
    (α : Row n F) : fixedAt D.toData τ (K+1) α ↔ fixedAt D.toData τ K α := by
  constructor
  · intro h
    refine ⟨h.1,fun st hs => ?_⟩
    have hd := depth_le_dictionary_card st α (h.1.2 _ hs).2 _ (singleton_dictionary D st hs)
    rw [singletonDictionary_card] at hd
    exact tighten_of_length_le τ K _ (h.2 st hs) (by rw [curvature_length]; omega)
  · intro h
    exact ⟨h.1,fun st hs => reversal_mono (by omega) (h.2 st hs)⟩

theorem low_dimension_commonAt (D : Dataset n F) (K : ℕ) (hn : n ≤ K+2)
    (α : Row n F) : commonAt D.toData (K+1) α ↔ commonAt D.toData K α := by
  simp only [commonAt, low_dimension_fixedAt D _ K hn α]

end Kodd.OrderedReport
