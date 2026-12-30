import Kodd.OrderedReport
import Kodd.BehaviorReports
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

namespace Kodd.OrderedReport

open scoped BigOperators

/-- The coordinates index distinct legal singleton queries on a fixed support. -/
structure Support (n : ℕ) (ι : Type*) where
  arc : ι ↪ CompensationArc n

variable {n : ℕ} {ι : Type*}

def Support.source (S : Support n ι) (e : ι) : Fin n := arcSource (S.arc e)
def Support.target (S : Support n ι) (e : ι) : Fin n := arcTarget (S.arc e)

theorem Support.nonself (S : Support n ι) (e : ι) : S.source e ≠ S.target e :=
  arc_nonself (S.arc e)

theorem Support.eq_of_endpoints (S : Support n ι) {e f : ι}
    (hs : S.source e = S.source f) (ht : S.target e = S.target f) : e = f :=
  S.arc.injective (Subtype.ext (Prod.ext hs ht))

variable [Fintype ι] {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

noncomputable def Support.incoming (S : Support n ι) (j : Fin n) : Finset ι :=
  Finset.univ.filter fun e => S.target e = j

@[simp] theorem Support.mem_incoming (S : Support n ι) (j : Fin n) (e : ι) :
    e ∈ S.incoming j ↔ S.target e = j := by simp [Support.incoming]

noncomputable def Support.keys (S : Support n ι) (a : ι → F) (j : Fin n) : List F := by
  classical
  exact ((S.incoming j).image a).sort

omit [Field F] [IsStrictOrderedRing F] in
theorem Support.mem_keys (S : Support n ι) (a : ι → F) (j : Fin n) (b : F) :
    b ∈ S.keys a j ↔ ∃ e, S.target e = j ∧ a e = b := by
  classical
  simp [Support.keys]

noncomputable def Support.bucket (S : Support n ι) (a : ι → F) (j : Fin n) (b : F) :
    Finset (Fin n) := by
  classical
  exact ((S.incoming j).filter fun e => a e = b).image S.source

omit [Field F] [IsStrictOrderedRing F] in
theorem Support.mem_bucket (S : Support n ι) (a : ι → F) (j : Fin n) (b : F) (i : Fin n) :
    i ∈ S.bucket a j b ↔ ∃ e, S.target e = j ∧ a e = b ∧ S.source e = i := by
  classical
  simp only [Support.bucket,Finset.mem_image,Finset.mem_filter,Support.mem_incoming,and_assoc]

omit [Field F] [IsStrictOrderedRing F] in
theorem Support.bucket_nonempty (S : Support n ι) (a : ι → F) (j : Fin n) (b : F)
    (hb : b ∈ S.keys a j) : (S.bucket a j b).Nonempty := by
  obtain ⟨e,he,hr⟩ := (S.mem_keys a j b).mp hb
  exact ⟨S.source e,(S.mem_bucket a j b _).mpr ⟨e,he,hr,rfl⟩⟩

noncomputable def Support.knot (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e)
    (j : Fin n) (b : F) (hb : b ∈ S.keys a j) : KnotClass n F where
  threshold := b
  sources := S.bucket a j b
  rep := (S.bucket a j b).min' (S.bucket_nonempty a j b hb)
  rep_mem := Finset.min'_mem _ _
  threshold_pos := by
    obtain ⟨e,_,rfl⟩ := (S.mem_keys a j b).mp hb
    exact ha e

noncomputable def Support.knots (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e)
    (j : Fin n) : List (KnotClass n F) :=
  (S.keys a j).attach.map fun b => S.knot a ha j b.val b.property

omit [IsStrictOrderedRing F] in
theorem Support.thresholds (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e) (j : Fin n) :
    (S.knots a ha j).map KnotClass.threshold = S.keys a j := by
  simp [Support.knots,Support.knot]

omit [IsStrictOrderedRing F] in
theorem Support.sources (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e)
    (j : Fin n) (k : KnotClass n F) (hk : k ∈ S.knots a ha j) (i : Fin n) :
    i ∈ k.sources ↔ ∃ e, S.target e = j ∧ a e = k.threshold ∧ S.source e = i := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
  exact S.mem_bucket a j _ i

omit [IsStrictOrderedRing F] in
theorem Support.observes (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e) (e : ι) :
    ∃ k ∈ S.knots a ha (S.target e), S.source e ∈ k.sources ∧ k.threshold = a e := by
  have hb := (S.mem_keys a (S.target e) (a e)).mpr ⟨e,rfl,rfl⟩
  refine ⟨S.knot a ha _ _ hb,List.mem_map.mpr ⟨⟨_,hb⟩,by simp,rfl⟩,?_,rfl⟩
  exact (S.mem_bucket a _ _ _).mpr ⟨e,rfl,rfl,rfl⟩

noncomputable def Support.star (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e)
    (j : Fin n) : StarSpec n F where
  target := j
  knots := S.knots a ha j
  threshold_strict := by
    classical
    rw [← List.pairwise_map, S.thresholds a ha j]
    exact List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  source_disjoint := by
    classical
    have ho : (S.knots a ha j).Pairwise (fun k p => k.threshold < p.threshold) := by
      rw [← List.pairwise_map, S.thresholds a ha j]
      exact List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
    apply ho.imp_of_mem
    intro k p hk hp hlt
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨e,he,heb,hei⟩ := (S.sources a ha j k hk i).mp hi
    obtain ⟨f,hf,hfb,hfi⟩ := (S.sources a ha j p hp i).mp hi'
    have hef := S.eq_of_endpoints (hei.trans hfi.symm) (he.trans hf.symm)
    exact hlt.ne (heb.symm.trans ((congrArg a hef).trans hfb))
  nonself := by
    intro k hk i hi
    obtain ⟨e,he,_,hei⟩ := (S.sources a ha j k hk i).mp hi
    simpa only [he,hei] using S.nonself e

noncomputable def Support.normalize (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e) :
    Dataset n F where
  stars := (List.finRange n).map (S.star a ha)
  targets_nodup := by
    simpa [List.map_map,Function.comp_def,Support.star] using List.nodup_finRange n

omit [IsStrictOrderedRing F] in
theorem Support.star_mem (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e) (j : Fin n) :
    S.star a ha j ∈ (S.normalize a ha).stars :=
  List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩

private theorem sum_sort_map {A : Type*} [LinearOrder A] (s : Finset A) (f : A → ℕ) :
    ((s.sort).map f).sum = ∑ a ∈ s, f a := by
  change ((↑((s.sort).map f) : Multiset ℕ)).sum = _
  rw [← Multiset.map_coe,Finset.sort_eq]
  rfl

omit [IsStrictOrderedRing F] in
theorem Support.star_count (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e) (j : Fin n) :
    (S.star a ha j).queryCount = (S.incoming j).card := by
  classical
  have hb (b : F) : (S.bucket a j b).card = ((S.incoming j).filter (fun e => a e = b)).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf hs
    rw [Finset.mem_coe,Finset.mem_filter,S.mem_incoming] at he hf
    exact S.eq_of_endpoints hs (he.1.trans hf.1.symm)
  change (((S.keys a j).attach.map (fun b => S.knot a ha j b.val b.property)).map
    (fun k => k.sources.card)).sum = _
  simp only [List.map_map,Function.comp_def,Support.knot,hb]
  let c (b : F) := ((S.incoming j).filter (fun e => a e = b)).card
  change (((S.keys a j).attach.map (fun b => c b.val)).sum) = _
  rw [show ((S.keys a j).attach.map (fun b => c b.val)) = (S.keys a j).map c from List.attach_map_val,
    Support.keys,sum_sort_map]
  exact (Finset.card_eq_sum_card_image a (S.incoming j)).symm

omit [IsStrictOrderedRing F] in
theorem Support.queryCount (S : Support n ι) (a : ι → F) (ha : ∀ e, 0 < a e) :
    (S.normalize a ha).queryCount = Fintype.card ι := by
  classical
  change (((List.finRange n).map (S.star a ha)).map StarSpec.queryCount).sum = _
  simp only [List.map_map,Function.comp_def,S.star_count]
  have hlist : List.finRange n = (Finset.univ : Finset (Fin n)).sort := by
    apply List.SortedLT.eq_of_mem_iff
    · exact List.sortedLT_finRange n
    · exact Finset.sortedLT_sort _
    · simp
  rw [hlist,sum_sort_map]
  simpa only [Support.incoming,Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := S.target) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

end Kodd.OrderedReport
