import Kodd.OrderedSupport
import Kodd.CastData

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {ι : Type*} [Fintype ι]

private theorem keys_cast (S : Support n ι) (a : ι → ℚ) (j : Fin n) :
    S.keys (fun e => (a e:ℝ)) j = (S.keys a j).map ((↑) : ℚ → ℝ) := by
  classical
  have hlo : (S.keys (fun e => (a e:ℝ)) j).SortedLT := Finset.sortedLT_sort _
  have hro : (S.keys a j).SortedLT := Finset.sortedLT_sort _
  have hro' : ((S.keys a j).map ((↑) : ℚ → ℝ)).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact (List.sortedLT_iff_pairwise.mp hro).imp (fun h => Rat.cast_strictMono h)
  apply hlo.eq_of_mem_iff hro'
  intro b
  constructor
  · intro hb
    obtain ⟨e,hj,rfl⟩ := (S.mem_keys _ j b).mp hb
    exact List.mem_map.mpr ⟨a e,(S.mem_keys a j (a e)).mpr ⟨e,hj,rfl⟩,rfl⟩
  · intro hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨e,hj,he⟩ := (S.mem_keys a j q).mp hq
    exact (S.mem_keys _ j (q:ℝ)).mpr ⟨e,hj,congrArg (fun t : ℚ => (t:ℝ)) he⟩

private theorem bucket_cast (S : Support n ι) (a : ι → ℚ) (j : Fin n) (b : ℚ) :
    S.bucket (fun e => (a e:ℝ)) j (b:ℝ) = S.bucket a j b := by
  ext i
  simp only [Support.mem_bucket,Rat.cast_inj]

private theorem knot_cast (S : Support n ι) (a : ι → ℚ) (ha : ∀ e, 0 < a e)
    (hr : ∀ e, 0 < (a e:ℝ)) (j : Fin n) (b : ℚ) (hb : b ∈ S.keys a j)
    (hb' : (b:ℝ) ∈ S.keys (fun e => (a e:ℝ)) j) :
    (S.knot (fun e => (a e:ℝ)) hr j (b:ℝ) hb').toKnot = (S.knot a ha j b hb).toKnot.castReal := by
  let kr := S.knot (fun e => (a e:ℝ)) hr j (b:ℝ) hb'
  let kq := S.knot a ha j b hb
  have hsrc : kr.sources = kq.sources := bucket_cast S a j b
  have hrep : kr.rep = kq.rep := by
    apply le_antisymm
    · have hmem : kq.rep ∈ kr.sources := hsrc.symm ▸ kq.rep_mem
      exact Finset.min'_le _ _ hmem
    · have hmem : kr.rep ∈ kq.sources := hsrc ▸ kr.rep_mem
      exact Finset.min'_le _ _ hmem
  change kr.toKnot = kq.toKnot.castReal
  have ht : kr.threshold = (kq.threshold:ℝ) := rfl
  simp only [KnotClass.toKnot,Knot.castReal,ht,hrep,hsrc,castVec_basisRow,List.map_map,Function.comp_def]

private theorem stars_cast (S : Support n ι) (a : ι → ℚ) (ha : ∀ e, 0 < a e)
    (hr : ∀ e, 0 < (a e:ℝ)) (j : Fin n) :
    (S.star (fun e => (a e:ℝ)) hr j).toStar = (S.star a ha j).toStar.castReal := by
  let r (k p : Knot n ℝ) := k.threshold < p.threshold
  let _ : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  let _ : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  let rs := (S.star (fun e => (a e:ℝ)) hr j).toStar.knots
  let qs := (S.star a ha j).toStar.castReal.knots
  have hl : rs.Pairwise r := by
    simpa only [rs,StarSpec.toStar,List.pairwise_map,KnotClass.toKnot,r] using
      (S.star (fun e => (a e:ℝ)) hr j).threshold_strict
  have hh : qs.Pairwise r := by
    simp only [qs,Star.castReal,StarSpec.toStar,List.pairwise_map,Knot.castReal,KnotClass.toKnot,r]
    exact (S.star a ha j).threshold_strict.imp (fun h => Rat.cast_strictMono h)
  have he : rs = qs := by
    apply hl.eq_of_mem_iff hh
    intro k
    simp only [rs,qs,Star.castReal,StarSpec.toStar,Support.star,Support.knots,List.mem_map,
      List.mem_attach,true_and]
    constructor
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      have hc : c.val ∈ (S.keys a j).map ((↑) : ℚ → ℝ) :=
        (congrArg (fun L : List ℝ => c.val ∈ L) (keys_cast S a j)).mp c.property
      obtain ⟨b,hb,heq⟩ := List.mem_map.mp hc
      have hb' : (b:ℝ) ∈ S.keys (fun e => (a e:ℝ)) j := heq.symm ▸ c.property
      refine ⟨(S.knot a ha j b hb).toKnot,⟨_,⟨⟨b,hb⟩,rfl⟩,rfl⟩,?_⟩
      have heq' : (⟨b,hb'⟩ : {x // x ∈ S.keys (fun e => (a e:ℝ)) j}) = c := Subtype.ext heq
      rw [← heq']
      exact (knot_cast S a ha hr j b hb hb').symm
    · rintro ⟨_,⟨_,⟨b,rfl⟩,rfl⟩,rfl⟩
      have hb' : (b.val:ℝ) ∈ S.keys (fun e => (a e:ℝ)) j := by
        rw [keys_cast S a j]
        exact List.mem_map.mpr ⟨b.val,b.property,rfl⟩
      exact ⟨_,⟨⟨_,hb'⟩,rfl⟩,knot_cast S a ha hr j b.val b.property hb'⟩
  exact congrArg (Star.mk j) he

/-- Casting the raw rational thresholds preserves the exact tie buckets and
    the deterministic representative in each bucket. -/
theorem normalize_cast (S : Support n ι) (a : ι → ℚ) (ha : ∀ e, 0 < a e)
    (hr : ∀ e, 0 < (a e:ℝ)) :
    (S.normalize (fun e => (a e:ℝ)) hr).toData = (S.normalize a ha).toData.castReal := by
  simp only [Dataset.toData,Support.normalize,Data.castReal,List.map_map,Function.comp_def]
  apply congrArg Data.mk
  exact List.map_congr_left fun j _ => stars_cast S a ha hr j

theorem fixedFits_cast_iff (S : Support n ι) (a : ι → ℚ) (ha : ∀ e, 0 < a e)
    (hr : ∀ e, 0 < (a e:ℝ)) (τ : Ori) (K : ℕ) :
    (S.normalize (fun e => (a e:ℝ)) hr).FixedFits τ K ↔ (S.normalize a ha).FixedFits τ K := by
  change (∃ α, fixedAt (S.normalize (fun e => (a e:ℝ)) hr).toData τ K α) ↔ _
  rw [normalize_cast S a ha hr]
  exact fixed_real_nonempty_iff_rat _ _ _

theorem commonFits_cast_iff (S : Support n ι) (a : ι → ℚ) (ha : ∀ e, 0 < a e)
    (hr : ∀ e, 0 < (a e:ℝ)) (K : ℕ) :
    (S.normalize (fun e => (a e:ℝ)) hr).CommonFits K ↔ (S.normalize a ha).CommonFits K := by
  simp only [commonFits_iff,fixedFits_cast_iff S a ha hr]

end Kodd.OrderedReport
