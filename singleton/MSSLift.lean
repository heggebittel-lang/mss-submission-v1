import Kodd.CastData
import Kodd.OrderedSupportCast
import Kodd.OpenAttainment
import Mathlib.Algebra.Order.Field.Subfield

set_option autoImplicit false

namespace Kodd.Lift

open scoped BigOperators

variable {n K : ℕ}
variable {F G H : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field G] [LinearOrder G] [IsStrictOrderedRing G] [Field H]

def mapFieldGain (f : F →+* G) (α : Row n F) : Row n G := fun i => f (α i)

def mapFieldKnot (f : F →+* G) (k : Knot n F) : Knot n G :=
  ⟨f k.threshold,mapFieldGain f k.rep,k.sources.map (mapFieldGain f)⟩

def mapFieldStar (f : F →+* G) (st : Star n F) : Star n G :=
  ⟨st.target,st.knots.map (mapFieldKnot f)⟩

def mapFieldData (f : F →+* G) (D : Data n F) : Data n G :=
  ⟨D.stars.map (mapFieldStar f)⟩

omit [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder G] [IsStrictOrderedRing G] in
private theorem mapped_eval (f : F →+* G) (r α : Row n F) :
    rowEval (mapFieldGain f r) (mapFieldGain f α) = f (rowEval r α) := by
  simp only [rowEval,mapFieldGain,map_sum,map_mul]

omit [IsStrictOrderedRing F] [IsStrictOrderedRing G] in
private theorem mapped_order (f : F →+* G) (hf : StrictMono f) (x : F) (xs : List F) :
    increasingFrom (f x) (xs.map f) ↔ increasingFrom x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,increasingFrom,hf.lt_iff_lt,ih]

omit [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder G] [IsStrictOrderedRing G] in
private theorem mapped_secants (f : F →+* G) (α : Row n F) (b x : F) (ks : List (Knot n F)) :
    secantsFrom (mapFieldGain f α) (f b) (f x) (ks.map (mapFieldKnot f)) =
      (secantsFrom α b x ks).map f := by
  induction ks generalizing b x with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,secantsFrom,mapFieldKnot,mapped_eval,map_div₀,map_sub,ih]

omit [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder G] [IsStrictOrderedRing G] in
private theorem mapped_differences (f : F →+* G) (x : F) (xs : List F) :
    differences (f x) (xs.map f) = (differences x xs).map f := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,differences,map_sub,ih]

omit [IsStrictOrderedRing F] [IsStrictOrderedRing G] in
private theorem mapped_completion (f : F →+* G) (hf : StrictMono f) (xs : List F) (ss : List Ori) :
    compatibleCompletion (xs.map f) ss ↔ compatibleCompletion xs ss := by
  have hcompat (s : Ori) (x : F) : compatibleEntry (f x) s ↔ compatibleEntry x s := by
    cases s <;> simp only [compatibleEntry,← f.map_zero,hf.le_iff_le]
  unfold compatibleCompletion
  induction xs generalizing ss with
  | nil => cases ss <;> simp
  | cons x xs ih =>
    cases ss with
    | nil => simp
    | cons s ss =>
      simp only [List.map_cons,List.forall₂_cons,hcompat,ih]

omit [IsStrictOrderedRing F] [IsStrictOrderedRing G] in
theorem mapFieldData_fixed (f : F →+* G) (hf : StrictMono f) (D : Data n F)
    (τ : Ori) (K : ℕ) (α : Row n F) :
    fixedAt (mapFieldData f D) τ K (mapFieldGain f α) ↔ fixedAt D τ K α := by
  have hpos (i : Fin n) : 0 < mapFieldGain f α i ↔ 0 < α i := by
    change (0 : G) < f (α i) ↔ 0 < α i
    rw [← f.map_zero,hf.lt_iff_lt]
  have ht (st : Star n F) : ties (mapFieldStar f st) (mapFieldGain f α) ↔ ties st α := by
    simp only [ties,mapFieldStar,List.forall_mem_map,mapFieldKnot,mapped_eval,hf.injective.eq_iff]
  have ho (st : Star n F) :
      increasingFrom 0 (gainValues (mapFieldStar f st) (mapFieldGain f α)) ↔
        increasingFrom 0 (gainValues st α) := by
    have hg : gainValues (mapFieldStar f st) (mapFieldGain f α) = (gainValues st α).map f := by
      simp only [gainValues,mapFieldStar,mapFieldKnot,List.map_map,Function.comp_def,mapped_eval]
    rw [hg,← f.map_zero,mapped_order f hf]
  have hr (st : Star n F) : reversalAtMost τ K (curvature (mapFieldStar f st) (mapFieldGain f α)) ↔
      reversalAtMost τ K (curvature st α) := by
    have hd : curvature (mapFieldStar f st) (mapFieldGain f α) = (curvature st α).map f := by
      simp only [curvature,mapFieldStar,mapFieldGain,← f.map_zero,mapped_secants,mapped_differences]
    simp only [hd,reversalAtMost,mapped_completion f hf]
  simp only [fixedAt,base,mapFieldData,List.forall_mem_map,hpos,ht,ho,hr]

omit [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder G] [IsStrictOrderedRing G] in
theorem mapFieldData_queryCount (f : F →+* G) (D : Data n F) :
    (mapFieldData f D).queryCount = D.queryCount := by
  simp only [Data.queryCount,mapFieldData,Star.queryCount,mapFieldStar,mapFieldKnot,
    List.map_map,Function.comp_def,List.length_map]
  rfl

omit [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder G] [IsStrictOrderedRing G] in
private theorem mapFieldData_comp (f : F →+* G) (g : G →+* H) (D : Data n F) :
    mapFieldData g (mapFieldData f D) = mapFieldData (g.comp f) D := by
  simp only [mapFieldData,mapFieldStar,mapFieldKnot,List.map_map,Function.comp_def]
  rfl

noncomputable def subfieldReport (S : Subfield ℝ) (D : Data n ℚ) : Data n S :=
  mapFieldData (Rat.castHom S) D

/-- Rational input data have the same fixed-sign existence tests in any
    real subfield containing the rational scalars. -/
theorem subfield_fixed_nonempty_iff_rat (S : Subfield ℝ) (D : Data n ℚ) (τ : Ori) (K : ℕ) :
    (∃ x : Row n S, fixedAt (subfieldReport S D) τ K x) ↔ ∃ q, fixedAt D τ K q := by
  constructor
  · rintro ⟨x,hx⟩
    have hcast : StrictMono S.subtype := fun _ _ h => h
    have h := (mapFieldData_fixed S.subtype hcast (subfieldReport S D) τ K x).mpr hx
    have hc : S.subtype.comp (Rat.castHom S) = Rat.castHom ℝ := by
      apply RingHom.ext
      intro q
      change S.subtype (q : S) = (q : ℝ)
      exact map_ratCast S.subtype q
    rw [show mapFieldData S.subtype (subfieldReport S D) = D.castReal by
      rw [subfieldReport,mapFieldData_comp,hc]; rfl] at h
    exact (fixed_real_nonempty_iff_rat D τ K).mp ⟨_,h⟩
  · rintro ⟨q,hq⟩
    have hc : StrictMono (Rat.castHom S) := Rat.cast_strictMono
    exact ⟨mapFieldGain (Rat.castHom S) q,(mapFieldData_fixed _ hc D τ K q).mpr hq⟩

end Kodd.Lift
namespace Kodd.OrderedReport
open Kodd.Lift
variable {n : ℕ} (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
def ofRatKnot (k : KnotClass n ℚ) : KnotClass n F :=
  ⟨(k.threshold:F),k.sources,k.rep,k.rep_mem,by exact_mod_cast k.threshold_pos⟩

def ofRatStar (st : StarSpec n ℚ) : StarSpec n F where
  target := st.target
  knots := st.knots.map (ofRatKnot F)
  threshold_strict := by
    rw [List.pairwise_map]
    exact st.threshold_strict.imp (fun h => Rat.cast_strictMono h)
  source_disjoint := by
    simpa only [List.pairwise_map,ofRatKnot] using st.source_disjoint
  nonself := by
    intro k hk i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
    exact st.nonself c hc i hi

def ofRat (D : Dataset n ℚ) : Dataset n F where
  stars := D.stars.map (ofRatStar F)
  targets_nodup := by
    simpa only [List.map_map,Function.comp_def,ofRatStar] using D.targets_nodup

private theorem rat_basisRow (i : Fin n) :
    mapFieldGain (Rat.castHom F) (basisRow i) = basisRow i := by
  funext j
  by_cases h : j = i <;> simp [mapFieldGain,basisRow,h]

private theorem fromRatKnot_data (k : KnotClass n ℚ) :
    (ofRatKnot F k).toKnot = mapFieldKnot (Rat.castHom F) (KnotClass.toKnot k) := by
  simp only [KnotClass.toKnot,ofRatKnot,mapFieldKnot,rat_basisRow,List.map_map,Function.comp_def]
  rfl

theorem ofRat_data (D : Dataset n ℚ) :
    (ofRat F D).toData = mapFieldData (Rat.castHom F) (Dataset.toData D) := by
  simp only [Dataset.toData,ofRat,mapFieldData,List.map_map,Function.comp_def,
    StarSpec.toStar,ofRatStar,mapFieldStar,fromRatKnot_data]

theorem ofRat_count (D : Dataset n ℚ) :
    (ofRat F D).queryCount = D.queryCount := by
  rw [← data_queryCount,ofRat_data,mapFieldData_queryCount,data_queryCount]

theorem ofRat_subfield_fixedFits (S : Subfield ℝ) (D : Dataset n ℚ)
    (τ : Ori) (L : ℕ) :
    (ofRat S D).FixedFits τ L ↔ D.FixedFits τ L := by
  rw [Dataset.FixedFits,ofRat_data,Dataset.FixedFits]
  exact subfield_fixed_nonempty_iff_rat S (Dataset.toData D) τ L

end Kodd.OrderedReport
