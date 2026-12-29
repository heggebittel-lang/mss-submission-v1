import Kodd.BehaviorCompletion
import Kodd.ZeroBudget
import JetLegacy.EndpointEquivalence

set_option autoImplicit false

open FinitePrecision

namespace Kodd

variable {n : ℕ}

def orientationWeight : Ori → ℝ
  | .plus => 1
  | .minus => -1

theorem orientationWeight_entry (τ : Ori) (x : ℝ) :
    compatibleEntry x τ ↔ 0 ≤ orientationWeight τ*x := by
  cases τ <;> simp [orientationWeight,compatibleEntry]

private theorem orientedSecantRows (τ : Ori) (α : Row n ℝ)
    (b v s : ℝ) (ks : List (Knot n ℝ))
    (ho : increasingFrom b (ks.map Knot.threshold)) :
    RowsFrom b (orientationWeight τ*v) (orientationWeight τ*s)
      (ks.map fun k => (k.threshold,orientationWeight τ*rowEval k.rep α)) ↔
      ∀ d ∈ differences s (secantsFrom α b v ks), compatibleEntry d τ := by
  induction ks generalizing b v s with
  | nil => simp [RowsFrom,secantsFrom,differences]
  | cons k ks ih =>
    let w := orientationWeight τ
    let t := (rowEval k.rep α-v)/(k.threshold-b)
    have hp : 0 < k.threshold-b := sub_pos.mpr ho.1
    have hsec : (w*rowEval k.rep α-w*v)/(k.threshold-b) = w*t := by
      rw [← mul_sub,mul_div_assoc]
    have hrow : w*s*(k.threshold-b) ≤ w*rowEval k.rep α-w*v ↔ compatibleEntry (t-s) τ := by
      rw [orientationWeight_entry]
      change _ ↔ 0 ≤ w*(t-s)
      rw [show w*(t-s) = w*t-w*s from mul_sub _ _ _,sub_nonneg,← hsec,le_div_iff₀ hp]
    simp only [List.map_cons,RowsFrom,ho.1,true_and,secantsFrom,differences,List.forall_mem_cons]
    change (w*s*(k.threshold-b) ≤ w*rowEval k.rep α-w*v ∧
      RowsFrom k.threshold (w*rowEval k.rep α) ((w*rowEval k.rep α-w*v)/(k.threshold-b)) _) ↔
      (compatibleEntry (t-s) τ ∧ _)
    rw [hsec]
    exact and_congr hrow (ih k.threshold (rowEval k.rep α) t ho.2)

theorem zeroStar_iff_orientedRows (τ : Ori) (α : Row n ℝ) (st : Star n ℝ)
    (ho : increasingFrom 0 (st.knots.map Knot.threshold)) :
    reversalAtMost τ 0 (curvature st α) ↔
    RowsFrom 0 0 (orientationWeight τ*α st.target)
      (st.knots.map fun k => (k.threshold,orientationWeight τ*rowEval k.rep α)) := by
  rw [reversal_zero_iff,curvature]
  simpa only [mul_zero] using (orientedSecantRows τ α 0 0 (α st.target) st.knots ho).symm

theorem singleton_losses_values {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e}
    {α : Row n ℝ} (hbase : base (singletonData E a ha) α)
    (L : Fin n → ℝ → ℝ) (h : ∀ st ∈ (singletonData E a ha).stars,
      ∀ k ∈ st.knots, L st.target k.threshold = rowEval k.rep α) :
    ∀ e ∈ E, L (arcTarget e) (a e) = α (arcSource e) := by
  intro e he
  obtain ⟨st,hs,k,hk,hj,ht,hsrc⟩ := singletonData_observes E a ha e he
  have htied := (hbase.2 st hs).1 k hk _ hsrc
  rw [rowEval_basis] at htied
  rw [← hj,← ht,h st hs k hk,← htied]

theorem singleton_zero_signed_curves {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e} {τ : Ori}
    {α : Row n ℝ} (h : fixedAt (singletonData E a ha) τ 0 α) :
    ∃ F : ∀ j, LossCurve (orientationWeight τ*α j),
      ∀ e ∈ E, (F (arcTarget e)).val (a e) = orientationWeight τ*α (arcSource e) := by
  let Q := singletonQueries E a ha
  let A := groupStar Q
  have hA (j : Fin n) : A j ∈ (singletonData E a ha).stars := groupStar_mem Q j
  have hF (j : Fin n) := finite_rows_interpolant
    ((zeroStar_iff_orientedRows τ α (A j)
      (normalizedBundleData_ordered Q _ (hA j))).mp (h.2 _ (hA j)))
  choose F hf using hF
  refine ⟨F,?_⟩
  intro e he
  obtain ⟨st,hs,k,hk,hj,ht,hsrc⟩ := singletonData_observes E a ha e he
  have hst : st = A (arcTarget e) := (eq_groupStar_of_mem Q st hs).trans (congrArg A hj)
  have htied := (h.1.2 st hs).1 k hk _ hsrc
  rw [rowEval_basis] at htied
  rw [hst] at hk
  rw [← ht,htied]
  exact hf _ _ (List.mem_map.mpr ⟨k,hk,rfl⟩)

theorem orderedFrom_of_increasingFrom {b : ℝ} {xs : List ℝ}
    (h : increasingFrom b xs) : OrderedFrom b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons t ts ih => exact ⟨h.1,ih h.2⟩

/-- Coarsening the recorded grid preserves either zero-switch orientation,
    with the original gains. The signed convex models encode both directions. -/
theorem singleton_restrict_zero {E G : Finset (CompensationArc n)} (hEG : E ⊆ G)
    {a b : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e} {hb : ∀ e ∈ G, 0 < b e}
    (hab : ∀ e ∈ E, b e = a e) {τ : Ori} {α : Row n ℝ}
    (h : fixedAt (singletonData G b hb) τ 0 α) : fixedAt (singletonData E a ha) τ 0 α := by
  let Q := singletonQueries G b hb
  let P := singletonQueries E a ha
  obtain ⟨L,hL,hobs⟩ := shared_losses_exist _ α h.1 (normalizedBundleData_ordered Q)
    (normalizedBundleData_unique Q)
  have hvals := singleton_losses_values h.1 L hobs
  obtain ⟨F,hF⟩ := singleton_zero_signed_curves h
  refine ⟨singleton_base_of_losses E a ha α h.1.1 L
    (fun j => ⟨(hL j).1,(hL j).2.1,(hL j).2.2.1⟩)
    (fun e he => (hab e he) ▸ hvals e (hEG he)),?_⟩
  intro st hs
  have ho := normalizedBundleData_ordered P st hs
  apply (zeroStar_iff_orientedRows τ α st ho).mpr
  have hmatch (k : Knot n ℝ) (hk : k ∈ st.knots) :
      (F st.target).val k.threshold = orientationWeight τ*rowEval k.rep α := by
    obtain ⟨e,he,hj,ht,hr⟩ := singletonData_source_of_rep E a ha st hs k hk
    rw [hj,ht,← hab e he,hr,rowEval_basis]
    exact hF e (hEG he)
  let f := (F st.target).val
  have h0 : f 0 = 0 := lossCurve_zero (F st.target)
  have hh := (increasingFrom_iff 0 _).mp ho
  have hr := convex_sample_rows (F st.target).convex (s := orientationWeight τ*α st.target)
    (orderedFrom_of_increasingFrom ho) (fun t ht => (F st.target).lower 0 t (hh.1 t ht).le)
  change RowsFrom 0 (f 0) _ _ at hr
  rw [h0,List.map_map] at hr
  convert hr using 1
  apply List.map_congr_left
  intro k hk
  exact Prod.ext rfl (hmatch k hk).symm

theorem projected_zero_iff_local {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e} {τ : Ori} :
    projectsComplete E a τ 0 ↔ singletonFeasible E a ha τ 0 := by
  constructor
  · rintro ⟨b,hb,hab,α,hα⟩
    exact ⟨α,singleton_restrict_zero (Finset.subset_univ E) hab hα⟩
  · exact singletonFeasible_projectsComplete

theorem singleton_plus_zero_arc {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e}
    {α : Row n ℝ} (h : fixedAt (singletonData E a ha) .plus 0 α)
    {e : CompensationArc n} (he : e ∈ E) :
    α (arcTarget e)*a e ≤ α (arcSource e) := by
  obtain ⟨F,hF⟩ := singleton_zero_signed_curves h
  have hh := (F (arcTarget e)).lower 0 (a e) (ha e he).le
  have hv := hF e he
  simpa only [orientationWeight,one_mul,sub_zero,lossCurve_zero,hv] using hh

theorem singleton_minus_zero_arc {E : Finset (CompensationArc n)}
    {a : CompensationArc n → ℝ} {ha : ∀ e ∈ E, 0 < a e}
    {α : Row n ℝ} (h : fixedAt (singletonData E a ha) .minus 0 α)
    {e : CompensationArc n} (he : e ∈ E) :
    α (arcSource e) ≤ α (arcTarget e)*a e := by
  obtain ⟨F,hF⟩ := singleton_zero_signed_curves h
  have hh := (F (arcTarget e)).lower 0 (a e) (ha e he).le
  have hv := hF e he
  simp only [sub_zero,lossCurve_zero,hv,orientationWeight,neg_mul,one_mul,neg_le_neg_iff] at hh
  exact hh

end Kodd
