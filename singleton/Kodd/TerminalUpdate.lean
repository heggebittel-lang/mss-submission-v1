import Kodd.ChordUpdate

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

omit [Field F] [IsStrictOrderedRing F] in
theorem increasingFrom_replace_terminal (start a b x y : F) (pre : List F)
    (hold : increasingFrom start (pre ++ [a,b,x])) (hby : b < y) :
    increasingFrom start (pre ++ [a,b,y]) := by
  induction pre generalizing start with
  | nil => exact ⟨hold.1, hold.2.1, hby, trivial⟩
  | cons p ps ih => exact ⟨hold.1, ih p hold.2⟩

theorem internal_zero_of_terminal (α : Row n F) (start b x : F)
    (pre : List (Knot n F)) (a p k : Knot n F)
    (hap : a.threshold < p.threshold) (hpk : p.threshold < k.threshold)
    (hmean : rowEval k.rep α = terminalMean (rowEval a.rep α) (rowEval p.rep α)
      (p.threshold-a.threshold) (k.threshold-p.threshold)) :
    (0 : F) ∈ (differences start (secantsFrom α b x (pre ++ [a,p,k]))).tail := by
  induction pre generalizing start b x with
  | nil =>
    have hzero := terminalMean_zero_curvature (rowEval a.rep α) (rowEval p.rep α)
      (p.threshold-a.threshold) (k.threshold-p.threshold) (sub_pos.mpr hap) (sub_pos.mpr hpk)
    rw [← hmean] at hzero
    simp only [List.nil_append, secantsFrom, differences, List.tail_cons, List.mem_cons]
    exact Or.inr (Or.inl hzero.symm)
  | cons q qs ih =>
    have hz := ih ((rowEval q.rep α-x)/(q.threshold-b)) q.threshold (rowEval q.rep α)
    simp only [List.cons_append, secantsFrom, differences, List.tail_cons]
    exact List.mem_of_mem_tail hz

/-- Terminal smoothing uses the CURRENT penultimate gains; no earlier scalar
    mean is cached. This includes the m=3 boundary. -/
theorem terminal_mean_escape (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K : Nat) (i : Fin n) (pre : List (Knot n F)) (a p k : Knot n F)
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α)
    (hknots : st.knots = pre ++ [a,p,k]) (hkrep : k.rep = basisRow i)
    (hkeep : ∀ q ∈ pre ++ [a,p], q.rep i = 0) (htarget : st.target ≠ i)
    (hties : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r i = q.rep i)
    (hap : a.threshold < p.threshold) (hpk : p.threshold < k.threshold)
    (hdepth : st.knots.length ≤ K+2)
    (houtside : ∀ s ∈ D.stars, s ≠ st → s.knots.length ≤ K+1)
    (hunused : unusedSourceOutside D st i)
    (hmove : directionNonnegative τ (α i - terminalMean (rowEval a.rep α) (rowEval p.rep α)
      (p.threshold-a.threshold) (k.threshold-p.threshold))) :
    let v := terminalMean (rowEval a.rep α) (rowEval p.rep α)
      (p.threshold-a.threshold) (k.threshold-p.threshold)
    fixedAt D τ K (Function.update α i v) := by
  classical
  let v := terminalMean (rowEval a.rep α) (rowEval p.rep α)
    (p.threshold-a.threshold) (k.threshold-p.threshold)
  let β := Function.update α i v
  have hgain := (hhigh.1.2 st hst).2
  have hgains : gainValues st α = pre.map (fun q => rowEval q.rep α) ++
      [rowEval a.rep α, rowEval p.rep α, rowEval k.rep α] := by simp [gainValues, hknots]
  rw [hgains] at hgain
  have hinc := increasingFrom_all_lt 0 _ hgain
  have hp : 0 < rowEval p.rep α := hinc _ (by simp)
  have hafter := increasingFrom_after 0 (rowEval a.rep α)
    (pre.map (fun q => rowEval q.rep α)) [rowEval p.rep α, rowEval k.rep α] hgain
  have hapgain : rowEval a.rep α < rowEval p.rep α := hafter.1
  have hpv := terminalMean_above (rowEval a.rep α) (rowEval p.rep α)
    (p.threshold-a.threshold) (k.threshold-p.threshold) hapgain (sub_pos.mpr hap) (sub_pos.mpr hpk)
  have hv : 0 < v := hp.trans hpv
  have hpre : ∀ q ∈ pre, q.rep i = 0 := fun q hq => hkeep q (by simp [hq])
  have hakeep := hkeep a (by simp)
  have hpkeep := hkeep p (by simp)
  have hak : rowEval a.rep β = rowEval a.rep α := rowEval_update_of_unused _ _ _ _ hakeep
  have hpp : rowEval p.rep β = rowEval p.rep α := rowEval_update_of_unused _ _ _ _ hpkeep
  have hkv : rowEval k.rep β = v := by simp [hkrep, β]
  have hnewgains : gainValues st β = pre.map (fun q => rowEval q.rep α) ++
      [rowEval a.rep α, rowEval p.rep α, v] := by
    simp only [gainValues, hknots, List.map_append, List.map_cons, List.map_nil, hak, hpp, hkv]
    rw [map_gains_update_of_unused α i v pre hpre]
  have hfbase : ties st β ∧ increasingFrom 0 (gainValues st β) := by
    refine ⟨ties_update_columns st α i v (hhigh.1.2 st hst).1 hties, ?_⟩
    rw [hnewgains]
    exact increasingFrom_replace_terminal _ _ _ _ _ _ hgain hpv
  have hfhead : headCompatible τ (curvature st β) := by
    apply (headCompatible_same_first τ st α β (by simp [β, htarget]) ?_).mpr
      (reversal_headCompatible τ (K+1) _ (hhigh.2 st hst))
    intro f fs hfs
    have hf : f ∈ pre ++ [a,p] := by
      cases pre with
      | nil => simp only [List.nil_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [h]
      | cons q qs => simp only [List.cons_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [← h]
    exact rowEval_update_of_unused f.rep α i v (hkeep f hf)
  have hz : (0 : F) ∈ (curvature st β).tail := by
    unfold curvature
    rw [hknots]
    apply internal_zero_of_terminal β (β st.target) 0 0 pre a p k hap hpk
    rw [hak, hpp, hkv]
  have hfrev : reversalAtMost τ K (curvature st β) := by
    cases hcurv : curvature st β with
    | nil => simp [hcurv] at hz
    | cons d ds =>
      have hlen := curvature_length st β
      rw [hcurv] at hlen hfhead hz
      exact reversal_of_internal_zero τ K d ds hfhead (by simpa using hz) (by simp at hlen; omega)
  exact unused_source_smoothing_escape D st α i v τ K hhigh hv hunused hmove houtside hfbase hfrev

end Kodd
