import Kodd.SourceUpdate
import Kodd.Smoothing
import Kodd.DictionaryDimension

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

omit [Field F] [IsStrictOrderedRing F] in
theorem increasingFrom_replace_internal (start l x r y : F) (pre post : List F)
    (hold : increasingFrom start (pre ++ l::x::r::post)) (hly : l < y) (hyr : y < r) :
    increasingFrom start (pre ++ l::y::r::post) := by
  induction pre generalizing start with
  | nil => exact ⟨hold.1, hly, hyr, hold.2.2.2⟩
  | cons a as ih => exact ⟨hold.1, ih a hold.2⟩

omit [Field F] [IsStrictOrderedRing F] in
theorem increasingFrom_after (start l : F) (pre xs : List F)
    (h : increasingFrom start (pre ++ l::xs)) : increasingFrom l xs := by
  induction pre generalizing start with
  | nil => exact h.2
  | cons a as ih => exact ih a h.2

theorem internal_zero_of_chord (α : Row n F) (start b x : F)
    (pre post : List (Knot n F)) (a k c : Knot n F)
    (hab : a.threshold < k.threshold) (hbc : k.threshold < c.threshold)
    (hmean : rowEval k.rep α = chordMean (rowEval a.rep α) (rowEval c.rep α)
      (k.threshold-a.threshold) (c.threshold-k.threshold)) :
    (0 : F) ∈ (differences start (secantsFrom α b x (pre ++ a::k::c::post))).tail := by
  induction pre generalizing start b x with
  | nil =>
    have hzero := chordMean_zero_curvature (rowEval a.rep α) (rowEval c.rep α)
      (k.threshold-a.threshold) (c.threshold-k.threshold) (sub_pos.mpr hab) (sub_pos.mpr hbc)
    rw [← hmean] at hzero
    simp only [List.nil_append, secantsFrom, differences, List.tail_cons, List.mem_cons]
    exact Or.inr (Or.inl hzero.symm)
  | cons p ps ih =>
    have hz := ih ((rowEval p.rep α-x)/(p.threshold-b)) p.threshold (rowEval p.rep α)
    simp only [List.cons_append, secantsFrom, differences, List.tail_cons]
    exact List.mem_of_mem_tail hz

omit [IsStrictOrderedRing F] in
theorem reversal_headCompatible (τ : Ori) (K : Nat) (ds : List F)
    (h : reversalAtMost τ K ds) : headCompatible τ ds := by
  cases ds with
  | nil => trivial
  | cons d ds =>
    obtain ⟨σ, hc, hs, _⟩ := h
    cases σ with
    | nil => cases hc
    | cons a as =>
      have ha : a = τ := hs
      exact ha ▸ (List.forall₂_cons.mp hc).1

omit [IsStrictOrderedRing F] in
theorem headCompatible_same_first (τ : Ori) (st : Star n F) (α β : Row n F)
    (htarget : β st.target = α st.target)
    (hfirst : ∀ f fs, st.knots = f::fs → rowEval f.rep β = rowEval f.rep α) :
    headCompatible τ (curvature st β) ↔ headCompatible τ (curvature st α) := by
  cases hk : st.knots with
  | nil => simp [curvature, hk, secantsFrom, differences, headCompatible]
  | cons f fs =>
    simp only [curvature, hk, secantsFrom, differences, headCompatible,
      hfirst f fs hk, htarget]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem ties_update_columns (st : Star n F) (α : Row n F) (i : Fin n) (v : F)
    (hties : ties st α)
    (hcol : ∀ k ∈ st.knots, ∀ c ∈ k.sources, c i = k.rep i) :
    ties st (Function.update α i v) := by
  intro k hk c hc
  rw [rowEval_update, rowEval_update, hties k hk c hc, hcol k hk c hc]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem map_gains_update_of_unused (α : Row n F) (i : Fin n) (v : F)
    (ks : List (Knot n F)) (h : ∀ k ∈ ks, k.rep i = 0) :
    ks.map (fun k => rowEval k.rep (Function.update α i v)) =
      ks.map (fun k => rowEval k.rep α) := by
  apply List.map_congr_left
  intro k hk
  exact rowEval_update_of_unused k.rep α i v (h k hk)

/-- Actual shared-gain chord smoothing on an internal single-source knot.
    Every outside target is allowed to use the moved attribute; only outside
    source uses obstruct the safe direction. -/
theorem internal_chord_escape (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K : Nat) (i : Fin n) (pre post : List (Knot n F)) (a k c : Knot n F)
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α)
    (hknots : st.knots = pre ++ a::k::c::post) (hkrep : k.rep = basisRow i)
    (hkeep : ∀ q ∈ pre ++ a::c::post, q.rep i = 0)
    (htarget : st.target ≠ i)
    (hties : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r i = q.rep i)
    (hab : a.threshold < k.threshold) (hbc : k.threshold < c.threshold)
    (hdepth : st.knots.length ≤ K+2)
    (houtside : ∀ s ∈ D.stars, s ≠ st → s.knots.length ≤ K+1)
    (hunused : unusedSourceOutside D st i)
    (hmove : directionNonnegative τ (α i - chordMean (rowEval a.rep α) (rowEval c.rep α)
      (k.threshold-a.threshold) (c.threshold-k.threshold))) :
    let v := chordMean (rowEval a.rep α) (rowEval c.rep α)
      (k.threshold-a.threshold) (c.threshold-k.threshold)
    fixedAt D τ K (Function.update α i v) := by
  classical
  let v := chordMean (rowEval a.rep α) (rowEval c.rep α)
    (k.threshold-a.threshold) (c.threshold-k.threshold)
  let β := Function.update α i v
  have hgain := (hhigh.1.2 st hst).2
  have hgains : gainValues st α = (pre.map (fun q => rowEval q.rep α)) ++
      rowEval a.rep α :: rowEval k.rep α :: rowEval c.rep α ::
      (post.map (fun q => rowEval q.rep α)) := by simp [gainValues, hknots]
  rw [hgains] at hgain
  have hinc := increasingFrom_all_lt 0 _ hgain
  have ha : 0 < rowEval a.rep α := hinc _ (by simp)
  have hac : rowEval a.rep α < rowEval c.rep α := by
    have hafter := increasingFrom_after 0 (rowEval a.rep α)
      (pre.map (fun q => rowEval q.rep α)) _ hgain
    exact hafter.1.trans hafter.2.1
  obtain ⟨hav, hvc⟩ := chordMean_between (rowEval a.rep α) (rowEval c.rep α)
    (k.threshold-a.threshold) (c.threshold-k.threshold) hac (sub_pos.mpr hab) (sub_pos.mpr hbc)
  have hv : 0 < v := ha.trans hav
  have hpre : ∀ q ∈ pre, q.rep i = 0 := fun q hq => hkeep q (by simp [hq])
  have hpost : ∀ q ∈ post, q.rep i = 0 := fun q hq => hkeep q (by simp [hq])
  have hakeep := hkeep a (by simp)
  have hckeep := hkeep c (by simp)
  have hak : rowEval a.rep β = rowEval a.rep α := rowEval_update_of_unused _ _ _ _ hakeep
  have hck : rowEval c.rep β = rowEval c.rep α := rowEval_update_of_unused _ _ _ _ hckeep
  have hkv : rowEval k.rep β = v := by simp [hkrep, β]
  have hnewgains : gainValues st β = pre.map (fun q => rowEval q.rep α) ++
      rowEval a.rep α :: v :: rowEval c.rep α :: post.map (fun q => rowEval q.rep α) := by
    simp only [gainValues, hknots, List.map_append, List.map_cons, hak, hck, hkv]
    rw [map_gains_update_of_unused α i v pre hpre, map_gains_update_of_unused α i v post hpost]
  have hfbase : ties st β ∧ increasingFrom 0 (gainValues st β) := by
    refine ⟨ties_update_columns st α i v (hhigh.1.2 st hst).1 hties, ?_⟩
    rw [hnewgains]
    exact increasingFrom_replace_internal _ _ _ _ _ _ _ hgain hav hvc
  have hfhead : headCompatible τ (curvature st β) := by
    apply (headCompatible_same_first τ st α β (by simp [β, htarget]) ?_).mpr
      (reversal_headCompatible τ (K+1) _ (hhigh.2 st hst))
    intro f fs hfs
    have hf : f ∈ pre ++ a::c::post := by
      cases pre with
      | nil => simp only [List.nil_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [h]
      | cons p ps => simp only [List.cons_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [← h]
    exact rowEval_update_of_unused f.rep α i v (hkeep f hf)
  have hz : (0 : F) ∈ (curvature st β).tail := by
    unfold curvature
    rw [hknots]
    apply internal_zero_of_chord β (β st.target) 0 0 pre post a k c hab hbc
    rw [hak, hck, hkv]
  have hfrev : reversalAtMost τ K (curvature st β) := by
    cases hcurv : curvature st β with
    | nil => simp [hcurv] at hz
    | cons d ds =>
      have hlen := curvature_length st β
      rw [hcurv] at hlen hfhead hz
      exact reversal_of_internal_zero τ K d ds hfhead (by simpa using hz) (by simp at hlen; omega)
  exact unused_source_smoothing_escape D st α i v τ K hhigh hv hunused hmove houtside hfbase hfrev

end Kodd
