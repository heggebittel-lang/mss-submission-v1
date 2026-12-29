import Kodd.HeadUpdate

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

theorem joint_head_escape_explicit (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K : Nat) (i : Fin n) (f s : Knot n F) (ks : List (Knot n F))
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α)
    (hknots : st.knots = f::s::ks) (hfrep : f.rep = basisRow i)
    (hkeepI : ∀ q ∈ s::ks, q.rep i = 0) (htarget : st.target ≠ i)
    (hkeepJ : ∀ q ∈ st.knots, q.rep st.target = 0)
    (htiesI : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r i = q.rep i)
    (htiesJ : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r st.target = q.rep st.target)
    (hbf : 0 < f.threshold) (hbs : f.threshold < s.threshold)
    (hdepth : st.knots.length ≤ K+2)
    (houtside : ∀ u ∈ D.stars, u ≠ st → u.knots.length ≤ K+1)
    (hunusedI : unusedSourceOutside D st i)
    (hunusedJ : unusedSourceOutside D st st.target)
    (hmove : directionNonnegative τ (α i-f.threshold*(rowEval s.rep α/s.threshold))) :
    let T := rowEval s.rep α/s.threshold
    let U := f.threshold*T
    let H := neutralHeadTarget τ (α st.target) T
    fixedAt D τ K (Function.update (Function.update α i U) st.target H) := by
  classical
  let T := rowEval s.rep α/s.threshold
  let U := f.threshold*T
  let H := neutralHeadTarget τ (α st.target) T
  let β := Function.update α i U
  let γ := Function.update β st.target H
  have hold : increasingFrom 0 (rowEval f.rep α :: rowEval s.rep α ::
      ks.map (fun q => rowEval q.rep α)) := by
    simpa only [gainValues, hknots, List.map_cons] using (hhigh.1.2 st hst).2
  have hy : 0 < rowEval s.rep α := hold.1.trans hold.2.1
  have hbspos : 0 < s.threshold := hbf.trans hbs
  have hT : 0 < T := div_pos hy hbspos
  obtain ⟨hU, hUy⟩ := head_chord_between f.threshold s.threshold (rowEval s.rep α) hbf hbs hy
  have hH : 0 < H := by
    cases τ with
    | plus => exact lt_min (hhigh.1.1 st.target) hT
    | minus => exact (hhigh.1.1 st.target).trans_le (le_max_left _ _)
  have hβJ : β st.target = α st.target := by simp [β, htarget]
  have hJmove : directionNonnegative τ (β st.target-H) := by
    rw [hβJ]
    cases τ with
    | plus => exact sub_nonneg.mpr (min_le_left _ _)
    | minus => exact sub_nonpos.mpr (le_max_left _ _)
  have hhead : compatibleEntry (T-H) τ := by
    cases τ with
    | plus => exact sub_nonneg.mpr (min_le_right _ _)
    | minus => exact sub_nonpos.mpr (le_max_right _ _)
  have hsI := hkeepI s (by simp)
  have hksI : ∀ q ∈ ks, q.rep i = 0 := fun q hq => hkeepI q (by simp [hq])
  have hfβ : rowEval f.rep β = U := by simp [hfrep, β]
  have hsβ : rowEval s.rep β = rowEval s.rep α := rowEval_update_of_unused _ _ _ _ hsI
  have hgβ : gainValues st β = U :: rowEval s.rep α :: ks.map (fun q => rowEval q.rep α) := by
    simp only [gainValues, hknots, List.map_cons, hfβ, hsβ]
    rw [map_gains_update_of_unused α i U ks hksI]
  have hfbaseβ : ties st β ∧ increasingFrom 0 (gainValues st β) := by
    refine ⟨ties_update_columns st α i U (hhigh.1.2 st hst).1 htiesI, ?_⟩
    rw [hgβ]
    exact ⟨hU, hUy, hold.2.2⟩
  have hbaseβ := base_update_outside D st α i U hhigh.1 hU hunusedI hfbaseβ
  have hgγ : gainValues st γ = gainValues st β :=
    map_gains_update_of_unused β st.target H st.knots hkeepJ
  have hfbaseγ : ties st γ ∧ increasingFrom 0 (gainValues st γ) := by
    refine ⟨ties_update_columns st β st.target H hfbaseβ.1 htiesJ, ?_⟩
    rw [hgγ]
    exact hfbaseβ.2
  have hbaseγ := base_update_outside D st β st.target H hbaseβ hH hunusedJ hfbaseγ
  have hfγ : rowEval f.rep γ = U := by
    rw [rowEval_update_of_unused f.rep β st.target H (hkeepJ f (by simp [hknots]))]
    exact hfβ
  have hsγ : rowEval s.rep γ = rowEval s.rep α := by
    rw [rowEval_update_of_unused s.rep β st.target H (hkeepJ s (by simp [hknots]))]
    exact hsβ
  have hγJ : γ st.target = H := by simp [γ]
  have hsec := head_chord_secants f.threshold s.threshold (rowEval s.rep α) H hbf hbs
  have hcurv : curvature st γ = (T-H) :: 0 ::
      differences ((rowEval s.rep α-U)/(s.threshold-f.threshold))
        (secantsFrom γ s.threshold (rowEval s.rep α) ks) := by
    simp only [curvature, hknots, secantsFrom, rowEval_zero, sub_zero, differences,
      hfγ, hsγ, hγJ]
    rw [hsec.1, hsec.2]
  have hrevγ : reversalAtMost τ K (curvature st γ) := by
    rw [hcurv]
    apply reversal_of_internal_zero τ K _ _ hhead (by simp)
    have hlen := curvature_length st γ
    rw [hcurv] at hlen
    simp only [List.length_cons] at hlen ⊢
    omega
  refine ⟨hbaseγ, ?_⟩
  intro u hu
  by_cases heq : u = st
  · subst u
    exact hrevγ
  · have hlow := tighten_of_length_le τ K _ (hhigh.2 u hu)
        (by simpa using houtside u hu heq)
    have hβ := outside_reversal_update D st u α i U τ K hu heq hunusedI hmove hlow
    exact outside_reversal_update D st u β st.target H τ K hu heq hunusedJ hJmove hβ

end Kodd
