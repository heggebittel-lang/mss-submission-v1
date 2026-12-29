import MSSGraph

set_option autoImplicit false
namespace Kodd
open MSS.Critical
variable {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

theorem rankedNetwork (τ : Ori) (dep : I → Option I) (A w x : I → F)
    (hA : ∀ i, 0 < A i) (hw : ∀ i, 0 < w i)
    (hsingle : ∀ i j, dep i = some j → ∀ k, k ≠ i → dep k = none)
    (hnoloop : ∀ i, dep i ≠ some i)
    (px : ∀ i, 0 < x i)
    (hinitial : ∀ i, directionNonnegative τ
      (x i - match dep i with | none => A i | some j => w i*x j)) :
    ∃ y : I → F, (∀ i, 0 < y i) ∧
      (∀ i, y i = match dep i with | none => A i | some j => w i*y j) ∧
      (∀ i, directionNonnegative τ (x i-y i)) := by
  classical
  let g : I ⊕ I → F := Sum.elim x A
  let r : I ⊕ I → Rule (I ⊕ I) F := Sum.elim
    (fun i => match dep i with
      | none => .link (.inr i) 1
      | some j => .link (.inl j) (w i)) (fun _ => .fixed)
  let rank : I ⊕ I → ℕ := Sum.elim (fun i => if dep i = none then 1 else 2) (fun _ => 0)
  have pos : ∀ i, 0 < g i := by
    rintro (i|i)
    · exact px i
    · exact hA i
  have ok : ∀ i, valid τ g rank i (r i) := by
    rintro (i|i)
    · have v := hinitial i
      cases e : dep i with
      | none =>
        simp only [e] at v
        simp [r,rank,e,valid,g]
        cases τ <;> exact v
      | some j =>
        have ne : j ≠ i := by intro hj; subst j; exact hnoloop i e
        have f := hsingle i j e j ne
        simp only [e] at v
        simp [r,rank,e,f,valid,g,hw]
        cases τ <;> exact v
    · exact True.intro
  obtain ⟨β,p,f,l,_,_⟩ := endpoint τ g r rank pos ok
  refine ⟨fun i => β (.inl i),fun i => (p _).1,?_,?_⟩
  · intro i
    cases e : dep i with
    | none =>
      have h := l (.inl i) (.inr i) 1 (by simp [r,e])
      rw [f (.inr i) rfl,one_mul] at h
      exact h
    | some j => exact l (.inl i) (.inl j) (w i) (by simp [r,e])
  · intro i
    have q := (p (.inl i)).2
    cases τ <;> exact q

theorem rankedHead (S E : Finset (Fin n)) (first J head : Fin n)
    (b : F) (α : Row n F) (τ : Ori) (hh : head ∈ S)
    (target : {i // i ∈ S} → Fin n) (c : {i // i ∈ S} → F)
    (hb : 0 < b) (ha : ∀ i, 0 < α i) (hc : ∀ i, 0 < c i)
    (hne : first ≠ J) (hhead : head = first ∨ head = J)
    (hfirstS : first ∈ S ↔ head = first) (hJS : J ∈ S ↔ head = J)
    (hfirstE : first ∉ E) (hES : ∀ i ∈ E, i ∉ S)
    (hunique : ∀ i j, target i ∉ E → target j ∉ E → i = j)
    (hnoSelf : ∀ i, target i ≠ i.val) (hnoJ : ∀ i, target i ≠ J)
    (hnoJfirst : ∀ i, i.val = J → target i ≠ first)
    (hproxy : directionNonnegative τ (α first-headFactor b first head*α head))
    (hinitial : ∀ i : {i // i ∈ S}, directionNonnegative τ (α i-c i*α (target i))) :
    ∃ ν : {i // i ∈ S} → F, (∀ i, 0 < ν i) ∧
      (∀ i : {i // i ∈ S}, headLift S first J head b α ν hh i =
        c i*headLift S first J head b α ν hh (target i)) ∧
      (∀ i : {i // i ∈ S}, directionNonnegative τ (α i-ν i)) ∧
      directionNonnegative τ (α first-headLift S first J head b α ν hh first) := by
  classical
  let dep := fun i => projectHeadTarget S first head hh (target i)
  let A := fun i => c i*α (target i)
  let w := fun i => if target i = first then c i*headFactor b first head else c i
  have hw : ∀ i, 0 < w i := by
    intro i
    dsimp only [w]
    split_ifs
    · exact mul_pos (hc i) (headFactor_positive b first head hb)
    · exact hc i
  have hdepE : ∀ i j, dep i = some j → target i ∉ E := by
    intro i j hij hiE
    have hnotS := hES (target i) hiE
    have hnotfirst : target i ≠ first := by intro hf; exact hfirstE (hf ▸ hiE)
    simp [dep, projectHeadTarget, hnotfirst, hnotS] at hij
  have hsingle : ∀ i j, dep i = some j → ∀ k, k ≠ i → dep k = none := by
    intro i j hij k hki
    cases hk : dep k with
    | none => rfl
    | some l => exact (hki (hunique k i (hdepE k l hk) (hdepE i j hij))).elim
  have hnoloop : ∀ i, dep i ≠ some i := by
    intro i hloop
    by_cases hf : target i = first
    · have heq : (⟨head, hh⟩ : {i // i ∈ S}) = i := Option.some.inj (by
        simpa only [dep, projectHeadTarget, if_pos hf] using hloop)
      have hihead : i.val = head := (congrArg Subtype.val heq).symm
      rcases hhead with hhfirst | hhJ
      · exact hnoSelf i (hf.trans (hihead.trans hhfirst).symm)
      · exact hnoJfirst i (hihead.trans hhJ) hf
    · by_cases hs : target i ∈ S
      · have heq : (⟨target i, hs⟩ : {i // i ∈ S}) = i := Option.some.inj (by
          simpa only [dep, projectHeadTarget, if_neg hf, dif_pos hs] using hloop)
        exact hnoSelf i (congrArg Subtype.val heq)
      · simp [dep, projectHeadTarget, hf, hs] at hloop
  have hinit : ∀ i : {i // i ∈ S}, directionNonnegative τ
      (α i - match dep i with | none => A i | some j => w i*α j) := by
    intro i
    by_cases hf : target i = first
    · have hscaled := directionNonnegative_mul τ (c i) _ (hc i).le hproxy
      have hsum := directionNonnegative_add τ _ _ (hinitial i) hscaled
      have heq : α i-(c i*headFactor b first head)*α head =
          (α i-c i*α (target i))+c i*(α first-headFactor b first head*α head) := by rw [hf]; ring
      simpa only [dep, projectHeadTarget, if_pos hf, w] using heq ▸ hsum
    · by_cases hs : target i ∈ S
      · simpa only [dep, projectHeadTarget, if_neg hf, dif_pos hs, w] using hinitial i
      · simpa only [dep, projectHeadTarget, if_neg hf, dif_neg hs, A] using hinitial i
  obtain ⟨ν, hνpos, hνeq, hνmove⟩ := rankedNetwork (I := {i // i ∈ S}) τ dep A w
    (fun i => α i.val) (fun i => mul_pos (hc i) (ha _)) hw hsingle hnoloop (fun i => ha i.val) (by
      intro i
      cases hi : dep i <;> simpa only [hi] using hinit i)
  refine ⟨ν, hνpos, ?_, hνmove, headLift_first_movement S first J head b α ν hh τ hb hproxy (hνmove ⟨head, hh⟩)⟩
  intro i
  rw [headLift_source S first J head b α ν hh hb hne hfirstS hJS i]
  by_cases hf : target i = first
  · rw [hf, headLift_first]
    have heq : ν i = (c i*headFactor b first head)*ν ⟨head, hh⟩ := by
      simpa only [dep, projectHeadTarget, if_pos hf, w] using hνeq i
    rw [heq]
    ring
  · by_cases hs : target i ∈ S
    · have heq := headLift_source S first J head b α ν hh hb hne hfirstS hJS ⟨target i, hs⟩
      rw [heq]
      simpa only [dep, projectHeadTarget, if_neg hf, dif_pos hs, w] using hνeq i
    · rw [headLift_fixed S first J head b α ν hh _ hf (hnoJ i) hs]
      simpa only [dep, projectHeadTarget, if_neg hf, dif_neg hs, A] using hνeq i

end Kodd


namespace Kodd
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

theorem directHead (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K : Nat) (i : Fin n) (f s : Knot n F) (ks : List (Knot n F))
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α)
    (hknots : st.knots = f::s::ks) (hfrep : f.rep = basisRow i)
    (hkeepI : ∀ q ∈ s::ks, q.rep i = 0) (_htarget : st.target ≠ i)
    (hkeepJ : ∀ q ∈ st.knots, q.rep st.target = 0)
    (htiesI : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r i = q.rep i)
    (htiesJ : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r st.target = q.rep st.target)
    (hbf : 0 < f.threshold) (hbs : f.threshold < s.threshold)
    (hdepth : st.knots.length ≤ K+2)
    (houtside : ∀ u ∈ D.stars, u ≠ st → u.knots.length ≤ K+1)
    (hunusedI : unusedSourceOutside D st i)
    (hunusedJ : unusedSourceOutside D st st.target)
    (unique : ∀ u ∈ D.stars, u ≠ st → u.target ≠ st.target)
    (hmove : directionNonnegative τ (α i-f.threshold*(rowEval s.rep α/s.threshold))) :
    let T := rowEval s.rep α/s.threshold
    let U := f.threshold*T
    let H := T
    fixedAt D τ K (Function.update (Function.update α i U) st.target H) := by
  classical
  let T := rowEval s.rep α/s.threshold
  let U := f.threshold*T
  let H := T
  let β := Function.update α i U
  let γ := Function.update β st.target H
  have hold : increasingFrom 0 (rowEval f.rep α :: rowEval s.rep α ::
      ks.map (fun q => rowEval q.rep α)) := by
    simpa only [gainValues, hknots, List.map_cons] using (hhigh.1.2 st hst).2
  have hy : 0 < rowEval s.rep α := hold.1.trans hold.2.1
  have hbspos : 0 < s.threshold := hbf.trans hbs
  have hT : 0 < T := div_pos hy hbspos
  obtain ⟨hU, hUy⟩ := head_chord_between f.threshold s.threshold (rowEval s.rep α) hbf hbs hy
  have hH : 0 < H := hT
  have hhead : compatibleEntry (T-H) τ := by
    change compatibleEntry (T-T) τ
    rw [sub_self]
    cases τ <;> exact le_rfl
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
    simp only [curvature, hknots, secantsFrom, sub_zero, differences,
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
    apply target_monotone_reversal u β _ τ K _ _ hβ
    · intro q hq
      exact rowEval_update_of_unused q.rep β st.target H (hunusedJ u hu heq q hq).1
    · rw [Function.update_of_ne (unique u hu heq),sub_self]
      cases τ <;> exact le_rfl

end Kodd

