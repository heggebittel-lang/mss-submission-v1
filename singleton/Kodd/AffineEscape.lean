import Kodd.AffineData

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

/-- A positive neutral endpoint yields a common-direction escape on the
    original complete Dataset. The endpoint itself need not have focal gain
    order: a first-zero segment and weak sharp signs supply that order. -/
theorem affine_neutral_escape (D : Data n F) (st : Star n F) (α β : Row n F)
    (τ : Ori) (K : Nat) (hK : 1 ≤ K) (hst : st ∈ D.stars)
    (hhigh : fixedAt D τ (K+1) α)
    (hnot : ¬reversalAtMost τ K (curvature st α))
    (hdepth : st.knots.length = K+2)
    (hthresholds : increasingFrom 0 (st.knots.map Knot.threshold))
    (hpositive : ∀ i, 0 < β i) (hties : ∀ u ∈ D.stars, ties u β)
    (hmove : oddMovement τ α β st.knots)
    (hfzero : zeroHead (curvature st β))
    (houtside : ∀ u ∈ D.stars, u ≠ st → u.knots.length ≤ 2 ∧
      increasingFrom 0 (gainValues u β) ∧ zeroHead (curvature u β)) :
    ∃ γ : Row n F, commonAt D K γ := by
  classical
  let R := (curvatureRows st).tail
  let S := alternatingRows τ.flip R
  have heval (γ : Row n F) : R.map (fun r => rowEval r γ) = (curvature st γ).tail := by
    dsimp only [R]
    rw [List.map_tail, eval_curvatureRows]
  have hstrict : ∀ r ∈ S, 0 < rowEval r α := by
    cases hc : curvature st α with
    | nil => have hl := curvature_length st α; rw [hc, hdepth] at hl; simp at hl
    | cons d ds =>
      have hl := curvature_length st α
      rw [hc, hdepth] at hl
      have hlen : ds.length = K+1 := by simp only [List.length_cons] at hl; omega
      have hn := (sharp_reversal_normal_form τ K d ds hlen
        (hc ▸ hhigh.2 st hst) (hc ▸ hnot)).2
      have he : R.map (fun r => rowEval r α) = ds := by simpa only [hc, List.tail_cons] using heval α
      apply alternatingRows_strict τ.flip R α
      intro i hi
      have hnormal : strictAlternatingFrom τ (R.map fun r => rowEval r α) := he.symm ▸ hn
      have hs := strictAlternatingFrom_get τ _ hnormal i (by simpa using hi)
      simpa only [List.getElem_map, Ori.flip_flip] using hs
  obtain ⟨t, ht, ht1, hclosed, hend⟩ := finite_affine_boundary S.toFinset
    (fun r => rowEval r α) (fun r => rowEval r β)
    (fun r hr => hstrict r (List.mem_toFinset.mp hr))
  let γ := affineGains t α β
  have htail : alternatingClosed τ.flip (curvature st γ).tail := by
    rw [← heval γ]
    apply (alternatingRows_nonnegative_iff τ.flip R γ).mp
    intro r hr
    have hc := hclosed r (List.mem_toFinset.mpr hr)
    change 0 ≤ rowEval r (fun i => affineAt t (α i) (β i))
    rw [rowEval_affineAt]
    exact hc
  have hfhead : headCompatible τ (curvature st γ) := headCompatible_affine_zero st τ t α β ht1
    (reversal_headCompatible τ (K+1) _ (hhigh.2 st hst)) hfzero
  have hforder : increasingFrom 0 (gainValues st γ) := by
    have hclosedf : oddClosedFrom τ γ 0 0 0 0 st.knots := by
      cases hk : st.knots with
      | nil => simp [hk] at hdepth
      | cons k rest =>
        cases rest with
        | nil => simp [hk] at hdepth
        | cons c ks =>
          apply oddClosedFrom_of_alternating_tail τ γ (γ st.target) 0 0 0 0 k c ks
          simpa only [curvature, hk] using htail
    exact increasingFrom_of_odd_movement τ α γ 0 0 0 0 st.knots (hhigh.1.2 st hst).2
      hthresholds (oddMovement_affineGains τ t α β st.knots ht.le hmove) hclosedf
      (fun h => by omega)
  have hbase : base D γ := by
    refine ⟨fun i => affineAt_positive t (α i) (β i) ht.le ht1 (hhigh.1.1 i) (hpositive i), ?_⟩
    intro u hu
    refine ⟨affineGains_ties u t α β (hhigh.1.2 u hu).1 (hties u hu), ?_⟩
    by_cases hueq : u = st
    · exact hueq ▸ hforder
    · have hb := (houtside u hu hueq).2.1
      have hinc := increasingFrom_affineGains t α β 0 0 u.knots ht.le ht1
        (hhigh.1.2 u hu).2 hb
      simpa only [affineAt, mul_zero, add_zero, gainValues, γ] using hinc
  have hother : ∀ u ∈ D.stars, u ≠ st → reversalAtMost τ K (curvature u γ) := by
    intro u hu hne
    have hout := houtside u hu hne
    apply (saturated_reversal τ K _ (by rw [curvature_length]; omega)).mpr
    exact headCompatible_affine_zero u τ t α β ht1
      (reversal_headCompatible τ (K+1) _ (hhigh.2 u hu)) hout.2.2
  refine ⟨γ, ?_⟩
  rcases hend with hend | ⟨r, hr, hz⟩
  · have hγ : γ = β := by funext i; simp [γ, affineGains, affineAt, hend]
    apply common_zero_heads D K γ hK hbase st hst (hγ.symm ▸ hfzero) hdepth.le
    intro u hu hne
    exact ⟨(houtside u hu hne).1, hγ.symm ▸ (houtside u hu hne).2.2⟩
  · have hzγ : rowEval r γ = 0 := by
      change rowEval r (fun i => affineAt t (α i) (β i)) = 0
      rw [rowEval_affineAt]
      exact hz
    have hzero := alternatingRows_zero τ.flip R γ r (List.mem_toFinset.mp hr) hzγ
    rw [heval γ] at hzero
    have hf : reversalAtMost τ K (curvature st γ) := by
      cases hc : curvature st γ with
      | nil => simp [hc] at hzero
      | cons d ds =>
        have hl := curvature_length st γ
        rw [hc, hdepth] at hl
        apply reversal_of_internal_zero τ K d ds (by simpa only [hc, headCompatible] using hfhead)
          (by simpa only [hc, List.tail_cons] using hzero)
        simp only [List.length_cons] at hl
        omega
    have hfixed : fixedAt D τ K γ := ⟨hbase, fun u hu => by
      by_cases heq : u = st
      · exact heq ▸ hf
      · exact hother u hu heq⟩
    cases τ with
    | plus => exact Or.inl hfixed
    | minus => exact Or.inr hfixed

end Kodd
