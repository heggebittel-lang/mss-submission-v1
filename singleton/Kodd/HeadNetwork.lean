import Kodd.HeadLift

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

noncomputable def projectHeadTarget (S : Finset (Fin n)) (first head : Fin n)
    (hh : head ∈ S) (z : Fin n) : Option {i // i ∈ S} := by
  classical
  exact if z = first then some ⟨head, hh⟩ else if hz : z ∈ S then some ⟨z, hz⟩ else none

/-- The complete head block can be incorporated into a one-edge singleton
    network, preserving both original-direction inequalities and positivity.
    The exceptional physical query J->first is explicitly excluded here. -/
theorem head_network_endpoint (S E : Finset (Fin n)) (first J head : Fin n)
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
  obtain ⟨ν, hνpos, hνeq, hνmove⟩ := one_edge_neutral_endpoint (I := {i // i ∈ S}) τ dep A w
    (fun i => α i.val) (fun i => mul_pos (hc i) (ha _)) hw hsingle hnoloop (by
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
