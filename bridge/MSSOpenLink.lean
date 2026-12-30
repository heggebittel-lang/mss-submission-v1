import MSSPolicyLink

/-! Arbitrary open sets in the observed singleton threshold coordinates.
The lower bound allows the gains to vary. The attaining open box uses
one positive vector and the positive start for the higher order. -/
namespace MSS.Link
open PL Kodd MSS.Singleton
noncomputable section
variable {n K q : ℕ} {b : Bool}

def openQuestions (n K : ℕ) (b : Bool) : Set ℕ :=
  {q | ∃ (E : Finset (CompensationArc n)) (U : Set (E → ℝ)),
    E.card = q ∧ IsOpen U ∧ U.Nonempty ∧
    ∀ a ∈ U, (∀ i, 0 < a i) ∧
      ∀ D, Arcs D E (readThreshold E a) → K+1 ∈ Orders D b ∧ K ∉ Orders D b}

theorem open_subset_exact (n K : ℕ) (b : Bool) :
    openQuestions n K b ⊆ costs n K b := by
  rintro _ ⟨E,U,rfl,_,⟨a,t⟩,f⟩
  obtain ⟨p,h⟩ := f a t
  have z (e) (m : e ∈ E) : 0 < readThreshold E a e := by
    rw [show readThreshold E a e = a ⟨e,m⟩ from read_observed E a ⟨e,m⟩]
    exact p _
  have d := report_spec E _ z
  exact ⟨_,d.single,d.size,h _ d⟩

theorem universalBox (b : Bool) (hn : K+3 ≤ n) :
    ∃ (E : Finset (CompensationArc n)) (l u : E → ℝ) (α : Row n ℝ),
      E.card = price b K ∧ IsOpen (OpenDesign.thresholdBox l u) ∧
      (OpenDesign.thresholdBox l u).Nonempty ∧ (∀ i, 0 < α i) ∧
      ∀ a ∈ OpenDesign.thresholdBox l u, (∀ i, 0 < a i) ∧
        (∃ D, Arcs D E (readThreshold E a)) ∧
        ∀ D, Arcs D E (readThreshold E a) →
          D.support.card = E.card ∧ Pinned D true (K+1) α ∧
          IsLeast (Orders D b) (K+1) ∧ IsLeast (Projected D b) 1 ∧
          (∀ τ β, (b = true ∨ τ = true) → ¬ Pinned D τ K β) := by
  obtain ⟨E,c,l,u,α,o,t,p,h⟩ := physicalBox b hn
  refine ⟨E,l,u,α,c,o,t,p,?_⟩
  intro a v
  obtain ⟨s,g,w,r⟩ := h a v
  refine ⟨fun i => by rw [← read_observed E a i]; exact s _ i.property,
    ⟨_,report_spec E _ s⟩,?_⟩
  intro D z
  have m : IsLeast (Orders D b) (K+1) := (z.orders s b).symm ▸ w
  refine ⟨z.size,((z.tracks s).fixed .plus _ _).mp g,m,(z.projected b).symm ▸ r,?_⟩
  intro τ β f d
  have := m.2 (show K ∈ Orders D b from ⟨τ,f,β,d⟩)
  omega

theorem openSharp (b : Bool) (hn : K+3 ≤ n) :
    IsLeast (openQuestions n K b) (price b K) := by
  refine ⟨?_,fun _ f => (minimum b hn).2 (open_subset_exact _ _ _ f)⟩
  obtain ⟨E,l,u,α,c,o,t,_,h⟩ := universalBox b hn
  refine ⟨E,OpenDesign.thresholdBox l u,c,o,t,?_⟩
  intro a v
  obtain ⟨p,_,w⟩ := h a v
  refine ⟨p,?_⟩
  intro D e
  obtain ⟨_,_,m,_⟩ := w D e
  exact ⟨m.1,fun k => by have := m.2 k; omega⟩

theorem openEmpty (b : Bool) (hn : n ≤ K+2) :
    openQuestions n K b = ∅ :=
  Set.eq_empty_of_subset_empty ((empty b hn) ▸ open_subset_exact n K b)

end
end MSS.Link
#check MSS.Link.open_subset_exact
#print axioms MSS.Link.open_subset_exact
#check MSS.Link.universalBox
#print axioms MSS.Link.universalBox
#check MSS.Link.openSharp
#print axioms MSS.Link.openSharp
#check MSS.Link.openEmpty
#print axioms MSS.Link.openEmpty
