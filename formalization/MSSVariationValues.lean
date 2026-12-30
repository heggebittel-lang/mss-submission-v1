import MSSDesignCases
import Mathlib.Data.ENat.Lattice

/-! Appendix C, equation for the two attained minima.
The supremum over all grids can itself be infinite. -/
namespace MSS.Variation
open PL Utility
noncomputable section
variable {ι : Type}

def V (L : ℝ → ℝ) : ℕ∞ :=
  ⨆ s : {s : List ℝ // Grid 0 s}, (ν (slopes L 0 s.val) : ℕ∞)

theorem V_le {L : ℝ → ℝ} {k : ℕ} :
    V L ≤ k ↔ ∀ s, Grid 0 s → ν (slopes L 0 s) ≤ k := by
  simp [V,iSup_le_iff]

theorem V_eq {L : ℝ → ℝ} {k : ℕ} (h : MaxTurns L k) : V L = k := by
  have a := V_le.mpr h.1
  obtain ⟨s,g,e⟩ := h.2
  refine le_antisymm a ?_
  rw [← e]
  exact le_iSup (fun t : {t : List ℝ // Grid 0 t} => (ν (slopes L 0 t.val) : ℕ∞)) ⟨s,g⟩

variable [Fintype ι] [DecidableEq ι]

def observationValues (D : Report ι) : Set ℕ :=
  {d | ∃ (α : ι → ℝ) (Y : ι → ℝ → ℝ), (∀ i, 0 < α i) ∧
    (∀ j S t, D.asks j S t → Y j t = ∑ i ∈ S, α i) ∧ (∀ j, Y j 0 = 0) ∧
    (∀ j, strictPoints 0 0 ((D.nodes j).map fun t => (t,Y j t))) ∧
    Finset.univ.sup (fun j => ν (slopes (Y j) 0 (D.nodes j))) = d}

def utilityValues (D : Report ι) : Set ℕ∞ :=
  {d | ∃ u L : ι → ℝ → ℝ, (∀ i, Continuous (u i) ∧ StrictMono (u i) ∧
      u i 0 = 0 ∧ Loss (L i) ∧ ∀ t : ℝ, 0 ≤ t → u i (-t) = -L i t) ∧
    (∀ j S t, D.asks j S t → (∑ i, u i (trade S j t i)) = 0) ∧ (⨆ i, V (L i)) = d}

theorem liftObservation {D : Report ι} {d : ℕ} (m : d ∈ observationValues D) :
    (d : ℕ∞) ∈ utilityValues D := by
  obtain ⟨α,Y,p,e,z,s,rfl⟩ := m
  let W (S : Finset ι) := ∑ i ∈ S, α i
  have g := (additive_iff W).mpr ⟨α,p,fun _ => rfl⟩
  obtain ⟨L,o,t⟩ := reportTurns D W Y e z s
  obtain ⟨u,c,f⟩ := additiveRealization g (L := L) (fun j => (o j).1)
  refine ⟨u,L,fun j => ?_,?_,?_⟩
  · obtain ⟨h,b,w,_,v⟩ := c j
    exact ⟨h,b,w,(o j).1,v⟩
  · intro j S v b
    obtain ⟨_,n,a⟩ := D.legal _ _ _ b
    rw [f _ _ n _ a.le,t _ _ _ b,sub_self]
  let q (j) := ν (slopes (Y j) 0 (D.nodes j))
  have fq (i) : V (L i) = (q i : ℕ∞) := V_eq (o i).2
  simp_rw [fq]
  change (⨆ i, (q i : ℕ∞)) = (Finset.univ.sup q : ℕ)
  apply le_antisymm
  · exact iSup_le fun i => by exact_mod_cast (Finset.le_sup (f := q) (Finset.mem_univ i))
  by_cases h : Nonempty ι
  · obtain ⟨j,_,b⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty q
    rw [b]
    exact le_iSup (fun i => (q i : ℕ∞)) j
  have : IsEmpty ι := not_nonempty_iff.mp h
  simp

theorem sampleUtility {D : Report ι} {d : ℕ∞} (m : d ∈ utilityValues D) :
    ∃ k ∈ observationValues D, (k : ℕ∞) ≤ d := by
  obtain ⟨u,L,c,g,rfl⟩ := m
  let α := fun i => u i 1
  let q := fun j => ν (slopes (L j) 0 (D.nodes j))
  refine ⟨Finset.univ.sup q,⟨α,L,?_,?_,fun j => (c j).2.2.2.1.2.2.1,?_,rfl⟩,?_⟩
  · intro i
    have y := (c i).2.1 zero_lt_one
    rwa [(c i).2.2.1] at y
  · intro j S t e
    obtain ⟨_,n,p⟩ := D.legal _ _ _ e
    have b (i : ι) : u i (trade S j t i) =
        (if i ∈ S then α i else 0) - (if i = j then L j t else 0) := by
      by_cases ij : i = j
      · subst i
        simpa [trade,n] using (c j).2.2.2.2 t p.le
      by_cases ii : i ∈ S <;> simp [trade,ij,ii,α,(c i).2.2.1]
    have f := g _ _ _ e
    simp only [b,Finset.sum_sub_distrib] at f
    rw [← Finset.sum_filter] at f
    simpa [Finset.sum_ite_eq'] using (sub_eq_zero.mp f).symm
  · intro j
    have t := (c j).2.2.2.1
    exact strict_of_loss t 0 0 le_rfl t.2.2.1 _ (D.sorted j (L j)) (by
      intro a b
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp b
      rfl)
  by_cases h : Nonempty ι
  · obtain ⟨j,_,b⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty q
    rw [b]
    have r : (q j : ℕ∞) ≤ V (L j) :=
      le_iSup (fun s : {s : List ℝ // Grid 0 s} => (ν (slopes (L j) 0 s.val) : ℕ∞))
        ⟨D.nodes j,nodeGrid D j⟩
    exact r.trans (le_iSup (fun i => V (L i)) j)
  have : IsEmpty ι := not_nonempty_iff.mp h
  simp

theorem exactV (D : Report ι) (h : Implemented D 1 False) :
    ∃ k : ℕ, IsLeast (observationValues D) k ∧ IsLeast (utilityValues D) (k : ℕ∞) := by
  classical
  obtain ⟨W,L,g,t,f⟩ := (implemented_iff _ _ _).mp h
  obtain ⟨α,p,w⟩ := (additive_iff _).mp g
  have e : ∃ k, k ∈ observationValues D := by
    refine ⟨_,α,L,p,fun j S a b => (f j S a b).trans (w S),
      fun i => (t i).1.2.2.1,?_,rfl⟩
    intro j
    exact strict_of_loss (t j).1 0 0 le_rfl (t j).1.2.2.1 _ (D.sorted j (L j)) (by
      intro y a
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp a
      rfl)
  refine ⟨Nat.find e,⟨Nat.find_spec e,fun _ h => Nat.find_min' e h⟩,
    liftObservation (Nat.find_spec e),?_⟩
  intro d a
  obtain ⟨q,b,r⟩ := sampleUtility a
  exact le_trans (by exact_mod_cast Nat.find_min' e b : (Nat.find e : ℕ∞) ≤ ↑q) r

end
end MSS.Variation
#check MSS.Variation.V_le
#print axioms MSS.Variation.V_le
#check MSS.Variation.V_eq
#print axioms MSS.Variation.V_eq
#check MSS.Variation.liftObservation
#print axioms MSS.Variation.liftObservation
#check MSS.Variation.sampleUtility
#print axioms MSS.Variation.sampleUtility
#check MSS.Variation.exactV
#print axioms MSS.Variation.exactV
