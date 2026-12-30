import MSSVariationValues

/-! Section 5.4. Actual values of the grid supremum on the payment axis
and across all components of a utility. -/
namespace MSS.Variation
open PL Set
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Report ι} {k : ℕ}

theorem V_zero (L : ℝ → ℝ) :
    V L = 0 ↔ ConvexOn ℝ (Ici 0) L ∨ ConcaveOn ℝ (Ici 0) L := by
  rw [← zeroVariation]
  simpa using (V_le (L := L) (k := 0))

theorem capAtOne (D : Report ι) (k : ℕ) :
    CurveCap D 1 k ↔ ∃ d ∈ observationValues D, d ≤ k := by
  rw [← cap_iff]
  constructor
  · rintro ⟨W,Y,g,h,z,s⟩
    obtain ⟨x,p,f⟩ := (additive_iff W).mp g
    refine ⟨_,⟨x,Y,p,fun j S a b => (h j S a b).trans (f S),z,fun j => (s j).1,rfl⟩,?_⟩
    exact Finset.sup_le fun i _ => (s i).2
  rintro ⟨_,⟨x,Y,p,h,z,s,rfl⟩,m⟩
  refine ⟨fun S => ∑ i ∈ S, x i,Y,(additive_iff _).mpr ⟨x,p,fun _ => rfl⟩,h,z,fun i => ⟨s i,?_⟩⟩
  exact (Finset.le_sup (f := fun j => ν (slopes (Y j) 0 (D.nodes j)))
    (Finset.mem_univ i)).trans m

theorem leastV_of_cap (h : IsLeast {d | CurveCap D 1 d} k) :
    IsLeast (observationValues D) k ∧ IsLeast (utilityValues D) (k : ℕ∞) := by
  have l : IsLeast (observationValues D) k := by
    obtain ⟨c,w,b⟩ := (capAtOne D k).mp h.1
    have lower : ∀ d ∈ observationValues D, k ≤ d :=
      fun d m => h.2 ((capAtOne D d).mpr ⟨d,m,le_rfl⟩)
    exact ⟨(le_antisymm b (lower c w)) ▸ w,fun {d} => lower d⟩
  refine ⟨l,liftObservation l.1,?_⟩
  intro d m
  obtain ⟨c,w,b⟩ := sampleUtility m
  exact (show (k : ℕ∞) ≤ c by exact_mod_cast l.2 w).trans b

/-- The attainable variation of the payment loss alone. Other losses have
no imposed cap. Heights must still come from the same positive gains. -/
def axisValues (D : Report ι) (j : ι) : Set ℕ∞ :=
  {d | ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ), Gain 1 W ∧ (∀ i, Loss (L i)) ∧
    (∀ p S t, D.asks p S t → L p t = W S) ∧ V (L j) = d}

namespace Repeated
variable {s : List GapWidth} {b : ℝ}

theorem Goods.proposition5 (G : Goods ι s.length) (hb : 0 < b) (hs : Positive s) :
    let d := ν (1/b :: s.map (fun p => 1/p.2))
    let R := G.report hb hs
    R.support.card = 2*s.length+1 ∧ IsLeast (axisValues R G.J) (d : ℕ∞) ∧
    IsLeast (utilityValues R) (d : ℕ∞) ∧ IsLeast (observationValues R) d := by
  intro d R
  have bound : ∀ q ∈ axisValues R G.J, (d : ℕ∞) ≤ q := by
    rintro q ⟨W,L,g,m,fit,rfl⟩
    obtain ⟨x,hx,eq⟩ := (additive_iff W).mp g
    have obs (z : Slot s.length) : L G.J (timeAt b s z) = ∑ i ∈ G.gift z, x i :=
      (fit _ _ _ ⟨rfl,z,rfl,rfl⟩).trans (eq _)
    have inc : increments (L G.J) (x G.A) b s := by
      apply (pair_increments _ _ _ _).mpr
      intro i
      have a := obs (some (i,false))
      have c := obs (some (i,true))
      simp [timeAt,gift,G.AB] at a c
      rw [a,c,add_sub_cancel_right]
    obtain ⟨t,a,f⟩ := lower (L G.J) (x G.A) b s hs (hx _) hb inc
      (by simpa [timeAt,gift,(m G.J).2.2.1] using obs none)
    refine (show (d : ℕ∞) ≤ ν (slopes (L G.J) 0 t) by exact_mod_cast f).trans ?_
    exact le_iSup (fun r : {r : List ℝ // Grid 0 r} =>
      (ν (slopes (L G.J) 0 r.val) : ℕ∞)) ⟨t,a⟩
  have a : IsLeast {k | CurveCap R 1 k} d := (G.rawMinimum hb hs).1
  obtain ⟨v,u⟩ := leastV_of_cap a
  obtain ⟨W,L,g,h,t⟩ := a.1
  have w : V (L G.J) ∈ axisValues R G.J := ⟨W,L,g,fun p => (h p).1,t,rfl⟩
  have e := le_antisymm (V_le.mpr (h G.J).2) (bound _ w)
  exact ⟨G.questions hb hs,⟨e ▸ w,fun {q} => bound q⟩,u,v⟩

theorem forceV (K : ℕ) (hn : K+4 ≤ Fintype.card ι) :
    ∃ R : Report ι, R.support.card = 2*K+5 ∧ IsLeast (utilityValues R) ((K+1 : ℕ) : ℕ∞) ∧
      IsLeast (observationValues R) (K+1) := by
  obtain ⟨R,p,h,_⟩ := forceRaw K hn
  obtain ⟨l,m⟩ := leastV_of_cap h
  exact ⟨R,p,m,l⟩

end Repeated
end
end MSS.Variation
#check MSS.Variation.V_zero
#print axioms MSS.Variation.V_zero
#check MSS.Variation.capAtOne
#print axioms MSS.Variation.capAtOne
#check MSS.Variation.leastV_of_cap
#print axioms MSS.Variation.leastV_of_cap
#check MSS.Variation.Repeated.Goods.proposition5
#print axioms MSS.Variation.Repeated.Goods.proposition5
#check MSS.Variation.Repeated.forceV
#print axioms MSS.Variation.Repeated.forceV
