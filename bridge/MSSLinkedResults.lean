import MSSArcLink

/-! Completion, exact costs and independent starts in the report language. -/
namespace MSS.Link
open PL Kodd MSS.Singleton
noncomputable section
variable {n K : ℕ} {D : Report (Fin n)} {E : Finset (CompensationArc n)}
  {v : CompensationArc n → ℝ}

def AllPairs (R : Report (Fin n)) :=
  Space.Single R ∧ ∀ e : CompensationArc n, ∃ t, R.asks (arcTarget e) {arcSource e} t

def Projected (D : Report (Fin n)) (b : Bool) : Set ℕ :=
  {k | ∃ R, AllPairs R ∧ (∀ j S t, D.asks j S t → R.asks j S t) ∧ k ∈ Orders R b}

theorem Arcs.projected (h : Arcs D E v) (b : Bool) :
    Projected D b = fullOrders E v (policy b) := by
  ext k
  constructor
  · rintro ⟨R,⟨s,r⟩,c,p⟩
    obtain ⟨G,w,z,o⟩ := toArcs s
    have all : G = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro e
      obtain ⟨t,g⟩ := r e
      exact ((o.read (e := e) t).mp g).1
    subst G
    rw [o.orders z] at p
    obtain ⟨τ,u,m⟩ := p
    refine ⟨τ,u,w,fun e => z e (Finset.mem_univ _),?_,m⟩
    intro e t
    exact ((o.read (e := e) _).mp (c _ _ _ ((h.read (e := e) _).mpr ⟨t,rfl⟩))).2
  rintro ⟨τ,u,w,z,l,m⟩
  let R := report Finset.univ w (fun e _ => z e)
  have o : Arcs R Finset.univ w := report_spec _ _ _
  refine ⟨R,⟨o.single,fun e => ⟨w e,(o.read _).mpr ⟨Finset.mem_univ _,rfl⟩⟩⟩,?_,?_⟩
  · intro j S t p
    obtain ⟨e,a,rfl,rfl,rfl⟩ := (h _ _ _).mp p
    exact (o.read _).mpr ⟨Finset.mem_univ _,l e a⟩
  rw [o.orders (fun e _ => z e)]
  exact ⟨τ,u,m⟩

theorem theorem2 (s : Space.Single D) (b : Bool) {d : ℕ}
    (m : IsLeast (Orders D b) d) : IsLeast (Projected D b) (min d 1) := by
  obtain ⟨E,v,p,o⟩ := toArcs s
  rw [o.projected]
  rw [o.orders p] at m
  exact completion m

def costs (n K : ℕ) (b : Bool) : Set ℕ :=
  {q | ∃ D : Report (Fin n), Space.Single D ∧ D.support.card = q ∧
    K+1 ∈ Orders D b ∧ K ∉ Orders D b}

theorem costs_eq (n K : ℕ) (b : Bool) : costs n K b = physicalCosts n K b := by
  ext q
  constructor
  · rintro ⟨D,s,rfl,f⟩
    obtain ⟨E,v,p,o⟩ := toArcs s
    rw [o.orders p] at f
    exact ⟨E,v,p,o.size.symm,f⟩
  rintro ⟨E,v,p,rfl,f⟩
  have o := report_spec E v p
  refine ⟨_,o.single,o.size,?_⟩
  rwa [o.orders p]

theorem minimum (b : Bool) (hn : K+3 ≤ n) :
    IsLeast (costs n K b) (price b K) := by
  rw [costs_eq]
  exact (physicalMinimum b hn).1

theorem empty (b : Bool) (hn : n ≤ K+2) :
    costs n K b = ∅ := by rw [costs_eq,(physicalEmpty b hn).1]

theorem openMinimum (b : Bool) (hn : K+3 ≤ n) :
    ∃ (E : Finset (CompensationArc n)) (l u : E → ℝ) (α : Row n ℝ),
      E.card = price b K ∧ IsLeast (costs n K b) E.card ∧
      IsOpen (OpenDesign.thresholdBox l u) ∧ (OpenDesign.thresholdBox l u).Nonempty ∧
      (∀ i, 0 < α i) ∧
      ∀ a ∈ OpenDesign.thresholdBox l u,
        ∃ p : ∀ e ∈ E, 0 < readThreshold E a e,
          let R := report E (readThreshold E a) p
          Space.Single R ∧ R.support.card = E.card ∧
          (∀ e : E, R.asks (arcTarget e) {arcSource e} (a e)) ∧ Pinned R true (K+1) α ∧
          IsLeast (Orders R b) (K+1) ∧ IsLeast (Projected R b) 1 := by
  obtain ⟨E,c,l,u,α,o,w,g,m⟩ := physicalBox b hn
  refine ⟨E,l,u,α,c,c.symm ▸ minimum b hn,o,w,g,?_⟩
  intro a h
  obtain ⟨p,t,r,z⟩ := m a h
  have e := report_spec _ _ p
  refine ⟨p,e.single,e.size,fun i => (e.read _).mpr ⟨i.property,read_observed _ _ i⟩,
    ((e.tracks p).fixed .plus _ _).mp t,?_,?_⟩
  · exact (e.orders p b).symm ▸ r
  exact (e.projected b).symm ▸ z

def discrepancies (n q : ℕ) (b : Bool) : Set ℕ :=
  {d | ∃ D : Report (Fin n), Space.Single D ∧ D.support.card ≤ q ∧
    ∃ k l, IsLeast (Orders D b) k ∧ IsLeast (Projected D b) l ∧ k-l = d}

theorem discrepancies_eq (n q : ℕ) (b : Bool) :
    discrepancies n q b = drops n q b := by
  ext d
  constructor
  · rintro ⟨D,s,a,m⟩
    obtain ⟨E,v,p,o⟩ := toArcs s
    rw [o.orders p,o.projected] at m
    exact ⟨E,v,p,o.size.symm.le.trans a,m⟩
  rintro ⟨E,v,p,a,m⟩
  have o := report_spec _ _ p
  refine ⟨_,o.single,o.size.le.trans a,?_⟩
  rw [o.orders p,o.projected]
  exact m

theorem sharpDiscrepancy (n q : ℕ) (b : Bool) :
    IsGreatest (discrepancies n q b) (MSS.Singleton.bound n q b) := by
  rw [discrepancies_eq]
  exact gapMaximum n q b

theorem allDrops (d : ℕ) (b : Bool) :
    ∃ n, d ∈ discrepancies n (price b d) b := by
  obtain ⟨E,_,_,_,c,_,_,⟨a,m⟩,_,f⟩ := openMinimum (n := d+3) (K := d) b le_rfl
  obtain ⟨_,s,v,_,_,k,l⟩ := f a m
  exact ⟨d+3,_,s,v.le.trans c.le,_,_,k,l,by omega⟩

def freeCosts (n : ℕ) : Set ℕ :=
  {q | ∃ D : Report (Fin n), Space.Single D ∧ D.support.card = q ∧
    1 ∈ FreeOrders D ∧ 0 ∉ FreeOrders D}

theorem freeCosts_eq (n : ℕ) : freeCosts n = Five.budgets n := by
  ext q
  constructor
  · rintro ⟨D,s,rfl,h⟩
    obtain ⟨E,v,p,o⟩ := toArcs s
    rw [o.free p,o.free p] at h
    exact ⟨E,v,p,o.size.symm,h⟩
  rintro ⟨E,v,p,rfl,h⟩
  have o := report_spec _ _ p
  refine ⟨_,o.single,o.size,?_⟩
  rwa [o.free p,o.free p]

theorem independentSix (hn : 3 ≤ n) : IsLeast (freeCosts n) 6 := by
  rw [freeCosts_eq]
  exact Five.sixExact n hn

theorem independentOne (h : Space.Single D) (u : Space.Consistent D) :
    1 ∈ FreeOrders D := by
  obtain ⟨E,v,p,o⟩ := toArcs h
  obtain ⟨W,g,a⟩ := Space.singleton D h u (γ := 1) le_rfl (σ := 1) (.inl rfl)
  obtain ⟨α,x,eq⟩ := (additive_iff W).mp g
  have id : W = sumGifts α := funext eq
  obtain ⟨Y,e,s⟩ := (full D _ (fun i S n => sub_pos.mp (g.pos i S n)) g.zero).mpr a
  have t : Chart D α Y := ⟨x,fun j S t r => (e _ _ _ r).trans (congrFun id S),fun j => (s j).1⟩
  rw [o.free p]
  exact Five.singletonFree E v p α ((o.tracks p).toBase t)

end
end MSS.Link
#check MSS.Link.Arcs.projected
#print axioms MSS.Link.Arcs.projected
#check MSS.Link.theorem2
#print axioms MSS.Link.theorem2
#check MSS.Link.costs_eq
#print axioms MSS.Link.costs_eq
#check MSS.Link.minimum
#print axioms MSS.Link.minimum
#check MSS.Link.empty
#print axioms MSS.Link.empty
#check MSS.Link.openMinimum
#print axioms MSS.Link.openMinimum
#check MSS.Link.discrepancies_eq
#print axioms MSS.Link.discrepancies_eq
#check MSS.Link.sharpDiscrepancy
#print axioms MSS.Link.sharpDiscrepancy
#check MSS.Link.allDrops
#print axioms MSS.Link.allDrops
#check MSS.Link.freeCosts_eq
#print axioms MSS.Link.freeCosts_eq
#check MSS.Link.independentSix
#print axioms MSS.Link.independentSix
#check MSS.Link.independentOne
#print axioms MSS.Link.independentOne
