import MSSCycleLink
import MSSUnconditional

/-! The two notions of order on the actual bundle report, and the
pointwise lower bounds with the direction quantifiers displayed. -/
namespace MSS.Link
open PL Kodd MSS.Singleton Variation
noncomputable section
variable {n k : ℕ} {D : Report (Fin n)} {α : Row n ℝ}

/-- A common loss vector is chosen before any of the grids. On a
given grid the free policy permits a separate first label for each row. -/
theorem independentGrids (D : Report (Fin n)) (k : ℕ) (α : Row n ℝ) :
    Independent D k α ↔ (∀ j, 0 < α j) ∧ ∃ L, Exact D α L ∧
      ∀ j, Loss (L j) ∧ ∀ s, Grid 0 s → FreeSigns (α j) k (slopes (L j) 0 s) := by
  have eq (p : ∀ j, 0 < α j) := proposition2Free D (sumGifts α)
    (by intro j; simpa [sumGifts] using p j) k
  have a (j : Fin n) : sumGifts α {j} = α j := by simp [sumGifts]
  constructor
  · rintro ⟨Y,⟨p,o,t⟩,h⟩
    have r := eq p
    simp only [a] at r
    exact ⟨p,r.mp ⟨Y,o,fun j => ⟨t j,h j⟩⟩⟩
  rintro ⟨p,g⟩
  have r := eq p
  simp only [a] at r
  obtain ⟨Y,o,h⟩ := r.mpr g
  exact ⟨Y,⟨p,o,fun j => (h j).1⟩,fun j => (h j).2⟩

def FixedGridTest (D : Report (Fin n)) (b : Bool) (k : ℕ) (α : Row n ℝ) :=
  (∀ j, 0 < α j) ∧ ∃ Y, Exact D α Y ∧
    ∀ j, FiniteAssigned b (α j) k (points D Y j)

theorem fixedGrids (D : Report (Fin n)) (b : Bool) (k : ℕ) (α : Row n ℝ) :
    FixedGridTest D b k α ↔ (∀ j, 0 < α j) ∧ ∃ L, Exact D α L ∧
      ∀ j, Loss (L j) ∧ ∀ s, Grid 0 s → FixedSigns b (α j) k (slopes (L j) 0 s) := by
  apply and_congr_right
  intro p
  have a (j : Fin n) : sumGifts α {j} = α j := by simp [sumGifts]
  have r := proposition2 D (sumGifts α) (by intro j; rw [a]; exact p j) b k
  simp only [a] at r
  exact r

theorem commonGrids (D : Report (Fin n)) (k : ℕ) :
    (∃ b α, FixedGridTest D b k α) ↔
    ∃ (b : Bool) (α : Row n ℝ), (∀ j, 0 < α j) ∧ ∃ L, Exact D α L ∧
      ∀ j, Loss (L j) ∧ ∀ s, Grid 0 s → FixedSigns b (α j) k (slopes (L j) 0 s) :=
  exists_congr fun b => exists_congr fun α => fixedGrids D b k α

theorem restrictGrids (b : Bool) (h : FixedGridTest D b k α) : Pinned D b k α := by
  obtain ⟨p,L,o,g⟩ := (fixedGrids _ _ _ _).mp h
  have t (j) := D.sorted j (L j)
  have f (j) : PL.Fits (L j) (points D L j) := by
    intro q m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    rfl
  have v (j) := strict_of_loss (g j).1 0 0 le_rfl (g j).1.2.2.1 _ (t j) (f j)
  exact ⟨L,⟨p,o,v⟩,fun j => by
    unfold recorded
    rw [← observed_eq (g j).1.2.2.1 (f j)]
    exact (g j).2 _ (grid_knots _ _ _ (v j))⟩

theorem fixedLower (h : Space.Single D) (b : Bool) (u : ∃ α, Pinned D b (k+1) α)
    (v : ¬ ∃ α, Pinned D b k α) :
    k+3 ≤ n ∧ k+2+(k+3)/2 ≤ D.support.card := by
  obtain ⟨E,w,p,o⟩ := toArcs h
  have eq (r : ℕ) : singletonFeasible E w p (dir b) r ↔ ∃ α, Pinned D b r α := by
    apply exists_congr
    intro α
    have m := (o.tracks p).fixed (dir b) r α
    rw [sign_dir] at m
    exact m
  rw [o.size]
  exact physicalFixedLower E w p (dir b) ((eq _).mpr u) (mt (eq _).mp v)

theorem commonLower (h : Space.Single D) (bound : D.support.card ≤ k+2+(k+3)/2)
    (u : ∃ b α, Pinned D b (k+1) α) : ∃ b α, Pinned D b k α := by
  by_contra bad
  obtain ⟨b,α,p⟩ := u
  have e : D.support.card ∈ costs n k true :=
    ⟨D,h,rfl,⟨b,.inl rfl,α,p⟩,by rintro ⟨c,_,β,r⟩; exact bad ⟨c,β,r⟩⟩
  rw [costs_eq] at e
  have a := (physicalLower e).2
  simp only [price,if_true] at a
  omega

/-- The zero-order case does not require the higher-order premise. -/
theorem threeRaw (h : Space.Single D) (bound : D.support.card ≤ 3) :
    ∃ b α, Pinned D b 0 α := by
  obtain ⟨E,v,p,o⟩ := toArcs h
  let S : OrderedReport.Support n E := ⟨⟨Subtype.val,Subtype.val_injective⟩⟩
  let a : E → ℝ := fun i => v i
  have ha : ∀ i, 0 < a i := fun i => p i i.property
  have im (x) : x ∈ E ↔ ∃ i, S.arc i = x :=
    ⟨fun f => ⟨⟨x,f⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩
  have fits : 0 ∈ Orders D true := by
    rw [o.orders p,convertOrders true S a ha E v p im (fun _ => rfl)]
    apply ThreeEdges.unconditional
    rwa [OrderedReport.Support.queryCount,Fintype.card_coe,← o.size]
  obtain ⟨s,_,α,c⟩ := fits
  exact ⟨s,α,c⟩

theorem commonZero (h : Space.Single D) (bound : D.support.card ≤ 3)
    (u : ∃ b α, Pinned D b 1 α) : ∃ b α, Pinned D b 0 α :=
  commonLower (k := 0) h bound u

theorem independentHigher (h : Space.Single D) (p : 0 < k) (m : k+1 ∈ FreeOrders D) :
    k ∈ FreeOrders D := by
  obtain ⟨E,v,a,o⟩ := toArcs h
  rw [o.free a] at m ⊢
  obtain ⟨α,b,_⟩ := m
  obtain ⟨β,t,c⟩ := Five.singletonFree E v a α b
  refine ⟨β,t,?_⟩
  intro st f
  obtain ⟨τ,w⟩ := c st f
  exact ⟨τ,reversal_mono p w⟩

theorem independentLower (h : Space.Single D) (f : k ∈ FreeOrders D)
    (z : 0 ∉ FreeOrders D) : 3 ≤ n ∧ 6 ≤ D.support.card := by
  obtain ⟨E,v,a,o⟩ := toArcs h
  rw [o.free a] at f z
  obtain ⟨α,b⟩ := f
  have q := Five.sixLower E v a b z
  rw [o.size]
  refine ⟨?_,q⟩
  by_contra! bad
  have t := Finset.card_le_univ E
  have card : Fintype.card (CompensationArc n) ≤ n*n :=
    (Fintype.card_subtype_le _).trans (by simp)
  nlinarith

end
end MSS.Link
#check MSS.Link.independentGrids
#print axioms MSS.Link.independentGrids
#check MSS.Link.fixedGrids
#print axioms MSS.Link.fixedGrids
#check MSS.Link.commonGrids
#print axioms MSS.Link.commonGrids
#check MSS.Link.restrictGrids
#print axioms MSS.Link.restrictGrids
#check MSS.Link.fixedLower
#print axioms MSS.Link.fixedLower
#check MSS.Link.commonLower
#print axioms MSS.Link.commonLower
#check MSS.Link.threeRaw
#print axioms MSS.Link.threeRaw
#check MSS.Link.commonZero
#print axioms MSS.Link.commonZero
#check MSS.Link.independentHigher
#print axioms MSS.Link.independentHigher
#check MSS.Link.independentLower
#print axioms MSS.Link.independentLower
