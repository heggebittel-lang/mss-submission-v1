import MSSUnitReport
import MSSSmall
namespace MSS.Unit
open PL
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem neighbor {D : Report ι} {j : ι} {x y : Option ι} (ne : x ≠ y)
    (p : Reach (reportGraph D j) x y ∨ Reach (reportGraph D j) y x) :
    ∃ a, a ≠ x ∧ ∃ r s t, Occurs D j r s x ∧ Occurs D j r t a := by
  by_contra h
  have e {a b} (l : (reportGraph D j).weak a b) : a = x ↔ b = x := by
    obtain ⟨r,s,t,u,v,_⟩ := l
    constructor
    · rintro rfl
      exact Classical.byContradiction fun n => h ⟨b,n,r,s,t,u,v⟩
    · rintro rfl
      exact Classical.byContradiction fun n => h ⟨a,n,r,t,s,v,u⟩
  have f {a b} (l : Reach (reportGraph D j) a b) : a = x ↔ b = x := by
    induction l with
    | refl => exact Iff.rfl
    | tail _ v ih => exact ih.trans (e v)
  rcases p with l|l
  · exact ne ((f l).mp rfl).symm
  · exact ne ((f l).mpr rfl).symm

theorem threeLower (D : Report ι) (j : ι) (s : Space.Single D) (h : Space.Consistent D)
    (force : (∀ v, Representation D j v → v (some j) < v none) ∨
      (∀ v, Representation D j v → v none < v (some j))) : 3 ≤ D.support.card := by
  classical
  have path : Reach (reportGraph D j) (some j) none ∨ Reach (reportGraph D j) none (some j) := by
    obtain ⟨a,b,_⟩ := reportIdentification D j s h
    rcases force with l|l
    · obtain ⟨u,v,r,e,t⟩ := a.mp l
      exact Or.inl ((r.tail ((reportGraph D j).strict_weak e)).trans t)
    · obtain ⟨u,v,r,e,t⟩ := b.mp l
      exact Or.inr ((r.tail ((reportGraph D j).strict_weak e)).trans t)
  obtain ⟨a,na,r,u,v,z,o⟩ := neighbor (by simp : (some j : Option ι) ≠ none) path
  obtain ⟨b,nb,q,t,w,f,g⟩ := neighbor (by simp : (none : Option ι) ≠ some j) path.symm
  have E : D.asks r {j} u := by simpa [Occurs] using z
  have nr : r ≠ j := by simpa using (D.legal _ _ _ E).2.1
  have eq : q = j := by simp [Occurs] at f; exact f.1
  subst q
  obtain ⟨i,rfl,I⟩ := o.resolve_right (fun e => nr e.2.1)
  obtain ⟨k,rfl,K⟩ := g.resolve_right (fun e => nb e.1)
  have ij : i ≠ j := by simpa using na
  let T : Finset (ι × Finset ι) := {(r,{j}),(r,{i}),(j,{k})}
  have sub : T ⊆ D.support := by
    intro x hx
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (D.mem _ _).mpr ⟨u,E⟩
    · exact (D.mem _ _).mpr ⟨v,I⟩
    · exact (D.mem _ _).mpr ⟨w,K⟩
  have card : T.card = 3 := by simp [T,nr,ij.symm]
  exact card ▸ Finset.card_le_card sub

omit [Fintype ι] [DecidableEq ι] in
theorem strictThree {D : Report ι} {A j k : ι} {u v w : ℝ}
    (a : D.asks j {A} u) (b : D.asks k {A} v) (c : D.asks k {j} w) (hu : u ≤ 1) (l : w < v)
    (f : Option ι → ℝ) (r : Representation D j f) : f (some j) < f none := by
  obtain ⟨L,_,m,o⟩ := r
  have e := (m k).2.1 (D.legal _ _ _ c).2.2.le (D.legal _ _ _ b).2.2.le l
  have g := (m j).2.1.monotoneOn (D.legal _ _ _ a).2.2.le (show (0:ℝ) ≤ 1 from zero_le_one) hu
  rw [o _ _ _ (Or.inl ⟨j,rfl,c⟩),o _ _ _ (Or.inl ⟨A,rfl,b⟩)] at e
  rw [o _ _ _ (Or.inl ⟨A,rfl,a⟩),o _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩)] at g
  exact e.trans_le g
end MSS.Unit
#check MSS.Unit.threeLower
#print axioms MSS.Unit.threeLower
#check MSS.Unit.strictThree
#print axioms MSS.Unit.strictThree
