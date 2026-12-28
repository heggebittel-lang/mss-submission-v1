import MSSUnit
import MSSGrid
import MSSSaturation
import Mathlib.Data.Finset.Sort
namespace MSS.Unit
open PL
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem times_of_pairwise {b : ℝ} {s : List ℝ} (h : s.Pairwise (· < ·))
    (a : ∀ t ∈ s, b < t) (Y : ℝ → ℝ) : Times b (s.map (fun t => (t,Y t))) := by
  induction s generalizing b with
  | nil => trivial
  | cons t s ih =>
    exact ⟨a t (by simp), ih (List.pairwise_cons.mp h).2 (List.pairwise_cons.mp h).1⟩

noncomputable def augment (D : Report ι) (j : ι) (h : Space.Single D) : Augmented D j := by
  classical
  let s := fun p => (D.nodes p).toFinset ∪ (if p = j then {1} else ∅)
  have mem (p t) : t ∈ s p ↔ ∃ a, Occurs D j p t a := by
    simp only [s,Finset.mem_union,List.mem_toFinset,D.cover]
    constructor
    · rintro (⟨S,e⟩|e)
      · obtain ⟨i,rfl⟩ := h _ _ _ e
        exact ⟨some i,Or.inl ⟨i,rfl,e⟩⟩
      by_cases pz : p = j
      · have t1 : t = 1 := by simpa [pz] using e
        exact ⟨none,Or.inr ⟨rfl,pz,t1⟩⟩
      simp [pz] at e
    · rintro ⟨a,⟨i,_,e⟩|⟨_,rfl,rfl⟩⟩
      · exact Or.inl ⟨_,e⟩
      exact Or.inr (by simp)
  refine ⟨fun p => (s p).sort (· ≤ ·),fun p t => (Finset.mem_sort (s := s p) (r := (· ≤ ·))).trans (mem p t),?_⟩
  intro p Y
  apply times_of_pairwise
  · have l := (s p).pairwise_sort (· ≤ ·)
    have n := (s p).sort_nodup (· ≤ ·)
    exact (l.and n).imp (fun p => lt_of_le_of_ne p.1 p.2)
  intro t e
  obtain ⟨a,k⟩ := (mem p t).mp ((Finset.mem_sort (s := s p) (r := (· ≤ ·))).mp e)
  exact occurrence_pos k

omit [Fintype ι] in
theorem initial (D : Report ι) (j : ι) (h : Space.Consistent D) :
    ∃ v, Representation D j v := by
  obtain ⟨W,L,z,i,m,o⟩ := h
  refine ⟨fun a => a.elim (L j 1) (fun t => W {t}),L,?_,m,?_⟩
  · intro a
    cases a with
    | none =>
      change 0 < L j 1
      rw [← (m j).2.2.1]
      exact (m j).2.1 (le_refl (0:ℝ)) (show (0:ℝ) ≤ 1 from zero_le_one) zero_lt_one
    | some t => simpa [z] using i t ∅ (by simp)
  rintro p t a (⟨i,rfl,e⟩|⟨rfl,rfl,rfl⟩)
  · exact o _ _ _ e
  rfl

theorem additive (D : Report ι) (j : ι) (h : Space.Single D) {v} (r : Representation D j v) :
    ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) (u : ι → ℝ → ℝ),
      Gain 1 W ∧ (∀ i, Loss (L i) ∧ W {i} = v (some i)) ∧ L j 1 = v none ∧
      (∀ i, Continuous (u i) ∧ StrictMono (u i) ∧ u i 0 = 0 ∧ u i 1 = v (some i)) ∧
      ∀ p S t, D.asks p S t → (∑ i, u i (Utility.trade S p t i)) = 0 := by
  obtain ⟨L,p,m,o⟩ := r
  let W := fun S : Finset ι => ∑ i ∈ S, v (some i)
  have e (i : ι) : W {i} = v (some i) := by simp [W]
  have k : Gain 1 W := (additive_iff W).mpr ⟨_,fun i => p (some i),fun _ => rfl⟩
  obtain ⟨u,s,g⟩ := additiveRealization k m
  refine ⟨W,L,u,k,fun i => ⟨m i,e i⟩,o _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩),
    fun i => ⟨(s i).1,(s i).2.1,(s i).2.2.1,(s i).2.2.2.1.trans (e i)⟩,?_⟩
  intro p S t a
  obtain ⟨i,rfl⟩ := h _ _ _ a
  rw [g _ _ (D.legal _ _ _ a).2.1 _ (D.legal _ _ _ a).2.2.le,e,
      o _ _ _ (Or.inl ⟨i,rfl,a⟩),sub_self]

theorem reportIdentification (D : Report ι) (j : ι) (s : Space.Single D) (h : Space.Consistent D) :
    ((∀ v, Representation D j v → v (some j) < v none) ↔ StrictPath (reportGraph D j) (some j) none) ∧
    ((∀ v, Representation D j v → v none < v (some j)) ↔ StrictPath (reportGraph D j) none (some j)) ∧
    ((∀ v, Representation D j v → v (some j) = v none) ↔
      Reach (reportGraph D j) (some j) none ∧ Reach (reportGraph D j) none (some j)) :=
  identified D j (augment D j s) (initial D j h)

end MSS.Unit
#check MSS.Unit.reportIdentification
#print axioms MSS.Unit.reportIdentification
#check MSS.Unit.additive
#print axioms MSS.Unit.additive
#check MSS.Unit.augment
#print axioms MSS.Unit.augment

