import MSSOrder
namespace MSS.Unit
open PL
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Occurs (D : Report ι) (j : ι) (p : ι) (t : ℝ) (a : Option ι) :=
  (∃ i, a = some i ∧ D.asks p {i} t) ∨ (a = none ∧ p = j ∧ t = 1)

def reportGraph (D : Report ι) (j : ι) : Graph (Option ι) where
  weak a b := ∃ p s t, Occurs D j p s a ∧ Occurs D j p t b ∧ s ≤ t
  strict a b := ∃ p s t, Occurs D j p s a ∧ Occurs D j p t b ∧ s < t
  strict_weak := fun ⟨p,s,t,h,k,lt⟩ => ⟨p,s,t,h,k,lt.le⟩

-- The grid is the sorted list of distinct positive quantities after adding one.
structure Augmented (D : Report ι) (j : ι) where
  grid : ι → List ℝ
  cover : ∀ p t, t ∈ grid p ↔ ∃ a, Occurs D j p t a
  sorted : ∀ p (Y : ℝ → ℝ), Times 0 ((grid p).map (fun t => (t,Y t)))

def Representation (D : Report ι) (j : ι) (v : Option ι → ℝ) :=
  ∃ L : ι → ℝ → ℝ, (∀ a, 0 < v a) ∧ (∀ p, Loss (L p)) ∧
    ∀ p t a, Occurs D j p t a → L p t = v a

omit [Fintype ι] [DecidableEq ι] in
theorem occurrence_pos {D : Report ι} {j p t a} (h : Occurs D j p t a) : 0 < t := by
  rcases h with ⟨i,_,e⟩|⟨_,_,rfl⟩
  · exact (D.legal _ _ _ e).2.2
  exact zero_lt_one

omit [DecidableEq ι] in
theorem repr_iff (D : Report ι) (j : ι) (A : Augmented D j) (v : Option ι → ℝ) :
    Representation D j v ↔ Fits (reportGraph D j) v := by
  constructor
  · rintro ⟨L,pos,loss,o⟩
    refine ⟨pos,?_,?_⟩
    · rintro a b ⟨p,s,t,h,k,le⟩
      rw [← o _ _ _ h,← o _ _ _ k]
      exact (loss p).2.1.monotoneOn (occurrence_pos h).le (occurrence_pos k).le le
    rintro a b ⟨p,s,t,h,k,lt⟩
    rw [← o _ _ _ h,← o _ _ _ k]
    exact (loss p).2.1 (occurrence_pos h).le (occurrence_pos k).le lt
  intro h
  classical
  let Y := fun p t => if e : ∃ a, Occurs D j p t a then v (Classical.choose e) else 0
  have eq (p t a) (e : Occurs D j p t a) : Y p t = v a := by
    unfold Y
    let q : ∃ b, Occurs D j p t b := ⟨a,e⟩
    rw [dif_pos q]
    exact le_antisymm (h.2.1 _ _ ⟨p,t,t,Classical.choose_spec q,e,le_rfl⟩)
      (h.2.1 _ _ ⟨p,t,t,e,Classical.choose_spec q,le_rfl⟩)
  have aux (p : ι) (l : List ℝ) (b x : ℝ) (ord : Times b (l.map (fun t => (t,Y p t))))
      (mem : ∀ t ∈ l, ∃ a, Occurs D j p t a)
      (step : ∀ t a, b < t → Occurs D j p t a → x < v a) :
      strictPoints b x (l.map (fun t => (t,Y p t))) := by
    induction l generalizing b x with
    | nil => trivial
    | cons t l ih =>
      obtain ⟨a,e⟩ := mem t (by simp)
      refine ⟨ord.1,by change x < Y p t; rw [eq _ _ _ e]; exact step t a ord.1 e,
        ih t (Y p t) ord.2 (fun s hs => mem s (by simp [hs])) ?_⟩
      intro s c lt k
      rw [eq _ _ _ e]
      exact h.2.2 _ _ ⟨p,t,s,e,k,lt⟩
  have spec (p : ι) : ∃ L, Loss L ∧ PL.Fits L ((A.grid p).map (fun t => (t,Y p t))) := by
    have s := aux p (A.grid p) 0 0 (A.sorted p (Y p))
      (fun t k => (A.cover p t).mp k) (fun _ a _ _ => h.1 a)
    have r (b x k : ℝ) (l : List (ℝ × ℝ)) : Run 0 b x k l := by
      induction l generalizing b x k with
      | nil => trivial
      | cons i l ih => exact ⟨by simp,ih _ _ _⟩
    obtain ⟨L,k,m,_⟩ := construct ⟨s,r _ _ _ _⟩
    exact ⟨L,k,m⟩
  choose L k m using spec
  refine ⟨L,h.1,k,?_⟩
  intro p t a e
  exact (m p (t,Y p t) (List.mem_map.mpr ⟨t,(A.cover p t).mpr ⟨a,e⟩,rfl⟩)).trans (eq _ _ _ e)

omit [DecidableEq ι] in
theorem identified (D : Report ι) (j : ι) (A : Augmented D j)
    (h : ∃ v, Representation D j v) :
    ((∀ v, Representation D j v → v (some j) < v none) ↔ StrictPath (reportGraph D j) (some j) none) ∧
    ((∀ v, Representation D j v → v none < v (some j)) ↔ StrictPath (reportGraph D j) none (some j)) ∧
    ((∀ v, Representation D j v → v (some j) = v none) ↔
      Reach (reportGraph D j) (some j) none ∧ Reach (reportGraph D j) none (some j)) := by
  obtain ⟨v,h⟩ := h
  have k := (repr_iff D j A v).mp h
  simp_rw [repr_iff D j A]
  exact ⟨forceStrict k,forceStrict k,forceEqual k⟩

omit [DecidableEq ι] in
theorem incomparable (D : Report ι) (j : ι) (A : Augmented D j)
    {v} (h : Representation D j v)
    (a : ¬ Reach (reportGraph D j) (some j) none)
    (b : ¬ Reach (reportGraph D j) none (some j)) :
    (∃ u, Representation D j u ∧ u (some j) < u none) ∧
    (∃ u, Representation D j u ∧ u none < u (some j)) ∧
    ∃ u, Representation D j u ∧ u (some j) = u none := by
  simp_rw [repr_iff D j A]
  exact choices ((repr_iff D j A v).mp h) a b
end MSS.Unit
#check MSS.Unit.identified
#print axioms MSS.Unit.identified
#check MSS.Unit.incomparable
#print axioms MSS.Unit.incomparable


