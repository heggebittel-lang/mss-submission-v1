import MSSBinaryEight
import MSSUnitReport

/-! Report constructors and the nine trades on three goods. -/

namespace MSS.PL
noncomputable section

variable {ι : Type}

def valueOf (q : ι → Finset ι → ℝ → Prop) (j : ι) (S : Finset ι) : ℝ := by
  classical
  exact if h : ∃ t, q j S t then h.choose else 0

theorem valueOf_iff {q : ι → Finset ι → ℝ → Prop}
    (hp : ∀ j S t, q j S t → 0 < t) (hu : ∀ j S t u, q j S t → q j S u → t = u)
    (j : ι) (S : Finset ι) (t : ℝ) :
    q j S t ↔ 0 < valueOf q j S ∧ valueOf q j S = t := by
  unfold valueOf
  split
  · rename_i h
    exact ⟨fun p => ⟨hp _ _ _ h.choose_spec,hu _ _ _ _ h.choose_spec p⟩,
      fun p => p.2 ▸ h.choose_spec⟩
  rename_i h
  exact ⟨fun p => (h ⟨_,p⟩).elim,fun p => (lt_irrefl _ p.1).elim⟩

/-- Sort the set of distinct positive thresholds, retaining every original
question. Only positivity, legality and uniqueness per trade are required. -/
def ofAsks [Fintype ι] [DecidableEq ι] (q : ι → Finset ι → ℝ → Prop)
    (hl : ∀ j S t, q j S t → S.Nonempty ∧ j ∉ S ∧ 0 < t)
    (hu : ∀ j S t u, q j S t → q j S u → t = u) : Report ι := by
  classical
  let vals (j : ι) := (Finset.univ.filter fun S => 0 < valueOf q j S).image (valueOf q j)
  have mem (j : ι) (t : ℝ) : t ∈ vals j ↔ ∃ S, q j S t := by
    simp only [vals,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    exact exists_congr fun S => (valueOf_iff (fun j S t h => (hl j S t h).2.2) hu j S t).symm
  refine ⟨q,hl,hu,fun j => (vals j).sort (· ≤ ·),fun j t =>
    (Finset.mem_sort (s := vals j) (r := (· ≤ ·))).trans (mem j t),?_⟩
  intro j y
  apply MSS.Unit.times_of_pairwise
  · exact ((vals j).pairwise_sort (· ≤ ·) |>.and ((vals j).sort_nodup (· ≤ ·))).imp
      (fun p => lt_of_le_of_ne p.1 p.2)
  intro t h
  obtain ⟨S,e⟩ := (mem j t).mp ((Finset.mem_sort (s := vals j) (r := (· ≤ ·))).mp h)
  exact (hl j S t e).2.2

end
end MSS.PL

namespace MSS.Three
open PL Binary
noncomputable section

abbrev Trade3 := Fin 3 × Finset (Fin 3)

def slot : Fin 9 → Trade3 :=
  ![(0,{1}),(0,{2}),(0,{1,2}),(1,{2}),(1,{0}),(1,{0,2}),(2,{0}),(2,{1}),(2,{0,1})]

theorem slotLegal : ∀ i, (slot i).2.Nonempty ∧ (slot i).1 ∉ (slot i).2 := by decide

theorem slotInj : Function.Injective slot := by
  unfold Function.Injective
  decide

theorem slotCovers : ∀ j : Fin 3, ∀ S : Finset (Fin 3), S.Nonempty → j ∉ S →
    ∃ i, slot i = (j,S) := by decide

def Correspond (R : Report (Fin 3)) (D : Data) :=
  ∀ i t, R.asks (slot i).1 (slot i).2 t ↔ 0 < time D i ∧ time D i = t

def encode (R : Report (Fin 3)) : Data :=
  let v := fun i => valueOf R.asks (slot i).1 (slot i).2
  ⟨⟨v 0,v 1,v 2⟩,⟨v 3,v 4,v 5⟩,⟨v 6,v 7,v 8⟩⟩

theorem encode_spec (R : Report (Fin 3)) : Correspond R (encode R) := by
  intro i t
  have eq : time (encode R) i = valueOf R.asks (slot i).1 (slot i).2 := by fin_cases i <;> rfl
  rw [eq]
  exact valueOf_iff (fun j S t h => (R.legal j S t h).2.2) R.unique _ _ _

def Data.raw (D : Data) : Report (Fin 3) := by
  apply ofAsks (fun j S t => ∃ i, slot i = (j,S) ∧ 0 < time D i ∧ time D i = t)
  · rintro j S t ⟨i,p,u,rfl⟩
    have e := slotLegal i
    rw [p] at e
    exact ⟨e.1,e.2,u⟩
  rintro j S _ _ ⟨i,p,_,rfl⟩ ⟨k,q,_,rfl⟩
  rw [slotInj (p.trans q.symm)]

theorem Data.raw_spec (D : Data) : Correspond D.raw D := by
  intro i t
  constructor
  · rintro ⟨k,p,q,rfl⟩
    have e : k = i := slotInj p
    subst k
    exact ⟨q,rfl⟩
  exact fun h => ⟨i,rfl,h⟩

variable {R : Report (Fin 3)} {D : Data}

theorem Correspond.cost (h : Correspond R D) : R.support.card = D.cost := by
  let active := Finset.univ.filter (fun i => 0 < time D i)
  have eq : R.support = active.image slot := by
    ext ⟨j,S⟩
    rw [Report.mem,Finset.mem_image]
    constructor
    · rintro ⟨t,a⟩
      obtain ⟨g,b,_⟩ := R.legal _ _ _ a
      obtain ⟨i,e⟩ := slotCovers j S g b
      have q := h i t
      rw [e] at q
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(q.mp a).1⟩,e⟩
    rintro ⟨i,p,q⟩
    have a := (h i _).mpr ⟨(Finset.mem_filter.mp p).2,rfl⟩
    rw [q] at a
    exact ⟨_,a⟩
  rw [eq,Finset.card_image_of_injective _ slotInj]
  unfold active
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,add_zero,Data.cost,Row.cost,add_assoc]
  rfl


def Match (D : Data) (W : Values) (L : Fin 3 → ℝ → ℝ) :=
  D.d.matchesAt (W {1}) (W {2}) (W {1,2}) (L 0) ∧
  D.e.matchesAt (W {2}) (W {0}) (W {0,2}) (L 1) ∧
  D.f.matchesAt (W {0}) (W {1}) (W {0,1}) (L 2)

theorem match_iff (D : Data) (W : Values) (L : Fin 3 → ℝ → ℝ) :
    Match D W L ↔ ∀ i, 0 < time D i → L (slot i).1 (time D i) = W (slot i).2 := by
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,k⟩⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g
    · exact h
    · exact k
  intro p
  exact ⟨⟨p 0,p 1,p 2⟩,⟨p 3,p 4,p 5⟩,⟨p 6,p 7,p 8⟩⟩

theorem Correspond.matches (h : Correspond R D) (W : Values) (L : Fin 3 → ℝ → ℝ) :
    (∀ j S t, R.asks j S t → L j t = W S) ↔ Match D W L := by
  rw [match_iff]
  constructor
  · intro p i a
    exact p _ _ _ ((h i _).mpr ⟨a,rfl⟩)
  intro p j S t a
  obtain ⟨g,b,_⟩ := R.legal _ _ _ a
  obtain ⟨i,e⟩ := slotCovers j S g b
  have q := h i t
  rw [e] at q
  obtain ⟨u,rfl⟩ := q.mp a
  have v := p i u
  rw [e] at v
  exact v

theorem Correspond.behavior (h : Correspond R D) (γ : ℝ) (P : Prop) :
    Implemented R γ P ↔ Behavior D γ P := by
  constructor
  · rintro ⟨W,L,u,g,m,c,s,z,p,f⟩
    refine ⟨W,L,u,g,m,c,s,z,p,(h.matches W L).mp ?_⟩
    intro j S t a
    obtain ⟨_,n,b⟩ := R.legal j S t a
    exact (sub_eq_zero.mp ((p S j n t b.le).symm.trans (f j S t a))).symm
  rintro ⟨W,L,u,g,m,c,s,z,p,f⟩
  refine ⟨W,L,u,g,m,c,s,z,p,?_⟩
  intro j S t a
  obtain ⟨_,n,b⟩ := R.legal j S t a
  rw [p S j n t b.le,(h.matches W L).mpr f _ _ _ a,sub_self]

variable {γ : ℝ}

theorem rawEight (hg : 0 < γ) (hu : γ ≤ 1) :
    IsLeast {q : ℕ | ∃ R : Report (Fin 3), R.support.card = q ∧
      Implemented R γ False ∧ ¬ Implemented R γ True} 8 := by
  obtain ⟨⟨D,q,a,b⟩,low⟩ := exactBehavior hg hu
  constructor
  · exact ⟨D.raw,D.raw_spec.cost.trans q,(D.raw_spec.behavior γ False).mpr a,
      fun p => b ((D.raw_spec.behavior γ True).mp p)⟩
  rintro _ ⟨R,rfl,a,b⟩
  have p := encode_spec R
  exact low ⟨encode R,p.cost.symm,(p.behavior γ False).mp a,
    fun q => b ((p.behavior γ True).mpr q)⟩

theorem rawOpenEight (hg : 0 < γ) (hu : γ ≤ 1) :
    ∀ a b c d e f g h : ℝ, Near a 1 → Near b (1+1/γ) → Near c (2+1/γ) →
      Near d 1 → Near e (3/2) → Near f (5/2) → Near g 1 → Near h 2 →
      let R := (design a b c d e f g h).raw
      R.support.card = 8 ∧ Implemented R γ False ∧ ¬ Implemented R γ True := by
  intro a b c d e f g h ha hb hc hd he hf hi hj
  obtain ⟨q,p,u⟩ := openBehavior hg hu a b c d e f g h ha hb hc hd he hf hi hj
  have r := (design a b c d e f g h).raw_spec
  exact ⟨r.cost.trans q,(r.behavior γ False).mpr p,fun v => u ((r.behavior γ True).mp v)⟩

end
end MSS.Three

namespace MSS.Binary
open PL Three
variable {γ : ℝ}

/-- Keep the price and the reply when replacing a slot by its actual trade. -/
def toTrade (q : Quote (Fin 9)) : Quote Trade3 := (slot q.1,q.2)

theorem records_iff {R : Report (Fin 3)} {D : Data} (h : Correspond R D)
    (s : Bool) (q : Quote (Fin 9)) :
    records R s (toTrade q) ↔ seen D s q := by
  constructor
  · rintro ⟨t,p,v⟩
    obtain ⟨a,rfl⟩ := (h q.1 t).mp p
    exact ⟨a,v⟩
  exact fun v => ⟨_,(h q.1 _).mpr ⟨v.1,rfl⟩,v.2⟩

theorem rawBinaryEight (hg : 0 < γ) (hu : γ ≤ 1) (s : Bool) :
    IsLeast (sizes (Fin 3) γ s (fun R => Implemented R γ True)) 8 := by
  obtain ⟨m,D,q,c,a,y,z⟩ := (exactEight hg hu s).1
  constructor
  · refine ⟨m.map toTrade,D.raw,by simpa using q,?_,(D.raw_spec.behavior γ False).mpr a,?_,?_⟩
    · intro j S t p
      obtain ⟨g,b,_⟩ := D.raw.legal _ _ _ p
      obtain ⟨i,e⟩ := slotCovers j S g b
      have l := D.raw_spec i t
      rw [e] at l
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (c i ((l.mp p).1))
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,e⟩
    · intro v hv
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      exact (records_iff D.raw_spec s q).mpr (y q hq)
    rintro ⟨R,f,v⟩
    exact z ⟨encode R,((encode_spec R).behavior γ True).mp f,
      fun u h => (records_iff (encode_spec R) false u).mp (v _ (List.mem_map.mpr ⟨u,h,rfl⟩))⟩
  intro n p
  obtain ⟨R,b,k,v⟩ := transfer p
  exact ((rawEight hg hu).2 ⟨R,rfl,k,v⟩).trans b

end MSS.Binary
#check MSS.Three.encode_spec
#print axioms MSS.Three.encode_spec
#check MSS.Three.Data.raw_spec
#print axioms MSS.Three.Data.raw_spec
#check MSS.Three.Correspond.cost
#print axioms MSS.Three.Correspond.cost
#check MSS.Three.Correspond.matches
#print axioms MSS.Three.Correspond.matches
#check MSS.Three.Correspond.behavior
#print axioms MSS.Three.Correspond.behavior
#check MSS.Three.rawEight
#print axioms MSS.Three.rawEight
#check MSS.Three.rawOpenEight
#print axioms MSS.Three.rawOpenEight
#check MSS.Binary.rawBinaryEight
#print axioms MSS.Binary.rawBinaryEight
