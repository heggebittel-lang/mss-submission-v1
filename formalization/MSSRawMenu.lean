import MSSTurnDesign
import MSSSmall
import MSSGridExact

/-! The repeated-gain design as a raw report. Index zero of the sequence of
intervals is represented by the single question about A. -/

namespace MSS.Variation.Repeated
open PL Function
noncomputable section

def pairTimes (b : ℝ) : (s : List GapWidth) → Fin s.length → Bool → ℝ
  | [],i => Fin.elim0 i
  | (g,d)::s,i => Fin.cases (fun h => if h then b+g+d else b+g) (pairTimes (b+g+d) s) i

theorem pair_mem (b t : ℝ) (s : List GapWidth) :
    t ∈ knots b s ↔ ∃ i h, pairTimes b s i h = t := by
  induction s generalizing b with
  | nil => simp [knots]
  | cons p s ih =>
    rcases p with ⟨g,d⟩
    simp only [knots,List.mem_cons,ih]
    constructor
    · rintro (rfl | rfl | ⟨i,h,rfl⟩)
      · exact ⟨0,false,by simp [pairTimes]⟩
      · exact ⟨0,true,by simp [pairTimes]⟩
      exact ⟨i.succ,h,by simp [pairTimes]⟩
    rintro ⟨i,h,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · cases h <;> simp [pairTimes]
    exact Or.inr (.inr ⟨j,h,by simp [pairTimes]⟩)

theorem pair_increments (L : ℝ → ℝ) (A b : ℝ) (s : List GapWidth) :
    increments L A b s ↔
      ∀ i, L (pairTimes b s i true) - L (pairTimes b s i false) = A := by
  induction s generalizing b with
  | nil => simp [increments]
  | cons p s ih =>
    rcases p with ⟨g,d⟩
    rw [increments,ih]
    constructor
    · rintro ⟨q,u⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [pairTimes] using q
      simpa [pairTimes] using u j
    intro q
    exact ⟨by simpa [pairTimes] using q 0,fun i => by simpa [pairTimes] using q i.succ⟩

abbrev Slot (r : ℕ) := Option (Fin r × Bool)

def timeAt (b : ℝ) (s : List GapWidth) : Slot s.length → ℝ
  | none => b
  | some (i,h) => pairTimes b s i h

theorem time_mem (b t : ℝ) (s : List GapWidth) :
    t ∈ b :: knots b s ↔ ∃ z, timeAt b s z = t := by
  rw [List.mem_cons,pair_mem]
  constructor
  · rintro (rfl|⟨i,h,rfl⟩)
    · exact ⟨none,rfl⟩
    exact ⟨some (i,h),rfl⟩
  rintro ⟨(_|⟨i,h⟩),e⟩
  · exact Or.inl e.symm
  exact Or.inr ⟨i,h,e⟩

variable {ι : Type} {r : ℕ} {s : List GapWidth} {b : ℝ}

/-- All goods used in the design are distinct. -/
structure Goods (ι : Type) (r : ℕ) where
  J : ι
  A : ι
  B : Fin r ↪ ι
  JA : J ≠ A
  JB : ∀ i, J ≠ B i
  AB : ∀ i, A ≠ B i

variable [DecidableEq ι]

def Goods.gift (D : Goods ι r) : Slot r → Finset ι
  | none => {D.A}
  | some (i,false) => {D.B i}
  | some (i,true) => {D.A,D.B i}

theorem Goods.giftLegal (D : Goods ι r) (z : Slot r) :
    (D.gift z).Nonempty ∧ D.J ∉ D.gift z := by
  rcases z with _|⟨i,_|_⟩ <;> simp [gift,D.JA,D.JB]

theorem Goods.giftInj (D : Goods ι r) : Injective D.gift := by
  have h (i : Fin r) (a : Bool) : D.B i ∈ D.gift (some (i,a)) := by cases a <;> simp [gift]
  rintro (_|⟨i,a⟩) (_|⟨j,c⟩) p
  · rfl
  · have q := h j c
    rw [← p] at q
    simp [gift,(D.AB j).symm] at q
  · have q := h i a
    rw [p] at q
    simp [gift,(D.AB i).symm] at q
  have q := h i a
  rw [p] at q
  have eq : i = j := by cases c <;> simpa [gift,(D.AB i).symm] using q
  subst j
  have k : D.A ∈ D.gift (some (i,a)) ↔ D.A ∈ D.gift (some (i,c)) := by rw [p]
  cases a <;> cases c <;> first | rfl | simp [gift,D.AB] at k

def Goods.report (D : Goods ι s.length) (hb : 0 < b) (hs : Positive s) : Report ι := by
  have grid : Grid 0 (b :: knots b s) := ⟨hb,knots_grid s hs b⟩
  have v := grid_pair grid
  refine ⟨fun j S t => j = D.J ∧ ∃ z, D.gift z = S ∧ timeAt b s z = t,?_,?_,
    (fun j => if j = D.J then b :: knots b s else []),?_,?_⟩
  · rintro _ _ _ ⟨rfl,z,rfl,rfl⟩
    exact ⟨(D.giftLegal z).1,(D.giftLegal z).2,v.2 _ ((time_mem _ _ _).mpr ⟨_,rfl⟩)⟩
  · rintro j _ _ _ ⟨_,z,rfl,rfl⟩ ⟨_,w,q,rfl⟩
    rw [D.giftInj q]
  · intro j t
    by_cases a : j = D.J
    · simp only [a,if_true,true_and,time_mem]
      exact ⟨fun ⟨z,e⟩ => ⟨_,z,rfl,e⟩,fun ⟨_,z,_,e⟩ => ⟨z,e⟩⟩
    simp [a]
  intro j y
  split_ifs
  · exact MSS.Unit.times_of_pairwise v.1 v.2 y
  trivial

theorem Goods.questions [Fintype ι] (D : Goods ι s.length) (hb : 0 < b) (hs : Positive s) :
    (D.report hb hs).support.card = 2*s.length+1 := by
  let label := fun z => (D.J,D.gift z)
  have inj : Injective label := fun _ _ p => D.giftInj (congrArg Prod.snd p)
  have eq : (D.report hb hs).support = Finset.univ.image label := by
    ext ⟨j,S⟩
    rw [Report.mem,Finset.mem_image]
    constructor
    · rintro ⟨_,rfl,z,rfl,rfl⟩
      exact ⟨z,Finset.mem_univ _,rfl⟩
    rintro ⟨z,_,q⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    exact ⟨_,rfl,z,rfl,rfl⟩
  rw [eq,Finset.card_image_of_injective _ inj]
  simp [Slot,mul_comm]


theorem Goods.budget_iff (D : Goods ι s.length) (hb : 0 < b) (hs : Positive s) (k : ℕ) :
    CurveCap (D.report hb hs) 1 k ↔ k ∈ Budgets b s := by
  constructor
  · rintro ⟨W,L,g,cap,fit⟩
    obtain ⟨x,hx,eq⟩ := (additive_iff W).mp g
    have obs (z : Slot s.length) : L D.J (timeAt b s z) = ∑ i ∈ D.gift z, x i :=
      (fit _ _ _ ⟨rfl,z,rfl,rfl⟩).trans (eq _)
    refine ⟨L D.J,x D.A,(cap D.J).1,hx _,by simpa [timeAt,gift] using obs none,
      (pair_increments _ _ _ _).mpr ?_,(cap D.J).2⟩
    intro i
    have a := obs (some (i,false))
    have c := obs (some (i,true))
    simp [timeAt,gift,D.AB] at a c
    rw [a,c,add_sub_cancel_right]
  rintro ⟨L,A,loss,pos,v,inc,cap⟩
  classical
  let x (j : ι) := if h : ∃ i, D.B i = j then L (pairTimes b s h.choose false) else A
  have xA : x D.A = A := by
    have ne : ¬ ∃ i, D.B i = D.A := fun ⟨i,p⟩ => D.AB i p.symm
    simp [x,ne]
  have xB (i : Fin s.length) : x (D.B i) = L (pairTimes b s i false) := by
    have p : ∃ j, D.B j = D.B i := ⟨i,rfl⟩
    rw [show x (D.B i) = _ from dif_pos p,D.B.injective p.choose_spec]
  have px (j : ι) : 0 < x j := by
    unfold x
    split
    · rename_i h
      have z := (grid_pair (knots_grid s hs b)).2 _
        ((pair_mem _ _ _).mpr ⟨h.choose,false,rfl⟩)
      have a := hb.trans z
      simpa [loss.2.2.1] using loss.2.1 (le_refl (0:ℝ)) a.le a
    exact pos
  refine ⟨fun S => ∑ i ∈ S, x i,fun _ => L,(additive_iff _).mpr ⟨x,px,fun _ => rfl⟩,
    fun _ => ⟨loss,cap⟩,?_⟩
  rintro _ _ _ ⟨rfl,z,rfl,rfl⟩
  rcases z with _|⟨i,_|_⟩
  · simp [gift,timeAt,xA,v]
  · simp [gift,timeAt,xB]
  simp [gift,timeAt,xA,xB,D.AB]
  exact sub_eq_iff_eq_add.mp ((pair_increments _ _ _ _).mp inc i)

theorem Goods.rawMinimum (D : Goods ι s.length) (hb : 0 < b) (hs : Positive s) :
    IsLeast {k | CurveCap (D.report hb hs) 1 k} (ν (1/b :: s.map (fun p => 1/p.2))) ∧
    IsLeast {k | FiniteCap (D.report hb hs) 1 k} (ν (1/b :: s.map (fun p => 1/p.2))) := by
  have e : {k | CurveCap (D.report hb hs) 1 k} = Budgets b s :=
    Set.ext (D.budget_iff hb hs)
  rw [identicalBudgets,e]
  exact ⟨minimum b hb s hs,minimum b hb s hs⟩

omit [DecidableEq ι] in
theorem enoughGoods [Fintype ι] (h : r+2 ≤ Fintype.card ι) : Nonempty (Goods ι r) := by
  let a : Fin (r+2) ↪ ι :=
    (Fin.castLEEmb h).trans (Fintype.equivFin ι).symm.toEmbedding
  let B : Fin r ↪ ι := ⟨fun i => a i.succ.succ,fun i j p => by
    have q := a.injective p
    simpa using q⟩
  exact ⟨⟨a 0,a 1,B,fun p => by have q := a.injective p; simp at q,
    fun i p => by have q : (0 : Fin (r+2)) = i.succ.succ := a.injective p; simp [Fin.ext_iff] at q,
    fun i p => by have q : (1 : Fin (r+2)) = i.succ.succ := a.injective p; simp [Fin.ext_iff] at q⟩⟩

theorem forceRaw [Fintype ι] (K : ℕ) (hn : K+4 ≤ Fintype.card ι) :
    ∃ D : Report ι, D.support.card = 2*K+5 ∧
      IsLeast {k | CurveCap D 1 k} (K+1) ∧ IsLeast {k | FiniteCap D 1 k} (K+1) := by
  obtain ⟨s,hs,len,goods,m⟩ := forceTurns K (Fintype.card ι) hn
  obtain ⟨D⟩ := enoughGoods goods
  have n (v : List GapWidth) (b : ℝ) : (knots b v).length = 2*v.length := by
    induction v generalizing b with
    | nil => rfl
    | cons p v ih =>
      rcases p with ⟨g,d⟩
      simp only [knots,List.length_cons,ih]
      omega
  rw [n] at len
  have eq := m.unique (menuMinimum 1 zero_lt_one _ hs)
  refine ⟨D.report zero_lt_one hs,(D.questions zero_lt_one hs).trans len,?_⟩
  rw [eq]
  exact D.rawMinimum zero_lt_one hs

end
end MSS.Variation.Repeated
#check MSS.Variation.Repeated.Goods.questions
#print axioms MSS.Variation.Repeated.Goods.questions
#check MSS.Variation.Repeated.Goods.budget_iff
#print axioms MSS.Variation.Repeated.Goods.budget_iff
#check MSS.Variation.Repeated.Goods.rawMinimum
#print axioms MSS.Variation.Repeated.Goods.rawMinimum
#check MSS.Variation.Repeated.forceRaw
#print axioms MSS.Variation.Repeated.forceRaw
