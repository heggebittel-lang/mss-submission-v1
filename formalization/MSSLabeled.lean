import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import MSSIncidence
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sum
namespace MSS.Incidence
open Fintype Function
noncomputable section

variable {t : ℕ} {X : Type} [Fintype X]
abbrev Src (t : ℕ) := Fin (t+1)
abbrev Rest (i : Src t) := {j : Src t // j ≠ i}
abbrev Edges (t : ℕ) (X : Type) := Src t → Fin t ⊕ X

def Legal (ok : Src t → X → Prop) (f : Edges t X) :=
  (∀ y : Fin t, ∃ i, f i = .inl y) ∧ ∀ i x, f i = .inr x → ok i x

def Redundant (f : Edges t X) (i : Src t) :=
  (∃ x, f i = .inr x) ∨ ∃ j, j < i ∧ f j = f i

theorem restCard (i : Src t) : card (Rest i) = t := by
  simp [Rest,Src,card_subtype_compl]

omit [Fintype X] in
theorem remaining {ok : Src t → X → Prop} {f : Edges t X} (l : Legal ok f)
    {i : Src t} (r : Redundant f i) :
    ∃ e : Rest i ≃ Fin t, ∀ j, f j.val = .inl (e j) := by
  have hit (y : Fin t) : ∃ j : Rest i, f j.val = .inl y := by
    obtain ⟨j,h⟩ := l.1 y
    by_cases n : j = i
    · subst j
      rcases r with ⟨x,v⟩|⟨k,u,v⟩
      · simp [h] at v
      exact ⟨⟨k,u.ne⟩,v.trans h⟩
    exact ⟨⟨j,n⟩,h⟩
  choose g hg using hit
  have inj : Injective g := by
    intro y z a
    have q := hg y
    rw [a,hg z] at q
    exact (Sum.inl.inj q).symm
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,by rw [restCard,card_fin]⟩)
  refine ⟨e.symm,fun j => ?_⟩
  have q : f (e (e.symm j)).val = .inl (e.symm j) := hg _
  simpa using q

omit [Fintype X] in
theorem uniqueEdge {ok : Src t → X → Prop} {f : Edges t X} (l : Legal ok f) :
    ∃! i, Redundant f i := by
  classical
  have ex : ∃ i, Redundant f i := by
    by_contra no
    have h (i) : ∃ y, f i = .inl y := by
      cases e : f i with
      | inl y => exact ⟨_,rfl⟩
      | inr x => exact (no ⟨i,Or.inl ⟨x,e⟩⟩).elim
    choose g hg using h
    have inj : Injective g := by
      intro a b q
      have eq : f a = f b := by rw [hg,hg,q]
      rcases lt_trichotomy a b with u|u|u
      · exact (no ⟨b,Or.inr ⟨a,u,eq⟩⟩).elim
      · exact u
      exact (no ⟨a,Or.inr ⟨b,u,eq.symm⟩⟩).elim
    have := card_le_of_injective g inj
    simp [Src] at this
  have lower (i j) (u : Redundant f i) (v : Redundant f j) (h : i < j) : False := by
    obtain ⟨e,p⟩ := remaining l v
    have q : f i = .inl (e ⟨i,h.ne⟩) := p ⟨i,h.ne⟩
    rcases u with ⟨x,w⟩|⟨k,a,w⟩
    · simp [q] at w
    have z : f k = .inl (e ⟨k,(a.trans h).ne⟩) := p ⟨k,(a.trans h).ne⟩
    rw [z,q] at w
    exact a.ne (congrArg Subtype.val (e.injective (Sum.inl.inj w)))
  obtain ⟨i,u⟩ := ex
  exact ⟨i,u,fun j v => le_antisymm (le_of_not_gt (lower i j u v)) (le_of_not_gt (lower j i v u))⟩
abbrev Choice (ok : Src t → X → Prop) (i : Src t) :=
  {x : X // ok i x} ⊕ {j : Src t // j < i}

abbrev Code (ok : Src t → X → Prop) :=
  Σ i : Src t, (Rest i ≃ Fin t) × Choice ok i

def dest {ok : Src t → X → Prop} {i : Src t} (e : Rest i ≃ Fin t) :
    Choice ok i → Fin t ⊕ X
  | .inl x => .inr x.val
  | .inr j => .inl (e ⟨j.val,j.property.ne⟩)

def draw {ok : Src t → X → Prop} (w : Code ok) : Edges t X :=
  fun j => if h : j ≠ w.1 then .inl (w.2.1 ⟨j,h⟩) else dest w.2.1 w.2.2

omit [Fintype X] in
theorem valid {ok : Src t → X → Prop} (w : Code ok) : Legal ok (draw w) ∧ Redundant (draw w) w.1 := by
  rcases w with ⟨i,e,d⟩
  constructor
  · constructor
    · intro y
      refine ⟨(e.symm y).val,?_⟩
      simp [draw,(e.symm y).property]
    · intro j x a
      by_cases h : j = i
      · subst j
        cases d with
        | inl z =>
          simp [draw,dest] at a
          exact a ▸ z.property
        | inr z => simp [draw,dest] at a
      simp [draw,h] at a
  · cases d with
    | inl x => exact Or.inl ⟨x.val,by simp [draw,dest]⟩
    | inr j => exact Or.inr ⟨j.val,j.property,by simp [draw,dest,j.property.ne]⟩

omit [Fintype X] in
theorem drawInj (ok : Src t → X → Prop) : Injective (draw (ok := ok)) := by
  rintro ⟨i,e,d⟩ ⟨j,g,b⟩ h
  have a := valid (ok := ok) ⟨i,e,d⟩
  have c := (valid (ok := ok) ⟨j,g,b⟩).2
  rw [← h] at c
  have eq : i = j := (uniqueEdge a.1).unique a.2 c
  subst j
  have eg : e = g := by
    apply Equiv.ext
    intro k
    simpa [draw,k.property] using congrFun h k.val
  subst g
  have z := congrFun h i
  cases d <;> cases b <;> simp [draw,dest] at z
  · exact congrArg (fun x => Sigma.mk i (e,Sum.inl x) : {x // ok i x} → Code ok) (Subtype.ext z)
  · congr 3
    exact Subtype.ext z

def coding (ok : Src t → X → Prop) : Code ok ≃ {f : Edges t X // Legal ok f} := by
  refine Equiv.ofBijective (fun w => ⟨draw w,(valid w).1⟩) ⟨fun _ _ h => drawInj ok (congrArg Subtype.val h),?_⟩
  rintro ⟨f,l⟩
  obtain ⟨i,r,_⟩ := uniqueEdge l
  obtain ⟨e,p⟩ := remaining l r
  have ex : ∃ d : Choice ok i, dest e d = f i := by
    rcases r with ⟨x,h⟩|⟨j,u,h⟩
    · exact ⟨.inl ⟨x,l.2 i x h⟩,h.symm⟩
    exact ⟨.inr ⟨j,u⟩,(p ⟨j,u.ne⟩).symm.trans h⟩
  obtain ⟨d,h⟩ := ex
  refine ⟨⟨i,e,d⟩,Subtype.ext (funext fun j => ?_)⟩
  by_cases q : j = i
  · subst j; simpa [draw] using h
  simpa [draw,q] using (p ⟨j,q⟩).symm

open scoped Classical
theorem graphCount (ok : Src t → X → Prop) :
    card {f : Edges t X // Legal ok f} =
      ((∑ i, card {x : X // ok i x}) + (t+1).choose 2) * t.factorial := by
  have rc (i : Src t) : card (Rest i ≃ Fin t) = t.factorial := by
    let e : Rest i ≃ Fin t := Fintype.equivOfCardEq (by rw [restCard,card_fin])
    rw [Fintype.card_equiv e,restCard]
  have less (i : Src t) : card {j : Src t // j < i} = i.val := by
    rw [Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun j : Src t => j < i)) = Finset.Iio i by ext; simp]
    exact Fin.card_Iio i
  rw [← card_congr (coding ok)]
  unfold Code
  simp only [card_sigma,card_prod,rc,Choice,card_sum,less]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_comm]
  have q : (∑ i : Fin (t+1), i.val) = (t+1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id,Nat.choose_two_right]
  rw [q]

abbrev Extra (t ell : ℕ) := Src t ⊕ Fin ell

def allowed (t ell : ℕ) (headJ : Bool) (i : Src t) (x : Extra t ell) :=
  (headJ = true ∧ i = 0) ∨ x ≠ .inl i

abbrev Graphs (t ell : ℕ) :=
  Σ h : Bool, {f : Edges t (Extra t ell) // Legal (allowed t ell h) f}

theorem labeledOdd (t ell : ℕ) :
    card (Graphs t ell) = (3*t^2+3*t+1+2*ell*(t+1))*t.factorial := by
  have base (i : Src t) : card {x : Extra t ell // x ≠ Sum.inl i} = t+ell := by
    simp [Ne,card_subtype_compl,Extra,Src]

  have f (i : Src t) : card {x // allowed t ell false i x} = t+ell := by
    simp [allowed,base]
  have g (i : Src t) : card {x // allowed t ell true i x} = t+ell+(if i = 0 then 1 else 0) := by
    by_cases e : i = 0
    · simp [allowed,e,Extra,Src]; omega
    simp [allowed,e,base]
  have pair : (t+1).choose 2 + (t+1).choose 2 = t*(t+1) := by
    clear base f g
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith
  unfold Graphs
  rw [card_sigma,Fintype.sum_bool]
  simp only [graphCount,f,g,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [show card (Src t) = t+1 by simp [Src]]
  rw [← add_mul]
  congr 1
  nlinarith
end
end MSS.Incidence
#check MSS.Incidence.coding
#print axioms MSS.Incidence.coding
#check MSS.Incidence.uniqueEdge
#print axioms MSS.Incidence.uniqueEdge
#check MSS.Incidence.labeledOdd
#print axioms MSS.Incidence.labeledOdd
