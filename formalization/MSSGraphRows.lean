import MSSLabeled

/-! Appendix H. Each row is a predicate on the outside target function.
The first source slot denotes J for the J head and good 1 for the other head. -/

namespace MSS.Incidence
open Fintype Function
open scoped Classical
noncomputable section

variable {t ell : ℕ} {X : Type} {ok : Src t → X → Prop} {f : Edges t X}

def ExtraHit (f : Edges t X) := ∃ i x, f i = .inr x

def FirstHit (f : Edges t (Extra t ell)) := ∃ i, f i = .inr (.inl 0)

def SharesHead (f : Edges t X) := ∃ j, j ≠ 0 ∧ f j = f 0

theorem single_iff_extra (l : Legal ok f) : Injective f ↔ ExtraHit f := by
  constructor
  · intro inj
    obtain ⟨i,r,_⟩ := uniqueEdge l
    rcases r with h|⟨j,p,q⟩
    · exact ⟨i,h⟩
    exact (p.ne (inj q)).elim
  rintro ⟨i,x,h⟩
  obtain ⟨e,q⟩ := remaining l (i := i) (.inl ⟨x,h⟩)
  intro a b eq
  by_cases u : a = i
  · subst a
    by_contra n
    have z := q ⟨b,Ne.symm n⟩
    cases h.symm.trans (eq.trans z)
  by_cases v : b = i
  · subst b
    cases (q ⟨a,u⟩).symm.trans (eq.trans h)
  exact congrArg Subtype.val (e.injective (Sum.inl.inj
    ((q ⟨a,u⟩).symm.trans (eq.trans (q ⟨b,v⟩)))))

def row (t ell : ℕ) (h : Bool) (P : Edges t (Extra t ell) → Prop) :=
  Nat.card {f // Legal (allowed t ell h) f ∧ P f}

private theorem partition (t ell : ℕ) (h : Bool) (P Q : Edges t (Extra t ell) → Prop) :
    row t ell h (fun f => P f ∧ Q f) + row t ell h (fun f => P f ∧ ¬ Q f) =
      row t ell h P := by
  unfold row
  simp only [Nat.card_eq_fintype_card,card_subtype]
  simpa only [Finset.filter_filter,and_assoc] using Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun f => Legal (allowed t ell h) f ∧ P f)) Q

private theorem split (t ell : ℕ) (h : Bool) :
    row t ell h Injective + row t ell h (fun f => ¬ Injective f) =
      card {f // Legal (allowed t ell h) f} := by
  have eq := partition t ell h (fun _ => True) Injective
  simp only [true_and] at eq
  refine eq.trans ?_
  unfold row
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))

theorem doubles (t ell : ℕ) (h : Bool) :
    row t ell h (fun f => ¬ Injective f) = (t+1).choose 2 * t.factorial := by
  let deny : Src t → Extra t ell → Prop := fun _ _ => False
  have eq (f : Edges t (Extra t ell)) :
      (Legal (allowed t ell h) f ∧ ¬ Injective f) ↔ Legal deny f := by
    constructor
    · rintro ⟨l,n⟩
      exact ⟨l.1,fun i x p => n ((single_iff_extra l).mpr ⟨i,x,p⟩)⟩
    intro l
    refine ⟨⟨l.1,fun i x p => False.elim (l.2 i x p)⟩, fun inj => ?_⟩
    obtain ⟨i,x,p⟩ := (single_iff_extra l).mp inj
    exact l.2 i x p
  unfold row
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),Nat.card_eq_fintype_card,graphCount]
  simp [deny]

private theorem permCard (i : Src t) : card (Rest i ≃ Fin t) = t.factorial := by
  let e : Rest i ≃ Fin t := Fintype.equivOfCardEq (by rw [restCard,card_fin])
  rw [Fintype.card_equiv e,restCard]

theorem feedbackCount (t ell : ℕ) :
    row t ell true (fun f => Injective f ∧ FirstHit f) = (t+1) * t.factorial := by
  let W := Σ i : Src t, Rest i ≃ Fin t
  have ok0 (i : Src t) : allowed t ell true i (.inl 0) := by
    by_cases h : i = 0 <;> simp [allowed,h,Ne.symm]
  let code : W → Code (allowed t ell true) :=
    fun w => ⟨w.1,w.2,.inl ⟨.inl 0,ok0 w.1⟩⟩
  let map : W → {f // Legal (allowed t ell true) f ∧ Injective f ∧ FirstHit f} := by
    intro w
    have l := (valid (code w)).1
    have z : draw (code w) w.1 = .inr (.inl 0) := by simp [code,draw,dest]
    exact ⟨draw (code w),l,(single_iff_extra l).mpr ⟨_,_,z⟩,_,z⟩
  have bi : Bijective map := by
    constructor
    · intro u v p
      have q : code u = code v := drawInj _ (congrArg Subtype.val p)
      exact congrArg (fun w : Code (allowed t ell true) => (⟨w.1,w.2.1⟩ : W)) q
    rintro ⟨f,l,_,i,p⟩
    obtain ⟨e,q⟩ := remaining l (i := i) (.inl ⟨_,p⟩)
    refine ⟨⟨i,e⟩,Subtype.ext (funext fun j => ?_)⟩
    change draw (code ⟨i,e⟩) j = f j
    by_cases d : j = i
    · subst j; simp [code,draw,dest,p]
    simpa [code,draw,d] using (q ⟨j,d⟩).symm
  unfold row
  rw [← Nat.card_congr (Equiv.ofBijective map bi),Nat.card_eq_fintype_card]
  simp only [W,card_sigma,permCard,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  simp [Src]

theorem doubleHeadCount (t ell : ℕ) :
    row t ell true (fun f => ¬ Injective f ∧ SharesHead f) = t * t.factorial := by
  let W := Σ i : Rest (0 : Src t), Rest i.val ≃ Fin t
  let code : W → Code (allowed t ell true) :=
    fun w => ⟨w.1.val,w.2,.inr ⟨0,Fin.pos_of_ne_zero w.1.property⟩⟩
  let map : W → {f // Legal (allowed t ell true) f ∧ ¬ Injective f ∧ SharesHead f} := by
    intro w
    have z : draw (code w) w.1.val = draw (code w) 0 := by
      simp [code,draw,dest,Ne.symm w.1.property]
    exact ⟨draw (code w),(valid (code w)).1,fun inj => w.1.property (inj z),_,w.1.property,z⟩
  have bi : Bijective map := by
    constructor
    · rintro ⟨⟨i,a⟩,e⟩ ⟨⟨j,b⟩,g⟩ p
      have q : code ⟨⟨i,a⟩,e⟩ = code ⟨⟨j,b⟩,g⟩ := drawInj _ (congrArg Subtype.val p)
      have eq : i = j := congrArg Sigma.fst q
      subst j
      have eg : e = g := by simpa [code] using q
      subst g
      rfl
    rintro ⟨f,l,_,i,u,p⟩
    obtain ⟨e,q⟩ := remaining l (i := i) (.inr ⟨0,Fin.pos_of_ne_zero u,p.symm⟩)
    refine ⟨⟨⟨i,u⟩,e⟩,Subtype.ext (funext fun j => ?_)⟩
    change draw (code ⟨⟨i,u⟩,e⟩) j = f j
    by_cases d : j = i
    · subst j; simpa [code,draw,dest,p] using (q ⟨0,u.symm⟩).symm
    simpa [code,draw,d] using (q ⟨j,d⟩).symm
  unfold row
  rw [← Nat.card_congr (Equiv.ofBijective map bi),Nat.card_eq_fintype_card]
  simp only [W,card_sigma,permCard,Finset.sum_const,Finset.card_univ,restCard,smul_eq_mul]


/-- Table of labeled critical graphs, in the order of the six rows of Appendix H. -/
theorem sixRows (t ell : ℕ) :
    row t ell false Injective = (t+1)*(t+ell)*t.factorial ∧
    row t ell true (fun f => Injective f ∧ ¬ FirstHit f) = (t*t+ell*(t+1))*t.factorial ∧
    row t ell true (fun f => Injective f ∧ FirstHit f) = (t+1)*t.factorial ∧
    row t ell false (fun f => ¬ Injective f) = (t+1).choose 2 * t.factorial ∧
    row t ell true (fun f => ¬ Injective f ∧ ¬ SharesHead f) = t.choose 2 * t.factorial ∧
    row t ell true (fun f => ¬ Injective f ∧ SharesHead f) = t*t.factorial := by
  refine ⟨?_,?_,feedbackCount t ell,doubles t ell false,?_,doubleHeadCount t ell⟩
  · have base (i : Src t) : card {x // allowed t ell false i x} = t+ell := by
      simp [allowed,Ne,card_subtype_compl,Extra,Src]
    have a := split t ell false
    rw [doubles,graphCount] at a
    simp only [base,Finset.sum_const,Finset.card_univ,smul_eq_mul,Src,card_fin] at a
    rw [add_mul] at a
    exact Nat.add_right_cancel a
  · have base (i : Src t) :
        card {x // allowed t ell true i x} = t+ell+(if i = 0 then 1 else 0) := by
      by_cases e : i = 0
      · simp [allowed,e,Extra,Src]; omega
      simp [allowed,e,Ne,card_subtype_compl,Extra,Src]
    have a := split t ell true
    have b := partition t ell true Injective FirstHit
    rw [doubles,graphCount] at a
    rw [feedbackCount] at b
    simp only [base,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] at a
    rw [show card (Src t) = t+1 by simp [Src],← b] at a
    nlinarith
  have a := partition t ell true (fun f => ¬ Injective f) SharesHead
  rw [doubleHeadCount,doubles,Nat.choose_succ_succ,Nat.choose_one_right,add_mul] at a
  exact Nat.add_left_cancel a

end
end MSS.Incidence

#check MSS.Incidence.single_iff_extra
#print axioms MSS.Incidence.single_iff_extra
#check MSS.Incidence.sixRows
#print axioms MSS.Incidence.sixRows
