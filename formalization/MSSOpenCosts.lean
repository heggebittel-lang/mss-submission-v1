import MSSShortRows

/-! The open minima on fixed supports in Theorems 3 and 5.
A coordinate is the threshold of an actual trade. -/

namespace MSS.OpenCosts
open PL Three Variation Function
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι] {q : ℕ} {γ σ : ℝ}

def Box (c : Fin q → ℝ) (δ : ℝ) : Set (Fin q → ℝ) :=
  {x | ∀ i, c i - δ < x i ∧ x i < c i + δ}

theorem box_open (c : Fin q → ℝ) {δ : ℝ} (p : 0 < δ) :
    IsOpen (Box c δ) ∧ (Box c δ).Nonempty := by
  constructor
  · have eq : Box c δ = ⋂ i, (fun x : Fin q → ℝ => x i) ⁻¹' Set.Ioo (c i - δ) (c i + δ) := by
      ext x
      simp [Box]
    rw [eq]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  exact ⟨c,fun i => ⟨by linarith,by linarith⟩⟩

def Presented (f : Fin q → ι × Finset ι) (x : Fin q → ℝ) (D : Report ι) :=
  D.support.card = q ∧ ∀ i, D.asks (f i).1 (f i).2 (x i)

theorem presented_iff {f : Fin q → ι × Finset ι} (inj : Injective f)
    (x : Fin q → ℝ) (D : Report ι) :
    Presented f x D ↔ ∀ j S t, D.asks j S t ↔ ∃ i, f i = (j,S) ∧ x i = t := by
  have card : (Finset.univ.image f).card = q := by rw [Finset.card_image_of_injective _ inj]; simp
  constructor
  · rintro ⟨n,h⟩ j S t
    have sub : Finset.univ.image f ⊆ D.support := by
      intro u a
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      exact (D.mem _ _).mpr ⟨_,h i⟩
    have eq := Finset.eq_of_subset_of_card_le sub (n.trans card.symm).le
    constructor
    · intro a
      have w := (D.mem j S).mpr ⟨_,a⟩
      rw [← eq] at w
      obtain ⟨i,_,b⟩ := Finset.mem_image.mp w
      have r := h i
      rw [b] at r
      exact ⟨i,b,D.unique j S _ _ r a⟩
    rintro ⟨i,b,rfl⟩
    have r := h i
    rw [b] at r
    exact r
  intro h
  have eq : D.support = Finset.univ.image f := by
    ext ⟨j,S⟩
    rw [Report.mem,Finset.mem_image]
    constructor
    · rintro ⟨t,a⟩
      obtain ⟨i,b,_⟩ := (h _ _ _).mp a
      exact ⟨i,Finset.mem_univ _,b⟩
    rintro ⟨i,_,b⟩
    exact ⟨_,(h _ _ _).mpr ⟨i,b,rfl⟩⟩
  exact ⟨eq ▸ card,fun i => (h _ _ _).mpr ⟨i,rfl,rfl⟩⟩

/-- One fixed list of distinct trades. Throughout a nonempty open box,
a fit with at most one turn per good exists and no null fit exists. -/
def costs (γ : ℝ) (N : Report ι → Prop) : Set ℕ :=
  {m | ∃ (f : Fin m → ι × Finset ι) (c : Fin m → ℝ) (δ : ℝ), Injective f ∧ 0 < δ ∧
    ∀ x ∈ Box c δ, ∃ D, Presented f x D ∧ CurveCap D γ 1 ∧ ¬ N D}

theorem attained {N : Report ι → Prop} (a : q ∈ costs γ N) :
    ∃ D, D.support.card = q ∧ Implemented D γ False ∧ ¬ N D := by
  obtain ⟨_,c,δ,_,p,h⟩ := a
  obtain ⟨x,v⟩ := (box_open c p).2
  obtain ⟨D,k,l,r⟩ := h x v
  exact ⟨D,k.1,capFit l,r⟩

theorem fixedBox (G : Gifts ι) (hg : 0 < γ) (hu : γ ≤ 1) (s : σ = 1 ∨ σ = -1) :
    IsLeast (costs γ (fun D : Report ι => Fixed D γ σ)) 3 := by
  obtain ⟨u,δ,p,h⟩ := fixedOpen G hg hu s
  let f : Fin 3 → ι × Finset ι := ![(G.J,{G.A}),(G.J,{G.B}),(G.J,{G.A,G.B})]
  have inj : Injective f := by
    obtain ⟨a,b,c⟩ := G.ne
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | simp [f,a,b,c,a.symm,b.symm,c.symm] at e
  refine ⟨⟨f,![1,2,u],δ,inj,p,?_⟩,fun _ w => (fixedExact G hg hu s).2 (attained w)⟩
  intro x v
  obtain ⟨r,A,B,C,n,k,l⟩ := h (x 0) (x 1) (x 2)
    (v 0).1 (v 0).2 (v 1).1 (v 1).2 (v 2).1 (v 2).2
  refine ⟨G.data r,⟨n,?_⟩,shortCap _ k n.le,l⟩
  intro i
  fin_cases i
  · exact ⟨rfl,.inl ⟨rfl,A.symm⟩⟩
  · exact ⟨rfl,.inr (.inl ⟨rfl,B.symm⟩)⟩
  exact ⟨rfl,.inr (.inr ⟨rfl,C.symm⟩)⟩

theorem fourBox (F : Four ι) (hg : 0 < γ) (hu : γ ≤ 1) :
    IsLeast (costs γ (fun D : Report ι => Implemented D γ True)) 4 := by
  let f : Fin 4 → ι × Finset ι :=
    ![(F.J,{F.A}),(F.J,{F.A,F.B}),(F.J,{F.A,F.C}),(F.J,{F.B,F.C})]
  have inj : Injective f := by
    obtain ⟨a,b,c,d,e,u⟩ := F.diff
    intro i j p
    fin_cases i <;> fin_cases j <;> first | rfl |
      simp [f,a,b,c,d,e,u,a.symm,b.symm,c.symm,d.symm,e.symm,u.symm] at p
  refine ⟨⟨f,![1,1+γ/2,2+γ/2,4+γ/2],γ/16,inj,by positivity,?_⟩,?_⟩
  · intro x v
    obtain ⟨r,A,B,C,D,n,_,l⟩ := openCoordinates F hg hu
      (a := x 0) (b := x 1) (c := x 2) (d := x 3) (v 0) (v 1) (v 2) (v 3)
    obtain ⟨u,w,y,z⟩ := F.answers r
    refine ⟨F.data r,⟨n,?_⟩,fourCap F r hg.le hu,fun t => l ((implemented_iff _ _ _).mp t)⟩
    intro i
    fin_cases i
    · exact ⟨rfl,by simp [f,Four.menu],(u.trans A).symm⟩
    · exact ⟨rfl,by simp [f,Four.menu],(w.trans B).symm⟩
    · exact ⟨rfl,by simp [f,Four.menu],(y.trans C).symm⟩
    exact ⟨rfl,by simp [f,Four.menu],(z.trans D).symm⟩
  intro m a
  obtain ⟨D,n,g,h⟩ := attained a
  exact (fourMinimum F hg hu).2 ⟨D,n,(implemented_iff _ _ _).mp g,
    fun p => h ((implemented_iff _ _ _).mpr p)⟩


theorem eightBox (hg : 0 < γ) (hu : γ ≤ 1) :
    IsLeast (costs γ (fun D : Report (Fin 3) => Implemented D γ True)) 8 := by
  let f : Fin 8 → Trade3 := fun i => slot i.castSucc
  let center : Fin 8 → ℝ := ![1,1+1/γ,2+1/γ,3/2,1,5/2,1,2]
  have inj : Injective f := fun _ _ h => Fin.castSucc_injective _ (slotInj h)
  refine ⟨⟨f,center,1/32,inj,by norm_num,?_⟩,fun _ a => (rawEight hg hu).2 (attained a)⟩
  intro x v
  have hp := inv_pos.mpr hg
  have pos (i : Fin 8) : 0 < x i := by
    refine lt_trans ?_ (v i).1
    fin_cases i <;> norm_num [center] <;> linarith
  let D := design (x 0) (x 1) (x 2) (x 4) (x 3) (x 5) (x 6) (x 7)
  obtain ⟨n,u,w⟩ := rawOpenEight hg hu (x 0) (x 1) (x 2) (x 4) (x 3) (x 5) (x 6) (x 7)
    (v 0) (v 1) (v 2) (v 4) (v 3) (v 5) (v 6) (v 7)
  refine ⟨D.raw,⟨n,?_⟩,threeCap _ u,w⟩
  intro i
  have eq : Binary.time D i.castSucc = x i := by fin_cases i <;> rfl
  exact (D.raw_spec _ _).mpr ⟨eq.symm ▸ pos i,eq⟩

theorem twoEmpty (γ σ : ℝ) :
    costs γ (fun D : Report (Fin 2) => Fixed D γ σ) = ∅ ∧
    costs γ (fun D : Report (Fin 2) => Implemented D γ True) = ∅ := by
  constructor <;> apply Set.eq_empty_of_forall_notMem <;> intro n w
  · obtain ⟨D,_,p,h⟩ := attained w
    exact h ((twoSaturation D p).2 σ)
  obtain ⟨D,_,p,h⟩ := attained w
  exact h (twoSaturation D p).1

theorem tableOpen (hg : 0 < γ) (hu : γ ≤ 1) (s : σ = 1 ∨ σ = -1) :
    (∀ n : ℕ, 3 ≤ n → IsLeast (costs γ (fun D : Report (Fin n) => Fixed D γ σ)) 3) ∧
    IsLeast (costs γ (fun D : Report (Fin 3) => Implemented D γ True)) 8 ∧
    (∀ n : ℕ, 4 ≤ n → IsLeast (costs γ (fun D : Report (Fin n) => Implemented D γ True)) 4) := by
  refine ⟨?_,eightBox hg hu,?_⟩
  · intro n hn
    exact fixedBox ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,by simp,by simp,by simp⟩ hg hu s
  intro n hn
  exact fourBox ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,
    ⟨by simp,by simp,by simp⟩,by simp,by simp,by simp⟩ hg hu

end
end MSS.OpenCosts

#check MSS.OpenCosts.box_open
#print axioms MSS.OpenCosts.box_open
#check MSS.OpenCosts.presented_iff
#print axioms MSS.OpenCosts.presented_iff
#check MSS.OpenCosts.fixedBox
#print axioms MSS.OpenCosts.fixedBox
#check MSS.OpenCosts.fourBox
#print axioms MSS.OpenCosts.fourBox
#check MSS.OpenCosts.eightBox
#print axioms MSS.OpenCosts.eightBox
#check MSS.OpenCosts.twoEmpty
#print axioms MSS.OpenCosts.twoEmpty
#check MSS.OpenCosts.tableOpen
#print axioms MSS.OpenCosts.tableOpen
