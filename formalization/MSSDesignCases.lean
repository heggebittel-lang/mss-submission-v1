import MSSOpenCosts
import MSSRawMenu

/-! The two cost definitions in Section 2 use the same raw report.
A rejection on an open box includes a one-turn witness throughout. -/
namespace MSS.Design
open PL Variation OpenCosts
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ σ : ℝ}

def exactCosts (γ : ℝ) (N : Report ι → Prop) : Set ℕ :=
  {q | ∃ D, D.support.card = q ∧ Implemented D γ False ∧ ¬ N D}

theorem emptyOpen {N : Report ι → Prop} (e : exactCosts γ N = ∅) :
    costs γ N = ∅ :=
  Set.eq_empty_of_subset_empty (e ▸ (show costs γ N ⊆ exactCosts γ N from fun _ p => attained p))

theorem singletonEmpty (hu : γ ≤ 1) (ι : Type) [DecidableEq ι] [Fintype ι] :
    let N := fun D : Report ι =>
      Space.Single D → Fixed D γ 1 ∧ Fixed D γ (-1) ∧ Implemented D γ True
    exactCosts γ N = ∅ ∧ costs γ N = ∅ := by
  intro N
  have e : exactCosts γ N = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro q ⟨D,_,g,r⟩
    exact r fun s => Space.singleBoth D s (Space.weaken ((implemented_iff _ _ _).mp g)) hu
  exact ⟨e,emptyOpen e⟩

theorem twoEmpty (γ σ : ℝ) :
    let N := fun D : Report (Fin 2) => Fixed D γ σ ∧ Implemented D γ True
    exactCosts γ N = ∅ ∧ costs γ N = ∅ := by
  intro N
  have e : exactCosts γ N = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro q ⟨D,_,g,r⟩
    obtain ⟨a,b⟩ := twoSaturation D g
    exact r ⟨b σ,a⟩
  exact ⟨e,emptyOpen e⟩

def Optimal (γ : ℝ) (N : Report ι → Prop) (q : ℕ) :=
  IsLeast (exactCosts γ N) q ∧ IsLeast (costs γ N) q

theorem theorem3and5 (hg : 0 < γ) (hu : γ ≤ 1) (s : σ = 1 ∨ σ = -1) :
    (∀ n, 3 ≤ n → Optimal γ (fun D : Report (Fin n) => Fixed D γ σ) 3) ∧
    Optimal γ (fun D : Report (Fin 3) => Implemented D γ True) 8 ∧
    (∀ n, 4 ≤ n → Optimal γ (fun D : Report (Fin n) => Implemented D γ True) 4) := by
  obtain ⟨fixed,eight,four⟩ := tableOpen hg hu s
  refine ⟨fun n h => ⟨fixedGoods n h hg hu s,fixed n h⟩,⟨Three.rawEight hg hu,eight⟩,?_⟩
  intro n h
  refine ⟨?_,four n h⟩
  have a : exactCosts γ (fun D : Report (Fin n) => Implemented D γ True) = RejectSizes (Fin n) γ := by
    ext q
    simp only [exactCosts,RejectSizes,Set.mem_ofPred_eq,implemented_iff]
  rw [a]
  exact fourGoods n h hg hu

theorem convexAtZero (G : Gifts ι) : Optimal 0 (fun D : Report ι => Fixed D 0 1) 3 := by
  let f : Fin 3 → ι × Finset ι := ![(G.J,{G.A}),(G.J,{G.B}),(G.J,{G.A,G.B})]
  have inj : Function.Injective f := by
    obtain ⟨a,b,c⟩ := G.ne
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | simp [f,a,b,c,a.symm,b.symm,c.symm] at e
  refine ⟨Space.convexZero G,⟨f,![1,2,4],1/8,inj,by norm_num,?_⟩,
    fun _ h => (Space.convexZero G).2 (attained h)⟩
  intro x h
  have a : 1-1/8 < x 0 ∧ x 0 < 1+1/8 := h 0
  have b : 2-1/8 < x 1 ∧ x 1 < 2+1/8 := h 1
  have c : 4-1/8 < x 2 ∧ x 2 < 4+1/8 := h 2
  let t : Times3 := ⟨x 0,x 1,x 2,by linarith,by linarith,by linarith⟩
  have g := (implemented_iff _ _ _).mpr (G.consistent t zero_le_one)
  refine ⟨G.data t,⟨G.count t,?_⟩,shortCap _ g (G.count t).le,
    G.exclude t (.inl ⟨rfl,by dsimp [t]; linarith⟩)⟩
  intro i
  fin_cases i
  · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  exact ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩

theorem noConcaveAtZero (ι : Type) [DecidableEq ι] [Fintype ι] :
    let N := fun D : Report ι => Fixed D 0 (-1) ∧ Implemented D 0 True
    exactCosts 0 N = ∅ ∧ costs 0 N = ∅ := by
  intro N
  have e : exactCosts 0 N = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro q ⟨D,_,g,r⟩
    exact r (Space.zeroSaturation D (Space.weaken ((implemented_iff _ _ _).mp g)))
  exact ⟨e,emptyOpen e⟩

open Variation.Repeated

theorem five (G : Goods ι 2) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ D : Report ι, D.support.card = 5 ∧
      D.asks G.J {G.A} 2 ∧ D.asks G.J {G.B 0} (2+a) ∧ D.asks G.J {G.A,G.B 0} (2+a+1) ∧
      D.asks G.J {G.B 1} (2+a+1+b) ∧ D.asks G.J {G.A,G.B 1} (2+a+1+b+2) ∧
      IsLeast {k | CurveCap D 1 k} 1 ∧ ¬ Implemented D 1 True := by
  let v : List GapWidth := [(a,1),(b,2)]
  have h : Positive v := by
    intro p e
    simp only [v,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> exact ⟨by assumption,by norm_num⟩
  have p : (0:ℝ) < 2 := by norm_num
  let g : Goods ι v.length := G
  let R := g.report p h
  have m : IsLeast {k | CurveCap R 1 k} 1 := by
    have f := (g.rawMinimum p h).1
    norm_num [v,ν,signs,steps,edge,count,cost] at f
    exact f
  refine ⟨R,g.questions p h,⟨rfl,none,rfl,rfl⟩,⟨rfl,some (0,false),rfl,rfl⟩,
    ⟨rfl,some (0,true),rfl,rfl⟩,⟨rfl,some (1,false),rfl,rfl⟩,⟨rfl,some (1,true),rfl,rfl⟩,m,?_⟩
  exact fun t => Nat.not_succ_le_zero _ (m.2 ((zeroCap _ _).mpr t))

end MSS.Design
#check MSS.Design.singletonEmpty
#print axioms MSS.Design.singletonEmpty
#check MSS.Design.twoEmpty
#print axioms MSS.Design.twoEmpty
#check MSS.Design.theorem3and5
#print axioms MSS.Design.theorem3and5
#check MSS.Design.convexAtZero
#print axioms MSS.Design.convexAtZero
#check MSS.Design.noConcaveAtZero
#print axioms MSS.Design.noConcaveAtZero
#check MSS.Design.five
#print axioms MSS.Design.five
