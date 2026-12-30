import MSSDesignCases

/-! The open version of the minimum in Section 2. Each coordinate is
one physical trade, even when two coordinates agree in value. -/
namespace MSS.Design
open PL Variation OpenCosts Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ σ : ℝ} {q : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem report_ext {D R : Report ι} (h : ∀ j S t, D.asks j S t ↔ R.asks j S t) : D = R := by
  have a : D.asks = R.asks := funext fun j => funext fun S => funext fun t => propext (h j S t)
  have b : D.nodes = R.nodes := by
    funext j
    apply List.Pairwise.eq_of_mem_iff (grid_pair (nodeGrid D j)).1 (grid_pair (nodeGrid R j)).1
    intro t
    rw [D.cover,R.cover,a]
  cases D
  cases R
  rw [Report.mk.injEq]
  exact ⟨a,b⟩

theorem uniqueReport {f : Fin q → ι × Finset ι} (i : Injective f) {x : Fin q → ℝ}
    {D R : Report ι} (d : Presented f x D) (r : Presented f x R) : D = R := by
  apply report_ext
  intro j S t
  exact ((presented_iff i x D).mp d j S t).trans ((presented_iff i x R).mp r j S t).symm

/-- Any nonempty open set on one fixed support is allowed. Only
consistency and exclusion are required. -/
def openQuestions (γ : ℝ) (N : Report ι → Prop) : Set ℕ :=
  {m | ∃ (f : Fin m → ι × Finset ι) (U : Set (Fin m → ℝ)),
    Injective f ∧ IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U,
      (∀ i, 0 < x i) ∧ (∃! D, Presented f x D) ∧
      ∀ D, Presented f x D → Implemented D γ False ∧ ¬ N D}

theorem universalBox {N : Report ι → Prop} (h : q ∈ costs γ N) :
    ∃ (f : Fin q → ι × Finset ι) (c : Fin q → ℝ) (δ : ℝ),
      Injective f ∧ 0 < δ ∧ IsOpen (OpenCosts.Box c δ) ∧ (OpenCosts.Box c δ).Nonempty ∧
      ∀ x ∈ OpenCosts.Box c δ, (∀ i, 0 < x i) ∧ (∃! D, Presented f x D) ∧
        ∀ D, Presented f x D → CurveCap D γ 1 ∧ Implemented D γ False ∧ ¬ N D := by
  obtain ⟨f,c,δ,i,p,w⟩ := h
  obtain ⟨o,t⟩ := box_open c p
  refine ⟨f,c,δ,i,p,o,t,?_⟩
  intro x m
  obtain ⟨D,d,u,v⟩ := w x m
  exact ⟨fun a => (D.legal _ _ _ (d.2 a)).2.2,
    ⟨D,d,fun _ r => uniqueReport i r d⟩,fun R a =>
      (uniqueReport i d a) ▸ (show CurveCap D γ 1 ∧ Implemented D γ False ∧ ¬ N D from
        ⟨u,capFit u,v⟩)⟩

theorem sandwich (γ : ℝ) (N : Report ι → Prop) :
    costs γ N ⊆ openQuestions γ N ∧ openQuestions γ N ⊆ exactCosts γ N := by
  constructor
  · intro m h
    obtain ⟨f,c,δ,i,_,o,t,w⟩ := universalBox h
    refine ⟨f,OpenCosts.Box c δ,i,o,t,?_⟩
    intro x b
    obtain ⟨p,a,k⟩ := w x b
    exact ⟨p,a,fun D h => (k D h).2⟩
  rintro m ⟨f,U,_,_,⟨x,o⟩,w⟩
  obtain ⟨_,⟨D,d,_⟩,k⟩ := w x o
  exact ⟨D,d.1,k D d⟩

theorem Optimal.openMinimum {N : Report ι → Prop} (h : Optimal γ N q) :
    IsLeast (openQuestions γ N) q := by
  obtain ⟨l,r⟩ := sandwich γ N
  exact ⟨l h.2.1,fun _ t => h.1.2 (r t)⟩

theorem openEmpty {N : Report ι → Prop} (h : exactCosts γ N = ∅) :
    openQuestions γ N = ∅ :=
  Set.eq_empty_of_subset_empty (h ▸ (sandwich γ N).2)

theorem theorem3and5Open (hg : 0 < γ) (hu : γ ≤ 1) (s : σ = 1 ∨ σ = -1) :
    (∀ n, 3 ≤ n → IsLeast (openQuestions γ (fun D : Report (Fin n) => Fixed D γ σ)) 3) ∧
    IsLeast (openQuestions γ (fun D : Report (Fin 3) => Implemented D γ True)) 8 ∧
    (∀ n, 4 ≤ n → IsLeast (openQuestions γ (fun D : Report (Fin n) => Implemented D γ True)) 4) := by
  obtain ⟨a,b,c⟩ := theorem3and5 hg hu s
  exact ⟨fun n h => (a n h).openMinimum,b.openMinimum,fun n h => (c n h).openMinimum⟩

end MSS.Design
#check MSS.Design.report_ext
#print axioms MSS.Design.report_ext
#check MSS.Design.uniqueReport
#print axioms MSS.Design.uniqueReport
#check MSS.Design.universalBox
#print axioms MSS.Design.universalBox
#check MSS.Design.sandwich
#print axioms MSS.Design.sandwich
#check MSS.Design.Optimal.openMinimum
#print axioms MSS.Design.Optimal.openMinimum
#check MSS.Design.openEmpty
#print axioms MSS.Design.openEmpty
#check MSS.Design.theorem3and5Open
#print axioms MSS.Design.theorem3and5Open
