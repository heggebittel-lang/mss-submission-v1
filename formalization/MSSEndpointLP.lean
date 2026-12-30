import MSSMargin

namespace MSS.Interval
open PL Projection Set
noncomputable section

variable {α ι E : Type}

private theorem guard (c : Prop) {P : Pred α} (h : Projection.System P) :
    Projection.System (fun d x => c → P d x) := by
  by_cases p : c
  · simpa [p] using h
  simp only [p,false_implies]
  exact always

private theorem runFinite {Y : ℝ → Expr α} (l : ∀ t, LinearIn (Y t))
    (σ b : ℝ) (s : List ℝ) {y v : Expr α} (hy : LinearIn y) (hv : LinearIn v) :
    Projection.System (fun d x =>
      Run σ b (y d x) (v d x) (s.map (fun t => (t,Y t d x)))) := by
  induction s generalizing b y v with
  | nil => exact always
  | cons a s ih =>
    have k := ((l a).sub hy).div (a-b)
    exact ((hv.scale σ).le (k.scale σ)).and (ih a (l a) k)

private theorem marginsFinite {Y : ℝ → Expr α} (l : ∀ t, LinearIn (Y t)) (s : List ℝ)
    {y : Expr α} (hy : LinearIn y) :
    Projection.System (fun d x => Margins d (y d x) (s.map (fun t => (t,Y t d x)))) := by
  induction s generalizing y with
  | nil => exact always
  | cons a s ih => exact (parameter.le ((l a).sub hy)).and (ih (l a))

private theorem testFinite {Y : ℝ → Expr α} (l : ∀ t, LinearIn (Y t)) (σ : ℝ) (s : List ℝ) :
    Projection.System (fun d x => WeakTest σ d (s.map (fun t => (t,Y t d x)))) := by
  have h : LinearIn (fun d x => start 0 0 (s.map (fun t => (t,Y t d x)))) := by
    cases s with
    | nil => exact constant 1
    | cons a s => exact ((l a).sub (constant 0)).div (a-0)
  exact (marginsFinite l s (constant 0)).and (runFinite l σ 0 s (constant 0) h)

variable [DecidableEq ι] [Fintype ι]

theorem finiteConstraints [Fintype E] (D : Survey ι E) (γ : ℝ) (σ : ι → ℝ)
    (W : Finset ι → Expr α) (Y : ι → ℝ → Expr α)
    (w : ∀ S, LinearIn (W S)) (y : ∀ j t, LinearIn (Y j t)) :
    Projection.System (fun d x => Constraints D γ σ d (fun S => W S d x)
      (fun j t => Y j t d x)) := by
  have marg (i : ι) (S) := (w (insert i S)).sub (w S)
  unfold Constraints WeakGain
  refine Projection.System.and ?_ (Projection.System.and ((w _).eq (constant 1))
    (Projection.System.and ?_ ?_))
  · refine Projection.System.and ((w _).eq (constant 0))
      (Projection.System.and ?_ (Projection.System.and ?_ ?_))
    · exact Projection.all (fun i => Projection.all (fun S =>
        guard (i ∉ S) (parameter.le (marg i S))))
    · exact Projection.all (fun i => Projection.all (fun S => Projection.all (fun T =>
        guard (S ⊆ T) (guard (i ∉ T) ((marg i T).le (marg i S))))))
    exact Projection.all (fun i => Projection.all (fun T =>
      guard (i ∉ T) (((w {i}).scale γ).le (marg i T))))
  · exact Projection.all (fun j => ((y j 0).eq (constant 0)).and (testFinite (y j) (σ j) (D.grid j)))
  exact Projection.all (fun e => ((y (D.pay e) (D.lo e)).le (w (D.gift e))).and
    ((w (D.gift e)).le (y (D.pay e) (D.hi e))))

/-- The finite list of unknowns includes one variable per (row, endpoint)
and one per bundle. Equal endpoints share a single coordinate. -/
abbrev Vars (D : Survey ι E) := Finset ι ⊕ (Σ j : ι, ↥(D.grid j).toFinset)

def Wval (D : Survey ι E) (S : Finset ι) : Expr (Vars D) :=
  fun _ x => x (.inl S)

def Yval (D : Survey ι E) (j : ι) (t : ℝ) : Expr (Vars D) :=
  fun _ x => if h : t ∈ (D.grid j).toFinset then x (.inr ⟨j,⟨t,h⟩⟩) else 0

omit [DecidableEq ι] [Fintype ι] in
theorem levelLinear (D : Survey ι E) (j : ι) (t : ℝ) : LinearIn (Yval D j t) := by
  unfold Yval
  by_cases p : t ∈ (D.grid j).toFinset
  · simp only [dif_pos p]
    exact coordinate _
  simp only [dif_neg p]
  exact constant _


variable (D : Survey ι E) (γ : ℝ) (σ : ι → ℝ)

theorem finiteVariables (d : ℝ) :
    (∃ W Y, Constraints D γ σ d W Y) ↔ ∃ x : Vars D → ℝ,
      Constraints D γ σ d (fun S => Wval D S d x) (fun j t => Yval D j t d x) := by
  constructor
  · rintro ⟨W,Y,g,n,v,h⟩
    let x : Vars D → ℝ := Sum.elim W (fun z => Y z.1 z.2.val)
    have eq (j : ι) (t : ℝ) (a : t ∈ D.grid j) : Yval D j t d x = Y j t := by
      simp [Yval,x,a]
    refine ⟨x,g,n,fun j => ⟨?_,?_⟩,fun e => ?_⟩
    · by_cases z : (0:ℝ) ∈ D.grid j
      · exact (eq j 0 z).trans (v j).1
      simp [Yval,z]
    · have m : (D.grid j).map (fun t => (t,Yval D j t d x)) =
          (D.grid j).map (fun t => (t,Y j t)) :=
        List.map_congr_left (fun t a => by rw [eq j t a])
      rw [m]
      exact (v j).2
    simp only [eq _ _ ((D.nodes _ _).mpr ⟨e,rfl,Or.inl rfl⟩),
        eq _ _ ((D.nodes _ _).mpr ⟨e,rfl,Or.inr rfl⟩)]
    exact h e
  exact fun ⟨_,p⟩ => ⟨_,_,p⟩

theorem compactProgram [Fintype E] : IsCompact (Program D γ σ) := by
  have h := finiteConstraints D γ σ (Wval D) (Yval D) (fun _ => coordinate _) (levelLinear D)
  apply isCompact_Icc.inter_right
  have eq : {d | ∃ W Y, Constraints D γ σ d W Y} =
      {d | ∃ x : Vars D → ℝ, Constraints D γ σ d (fun S => Wval D S d x) (fun j t => Yval D j t d x)} :=
    Set.ext (finiteVariables D γ σ)
  rw [eq]
  exact h.closed

theorem optimum [Fintype E] (h : (Program D γ σ).Nonempty) :
    ∃ δ, IsGreatest (Program D γ σ) δ := by
  obtain ⟨δ,p,k⟩ := (compactProgram D γ σ).exists_isMaxOn h continuous_id.continuousOn
  exact ⟨δ,p,fun _ q => k q⟩

theorem positiveOptimum [Nonempty ι] [Fintype E] :
    Feasible D γ σ ↔ ∃ δ, IsGreatest (Program D γ σ) δ ∧ 0 < δ := by
  rw [← endpoint_iff,positiveMargin]
  constructor
  · rintro ⟨d,k,p⟩
    obtain ⟨e,a⟩ := optimum D γ σ ⟨d,k⟩
    exact ⟨e,a,p.trans_le (a.2 k)⟩
  exact fun ⟨d,a,p⟩ => ⟨d,a.1,p⟩

end
end MSS.Interval
#check MSS.Interval.finiteConstraints
#print axioms MSS.Interval.finiteConstraints
#check MSS.Interval.finiteVariables
#print axioms MSS.Interval.finiteVariables
#check MSS.Interval.compactProgram
#print axioms MSS.Interval.compactProgram
#check MSS.Interval.optimum
#print axioms MSS.Interval.optimum
#check MSS.Interval.positiveOptimum
#print axioms MSS.Interval.positiveOptimum
