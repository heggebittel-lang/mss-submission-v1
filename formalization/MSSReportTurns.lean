import MSSTurns
namespace MSS.Variation
open PL
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def secantTarget (Y : ℝ → ℝ) (s : List ℝ) :=
    slopes Y 0 s

omit [Fintype ι] [DecidableEq ι] in
theorem reportTurns (D : Report ι) (W : Finset ι → ℝ) (Y : ι → ℝ → ℝ)
    (observed : ∀ j S t, D.asks j S t → Y j t = W S)
    (startZero : ∀ j, Y j 0 = 0)
    (h : ∀ j, strictPoints 0 0 ((D.nodes j).map (fun t => (t,Y j t)))) :
    ∃ L : ι → ℝ → ℝ, (∀ j, Loss (L j) ∧ MaxTurns (L j) (ν (secantTarget (Y j) (D.nodes j)))) ∧
      ∀ j S t, D.asks j S t → L j t = W S := by
  let points := fun j => (D.nodes j).map (fun t => (t,Y j t))
  let L := fun j => interpolate 0 0 1 (points j)
  have props (j : ι) := interpolate_spec 0 0 1 (points j) zero_lt_one (h j)
  have fit (j : ι) (t : ℝ) (e : t ∈ D.nodes j) : L j t = Y j t :=
    (props j).2.2.2 (t,Y j t) (List.mem_map.mpr ⟨t,e,rfl⟩)
  refine ⟨L,fun j => ⟨⟨(props j).1.continuousOn,(props j).2.1.strictMonoOn _,
    (props j).2.2.1,unbounded _ _ _ _ zero_lt_one (h j)⟩,?_⟩,?_⟩
  · have e := slopesSame (L j) (Y j) 0 (D.nodes j)
      ((props j).2.2.1.trans (startZero j).symm) (fit j)
    have r : (points j).map Prod.fst = D.nodes j := by simp [points,List.map_map,Function.comp_def]
    have m := exactTurns 1 (points j) zero_lt_one (h j)
    rw [r,e] at m
    exact m
  intro j S t e
  exact (fit j t ((D.cover j t).mpr ⟨S,e⟩)).trans (observed j S t e)

def FiniteCap (D : Report ι) (γ : ℝ) (k : ℕ) :=
  ∃ (W : Finset ι → ℝ) (Y : ι → ℝ → ℝ),
    Gain γ W ∧ (∀ j S t, D.asks j S t → Y j t = W S) ∧ (∀ j, Y j 0 = 0) ∧
    ∀ j, strictPoints 0 0 ((D.nodes j).map (fun t => (t,Y j t))) ∧
      ν (slopes (Y j) 0 (D.nodes j)) ≤ k

def CurveCap (D : Report ι) (γ : ℝ) (k : ℕ) :=
  ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ), Gain γ W ∧
    (∀ j, Loss (L j) ∧ ∀ s, Grid 0 s → ν (slopes (L j) 0 s) ≤ k) ∧
    ∀ j S t, D.asks j S t → L j t = W S

omit [Fintype ι] in
theorem cap_iff (D : Report ι) (γ : ℝ) (k : ℕ) : FiniteCap D γ k ↔ CurveCap D γ k := by
  constructor
  · rintro ⟨W,Y,m,e,z,h⟩
    obtain ⟨L,l,f⟩ := reportTurns D W Y e z (fun j => (h j).1)
    exact ⟨W,L,m,fun j => ⟨(l j).1,fun s g => ((l j).2.1 s g).trans (h j).2⟩,f⟩
  · rintro ⟨W,L,m,h,e⟩
    refine ⟨W,L,m,e,fun j => (h j).1.2.2.1,?_⟩
    intro j
    have p := strict_of_loss (h j).1 0 0 le_rfl (h j).1.2.2.1 _ (D.sorted j (L j)) (by
      intro a ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      rfl)
    have r : (((D.nodes j).map (fun t => (t,L j t))).map Prod.fst) = D.nodes j := by
      simp [List.map_map,Function.comp_def]
    exact ⟨p,(h j).2 _ (by simpa only [r] using grid_knots 0 0 _ p)⟩

omit [Fintype ι] in
theorem identicalBudgets (D : Report ι) (γ : ℝ) :
    {k | FiniteCap D γ k} = {k | CurveCap D γ k} := Set.ext (cap_iff D γ)
end
end MSS.Variation
#check MSS.Variation.reportTurns
#print axioms MSS.Variation.reportTurns
#check MSS.Variation.cap_iff
#print axioms MSS.Variation.cap_iff
#check MSS.Variation.identicalBudgets
#print axioms MSS.Variation.identicalBudgets





