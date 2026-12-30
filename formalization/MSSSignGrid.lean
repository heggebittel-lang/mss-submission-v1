import MSSAssigned

/-! Proposition 2 stated directly with lists of assigned signs and
the secants of the observed points. -/

namespace MSS.Variation
open PL
noncomputable section

def differences (x y : ℝ) : List (ℝ × ℝ) → List ℝ
  | [] => []
  | p :: ps => (p.2-y)/(p.1-x) :: differences p.1 p.2 ps

theorem observed_eq {L : ℝ → ℝ} {x y : ℝ} {ps : List (ℝ × ℝ)}
    (h : L x = y) (a : PL.Fits L ps) :
    slopes L x (ps.map Prod.fst) = differences x y ps := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    have e := a p (List.mem_cons_self ..)
    simp only [List.map_cons,slopes,differences,secant,h,e]
    exact congrArg (List.cons _) (ih e (fun z u => a z (List.mem_cons_of_mem _ u)))

def FiniteAssigned (b : Bool) (A : ℝ) (K : ℕ) (l : List (ℝ × ℝ)) :=
  strictPoints 0 0 l ∧ (∀ z ∈ l, 0 ≤ orientation b*(z.2-A*z.1)) ∧
  (l = [] ∨ ∃ (p : List ℝ) (d : ℝ), 0 < d ∧ differences 0 0 l = p ++ [d] ∧
    FixedSigns b A K (p ++ [d,terminal (orientation b) A d]))

theorem checked_iff (b : Bool) (A : ℝ) (K : ℕ) (l : List (ℝ × ℝ)) (ha : 0 < A) :
    checkRow (orientation b) A K l ↔ FiniteAssigned b A K l := by
  unfold checkRow FiniteAssigned
  apply and_congr_right
  intro strict
  obtain ⟨_,_,z,h⟩ := interpolate_spec _ _ _ _ ha strict
  have eq := observed_eq z h
  constructor
  · rintro (rfl|⟨ps,t,y,d,p,e,q,m,u,v⟩)
    · exact ⟨by simp,Or.inl rfl⟩
    rw [eq] at m
    refine ⟨u,Or.inr ⟨p,d,q,m,(fixedSigns_iff _ _ _ _).mpr ⟨?_,v⟩⟩⟩
    rw [show p ++ [d,terminal (orientation b) A d] =
      (p ++ [d]) ++ [terminal (orientation b) A d] by simp,← m]
    cases l with
    | nil => simp at e
    | cons a l =>
      simp only [differences,List.cons_append,firstOK,sub_zero]
      exact (initialAverage b A a.1 a.2 strict.1).mpr (u a (List.mem_cons_self ..))
  rintro ⟨u,rfl|⟨p,d,q,m,v⟩⟩
  · exact Or.inl rfl
  by_cases e : l = []
  · exact Or.inl e
  right
  obtain ⟨ps,⟨t,y⟩,w⟩ : ∃ ps a, l = ps ++ [a] :=
    ⟨l.dropLast,l.getLast e,(List.dropLast_append_getLast e).symm⟩
  exact ⟨ps,t,y,d,p,w,q,eq.trans m,u,((fixedSigns_iff _ _ _ _).mp v).2⟩

def FiniteFree (A : ℝ) (K : ℕ) (l : List (ℝ × ℝ)) :=
  strictPoints 0 0 l ∧ FreeSigns A K (differences 0 0 l)

theorem checked_free (A : ℝ) (K : ℕ) (l : List (ℝ × ℝ)) (ha : 0 < A) (ts : Times 0 l) :
    checkRow 0 A K l ↔ FiniteFree A K l := by
  rw [rowGrid _ _ _ _ ha ts]
  constructor
  · rintro ⟨L,g,f⟩
    have h := strict_of_loss g.1 0 0 le_rfl g.1.2.2.1 l ts f
    refine ⟨h,?_⟩
    rw [← observed_eq g.1.2.2.1 f]
    exact ((freeAll _ _ _).mp g).2 _ (grid_knots _ _ _ h)
  rintro ⟨h,v⟩
  obtain ⟨c,m,z,f⟩ := interpolate_spec _ _ _ _ ha h
  have eq (s) : anchored 0 A s = ν (A::s) := by simp [anchored,ν,signs,steps,edge]
  refine ⟨interpolate 0 0 A l,⟨⟨c.continuousOn,m.strictMonoOn _,z,unbounded _ _ _ _ ha h⟩,
    by simp,fun s e => (anchored_bound 0 A ha l h s e).trans ?_⟩,f⟩
  rw [eq,observed_eq z f]
  exact (freeSigns_iff _ _ _).mp v

variable {ι : Type} (D : Report ι) (W : Finset ι → ℝ)

theorem proposition2 (pos : ∀ j, 0 < W {j}) (b : Bool) (K : ℕ) :
    (∃ Y : ι → ℝ → ℝ, (∀ j S t, D.asks j S t → Y j t = W S) ∧
      ∀ j, FiniteAssigned b (W {j}) K ((D.nodes j).map fun t => (t,Y j t))) ↔
    (∃ L : ι → ℝ → ℝ, (∀ j S t, D.asks j S t → L j t = W S) ∧
      ∀ j, Loss (L j) ∧ ∀ s, Grid 0 s → FixedSigns b (W {j}) K (slopes (L j) 0 s)) := by
  have h := reportGrid D W pos (orientation b) K
  simp_rw [assignedAll] at h
  refine Iff.trans ?_ h
  apply exists_congr
  intro Y
  exact and_congr_right (fun _ => forall_congr' fun j => (checked_iff b _ K _ (pos j)).symm)

theorem proposition2Free (pos : ∀ j, 0 < W {j}) (K : ℕ) :
    (∃ Y : ι → ℝ → ℝ, (∀ j S t, D.asks j S t → Y j t = W S) ∧
      ∀ j, FiniteFree (W {j}) K ((D.nodes j).map fun t => (t,Y j t))) ↔
    (∃ L : ι → ℝ → ℝ, (∀ j S t, D.asks j S t → L j t = W S) ∧
      ∀ j, Loss (L j) ∧ ∀ s, Grid 0 s → FreeSigns (W {j}) K (slopes (L j) 0 s)) := by
  have h := reportGrid D W pos 0 K
  simp_rw [freeAll] at h
  refine Iff.trans ?_ h
  apply exists_congr
  intro Y
  exact and_congr_right (fun _ => forall_congr' fun j =>
    (checked_free _ K _ (pos j) (D.sorted j (Y j))).symm)

end
end MSS.Variation
#check MSS.Variation.checked_iff
#print axioms MSS.Variation.checked_iff
#check MSS.Variation.checked_free
#print axioms MSS.Variation.checked_free
#check MSS.Variation.proposition2
#print axioms MSS.Variation.proposition2
#check MSS.Variation.proposition2Free
#print axioms MSS.Variation.proposition2Free
