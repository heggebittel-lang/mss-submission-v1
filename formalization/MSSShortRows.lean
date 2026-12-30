import MSSRawThree
import MSSFourCurve
import MSSResults
import MSSZeroVariation

/-! Transfer the turn bound to the raw reports used in the minimum designs. -/
namespace MSS.Variation
open PL Three

theorem turns_length (v : List ℝ) : ν v ≤ v.length - 2 := by
  have cost_le (a b) : cost a b ≤ 1 := by
    cases a <;> simp [cost]
    split <;> omega
  have count_le (s : List Bool) (a) : count a s ≤ s.length := by
    induction s generalizing a with
    | nil => simp [count]
    | cons b s ih =>
      rw [count,List.length_cons]
      have := ih (some b)
      have := cost_le a b
      omega
  have none_le (s : List Bool) : count none s ≤ s.length - 1 := by
    cases s with
    | nil => simp [count]
    | cons a s => simpa [count,cost] using count_le s (some a)
  have steps_le (v : List ℝ) (x) : (steps x v).length ≤ v.length := by
    induction v generalizing x with
    | nil => simp [steps]
    | cons y v ih =>
      have k : (edge x y).length ≤ 1 := by unfold edge; split_ifs <;> simp
      rw [steps,List.length_append,List.length_cons]
      have := ih y
      omega
  refine (none_le (signs v)).trans ?_
  cases v with
  | nil => simp [signs]
  | cons x s =>
    rw [signs,List.length_cons]
    have := steps_le s x
    omega

theorem length_slopes (L : ℝ → ℝ) (a : ℝ) (v : List ℝ) :
    (slopes L a v).length = v.length := by
  induction v generalizing a with
  | nil => rfl
  | cons x v ih => simp [slopes,ih]

variable {ι : Type} {γ σ : ℝ} {R : Report ι}

theorem nodeGrid (R : Report ι) (j : ι) : Grid 0 (R.nodes j) := by
  have aux (s : List ℝ) (x : ℝ) : Times x (s.map (fun t => (t,(0:ℝ)))) → Grid x s := by
    induction s generalizing x with
    | nil => exact fun _ => trivial
    | cons a s ih => exact fun e => ⟨e.1,ih _ e.2⟩
  exact aux _ _ (R.sorted j (fun _ => 0))

theorem nodeBound (R : Report ι) (j : ι) (U : Finset (ι × Finset ι))
    (cov : ∀ S t, R.asks j S t → (j,S) ∈ U) : (R.nodes j).length ≤ U.card := by
  classical
  have nd : (R.nodes j).Nodup := (grid_pair (nodeGrid R j)).1.imp (fun h => ne_of_lt h)
  let f := fun p : ι × Finset ι => valueOf R.asks p.1 p.2
  have sub : (R.nodes j).toFinset ⊆ U.image f := by
    intro t ht
    obtain ⟨S,q⟩ := (R.cover j t).mp (List.mem_toFinset.mp ht)
    exact Finset.mem_image.mpr ⟨(j,S),cov S t q,
      ((valueOf_iff (fun j S t h => (R.legal j S t h).2.2) R.unique j S t).mp q).2⟩
  rw [← List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem threeGoodsBound (D : Report (Fin 3)) (j : Fin 3) : (D.nodes j).length ≤ 3 := by
  let U := (Finset.univ.filter fun i => (slot i).1 = j).image slot
  have n : (Finset.univ.filter fun i => (slot i).1 = j).card = 3 := by
    fin_cases j <;> decide
  refine (nodeBound D j U ?_).trans (Finset.card_image_le.trans n.le)
  intro S t a
  obtain ⟨g,b,_⟩ := D.legal j S t a
  obtain ⟨i,q⟩ := slotCovers _ _ g b
  exact Finset.mem_image.mpr ⟨i,by simp [q],q⟩

variable [DecidableEq ι] [Fintype ι]

theorem zeroCap (D : Report ι) (γ : ℝ) : CurveCap D γ 0 ↔ Implemented D γ True := by
  rw [implemented_iff]
  constructor
  · rintro ⟨W,L,g,h,m⟩
    exact ⟨W,L,g,fun j => ⟨(h j).1,fun _ => (zeroVariation _).mp
      (fun s u => Nat.eq_zero_of_le_zero ((h j).2 s u))⟩,m⟩
  rintro ⟨W,L,g,h,m⟩
  exact ⟨W,L,g,fun j => ⟨(h j).1,fun s u => ((zeroVariation _).mpr ((h j).2 trivial) s u).le⟩,m⟩

theorem depthCap (D : Report ι) (fit : Implemented D γ False) {k : ℕ}
    (depth : ∀ j, (D.nodes j).length ≤ k+2) : CurveCap D γ k := by
  obtain ⟨W,L,g,h,m⟩ := (implemented_iff _ _ _).mp fit
  apply (cap_iff _ _ _).mp
  refine ⟨W,L,g,m,fun j => (h j).1.2.2.1,fun j => ⟨?_,?_⟩⟩
  · apply strict_of_loss (h j).1 0 0 le_rfl (h j).1.2.2.1 _ (D.sorted j (L j))
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    rfl
  refine (turns_length _).trans ?_
  rw [length_slopes]
  have := depth j
  omega

theorem shortCap (D : Report ι) (fit : Implemented D γ False) (n : D.support.card ≤ 3) :
    CurveCap D γ 1 := by
  refine depthCap D fit (fun j => ?_)
  exact (nodeBound D j D.support (fun S t p => (D.mem j S).mpr ⟨t,p⟩)).trans n

omit [Fintype ι] in
theorem fourCap (F : Four ι) (r : Times4) (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    CurveCap (F.data r) γ 1 := by
  obtain ⟨W,L,g,l,a,b,c,d,cap,_⟩ := fourCurve F.t r.ha (sub_pos.mpr r.ab)
    (sub_pos.mpr r.bc) (sub_pos.mpr r.cd) hg hu
  have p : r.a+(r.b-r.a) = r.b := by ring
  have q : r.b+(r.c-r.b) = r.c := by ring
  have u : r.c+(r.d-r.c) = r.d := by ring
  rw [p] at b
  rw [p,q] at c
  rw [p,q,u] at d
  obtain ⟨A,B,C,D⟩ := F.answers r
  refine ⟨W,fun _ => L,g,fun _ => ⟨l,cap⟩,?_⟩
  rintro _ S _ ⟨_,i,rfl⟩
  simp only [Four.menu,Finset.mem_insert,Finset.mem_singleton] at i
  rcases i with rfl|rfl|rfl|rfl
  · rw [A]; exact a
  · rw [B]; exact b
  · rw [C]; exact c
  rw [D]; exact d

theorem capFit {k : ℕ} (h : CurveCap R γ k) : Implemented R γ False := by
  obtain ⟨W,L,g,m,a⟩ := h
  exact (implemented_iff _ _ _).mpr
    ⟨W,L,g,fun j => ⟨(m j).1,fun p => p.elim⟩,a⟩

theorem threeCap (D : Report (Fin 3)) (fit : Implemented D γ False) :
    CurveCap D γ 1 := depthCap D fit (threeGoodsBound D)

theorem goodSpecificTurns (D : Report ι) (h : ¬ Implemented D γ True) (c : CurveCap D γ 1) :
    IsLeast {k | CurveCap D γ k} 1 := by
  refine ⟨c,?_⟩
  intro k f
  by_contra! n
  have : k = 0 := by omega
  subst k
  exact h ((zeroCap D γ).mp f)

end MSS.Variation
#check MSS.Variation.turns_length
#print axioms MSS.Variation.turns_length
#check MSS.Variation.zeroCap
#print axioms MSS.Variation.zeroCap
#check MSS.Variation.depthCap
#print axioms MSS.Variation.depthCap
#check MSS.Variation.shortCap
#print axioms MSS.Variation.shortCap
#check MSS.Variation.threeCap
#print axioms MSS.Variation.threeCap
#check MSS.Variation.fourCap
#print axioms MSS.Variation.fourCap
#check MSS.Variation.goodSpecificTurns
#print axioms MSS.Variation.goodSpecificTurns
