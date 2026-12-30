import MSSTree
import MSSStrict

/-! The four-offer test at the actual posted prices, with common bundle
values, loss curves and a utility defined on the full commodity space. -/

namespace MSS.Binary
open PL Three Posted
variable {ι : Type} [DecidableEq ι] {γ u w h k : ℝ}

def posted (F : Four ι) (u w h k : ℝ) (i j l m : Bool) : Menu ι :=
  [((F.J,{F.A}),u,i),((F.J,{F.A,F.B}),w,j),((F.J,{F.A,F.C}),h,l),((F.J,{F.B,F.C}),k,m)]

theorem four_votes (F : Four ι) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (i j l m s : Bool) (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) :
    Quoted (posted F u w h k i j l m) s W L ↔
      vote s i (W {F.A}) (L F.J u) ∧ vote s j (W {F.A,F.B}) (L F.J w) ∧
      vote s l (W {F.A,F.C}) (L F.J h) ∧ vote s m (W {F.B,F.C}) (L F.J k) := by
  simp [Quoted,posted,F.ja,F.jb,F.jc,hu,hu.trans hw,(hu.trans hw).trans hh,
    ((hu.trans hw).trans hh).trans hk]

private theorem weakVote (s y : Bool) (v c : ℝ) (p : vote s y v c) : Choice y v c := by
  cases s <;> cases y <;> simp [vote,Choice] at * <;> linarith

private theorem strictToVote (s y : Bool) (v c : ℝ) (p : strictVote y v c) : vote s y v c := by
  cases s <;> cases y <;> simp [vote,strictVote] at * <;> linarith

theorem directNull (F : Four ι) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (hg : 0 ≤ γ) (ho : γ ≤ 1) (i j l m s : Bool) :
    Direct (posted F u w h k i j l m) γ s either ↔ Null F.A F.B F.C γ u w h k i j l m := by
  constructor
  · rintro ⟨W,L,g,f,a⟩
    obtain ⟨b,c,d,e⟩ := (four_votes F hu hw hh hk i j l m s W L).mp a
    obtain ⟨z,shape⟩ := f F.J
    have y := z.2.1
    have wp := hu.trans hw
    have hp := wp.trans hh
    have kp := hp.trans hk
    have p : 0 < L F.J u := by simpa [z.2.2.1] using y (le_refl (0:ℝ)) hu.le hu
    refine ⟨W,L F.J u,L F.J w,L F.J h,L F.J k,g,p,y hu.le wp.le hw,y wp.le hp.le hh,
      y hp.le kp.le hk,?_,weakVote _ _ _ _ b,weakVote _ _ _ _ c,weakVote _ _ _ _ d,
      weakVote _ _ _ _ e⟩
    rcases shape with cv|cc
    · exact Or.inl ⟨by simpa [z.2.2.1] using cv.slope_mono_adjacent (le_refl (0:ℝ)) wp.le hu hw,
        cv.slope_mono_adjacent hu.le hp.le hw hh,cv.slope_mono_adjacent wp.le kp.le hh hk⟩
    exact Or.inr ⟨by simpa [z.2.2.1] using cc.slope_anti_adjacent (le_refl (0:ℝ)) wp.le hu hw,
      cc.slope_anti_adjacent hu.le hp.le hw hh,cc.slope_anti_adjacent wp.le kp.le hh hk⟩
  intro n
  obtain ⟨W,L,g,f,b,c,d,e⟩ := strictNull F.t hu hw hh hk hg ho i j l m n
  exact ⟨W,fun _ => L,g,fun _ => ⟨f.1,f.2 trivial⟩,
    (four_votes F hu hw hh hk i j l m s _ _).mpr ⟨strictToVote _ _ _ _ b,
      strictToVote _ _ _ _ c,strictToVote _ _ _ _ d,strictToVote _ _ _ _ e⟩⟩

theorem directFour (F : Four ι) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (hg : 0 ≤ γ) (ho : γ ≤ 1) (i j l m s : Bool) :
    Direct (posted F u w h k i j l m) γ true anyLoss ∧
      (¬ Direct (posted F u w h k i j l m) γ s either ↔
        (i = true ∧ j = false ∧ l = false ∧ m = true) ∧ w-u ≤ min (k-h) (γ*u)) := by
  constructor
  · by_cases eq : i = true ∧ j = false ∧ l = false ∧ m = true
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      obtain ⟨W,L,g,f,b,c,d,e⟩ := strictPattern F.t hu hw hh hk hg ho
      exact ⟨W,fun _ => L,g,fun _ => ⟨f.1,trivial⟩,
        (four_votes F hu hw hh hk _ _ _ _ _ _ _).mpr ⟨b,c,d,e⟩⟩
    obtain ⟨W,L,g,f,a⟩ := (directNull F hu hw hh hk hg ho i j l m true).mpr
      (other F.t hu hw hh hk ho i j l m eq)
    exact ⟨W,L,g,fun j => ⟨(f j).1,trivial⟩,a⟩
  rw [directNull F hu hw hh hk hg ho,binary_iff F.t hu hw hh hk hg ho,le_min_iff]

/-- Vote at the endowment zero, with strict inequalities if requested. -/
def AtReference (m : Menu ι) (s : Bool) (U : (ι → ℝ) → ℝ) :=
  ∀ q ∈ m, q.1.2.Nonempty ∧ q.1.1 ∉ q.1.2 ∧ 0 < q.2.1 ∧
    vote s q.2.2 (U (Utility.trade q.1.2 q.1.1 q.2.1)) (U 0)

theorem utilityVotes [Fintype ι] (m : Menu ι) (γ : ℝ) (s : Bool) (H : Shape) :
    Direct m γ s H ↔
    ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) (U : (ι → ℝ) → ℝ),
      Gain γ W ∧ (∀ j, Loss (L j) ∧ H (L j)) ∧
      Continuous U ∧ StrictMono U ∧ U 0 = 0 ∧
      (∀ S j, j ∉ S → ∀ t : ℝ, 0 ≤ t → U (Utility.trade S j t) = W S - L j t) ∧
      AtReference m s U := by
  have vw (y : Bool) (v c : ℝ) : vote s y (v-c) 0 ↔ vote s y v c := by
    cases s <;> cases y <;> simp [vote]
  constructor
  · rintro ⟨W,L,g,f,a⟩
    obtain ⟨U,c,i,z,e⟩ := Utility.implementation (W := W) (L := L)
      (fun j S n => sub_pos.mp (g.pos j S n)) g.zero
      (fun j => (f j).1.2.2.1) (fun j => (f j).1.1) (fun j => (f j).1.2.1)
    refine ⟨W,L,U,g,f,c,i,z,e,?_⟩
    intro q p
    obtain ⟨b,n,h,w⟩ := a q p
    exact ⟨b,n,h,by rw [z,e _ _ n _ h.le,vw]; exact w⟩
  rintro ⟨W,L,U,g,f,_,_,z,e,a⟩
  refine ⟨W,L,g,f,?_⟩
  intro q p
  obtain ⟨b,n,h,w⟩ := a q p
  rw [z,e _ _ n _ h.le,vw] at w
  exact ⟨b,n,h,w⟩

end MSS.Binary
#check MSS.Binary.directNull
#print axioms MSS.Binary.directNull
#check MSS.Binary.directFour
#print axioms MSS.Binary.directFour
#check MSS.Binary.utilityVotes
#print axioms MSS.Binary.utilityVotes
