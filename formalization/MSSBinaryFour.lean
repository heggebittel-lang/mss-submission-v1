import MSSBinary
namespace MSS.Binary
open PL Three
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ : ℝ}

theorem secants {L : ℝ → ℝ} (l : Good True L) {a b c : ℝ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) :
    Mono3 (L a/a) ((L b-L a)/(b-a)) ((L c-L b)/(c-b)) := by
  have hb := ha.trans ab
  have hc := hb.trans bc
  rcases l.2 trivial with m|m
  · left
    exact ⟨by simpa [l.1.2.2.1] using m.slope_mono_adjacent (le_refl (0:ℝ)) hb.le ha ab,
      m.slope_mono_adjacent ha.le hc.le ab bc⟩
  · right
    exact ⟨m.slope_anti_adjacent ha.le hc.le ab bc,
      by simpa [l.1.2.2.1] using m.slope_anti_adjacent (le_refl (0:ℝ)) hb.le ha ab⟩

variable (F : Four ι)
include F in
theorem fourMin (hg : 0 < γ) (hu : γ ≤ 1) (s : Bool) :
    IsLeast (sizes ι γ s (fun D => Implemented D γ True)) 4 := by
  constructor
  · let w := 1+γ/2
    have hw : 1 < w := by unfold w; linarith
    have wh : w < 2 := by unfold w; linarith
    let r : Times4 := ⟨1+γ/8,1+3*γ/8,2-γ/8,3+γ/8,by linarith,by linarith,by linarith,by linarith⟩
    let m : Menu ι := [((F.J,{F.A}),1,true),((F.J,{F.A,F.B}),w,false),
      ((F.J,{F.A,F.C}),2,false),((F.J,{F.B,F.C}),3,true)]
    have fit := (F.attain r hg.le hu (by dsimp [r]; nlinarith) (by dsimp [r]; linarith)).1
    refine ⟨m,F.data r,rfl,?_,(implemented_iff _ _ _).mpr fit,?_,?_⟩
    · rintro j S t ⟨rfl,a,rfl⟩
      simpa [m,Four.menu] using a
    · obtain ⟨a,b,c,d⟩ := F.answers r
      simp only [m,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      refine ⟨⟨r.a,⟨rfl,by simp [Four.menu],a.symm⟩,?_⟩,
        ⟨r.b,⟨rfl,by simp [Four.menu],b.symm⟩,?_⟩,
        ⟨r.c,⟨rfl,by simp [Four.menu],c.symm⟩,?_⟩,
        ⟨r.d,⟨rfl,by simp [Four.menu],d.symm⟩,?_⟩⟩
      all_goals cases s <;> simp [reply,w,r] <;> repeat' first | constructor | linarith
    · rintro ⟨R,f,o⟩
      obtain ⟨W,L,g,l,e⟩ := (implemented_iff _ _ _).mp f
      simp only [m,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at o
      obtain ⟨a,b,c,d⟩ := o
      have read := @atPrice ι R W L (fun j => (l j).1) e
      have hu1 : (0:ℝ) < 1 := by norm_num
      have h3 : (2:ℝ) < 3 := by norm_num
      apply (Posted.target F.t hu1 hw wh h3 hg.le hu).mpr (by unfold w; constructor <;> linarith)
      have k := (l F.J).1.2.1
      have pos := k (le_refl (0:ℝ)) hu1.le hu1
      rw [(l F.J).1.2.2.1] at pos
      have pw := hu1.trans hw
      have ph := pw.trans wh
      refine ⟨W,L F.J 1,L F.J w,L F.J 2,L F.J 3,g,pos,k hu1.le pw.le hw,
        k pw.le ph.le wh,k ph.le (ph.trans h3).le h3,?_,read a,read b,read c,read d⟩
      rcases (l F.J).2 trivial with cv|cc
      · left
        exact ⟨by simpa [(l F.J).1.2.2.1] using cv.slope_mono_adjacent (le_refl (0:ℝ)) pw.le hu1 hw,
          cv.slope_mono_adjacent hu1.le ph.le hw wh,cv.slope_mono_adjacent pw.le (ph.trans h3).le wh h3⟩
      · right
        exact ⟨by simpa [(l F.J).1.2.2.1] using cc.slope_anti_adjacent (le_refl (0:ℝ)) pw.le hu1 hw,
          cc.slope_anti_adjacent hu1.le ph.le hw wh,cc.slope_anti_adjacent pw.le (ph.trans h3).le wh h3⟩
  · intro n h
    obtain ⟨D,c,f,z⟩ := transfer h
    by_contra! bad
    exact z ((implemented_iff _ _ _).mpr (threeLower D hu (by omega) ((implemented_iff _ _ _).mp f)))

theorem exactFour (n : ℕ) (hn : 4 ≤ n) (hg : 0 < γ) (hu : γ ≤ 1) (s : Bool) :
    IsLeast (sizes (Fin n) γ s (fun D => Implemented D γ True)) 4 := by
  let F : Four (Fin n) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,
    ⟨by simp,by simp,by simp⟩,by simp,by simp,by simp⟩
  exact fourMin F hg hu s

theorem exactFixed (n : ℕ) (hn : 3 ≤ n) (hg : 0 < γ) (hu : γ ≤ 1) (s : Bool)
    {σ : ℝ} (dir : σ = 1 ∨ σ = -1) :
    IsLeast (sizes (Fin n) γ s (fun D => Fixed D γ σ)) 3 := by
  let G : Gifts (Fin n) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,by simp,by simp,by simp⟩
  exact fixedMin G hg hu s dir

end MSS.Binary
#check MSS.Binary.exactFour
#print axioms MSS.Binary.exactFour
#check MSS.Binary.exactFixed
#print axioms MSS.Binary.exactFixed
