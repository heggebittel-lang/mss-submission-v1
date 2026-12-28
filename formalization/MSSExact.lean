import MSSModel
import MSSRobust
namespace MSS.Three

def design (a b c d e f g h : ℝ) : Data :=
  ⟨⟨a,b,c⟩,⟨e,d,f⟩,⟨g,h,0⟩⟩

private theorem strictSame {a b x y : ℝ} (h : a < b) (k : x < y) :
    Same a b x y :=
  ⟨iff_of_true h k,iff_of_false (not_lt.mpr h.le) (not_lt.mpr k.le)⟩

variable {γ : ℝ}

theorem openEight (hg : 0 < γ) (hu : γ ≤ 1) :
    ∃ V : Values, Gain γ V ∧
    ∀ a b c d e f g h : ℝ, Near a 1 → Near b (1+1/γ) → Near c (2+1/γ) →
      Near d 1 → Near e (3/2) → Near f (5/2) → Near g 1 → Near h 2 →
      let D := design a b c d e f g h
      D.cost = 8 ∧ D.orders V ∧ D.reject γ := by
  have t : Trio (0 : Fin 3) 1 2 := ⟨by decide,by decide,by decide⟩
  obtain ⟨V,k,o,r⟩ := robust8 t hg hu
  refine ⟨V,k,?_⟩
  intro a b c d e f g h ha hb hc hd he hf hg' hh
  obtain ⟨⟨pa,ab,bc,pd,de,ef,pg,gh⟩,n⟩ := r a b c d e f g h ha hb hc hd he hf hg' hh
  have pb := pa.trans ab
  have pc := pb.trans bc
  have pe := pd.trans de
  have pf := pe.trans ef
  have ph := pg.trans gh
  obtain ⟨i,j,l,m⟩ := o
  have orders : (design a b c d e f g h).orders V := by
    exact ⟨⟨fun _ _ => strictSame ab j,fun _ _ => strictSame (ab.trans bc) (j.trans l),
      fun _ _ => strictSame bc l⟩,
      ⟨fun _ _ => (strictSame de (i.trans j)).swap,fun _ _ => strictSame ef m,
        fun _ _ => strictSame (de.trans ef) ((i.trans j).trans m)⟩,
      fun _ _ => strictSame gh i,fun _ h => (lt_irrefl _ h).elim,fun _ h => (lt_irrefl _ h).elim⟩
  refine ⟨?_,orders,⟨V,k,orders⟩,?_⟩
  · simp [Data.cost,design,Row.cost,pa,pb,pc,pd,pe,pf,pg,ph]
  · rintro ⟨W,w,⟨i₁,i₂,i₃⟩,s₁,s₂,_⟩
    exact n ⟨W,w,⟨(i₃.1 pg ph).1.mp gh,(i₁.1 pa pb).1.mp ab,
      (i₁.2.2 pb pc).1.mp bc,(i₂.2.1 pe pf).1.mp ef⟩,
      (s₁ ⟨pa,pb,pc⟩).1 ab,(s₂ ⟨pe,pd,pf⟩).2 de⟩

theorem minimum (hg : 0 < γ) (hu : γ ≤ 1) :
    IsLeast {q : ℕ | ∃ D : Data, D.cost = q ∧ D.reject γ} 8 := by
  obtain ⟨V,k,r⟩ := openEight hg hu
  have mid (x : ℝ) : Near x x := ⟨by linarith,by linarith⟩
  obtain ⟨c,_,h⟩ := r _ _ _ _ _ _ _ _ (mid _) (mid _) (mid _) (mid _) (mid _) (mid _) (mid _) (mid _)
  refine ⟨⟨_,c,h⟩,?_⟩
  rintro q ⟨D,rfl,o⟩
  exact lower D hu o
end MSS.Three
