import MSSBinaryFour

namespace MSS.Binary
open PL Three Posted
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ u w h k : ℝ}

def strictVote (i : Bool) (x z : ℝ) := if i then z < x else x < z

def strictFit (A B C : ι) (γ u w h k : ℝ) (i j l m : Bool) (P : Prop) :=
  ∃ (W : Finset ι → ℝ) (L : ℝ → ℝ), Gain γ W ∧ Good P L ∧
    strictVote i (W {A}) (L u) ∧ strictVote j (W {A,B}) (L w) ∧
    strictVote l (W {A,C}) (L h) ∧ strictVote m (W {B,C}) (L k)

private theorem curve {P : Prop} {a b c d : ℝ}
    (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d)
    (s : P → Up (a/u) ((b-a)/(w-u)) ((c-b)/(h-w)) ((d-c)/(k-h)) ∨
      Down (a/u) ((b-a)/(w-u)) ((c-b)/(h-w)) ((d-c)/(k-h))) :
    ∃ L, Good P L ∧ L u = a ∧ L w = b ∧ L h = c ∧ L k = d := by
  suffices ∃ σ : ℝ, (P → σ = 1 ∨ σ = -1) ∧ Test σ [(u,a),(w,b),(h,c),(k,d)] by
    obtain ⟨σ,e,v⟩ := this
    obtain ⟨L,g,f,r⟩ := construct v
    exact ⟨L,⟨g,fun p => (directions L).mp ⟨σ,e p,r⟩⟩,f (u,a) (by simp),
      f (w,b) (by simp),f (h,c) (by simp),f (k,d) (by simp)⟩
  by_cases p : P
  · rcases s p with r|r
    · exact ⟨1,fun _ => Or.inl rfl,by
        simp [Test,strictPoints,Run,start,hu,hw,hh,hk,ha,hb,hc,hd,r.1,r.2.1,r.2.2]⟩
    · exact ⟨-1,fun _ => Or.inr rfl,by
        simp [Test,strictPoints,Run,start,hu,hw,hh,hk,ha,hb,hc,hd,r.1,r.2.1,r.2.2]⟩
  exact ⟨0,fun h => (p h).elim,by simp [Test,strictPoints,Run,start,hu,hw,hh,hk,ha,hb,hc,hd]⟩

private noncomputable def shift (x δ : ℝ) (i : Bool) := if i then x+δ else x-δ

private theorem perturb (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (i j l m : Bool) (γ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < shift u δ i ∧ shift u δ i < shift w δ j ∧
      shift w δ j < shift h δ l ∧ shift h δ l < shift k δ m ∧
      (shift w δ j-shift u δ i ≤ shift k δ m-shift h δ l → w-u ≤ k-h) ∧
      (shift w δ j-shift u δ i ≤ γ*shift u δ i → w-u ≤ γ*u) := by
  have c (x : ℝ) (b : Bool) : Continuous (fun δ => shift x δ b) := by
    cases b <;> simp [shift] <;> fun_prop
  have z (x : ℝ) (b : Bool) : shift x 0 b = x := by cases b <;> simp [shift]
  have ev (f g : ℝ → ℝ) (a : Continuous f) (b : Continuous g) (r : f 0 < g 0) :
      ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), f δ < g δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (a.continuousAt.eventually_lt b.continuousAt r)
  have keep (f g : ℝ → ℝ) (a : Continuous f) (b : Continuous g) :
      ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), f δ ≤ g δ → f 0 ≤ g 0 := by
    rcases le_or_gt (f 0) (g 0) with r|r
    · exact Filter.Eventually.of_forall fun _ _ => r
    exact (ev g f b a r).mono fun _ h l => (h.not_ge l).elim
  have v := ev (fun _ => 0) _ continuous_const (c u i) (by simpa [z] using hu)
  have a := ev _ _ (c u i) (c w j) (by simpa [z] using hw)
  have b := ev _ _ (c w j) (c h l) (by simpa [z] using hh)
  have d := ev _ _ (c h l) (c k m) (by simpa [z] using hk)
  have r := keep _ _ ((c w j).sub (c u i)) ((c k m).sub (c h l))
  have s := keep _ _ ((c w j).sub (c u i)) ((continuous_const (y := γ)).mul (c u i))
  have pos : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,t,p,q,f,g,x,y⟩ := (pos.and
    (v.and (a.and (b.and (d.and (r.and s)))))).exists
  exact ⟨δ,t,p,q,f,g,by simpa only [Pi.sub_apply,Pi.mul_apply,z] using x,by simpa only [Pi.sub_apply,Pi.mul_apply,z] using y⟩

private theorem strictOfShift {L : ℝ → ℝ} {x δ a : ℝ} {i : Bool}
    (g : Loss L) (hx : 0 < x) (hd : 0 < δ) (e : 0 < shift x δ i)
    (r : Choice i a (L (shift x δ i))) : strictVote i a (L x) := by
  cases i
  · exact lt_of_le_of_lt r (g.2.1 e.le hx.le (by simp [shift,hd]))
  · exact lt_of_lt_of_le (g.2.1 hx.le e.le (by simp [shift,hd])) r

theorem strictNull (t : Trio A B C) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (hg : 0 ≤ γ) (ho : γ ≤ 1) (i j l m : Bool) (n : Null A B C γ u w h k i j l m) :
    strictFit A B C γ u w h k i j l m True := by
  obtain ⟨δ,dp,a,b,c,d,r,s⟩ := perturb hu hw hh hk i j l m γ
  have f : Null A B C γ (shift u δ i) (shift w δ j) (shift h δ l) (shift k δ m) i j l m := by
    by_contra e
    obtain ⟨z,x,y⟩ := (binary_iff t a b c d hg ho i j l m).mp e
    exact (binary_iff t hu hw hh hk hg ho i j l m).mpr ⟨z,r x,s y⟩ n
  obtain ⟨W,A₁,A₂,A₃,A₄,g,p,q,v,w',z,o⟩ := f
  obtain ⟨L,u',r₁,r₂,r₃,r₄⟩ := curve (P := True) a b c d p q v w' (fun _ => z)
  rw [← r₁,← r₂,← r₃,← r₄] at o
  exact ⟨W,L,g,u',strictOfShift u'.1 hu dp a o.1,
    strictOfShift u'.1 (hu.trans hw) dp (a.trans b) o.2.1,
    strictOfShift u'.1 ((hu.trans hw).trans hh) dp ((a.trans b).trans c) o.2.2.1,
    strictOfShift u'.1 (((hu.trans hw).trans hh).trans hk) dp (((a.trans b).trans c).trans d) o.2.2.2⟩

theorem strictPattern (t : Trio A B C) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (hg : 0 ≤ γ) (ho : γ ≤ 1) :
    strictFit A B C γ u w h k true false false true False := by
  obtain ⟨δ,dp,a,b,c,d,_⟩ := perturb hu hw hh hk true false false true γ
  obtain ⟨W,g,p,q,v,z,_⟩ := (MSS.four t a (sub_pos.mpr b) (sub_pos.mpr c)
    (sub_pos.mpr d) hg ho).2.2
  obtain ⟨L,u',r₁,r₂,r₃,r₄⟩ := curve (P := False) a b c d p q v z (fun e => e.elim)
  exact ⟨W,L,g,u',strictOfShift u'.1 hu dp a r₁.le,
    strictOfShift u'.1 (hu.trans hw) dp (a.trans b) r₂.ge,
    strictOfShift u'.1 ((hu.trans hw).trans hh) dp ((a.trans b).trans c) r₃.ge,
    strictOfShift u'.1 (((hu.trans hw).trans hh).trans hk) dp (((a.trans b).trans c).trans d) r₄.le⟩
end MSS.Binary
#check MSS.Binary.strictNull
#print axioms MSS.Binary.strictNull
#check MSS.Binary.strictPattern
#print axioms MSS.Binary.strictPattern
