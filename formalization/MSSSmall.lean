import MSSBehavior
import MSSAdjust
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
namespace MSS.PL
open Set Three
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ : ℝ}

noncomputable def Report.support (D : Report ι) : Finset (ι × Finset ι) := by
  classical
  exact Finset.univ.filter (fun u => ∃ t, D.asks u.1 u.2 t)

omit [DecidableEq ι] in
theorem Report.mem (D : Report ι) (j : ι) (S : Finset ι) :
    (j,S) ∈ D.support ↔ ∃ t, D.asks j S t := by
  classical
  simp [Report.support]

def Permitted (D : Report ι) (γ : ℝ) (P : Prop) :=
  ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ), Gain γ W ∧
    (∀ j, Good P (L j)) ∧ ∀ j S t, D.asks j S t → L j t = W S

theorem permitted_iff (D : Report ι) (γ : ℝ) :
    Permitted D γ True ↔ ∃ W σ, Gain γ W ∧ (∀ j, σ j = 1 ∨ σ j = -1) ∧ Realized D W σ := by
  rw [← goodSpecific]
  constructor
  · rintro ⟨W,L,h,m,o⟩
    choose σ s c using fun j => (directions _).mpr ((m j).2 trivial)
    exact ⟨W,σ,h,s,(shared D W σ).mpr ⟨L,fun j => ⟨(m j).1,c j⟩,o⟩⟩
  · rintro ⟨W,σ,h,s,k⟩
    obtain ⟨L,m,o⟩ := (shared D W σ).mp k
    exact ⟨W,L,h,fun j => ⟨(m j).1,fun _ => (directions _).mp ⟨_,s j,(m j).2⟩⟩,o⟩

private theorem shortGrid (ps : List (ℝ × ℝ)) (h : strictPoints 0 0 ps) (n : ps.length ≤ 2) :
    ∃ L, Good True L ∧ Fits L ps := by
  suffices ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Test σ ps by
    obtain ⟨σ,s,t⟩ := this
    obtain ⟨L,l,e,c⟩ := construct t
    exact ⟨L,⟨l,fun _ => (directions _).mp ⟨σ,s,c⟩⟩,e⟩
  match ps with
  | [] => exact ⟨1,Or.inl rfl,h,trivial⟩
  | [p] => exact ⟨1,Or.inl rfl,h,le_rfl,trivial⟩
  | [p,q] =>
    rcases le_total ((p.2-0)/(p.1-0)) ((q.2-p.2)/(q.1-p.1)) with a|a
    · exact ⟨1,Or.inl rfl,h,le_rfl,mul_le_mul_of_nonneg_left a zero_le_one,trivial⟩
    exact ⟨-1,Or.inr rfl,h,le_rfl,mul_le_mul_of_nonpos_left a (by linarith),trivial⟩
  | _::_::_::_ => simp at n

private theorem threeOnly (D : Report ι) (hq : D.support.card ≤ 3)
    {j : ι} {S T R : Finset ι} {a b c : ℝ}
    (i : D.asks j S a) (k : D.asks j T b) (l : D.asks j R c)
    (ab : a < b) (bc : b < c) :
    ∀ j' S' t, D.asks j' S' t → j' = j ∧
      ((S' = S ∧ t = a) ∨ (S' = T ∧ t = b) ∨ (S' = R ∧ t = c)) := by
  have st : S ≠ T := by intro e; subst T; exact ab.ne (D.unique _ _ _ _ i k)
  have sr : S ≠ R := by intro e; subst R; exact (ab.trans bc).ne (D.unique _ _ _ _ i l)
  have tr : T ≠ R := by intro e; subst R; exact bc.ne (D.unique _ _ _ _ k l)
  have eq : ({(j,S),(j,T),(j,R)} : Finset _) = D.support := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact (D.mem _ _).mpr ⟨_,i⟩
      · exact (D.mem _ _).mpr ⟨_,k⟩
      exact (D.mem _ _).mpr ⟨_,l⟩
    simpa [st,sr,tr] using hq
  intro j' S' t e
  have m := (D.mem j' S').mpr ⟨_,e⟩
  rw [← eq] at m
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,Or.inl ⟨rfl,D.unique _ _ _ _ e i⟩⟩
  · exact ⟨rfl,Or.inr (Or.inl ⟨rfl,D.unique _ _ _ _ e k⟩)⟩
  exact ⟨rfl,Or.inr (Or.inr ⟨rfl,D.unique _ _ _ _ e l⟩)⟩

theorem threeLower (D : Report ι) (hu : γ ≤ 1)
    (hq : D.support.card ≤ 3) (h : Permitted D γ False) : Permitted D γ True := by
  obtain ⟨W,L,k,m,o⟩ := h
  by_cases short : ∀ j, (D.nodes j).length ≤ 2
  · have aux (j : ι) := shortGrid ((D.nodes j).map (fun t => (t,L j t)))
      (strict_of_loss (m j).1 0 0 le_rfl (m j).1.2.2.1 _ (D.sorted j (L j)) (by
        intro p hp
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
        rfl)) (by simpa using short j)
    choose F g f using aux
    refine ⟨W,F,k,g,?_⟩
    intro j S a e
    exact (f j (a,L j a) (List.mem_map.mpr ⟨a,(D.cover j a).mpr ⟨S,e⟩,rfl⟩)).trans (o j S _ e)
  push Not at short
  obtain ⟨j,hj⟩ := short
  obtain ⟨a,b,c,ps,e⟩ : ∃ a b c ps, D.nodes j = a::b::c::ps := by
    match h : D.nodes j with
    | a::b::c::ps => exact ⟨a,b,c,ps,rfl⟩
    | [] | [_] | [_,_] => simp [h] at hj
  have ord := D.sorted j (L j)
  rw [e] at ord
  simp only [List.map_cons,Times] at ord
  obtain ⟨pa,ab,bc,_⟩ := ord
  obtain ⟨S,i⟩ := (D.cover j a).mp (by simp [e])
  obtain ⟨T,u⟩ := (D.cover j b).mp (by simp [e])
  obtain ⟨R,v⟩ := (D.cover j c).mp (by simp [e])
  have x := (m j).1.2.1 pa.le (pa.trans ab).le ab
  have y := (m j).1.2.1 (pa.trans ab).le ((pa.trans ab).trans bc).le bc
  rw [o j S a i,o j T b u] at x
  rw [o j T b u,o j R c v] at y
  obtain ⟨V,hv,vs,vt,vr⟩ := Adjust.three (S := S) (T := T) (R := R) pa ab (D.legal _ _ _ i).1
    (fun z => x.not_ge (Adjust.mono k z)) (fun z => (x.trans y).not_ge (Adjust.mono k z))
    (fun z => y.not_ge (Adjust.mono k z))
  obtain ⟨F,g,fa,fb,fc⟩ := Three.triple (P := True) pa ab bc pa ab vr (by
    intro _
    rw [div_self pa.ne',div_self (sub_pos.mpr ab).ne']
    rcases le_total 1 ((V R-b)/(c-b)) with l|l
    · exact Or.inl ⟨le_rfl,l⟩
    exact Or.inr ⟨l,le_rfl⟩)
  refine ⟨V,fun _ => F,Adjust.relax hv hu,fun _ => g,?_⟩
  intro j' S' t r
  rcases threeOnly D hq i u v ab bc j' S' t r with ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact fa.trans vs.symm
  · exact fb.trans vt.symm
  exact fc
end MSS.PL
