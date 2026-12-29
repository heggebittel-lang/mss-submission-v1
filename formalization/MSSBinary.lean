import MSSFiniteMenu
import MSSPosted

namespace MSS.Binary
open PL Three
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ σ : ℝ}

abbrev Quote (S : Type) := S × ℝ × Bool

def reply (strict yes : Bool) (t p : ℝ) :=
  0 < p ∧ if yes then (if strict then p < t else p ≤ t)
    else (if strict then t < p else t ≤ p)

theorem weak {s y : Bool} {t p : ℝ} (h : reply s y t p) : reply false y t p := by
  cases s <;> cases y <;> simp [reply] at * <;> exact ⟨h.1,by linarith [h.2]⟩

abbrev Menu (ι : Type) := List (Quote (ι × Finset ι))

def records (D : Report ι) (s : Bool) (q : Quote (ι × Finset ι)) :=
  ∃ t, D.asks q.1.1 q.1.2 t ∧ reply s q.2.2 t q.2.1

def covered (D : Report ι) (m : Menu ι) :=
  ∀ j S t, D.asks j S t → (j,S) ∈ m.map Prod.fst

def sizes (ι : Type) [DecidableEq ι] [Fintype ι] (γ : ℝ) (s : Bool)
    (N : Report ι → Prop) : Set ℕ :=
  {n | ∃ (m : Menu ι) (D : Report ι), m.length = n ∧ covered D m ∧
    Implemented D γ False ∧ (∀ q ∈ m, records D s q) ∧
    ¬ ∃ R, N R ∧ ∀ q ∈ m, records R false q}

theorem transfer {N : Report ι → Prop} {s : Bool} {n : ℕ} (h : n ∈ sizes ι γ s N) :
    ∃ D : Report ι, D.support.card ≤ n ∧ Implemented D γ False ∧ ¬ N D := by
  obtain ⟨m,D,rfl,c,g,y,z⟩ := h
  refine ⟨D,?_,g,?_⟩
  · have sub : D.support ⊆ (m.map Prod.fst).toFinset := by
      rintro ⟨j,S⟩ h
      obtain ⟨t,e⟩ := (D.mem j S).mp h
      exact List.mem_toFinset.mpr (c j S t e)
    exact (Finset.card_le_card sub).trans (by simpa using (m.map Prod.fst).toFinset_card_le)
  · intro nd
    apply z
    refine ⟨D,nd,?_⟩
    intro q h
    obtain ⟨t,e,r⟩ := y q h
    exact ⟨t,e,weak r⟩

theorem two (γ : ℝ) (s : Bool) (σ : ℝ) :
    sizes (Fin 2) γ s (fun D => Implemented D γ True) = ∅ ∧
    sizes (Fin 2) γ s (fun D => Fixed D γ σ) = ∅ := by
  constructor <;> apply Set.eq_empty_of_forall_notMem <;> intro n h
  · obtain ⟨D,_,f,z⟩ := transfer h
    exact z (twoSaturation D f).1
  · obtain ⟨D,_,f,z⟩ := transfer h
    exact z ((twoSaturation D f).2 σ)

omit [Fintype ι] [DecidableEq ι] in
theorem atPrice {D : Report ι} {W : Finset ι → ℝ} {L : ι → ℝ → ℝ}
    (loss : ∀ j, Loss (L j)) (eq : ∀ j S t, D.asks j S t → L j t = W S)
    {j : ι} {S : Finset ι} {p : ℝ} {y : Bool}
    (r : records D false ((j,S),p,y)) : if y then L j p ≤ W S else W S ≤ L j p := by
  obtain ⟨t,e,h⟩ := r
  have a := (D.legal j S t e).2.2
  rw [← eq j S t e]
  cases y <;> simp [reply] at h ⊢
  · exact (loss j).2.1.monotoneOn a.le h.1.le h.2
  · exact (loss j).2.1.monotoneOn h.1.le a.le h.2

variable (G : Gifts ι)
include G in
theorem fixedMin (hg : 0 < γ) (hu : γ ≤ 1) (s : Bool)
    (dir : σ = 1 ∨ σ = -1) : IsLeast (sizes ι γ s (fun D => Fixed D γ σ)) 3 := by
  constructor
  · let y : Bool := decide (σ = -1)
    let p : ℝ := if y then 1+γ/2 else 3
    let m : Menu ι := [((G.J,{G.A}),1,y),((G.J,{G.B}),1,y),((G.J,{G.A,G.B}),p,!y)]
    have witness : ∃ r : Times3, reply s y r.a 1 ∧ reply s y r.b 1 ∧ reply s (!y) r.c p := by
      rcases dir with rfl|rfl
      · refine ⟨⟨1/2,3/4,4,by norm_num,by norm_num,by norm_num⟩,?_⟩
        cases s <;> norm_num [p,y,reply]
      · refine ⟨⟨1+γ/8,1+γ/4,1+3*γ/8,by linarith,by linarith,by linarith⟩,?_⟩
        cases s <;> simp [p,y,reply] <;> repeat' first | constructor | linarith
    obtain ⟨r,a,b,c⟩ := witness
    refine ⟨m,G.data r,rfl,?_,(implemented_iff _ _ _).mpr (G.consistent r hu),?_,?_⟩
    · rintro j S t ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp [m]
    · simp only [m,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨⟨r.a,⟨rfl,.inl ⟨rfl,rfl⟩⟩,a⟩,⟨r.b,⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,b⟩,
        ⟨r.c,⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,c⟩⟩
    · rintro ⟨R,f,o⟩
      obtain ⟨W,L,k,l,e⟩ := (fixed_curve _ _ _).mp f
      have read := @atPrice ι R W L (fun j => (l j).1) e
      have i := read (j := G.J) (S := {G.A}) (p := 1) (y := y) (o _ (by simp [m]))
      have j := read (j := G.J) (S := {G.B}) (p := 1) (y := y) (o _ (by simp [m]))
      have u := read (j := G.J) (S := {G.A,G.B}) (p := p) (y := !y) (o _ (by simp [m]))
      have pos := (l G.J).1.2.1 (le_refl (0:ℝ)) (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) < 1 by norm_num)
      rw [(l G.J).1.2.2.1] at pos
      have pp : 1 < p := by unfold p; split <;> linarith
      have sl := (l G.J).2.slope_mono_adjacent (le_refl (0:ℝ)) ((show (0:ℝ) ≤ 1 by norm_num).trans pp.le) (show (0:ℝ) < 1 by norm_num) pp
      simp only [(l G.J).1.2.2.1,mul_zero,sub_zero,div_one] at sl
      have bound := (le_div_iff₀ (sub_pos.mpr pp)).mp sl
      rcases dir with rfl|rfl
      · have sub := k.sub G.A ∅ {G.B} (by simp) (by simp [G.ab])
        simp [Marg,k.zero] at sub
        norm_num [p,y] at i j u bound
        linarith
      · have floor := k.floor G.A {G.B} (by simp [G.ab])
        unfold Marg at floor
        simp [p,y] at i j u bound
        nlinarith [mul_le_mul_of_nonneg_left i hg.le]
  · intro n h
    obtain ⟨D,c,f,z⟩ := transfer h
    by_contra! bad
    exact z (fixedLower D hu ((implemented_iff _ _ _).mp f) (by omega) σ)

end MSS.Binary
#check MSS.Binary.transfer
#print axioms MSS.Binary.transfer
#check MSS.Binary.two
#print axioms MSS.Binary.two
#check MSS.Binary.fixedMin
#print axioms MSS.Binary.fixedMin
