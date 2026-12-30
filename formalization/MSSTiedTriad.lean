import MSSBinaryTriad

/-! A pair of gifts at a common payment good. The two singleton
thresholds may coincide. The questionnaire still has three trades. -/
namespace MSS.PL.Gifts
open Set
noncomputable section

variable {ι : Type} [DecidableEq ι] (G : Gifts ι)
variable {a b c γ y : ℝ}

def twoValue (a b y : ℝ) (S : Finset ι) :=
  (∑ i ∈ S, if i = G.A then a else if i = G.B then b else 1) -
    if G.A ∈ S ∧ G.B ∈ S then a-y else 0

theorem twoGain (ha : 0 < a) (ab : a ≤ b) (hu : γ ≤ 1)
    (hy : 0 < y) (uy : y ≤ a) (ly : γ*a ≤ y) :
    Gain γ (G.twoValue a b y) := by
  have p : 0 < b := ha.trans_le ab
  have q : γ*b ≤ b-a+y := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ab)]
  have ma (S : Finset ι) (hn : G.A ∉ S) :
      Marg (G.twoValue a b y) G.A S = if G.B ∈ S then y else a := by
    simp [Marg,twoValue,Finset.sum_insert hn,hn,G.ab.symm]
    split <;> linarith
  have mb (S : Finset ι) (hn : G.B ∉ S) :
      Marg (G.twoValue a b y) G.B S = if G.A ∈ S then b-a+y else b := by
    simp [Marg,twoValue,Finset.sum_insert hn,hn,G.ab,G.ab.symm]
    split <;> linarith
  have mo (i : ι) (u : i ≠ G.A) (v : i ≠ G.B) (S : Finset ι) (hn : i ∉ S) :
      Marg (G.twoValue a b y) i S = 1 := by
    simp [Marg,twoValue,Finset.sum_insert hn,u,v,u.symm,v.symm]
  have zero : G.twoValue a b y ∅ = 0 := by simp [twoValue]
  have both (i : ι) (S : Finset ι) (hn : i ∉ S) :
      0 < Marg (G.twoValue a b y) i S ∧
      γ * G.twoValue a b y {i} ≤ Marg (G.twoValue a b y) i S := by
    have e : G.twoValue a b y {i} = Marg (G.twoValue a b y) i ∅ := by simp [Marg,zero]
    rw [e]
    by_cases u : i = G.A
    · subst i
      rw [ma S hn,ma ∅ (by simp),if_neg (show G.B ∉ (∅ : Finset ι) by simp)]
      split <;> constructor <;> linarith
    by_cases v : i = G.B
    · subst i
      rw [mb S hn,mb ∅ (by simp),if_neg (show G.A ∉ (∅ : Finset ι) by simp)]
      split <;> constructor <;> linarith
    rw [mo i u v S hn,mo i u v ∅ (by simp),mul_one]
    exact ⟨zero_lt_one,hu⟩
  refine ⟨zero,fun i S hn => (both i S hn).1,?_,fun i S hn => (both i S hn).2⟩
  intro i S T st hn
  have ns : i ∉ S := fun h => hn (st h)
  by_cases u : i = G.A
  · subst i
    rw [ma S ns,ma T hn]
    split <;> split <;> first | linarith | exact (‹G.B ∉ T› (st ‹G.B ∈ S›)).elim
  by_cases v : i = G.B
  · subst i
    rw [mb S ns,mb T hn]
    split <;> split <;> first | linarith | exact (‹G.A ∉ T› (st ‹G.A ∈ S›)).elim
  rw [mo i u v S ns,mo i u v T hn]

structure Spacings where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  ab : a ≤ b
  bc : b < c

variable [Fintype ι] (t : Spacings)

def three : Report ι := by
  apply ofAsks (fun j S u => j = G.J ∧ ((S = {G.A} ∧ u = t.a) ∨
    (S = {G.B} ∧ u = t.b) ∨ (S = {G.A,G.B} ∧ u = t.c)))
  · rintro j S u ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      simp [G.ja,G.jb,t.ha,t.ha.trans_le t.ab,(t.ha.trans_le t.ab).trans t.bc]
  obtain ⟨a,b,c⟩ := G.ne
  rintro j S u v ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨_,k⟩ <;>
    simp [a,b,c,a.symm,b.symm,c.symm] at k <;> exact k.symm

theorem questions : (G.three t).support.card = 3 := by
  have e : (G.three t).support =
      {(G.J,{G.A}),(G.J,{G.B}),(G.J,{G.A,G.B})} := by
    ext ⟨j,S⟩
    simp [Report.mem,three,ofAsks,and_or_left,exists_or]
  obtain ⟨a,b,c⟩ := G.ne
  rw [e]
  simp [a,b,c]

theorem tiedNodes (e : t.a = t.b) :
    (G.three t).support.card = 3 ∧ ((G.three t).nodes G.J).length = 2 ∧
    ∀ W σ, FiniteFit (G.three t) W σ → W {G.A} = W {G.B} := by
  classical
  let D := G.three t
  refine ⟨G.questions t,?_,?_⟩
  · have nd : (D.nodes G.J).Nodup :=
      (Variation.grid_pair (Variation.nodeGrid D G.J)).1.imp (fun h => ne_of_lt h)
    have h : (D.nodes G.J).toFinset = {t.b,t.c} := by
      ext u
      rw [List.mem_toFinset,D.cover]
      change (∃ S : Finset ι, G.J = G.J ∧ ((S = {G.A} ∧ u = t.a) ∨
        (S = {G.B} ∧ u = t.b) ∨ (S = {G.A,G.B} ∧ u = t.c))) ↔ _
      simp [exists_or,e]
    change (D.nodes G.J).length = _
    rw [← List.toFinset_card_of_nodup nd,h]
    simp [t.bc.ne]
  rintro W σ ⟨Y,v,_⟩
  have a := v G.J {G.A} t.a ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  have b := v G.J {G.B} t.b ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  rw [← a,← b,e]

theorem limits {σ : ℝ} (h : Fixed (G.three t) γ σ) :
    (σ = 1 → t.c ≤ t.a+t.b) ∧ (σ = -1 → γ*t.a ≤ t.c-t.b) := by
  obtain ⟨W,L,g,m,o⟩ := (fixed_curve _ _ _).mp h
  have x := o G.J {G.A} t.a ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  have z := o G.J {G.B} t.b ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have u := o G.J {G.A,G.B} t.c ⟨rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  have b := t.ha.trans_le t.ab
  have c := b.trans t.bc
  have s : σ*L G.J t.a/t.a ≤ (σ*L G.J t.c-σ*L G.J t.b)/(t.c-t.b) := by
    rcases t.ab.eq_or_lt with e|e
    · rw [e]
      simpa [(m G.J).1.2.2.1] using
        (m G.J).2.slope_mono_adjacent (le_refl (0:ℝ)) c.le b t.bc
    have a1 := (m G.J).2.slope_mono_adjacent (le_refl (0:ℝ)) b.le t.ha e
    have a2 := (m G.J).2.slope_mono_adjacent t.ha.le c.le e t.bc
    simpa [(m G.J).1.2.2.1] using a1.trans a2
  rw [x,z,u] at s
  have d := (div_le_div_iff₀ t.ha (sub_pos.mpr t.bc)).mp s
  have v : 0 < W {G.A} := by simpa [Marg,g.zero] using g.pos G.A ∅ (by simp)
  constructor
  · rintro rfl
    have f := g.sub G.A ∅ {G.B} (by simp) (by simp [G.ab])
    simp [Marg,g.zero] at f
    by_contra! e
    nlinarith [mul_lt_mul_of_pos_left e v,mul_le_mul_of_nonneg_right f t.ha.le]
  rintro rfl
  have f := g.floor G.A {G.B} (by simp [G.ab])
  unfold Marg at f
  by_contra! e
  nlinarith [mul_lt_mul_of_pos_left e v,mul_le_mul_of_nonneg_right f t.ha.le]

theorem constructThree {σ : ℝ} (hu : γ ≤ 1) (p : 0 < y) (u : y ≤ t.a)
    (l : γ*t.a ≤ y) (s : σ ≤ σ*(y/(t.c-t.b))) : Fixed (G.three t) γ σ := by
  have b := t.ha.trans_le t.ab
  have f : ∃ L : ℝ → ℝ, Loss L ∧ ConvexOn ℝ (Ici 0) (fun v => σ*L v) ∧
      L t.a = t.a ∧ L t.b = t.b ∧ L t.c = t.b+y := by
    rcases t.ab.eq_or_lt with e|e
    · have g : Test σ [(t.b,t.b),(t.c,t.b+y)] := by
        simp [Test,Run,strictPoints,start,t.bc,b,p,div_self b.ne',s]
      obtain ⟨L,m,k,h⟩ := construct g
      have n : L t.b = t.b := k _ (List.mem_cons_self ..)
      exact ⟨L,m,h,by rw [e,n],n,k (_,_) (by simp)⟩
    have g : Test σ [(t.a,t.a),(t.b,t.b),(t.c,t.b+y)] := by
      simp [Test,Run,strictPoints,start,t.bc,t.ha,p,e,div_self t.ha.ne',
        div_self (sub_pos.mpr e).ne',s]
    obtain ⟨L,m,k,h⟩ := construct g
    exact ⟨L,m,h,k _ (List.mem_cons_self ..),k (_,_) (by simp),k (_,_) (by simp)⟩
  obtain ⟨L,m,h,x,z,w⟩ := f
  apply (fixed_curve _ _ _).mpr
  refine ⟨_,fun _ => L,G.twoGain t.ha t.ab hu p u l,fun _ => ⟨m,h⟩,?_⟩
  rintro j S v ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    simp [twoValue,G.ab,G.ab.symm,x,z,w]

theorem triad (hu : γ ≤ 1) :
    (Fixed (G.three t) γ 1 ↔ t.c ≤ t.a+t.b) ∧
    (Fixed (G.three t) γ (-1) ↔ γ*t.a ≤ t.c-t.b) ∧
    Implemented (G.three t) γ True := by
  have w := mul_le_of_le_one_left t.ha.le hu
  have cv : Fixed (G.three t) γ 1 ↔ t.c ≤ t.a+t.b := by
    refine ⟨fun h => (G.limits t h).1 rfl,fun h => G.constructThree t hu t.ha le_rfl w ?_⟩
    rw [one_mul]
    exact (one_le_div (sub_pos.mpr t.bc)).mpr (by linarith)
  have cc : Fixed (G.three t) γ (-1) ↔ γ*t.a ≤ t.c-t.b := by
    refine ⟨fun h => (G.limits t h).2 rfl,fun h =>
      G.constructThree t hu (lt_min t.ha (sub_pos.mpr t.bc)) (min_le_left _ _) (le_min w h) ?_⟩
    simp only [neg_one_mul,neg_le_neg_iff]
    exact (div_le_one (sub_pos.mpr t.bc)).mpr (min_le_right _ _)
  refine ⟨cv,cc,?_⟩
  rcases le_total t.c (t.a+t.b) with v|v
  · exact Space.free_of_fixed (.inl rfl) (cv.mpr v)
  exact Space.free_of_fixed (.inr rfl) (cc.mpr (by linarith))

end
end MSS.PL.Gifts
#check MSS.PL.Gifts.twoGain
#print axioms MSS.PL.Gifts.twoGain
#check MSS.PL.Gifts.questions
#print axioms MSS.PL.Gifts.questions
#check MSS.PL.Gifts.tiedNodes
#print axioms MSS.PL.Gifts.tiedNodes
#check MSS.PL.Gifts.limits
#print axioms MSS.PL.Gifts.limits
#check MSS.PL.Gifts.constructThree
#print axioms MSS.PL.Gifts.constructThree
#check MSS.PL.Gifts.triad
#print axioms MSS.PL.Gifts.triad
