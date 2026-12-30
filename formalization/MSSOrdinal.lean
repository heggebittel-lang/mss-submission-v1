import MSSNormalization

/-! Unrestricted singleton data identify orders, not cardinal ratios.
The same strictly increasing transformation is applied on every axis. -/
namespace MSS.PL
open Set Utility
noncomputable section
variable {ι : Type} {D R : Report ι} {γ σ a b : ℝ} {i j k : ι}

def RetainsAnswers (D R : Report ι) : Prop := ∀ j S t, D.asks j S t → R.asks j S t

theorem restrictClasses [DecidableEq ι] (h : RetainsAnswers D R) (γ σ : ℝ) (P : Prop) :
    (Implemented R γ P → Implemented D γ P) ∧ (Fixed R γ σ → Fixed D γ σ) := by
  constructor
  · rintro ⟨W,L,u,g,l,c,m,z,t,e⟩
    exact ⟨W,L,u,g,l,c,m,z,t,fun _ _ _ a => e _ _ _ (h _ _ _ a)⟩
  rintro ⟨W,g,L,u,l,c,m,z,t,e⟩
  exact ⟨W,g,L,u,l,c,m,z,t,fun _ _ _ a => e _ _ _ (h _ _ _ a)⟩

theorem opposed [DecidableEq ι] {p q : ℝ} {S T : Finset ι}
    (x : D.asks j S a) (y : D.asks j T b) (ab : a < b)
    (z : D.asks k T p) (w : D.asks k S q) (pq : p < q) : ¬ Space.Consistent D := by
  rintro ⟨W,L,_,_,l,o⟩
  have m := (l j).2.1 (D.legal _ _ _ x).2.2.le (D.legal _ _ _ y).2.2.le ab
  have n := (l k).2.1 (D.legal _ _ _ z).2.2.le (D.legal _ _ _ w).2.2.le pq
  rw [o _ _ _ x,o _ _ _ y] at m
  rw [o _ _ _ z,o _ _ _ w] at n
  exact lt_asymm m n

theorem Loss.compose {L f : ℝ → ℝ} (u : Loss L) (v : Loss f) : Loss (f ∘ L) := by
  have maps : MapsTo L (Ici 0) (Ici 0) := by
    intro x h
    exact u.2.2.1 ▸ u.2.1.monotoneOn (le_refl (0:ℝ)) h h
  refine ⟨v.1.comp u.1 maps,fun _ hx _ hy p => v.2.1 (maps hx) (maps hy) (u.2.1 hx hy p),
    by simp [u.2.2.1,v.2.2.1],?_⟩
  intro M
  obtain ⟨s,p,e⟩ := v.2.2.2 M
  obtain ⟨t,q,r⟩ := u.2.2.2 s
  exact ⟨t,q,e.trans (v.2.1 p.le (maps q.le) r)⟩

variable [DecidableEq ι] [Fintype ι]

theorem singletonTransform {W : Finset ι → ℝ} {L : ι → ℝ → ℝ}
    (s : Space.Single D) (z : W ∅ = 0) (i : Inc W) (m : ∀ j, Loss (L j))
    (o : ∀ j S t, D.asks j S t → L j t = W S) {f : ℝ → ℝ} (l : Loss f) :
    ∃ V, Gain 1 V ∧ Realized D V (fun _ => 0) ∧ ∀ k, V {k} = f (W {k}) := by
  let V (S : Finset ι) := ∑ j ∈ S, f (W {j})
  have u (j) : 0 < f (W {j}) := by
    have p : 0 < W {j} := by simpa [z] using i j ∅ (by simp)
    simpa [l.2.2.1] using l.2.1 (le_refl (0:ℝ)) p.le p
  have g : Gain 1 V := (additive_iff V).mpr ⟨_,u,fun _ => rfl⟩
  refine ⟨V,g,(full D _ (fun j S n => sub_pos.mp (g.pos j S n)) g.zero).mp
    ((shared _ _ _).mpr ⟨fun j => f ∘ L j,?_,?_⟩),by simp [V]⟩
  · intro j
    exact ⟨(m j).compose l,by simpa using
      (convexOn_const (c := (0:ℝ)) (convex_Ici (0:ℝ)) : ConvexOn ℝ (Ici (0:ℝ)) (fun _ => (0:ℝ)))⟩
  intro j S t e
  obtain ⟨k,rfl⟩ := s _ _ _ e
  simp [V,o _ _ _ e]

def CardinalRatios (D : Report ι) (i j : ι) : Set ℝ :=
  {r | ∃ W, Gain 1 W ∧ Realized D W (fun _ => 0) ∧ W {j} = r * W {i}}

theorem singletonRatios (s : Space.Single D) (h : Space.Consistent D)
    (x : D.asks k {i} a) (y : D.asks k {j} b) (ab : a < b) :
    CardinalRatios D i j = Ioi 1 := by
  have ord {W : Finset ι → ℝ} {L : ι → ℝ → ℝ} (l : ∀ j, Loss (L j))
      (o : ∀ j S t, D.asks j S t → L j t = W S) : W {i} < W {j} := by
    rw [← o _ _ _ x,← o _ _ _ y]
    exact (l k).2.1 (D.legal _ _ _ x).2.2.le (D.legal _ _ _ y).2.2.le ab
  ext r
  constructor
  · rintro ⟨W,g,p,u⟩
    obtain ⟨L,l,e⟩ := (shared _ _ _).mp
      ((full D _ (fun i S n => sub_pos.mp (g.pos i S n)) g.zero).mpr p)
    have q := ord (fun k => (l k).1) e
    have v : 0 < W {i} := by simpa [Marg,g.zero] using g.pos i ∅ (by simp)
    change 1 < r
    exact lt_of_mul_lt_mul_right (by rw [one_mul,← u]; exact q) v.le
  intro hr
  change 1 < r at hr
  obtain ⟨W,L,z,g,l,o⟩ := h
  have w := ord l o
  have p : 0 < W {i} := by simpa [z] using g i ∅ (by simp)
  obtain ⟨f,m,e,_⟩ := construct (show Test 0 [(W {i},1),(W {j},r)] by
    simp [Test,strictPoints,Run,p,w,hr])
  obtain ⟨V,u,v,t⟩ := singletonTransform s z g l o m
  have v1 : f (W {i}) = 1 := e (_,1) (by simp)
  have v2 : f (W {j}) = r := e (_,r) (by simp)
  exact ⟨V,u,v,by rw [t,t,v1,v2,mul_one]⟩

end
end MSS.PL
#check MSS.PL.restrictClasses
#print axioms MSS.PL.restrictClasses
#check MSS.PL.opposed
#print axioms MSS.PL.opposed
#check MSS.PL.Loss.compose
#print axioms MSS.PL.Loss.compose
#check MSS.PL.singletonTransform
#print axioms MSS.PL.singletonTransform
#check MSS.PL.singletonRatios
#print axioms MSS.PL.singletonRatios
