import MSSSam

/-! Three exact thresholds followed by a single binding offer. No
ordering assumption on the fourth threshold is imposed in the test. -/
namespace MSS.Binary
open PL Three
noncomputable section
variable {ι : Type} [DecidableEq ι] (F : Four ι)
variable {γ a b c p : ℝ}

def Predict (a b c p γ : ℝ) (s : Bool) :=
  ∃ (W : Finset ι → ℝ) (L : ℝ → ℝ), Gain γ W ∧ Good True L ∧
    L a = W {F.A} ∧ L b = W {F.A,F.B} ∧ L c = W {F.A,F.C} ∧
    vote s true (W {F.B,F.C}) (L p)

variable [Fintype ι]

omit [Fintype ι] in
theorem readings (r : Times4) (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) :
    (∀ j S t, (F.data r).asks j S t → L j t = W S) ↔
      L F.J r.a = W {F.A} ∧ L F.J r.b = W {F.A,F.B} ∧
        L F.J r.c = W {F.A,F.C} ∧ L F.J r.d = W {F.B,F.C} := by
  obtain ⟨v,w,x,y⟩ := F.answers r
  constructor
  · intro h
    exact ⟨h _ _ _ ⟨rfl,by simp [Four.menu],v.symm⟩,
      h _ _ _ ⟨rfl,by simp [Four.menu],w.symm⟩,h _ _ _ ⟨rfl,by simp [Four.menu],x.symm⟩,
      h _ _ _ ⟨rfl,by simp [Four.menu],y.symm⟩⟩
  rintro ⟨f,g,h,k⟩ j S t ⟨rfl,u,rfl⟩
  simp only [Four.menu,Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl|rfl|rfl
  · rwa [v]
  · rwa [w]
  · rwa [x]
  rwa [y]

theorem predict_iff (ha : 0 < a) (hb : a < b) (hc : b < c) (hp : 0 < p)
    (hg : 0 ≤ γ) (hu : γ ≤ 1) (s : Bool) :
    Predict F a b c p γ s ↔ p < c+(b-a) ∨ γ*a < b-a := by
  constructor
  · rintro ⟨W,L,g,k,x,y,z,f⟩
    have q : L p ≤ W {F.B,F.C} := by
      cases s <;> simp [vote] at f <;> first | exact f | exact f.le
    by_cases low : p ≤ c
    · exact .inl (by linarith)
    have pos : 0 < L p := by
      simpa [k.1.2.2.1] using k.1.2.1 (le_refl (0:ℝ)) hp.le hp
    obtain ⟨d,⟨hd,u⟩,_⟩ := threshold_exists k.1 (pos.trans_le q)
    have pd := (k.1.2.1.le_iff_le hp.le hd.le).mp (q.trans_eq u.symm)
    let r : Times4 := ⟨a,b,c,d,ha,hb,hc,(lt_of_not_ge low).trans_le pd⟩
    have fit : Implemented (F.data r) γ True :=
      (implemented_iff _ _ _).mpr ⟨W,fun _ => L,g,fun _ => k,
        (readings F r _ _).mpr ⟨x,y,z,u⟩⟩
    have excl := (F.theorem4 r hg hu).2.2.1
    by_contra! e
    exact (excl.mpr (le_min (by change b-a ≤ d-c; linarith [e.1]) e.2)) fit
  intro e
  obtain ⟨d,cd,pd,ok⟩ : ∃ d : ℝ, c < d ∧ p < d ∧ (d-c < b-a ∨ γ*a < b-a) := by
    rcases e with e|e
    · obtain ⟨d,l,u⟩ := exists_between (max_lt (show c < c+(b-a) by linarith) e)
      exact ⟨d,(max_lt_iff.mp l).1,(max_lt_iff.mp l).2,.inl (by linarith)⟩
    exact ⟨max c p + 1,by linarith [le_max_left c p],by linarith [le_max_right c p],.inr e⟩
  let r : Times4 := ⟨a,b,c,d,ha,hb,hc,cd⟩
  obtain ⟨b1,b2,_⟩ := F.theorem4 r hg hu
  have fit : Implemented (F.data r) γ True := (F.either_iff r γ).mpr (ok.imp b1.mpr b2.mpr)
  obtain ⟨W,L,g,l,h⟩ := (implemented_iff _ _ _).mp fit
  obtain ⟨x,y,z,u⟩ := (readings F r W L).mp h
  refine ⟨W,L F.J,g,l _,x,y,z,?_⟩
  have t := (l F.J).1.2.1 hp.le (hp.trans pd).le pd
  change L F.J d = W {F.B,F.C} at u
  rw [u] at t
  cases s <;> simp [vote,t,t.le]

theorem samOffer (s : Bool) (hp : 0 < p) :
    Predict F 2 3 4 p (1/2) s ↔ p < 5 := by
  rw [predict_iff F (by norm_num) (by norm_num) (by norm_num) hp (by norm_num) (by norm_num)]
  norm_num

omit [Fintype ι] in
/-- The exact outdoor report makes the first three decisions ties and
the fourth strictly positive, whatever legal fit is chosen. -/
theorem samTies {W : Finset ι → ℝ} {L : ι → ℝ → ℝ}
    (l : Loss (L F.J))
    (x : ∀ j S t, (F.data Four.outdoors).asks j S t → L j t = W S) :
    W {F.A} = L F.J 2 ∧ W {F.A,F.B} = L F.J 3 ∧ W {F.A,F.C} = L F.J 4 ∧
    L F.J 5 < W {F.B,F.C} ∧
    ∀ i j k, Quoted (posted F 2 3 4 5 i j k true) false W L := by
  obtain ⟨a,b,c,d⟩ := (readings F _ _ _).mp x
  change L F.J 6 = _ at d
  have y := l.2.1 (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
  rw [d] at y
  refine ⟨a.symm,b.symm,c.symm,y,fun i j k => ?_⟩
  rw [four_votes F (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp [Four.outdoors] at a b c
  simp [vote,a,b,c,y.le]

def missed : Times4 := ⟨3,4,5,7,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem strictMiss :
    Implemented (F.data missed) 1 False ∧ ¬ Implemented (F.data missed) 1 True ∧
    (∀ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ), Loss (L F.J) →
      (∀ j S t, (F.data missed).asks j S t → L j t = W S) →
      Quoted (posted F 2 3 4 5 true true true true) true W L) ∧
    (∃ W, Gain 1 W ∧ Quoted (posted F 2 3 4 5 true true true true) true W (fun _ => id)) ∧
    Direct (posted F 2 3 4 5 true true true true) 1 true either := by
  have g : Gain 1 (offer F.A F.B F.C 7 1 6 6) :=
    offer_gain F.t (by norm_num) (by norm_num) le_rfl (by norm_num [Pair])
  have v : Quoted (posted F 2 3 4 5 true true true true) true
      (offer F.A F.B F.C 7 1 6 6) (fun _ => id) := by
    rw [four_votes F (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    obtain ⟨a,b,c,d⟩ := levels F.t 7 1 6 6
    norm_num [vote,a,b,c,d]
  have m : Loss id := by
    refine ⟨continuous_id.continuousOn,fun _ _ _ _ e => e,rfl,fun M => ?_⟩
    exact ⟨max M 0 + 1,by linarith [le_max_right M 0],(le_max_left M 0).trans_lt (lt_add_one _)⟩
  obtain ⟨f,_,_,r,_⟩ := F.proposition4 missed
  refine ⟨f,r.mpr (by norm_num [missed]),?_,⟨_,g,v⟩,⟨_,_,g,fun _ =>
    ⟨m,.inl (convexOn_id (convex_Ici _))⟩,v⟩⟩
  intro W L l f
  obtain ⟨a,b,c,d⟩ := (readings F _ _ _).mp f
  rw [four_votes F (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp only [vote,if_true,← a,← b,← c,← d]
  exact ⟨l.2.1 (by norm_num) (by norm_num [missed]) (by norm_num [missed]),
    l.2.1 (by norm_num) (by norm_num [missed]) (by norm_num [missed]),
    l.2.1 (by norm_num) (by norm_num [missed]) (by norm_num [missed]),
    l.2.1 (by norm_num) (by norm_num [missed]) (by norm_num [missed])⟩

end
end MSS.Binary
#check MSS.Binary.readings
#print axioms MSS.Binary.readings
#check MSS.Binary.predict_iff
#print axioms MSS.Binary.predict_iff
#check MSS.Binary.samOffer
#print axioms MSS.Binary.samOffer
#check MSS.Binary.samTies
#print axioms MSS.Binary.samTies
#check MSS.Binary.strictMiss
#print axioms MSS.Binary.strictMiss
