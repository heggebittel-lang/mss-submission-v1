import JFifth
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

variable (F : Four ι) (r : Times4)

theorem as_report [Fintype ι] (W : Finset ι → ℝ) (L : ℝ → ℝ) :
    Match F r g W L ↔ Gain g W ∧ Loss L ∧
      ∀ j S t, (F.data r).asks j S t → L t = W S := by
  obtain ⟨a,b,c,d⟩ := F.answers r
  constructor
  · rintro ⟨G,h,⟨p,q,s,v⟩⟩
    refine ⟨G,h,?_⟩
    rintro j S t ⟨_,i,rfl⟩
    simp only [Four.menu,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl
    · rw [a,p]
    · rw [b,q]
    · rw [c,s]
    rw [d,v]
  rintro ⟨G,h,e⟩
  exact ⟨G,h,(e F.J _ _ ⟨rfl,by simp [Four.menu],a.symm⟩).symm,
    (e F.J _ _ ⟨rfl,by simp [Four.menu],b.symm⟩).symm,
    (e F.J _ _ ⟨rfl,by simp [Four.menu],c.symm⟩).symm,
    (e F.J _ _ ⟨rfl,by simp [Four.menu],d.symm⟩).symm⟩

theorem implemented [Fintype ι] :
    (∃ W L, Match F r g W L) ↔ PL.Implemented (F.data r) g False := by
  rw [← model_any]
  constructor
  · rintro ⟨W,L,h⟩
    obtain ⟨G,l,m⟩ := (as_report F r W L).mp h
    exact ⟨W,fun _ => L,G,fun _ => ⟨l,trivial⟩,m⟩
  rintro ⟨W,L,G,l,m⟩
  refine ⟨W,L F.J,(as_report F r W (L F.J)).mpr ⟨G,(l F.J).1,?_⟩⟩
  intro j S t h
  have eq : j = F.J := h.1
  subst j
  exact m _ _ _ h

theorem point_range_fixed_values {W : Finset ι → ℝ} {L : ℝ → ℝ}
    (h : Match F r g W L) (m : ℝ) :
    (∃ L', Match F r g W L' ∧ EqualAt r L' m ∧
      L' r.a = L r.a ∧ L' r.b = L r.b ∧ L' r.c = L r.c ∧ L' r.d = L r.d) ↔
      r.a < m ∧ m < r.b := by
  obtain ⟨ha,_,hc,hd⟩ := ordered r h.2.1
  have q := (key F.t h.1).1
  obtain ⟨ea,eb,ec,ed⟩ := h.2.2
  rw [ea,eb,ec,ed] at q
  constructor
  · rintro ⟨L',H,⟨hm,p⟩,A,B,C,D⟩
    have mono := H.2.1.2.1
    exact ⟨(mono.lt_iff_lt r.ha.le hm.le).mp (by linarith),
      (mono.lt_iff_lt hm.le (r.ha.trans r.ab).le).mp (by linarith)⟩
  rintro ⟨am,mb⟩
  let v := L r.a + (L r.d - L r.c)
  have av : L r.a < v := by unfold v; linarith
  have vb : v < L r.b := by unfold v; linarith
  let ps : List (ℝ × ℝ) :=
    [(r.a,L r.a),(m,v),(r.b,L r.b),(r.c,L r.c),(r.d,L r.d)]
  obtain ⟨L',H,f⟩ := curve (ps:=ps) (by
    simp only [ps,strictPoints]
    exact ⟨r.ha,ha,am,av,mb,vb,r.bc,hc,r.cd,hd,trivial⟩)
  have A : L' r.a = L r.a := f (r.a,L r.a) (by simp [ps])
  have B : L' r.b = L r.b := f (r.b,L r.b) (by simp [ps])
  have C : L' r.c = L r.c := f (r.c,L r.c) (by simp [ps])
  have D : L' r.d = L r.d := f (r.d,L r.d) (by simp [ps])
  have M : L' m = v := f (m,v) (by simp [ps])
  refine ⟨L',⟨h.1,H,?_⟩,⟨r.ha.trans am,?_⟩,A,B,C,D⟩
  · rw [A,B,C,D]
    exact h.2.2
  rw [M,A,D,C]
  unfold v
  ring

theorem no_common (u : g ≤ 1) :
    ¬ ∃ m, ∀ W L, Match F r g W L → EqualAt r L m := by
  rintro ⟨m,h⟩
  have a (n : ℝ) (p : r.a < n) (q : n < r.b) : m = n := by
    obtain ⟨W,L,H,e⟩ := (point_range F r u n).mpr ⟨p,q⟩
    exact (unique_point F r H).unique (h W L H) e
  have b := r.ab
  linarith [a ((r.a+r.b)/2) (by linarith) (by linarith),
    a ((2*r.a+r.b)/3) (by linarith) (by linarith)]

theorem accept {d : ℝ} (lo : 0 ≤ g) (u : g ≤ 1) :
    Range F r g d (fun b a => vote false true b a) ↔
      0 < d ∧ g ≤ d ∧ (g = 1 → d = 1) := by
  constructor
  · rintro ⟨W,L,h,v,_⟩
    exact (sharp F r lo u).mp ⟨W,L,h,v,trivial⟩
  rintro ⟨p,l,c⟩
  have b := r.ab
  obtain ⟨W,L,h,v,e⟩ := (fifth F r (d:=d) lo u (e:=(r.a+r.b)/2)
    (by linarith [r.ha])).mpr ⟨by linarith,p,l,c,fun a => by linarith⟩
  refine ⟨W,L,h,v,?_⟩
  change W {F.A} ≤ W {F.B}
  rw [h.2.2.1,← e]
  exact h.2.1.2.1.monotoneOn r.ha.le (by rw [Set.mem_Ici]; linarith [r.ha]) (by linarith)
end MSS.JMP
