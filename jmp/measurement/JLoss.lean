import JExact
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

variable (F : Four ι) (r : Times4)
def Match (g : ℝ) (W : Finset ι → ℝ) (L : ℝ → ℝ) :=
  Gain g W ∧ Loss L ∧ AtFour F.A F.B F.C W (L r.a) (L r.b) (L r.c) (L r.d)

theorem ordered {L : ℝ → ℝ} (h : Loss L) :
    0 < L r.a ∧ L r.a < L r.b ∧ L r.b < L r.c ∧ L r.c < L r.d := by
  have a := r.ha
  have b := a.trans r.ab
  have c := b.trans r.bc
  have d := c.trans r.cd
  have m := h.2.1
  exact ⟨h.2.2.1 ▸ m (show 0 ≤ (0:ℝ) from le_rfl) a.le a,
    m a.le b.le r.ab,m b.le c.le r.bc,m c.le d.le r.cd⟩

theorem exact_iff (lo : 0 ≤ g) (u : g ≤ 1) {L : ℝ → ℝ} (h : Loss L) :
    (∃ W, Match F r g W L) ↔ Bounds g (L r.a) (L r.b) (L r.c) (L r.d) := by
  obtain ⟨a,b,c,d⟩ := ordered r h
  constructor
  · rintro ⟨W,G,_,e⟩
    exact necessary F.t G lo e
  intro H
  obtain ⟨W,G,e,_⟩ := attain F.t u a b c d H
  exact ⟨W,G,h,e⟩

def EqualAt (r : Times4) (L : ℝ → ℝ) (m : ℝ) :=
  0 < m ∧ L m - L r.a = L r.d - L r.c

theorem unique_point {W : Finset ι → ℝ} {L : ℝ → ℝ} (h : Match F r g W L) :
    ∃! m, EqualAt r L m := by
  obtain ⟨a,_,_,d⟩ := ordered r h.2.1
  simp only [EqualAt,sub_eq_iff_eq_add]
  exact threshold_exists h.2.1 (by linarith)

theorem point_range (u : g ≤ 1) (m : ℝ) :
    (∃ W L, Match F r g W L ∧ EqualAt r L m) ↔ r.a < m ∧ m < r.b := by
  constructor
  · rintro ⟨W,L,⟨G,h,e⟩,hm,p⟩
    obtain ⟨a,b,c,d⟩ := ordered r h
    have q := (key F.t G).1
    obtain ⟨ea,eb,ec,ed⟩ := e
    rw [ea,eb,ec,ed] at q
    exact ⟨(h.2.1.lt_iff_lt r.ha.le hm.le).mp (by linarith),
      (h.2.1.lt_iff_lt hm.le (r.ha.trans r.ab).le).mp (by linarith)⟩
  rintro ⟨a,b⟩
  let ps : List (ℝ × ℝ) := [(r.a,1),(m,2),(r.b,3),(r.c,4),(r.d,5)]
  obtain ⟨L,h,f⟩ := curve (ps:=ps) (by simp [ps,strictPoints,r.ha,a,b,r.bc,r.cd]; norm_num)
  have A : L r.a = 1 := f (r.a,1) (by simp [ps])
  have B : L r.b = 3 := f (r.b,3) (by simp [ps])
  have C : L r.c = 4 := f (r.c,4) (by simp [ps])
  have D : L r.d = 5 := f (r.d,5) (by simp [ps])
  have M : L m = 2 := f (m,2) (by simp [ps])
  obtain ⟨W,G,e,_⟩ := attain F.t u (x:=1) (y:=3) (z:=4) (k:=5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold Bounds; constructor <;> [linarith; constructor <;> linarith])
  exact ⟨W,L,⟨G,h,by rw [A,B,C,D]; exact e⟩,r.ha.trans a,by rw [M,A,D,C]; norm_num⟩

theorem fifth_additive {W : Finset ι → ℝ} {L : ℝ → ℝ} (h : Match F r 1 W L)
    {e : ℝ} (he : 0 < e) (v : L e = W {F.B}) : EqualAt r L e := by
  obtain ⟨G,_,H⟩ := h
  obtain ⟨_,q,r'⟩ := necessary F.t G zero_le_one H
  have f := G.floor F.B {F.A} (by simp [F.t.ab.symm])
  unfold Marg at f
  rw [Finset.pair_comm] at f
  obtain ⟨a,b,c,d⟩ := H
  refine ⟨he,?_⟩
  linarith [(upper F.t G zero_le_one).1]
end MSS.JMP
