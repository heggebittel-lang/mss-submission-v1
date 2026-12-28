import MSSEight
namespace MSS.Three

-- Zero denotes absence. Each row has exactly three available distinct questions.
structure Row where
  l : ℝ
  r : ℝ
  b : ℝ

noncomputable def Row.cost (d : Row) : ℕ :=
  (if 0 < d.l then 1 else 0) + (if 0 < d.r then 1 else 0) + (if 0 < d.b then 1 else 0)

def Row.full (d : Row) := 0 < d.l ∧ 0 < d.r ∧ 0 < d.b

def Same (x y u v : ℝ) := (x < y ↔ u < v) ∧ (y < x ↔ v < u)

def Row.order (d : Row) (x y z : ℝ) :=
  (0 < d.l → 0 < d.r → Same d.l d.r x y) ∧
  (0 < d.l → 0 < d.b → Same d.l d.b x z) ∧
  (0 < d.r → 0 < d.b → Same d.r d.b y z)

def Row.shape (d : Row) (x y z : ℝ) :=
  d.full →
  (d.l < d.r → Mono3 (x/d.l) ((y-x)/(d.r-d.l)) ((z-y)/(d.b-d.r))) ∧
  (d.r < d.l → Mono3 (y/d.r) ((x-y)/(d.l-d.r)) ((z-x)/(d.b-d.l)))

def Row.ok (d : Row) (x y : ℝ) := d.order x y (x+y) ∧ d.shape x y (x+y)

variable {d e f : Row} {x y z u v : ℝ}

theorem Same.tie (h : Same x y u v) (t : x = y) : u = v :=
  le_antisymm (le_of_not_gt (fun k => (ne_of_lt (h.2.mpr k)) t.symm))
    (le_of_not_gt (fun k => (ne_of_lt (h.1.mpr k)) t))

theorem Same.swap (h : Same x y u v) : Same y x v u := ⟨h.2,h.1⟩
theorem Same.trans {s t : ℝ} (h : Same x y u v) (k : Same u v s t) :
    Same x y s t := ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem Row.adapt (o : d.order x y z) (xz : x < z) (yz : y < z)
    (hu : 0 < u) (hv : 0 < v) (s : 0 < d.l → 0 < d.r → Same x y u v) :
    d.order u v (u+v) := by
  refine ⟨fun a b => (o.1 a b).trans (s a b),?_,?_⟩
  · intro a b
    apply (o.2.1 a b).trans
    unfold Same
    constructor <;> constructor <;> intro <;> linarith
  · intro a b
    apply (o.2.2 a b).trans
    unfold Same
    constructor <;> constructor <;> intro <;> linarith

theorem Row.short (o : d.order x y (x+y)) (h : ¬d.full) (hu : 0 < u) (hv : 0 < v)
    (s : 0 < d.l → 0 < d.r → Same x y u v) (hx : 0 < x) (hy : 0 < y) : d.ok u v :=
  ⟨Row.adapt o (by linarith) (by linarith) hu hv s,fun a => (h a).elim⟩

theorem Row.count (d : Row) : d.full ↔ d.cost = 3 := by
  unfold Row.full Row.cost
  split <;> split <;> split <;> simp_all

theorem Row.small (d : Row) (h : d.cost ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (o : d.order x y (x+y)) (hu : 0 < u) (hv : 0 < v) : d.ok u v := by
  refine Row.short o (fun k => by have := d.count.mp k; omega) hu hv ?_ hx hy
  intro a b
  simp [Row.cost,a,b] at h
  omega

private theorem firstTwo {a b c k w : ℝ} (ha : 0 < a) (hab : a < b) :
    Mono3 (k*a/a) ((k*b-k*a)/(b-a)) (w/c) := by
  rw [← mul_sub,mul_div_cancel_right₀ _ ha.ne',mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne']
  rcases le_total k (w/c) with h|h
  · exact Or.inl ⟨le_rfl,h⟩
  · exact Or.inr ⟨h,le_rfl⟩

theorem proportional (o : d.order x y (x+y)) (h : d.full)
    (hx : 0 < x) (hy : 0 < y) {k : ℝ} (hk : 0 < k) :
    let u := k*d.l
    let v := k*d.r
    0 < u ∧ 0 < v ∧ Same x y u v ∧ d.ok u v := by
  have a := mul_pos hk h.1
  have b := mul_pos hk h.2.1
  have m := o.1 h.1 h.2.1
  have s : Same x y (k*d.l) (k*d.r) :=
    ⟨m.1.symm.trans (mul_lt_mul_iff_right₀ hk).symm,
     m.2.symm.trans (mul_lt_mul_iff_right₀ hk).symm⟩
  exact ⟨a,b,s,Row.adapt o (by linarith) (by linarith) a b (fun _ _ => s),
    fun _ => ⟨fun l => firstTwo h.1 l,fun r => firstTwo h.2.1 r⟩⟩

end MSS.Three

