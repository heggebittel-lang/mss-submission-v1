import MSSEndpointLP

namespace MSS.Interval
open Set Filter
noncomputable section
open scoped Classical

/-- One feasibility query per step. The endpoints start at zero and one. -/
def bisect (P : ℝ → Prop) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 =>
    let z := bisect P n
    let mid := (z.1+z.2)/2
    if P mid then (mid,z.2) else (z.1,mid)

def rangeOf (P : ℝ → Prop) := {d | d ∈ Icc (0:ℝ) 1 ∧ P d}

theorem bracket {P : ℝ → Prop} (a : P 0)
    (down : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → P y → P x) (n : ℕ) :
    let z := bisect P n
    z.1 ∈ rangeOf P ∧ z.2 ≤ 1 ∧ (∀ y ∈ rangeOf P, y ≤ z.2) ∧
    z.2 - z.1 = (1/2 : ℝ)^n := by
  induction n with
  | zero => exact ⟨⟨⟨le_rfl,zero_le_one⟩,a⟩,le_rfl,fun _ q => q.1.2,by simp [bisect]⟩
  | succ n ih =>
    obtain ⟨p,u,r,e⟩ := ih
    let z := bisect P n
    let m := (z.1+z.2)/2
    have lo : z.1 ≤ m := by dsimp [m]; linarith [show z.1 ≤ z.2 from r _ p]
    have hi : m ≤ z.2 := by dsimp [m]; linarith [show z.1 ≤ z.2 from r _ p]
    have l : 0 ≤ m := le_trans p.1.1 lo
    have h : m ≤ 1 := hi.trans u
    rw [bisect]
    change (if P m then (m,z.2) else (z.1,m)).1 ∈ rangeOf P ∧ _
    split
    · refine ⟨⟨⟨l,h⟩,by assumption⟩,u,r,?_⟩
      change z.2-m = _
      rw [pow_succ]
      dsimp [m,z]; linarith
    rename_i ne
    refine ⟨p,h,?_,?_⟩
    · intro y hy
      exact le_of_not_gt (fun v => ne (down m y l v.le hy.1.2 hy.2))
    change m-z.1 = _
    rw [pow_succ]
    dsimp [m,z]; linarith

theorem errorBound {P : ℝ → Prop} (a : P 0)
    (down : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → P y → P x) (n : ℕ) :
    let z := bisect P n
    P z.1 ∧ z.1 ≤ sSup (rangeOf P) ∧ sSup (rangeOf P) ≤ z.2 ∧
    0 ≤ sSup (rangeOf P) - z.1 ∧ sSup (rangeOf P) - z.1 ≤ (1/2 : ℝ)^n := by
  obtain ⟨p,_,r,e⟩ := bracket a down n
  have h := le_csSup (show BddAbove (rangeOf P) from ⟨_,r⟩) p
  have k := csSup_le (show (rangeOf P).Nonempty from ⟨_,p⟩) r
  exact ⟨p.2,h,k,sub_nonneg.mpr h,by rw [← e]; exact sub_le_sub_right k _⟩

theorem converges {P : ℝ → Prop} (a : P 0)
    (down : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → P y → P x) :
    Tendsto (fun n => (bisect P n).1) atTop (nhds (sSup (rangeOf P))) := by
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have e : Tendsto (fun n => sSup (rangeOf P) - (bisect P n).1) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (errorBound a down n).2.2.2.1) (fun n => (errorBound a down n).2.2.2.2)
  simpa using (tendsto_const_nhds (x := sSup (rangeOf P))).sub e

theorem endpoint {P : ℝ → Prop} (a : P 0)
    (down : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → P y → P x) :
    let b := sSup (rangeOf P)
    b ∈ Icc (0:ℝ) 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, P x ↔ x < b ∨ x = b ∧ P b) ∧
      (IsGreatest (rangeOf P) b ↔ P b) := by
  have a0 : 0 ∈ rangeOf P := ⟨⟨le_rfl,zero_le_one⟩,a⟩
  have ne : (rangeOf P).Nonempty := ⟨0,a0⟩
  have bound : BddAbove (rangeOf P) := ⟨1,fun _ h => h.1.2⟩
  have c : sSup (rangeOf P) ∈ Icc (0:ℝ) 1 := ⟨le_csSup bound a0,csSup_le ne (fun _ h => h.1.2)⟩
  refine ⟨c,?_,⟨fun h => h.1.2,fun h => ⟨⟨c,h⟩,fun _ u => le_csSup bound u⟩⟩⟩
  intro x hx
  constructor
  · intro p
    rcases (le_csSup bound (show x ∈ rangeOf P from ⟨hx,p⟩)).eq_or_lt with h|h
    · exact Or.inr ⟨h,h ▸ p⟩
    exact Or.inl h
  rintro (h | ⟨rfl,p⟩)
  · by_contra n
    apply h.not_ge
    apply csSup_le ne
    intro y hy
    exact le_of_not_gt (fun l => n (down x y hx.1 l.le hy.1.2 hy.2))
  exact p

variable {ι E : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
variable (D : Survey ι E)

def Compatible (D : Survey ι E) (P : (ι → ℝ) → Prop) (γ : ℝ) :=
  ∃ σ, P σ ∧ Feasible D γ σ

theorem monotoneFloor (P : (ι → ℝ) → Prop) {δ γ : ℝ} (h : δ ≤ γ) :
    Compatible D P γ → Compatible D P δ := by
  rintro ⟨σ,g,e⟩
  exact ⟨σ,g,(endpoint_iff D δ σ).mp (downward D γ σ h ((endpoint_iff D γ σ).mpr e))⟩

theorem retentionBisection (P : (ι → ℝ) → Prop) (h : Compatible D P 0) :
    let f := Compatible D P
    let b := sSup (rangeOf f)
    (∀ n, let z := bisect f n
          f z.1 ∧ z.1 ≤ b ∧ b ≤ z.2 ∧ 0 ≤ b-z.1 ∧ b-z.1 ≤ (1/2 : ℝ)^n) ∧
      Tendsto (fun n => (bisect f n).1) atTop (nhds b) ∧
      (∀ x ∈ Icc (0:ℝ) 1, f x ↔ x < b ∨ x = b ∧ f b) ∧
      (IsGreatest (rangeOf f) b ↔ f b) := by
  have l : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → Compatible D P y → Compatible D P x :=
    fun _ _ _ v _ => monotoneFloor D P v
  exact ⟨errorBound h l,converges h l,(endpoint h l).2⟩

theorem oracle [Fintype E] (P : (ι → ℝ) → Prop) (γ : ℝ) :
    Compatible D P γ ↔ ∃ σ, P σ ∧ ∃ δ, IsGreatest (Program D γ σ) δ ∧ 0 < δ := by
  simp only [Compatible,positiveOptimum]

end
end MSS.Interval
#check MSS.Interval.bracket
#print axioms MSS.Interval.bracket
#check MSS.Interval.retentionBisection
#print axioms MSS.Interval.retentionBisection
#check MSS.Interval.oracle
#print axioms MSS.Interval.oracle
