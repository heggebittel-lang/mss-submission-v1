import MSSMix
namespace MSS.Utility
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def clip (z : ℝ) := min 1 (max 0 z)
def extra (w : ℝ) (L : ℝ → ℝ) (z : ℝ) := w * max 0 (z-1) - L (max 0 (-z))

def U (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) (z : ι → ℝ) :=
  mix W (fun i => clip (z i)) Finset.univ.toList ∅ + ∑ i, extra (W {i}) (L i) (z i)

def trade (S : Finset ι) (j : ι) (t : ℝ) (i : ι) : ℝ :=
  if i = j then -t else if i ∈ S then 1 else 0

variable {W : Finset ι → ℝ} {L : ι → ℝ → ℝ}

theorem continuous_U (W : Finset ι → ℝ) (c : ∀ i, ContinuousOn (L i) (Set.Ici 0)) :
    Continuous (U W L) := by
  have p : Continuous (fun z : ι → ℝ => fun i => clip (z i)) :=
    continuous_pi fun i => continuous_const.min (continuous_const.max (continuous_apply i))
  apply Continuous.add ((mix_cont W Finset.univ.toList ∅).comp p)
  apply continuous_finsetSum
  intro i _
  have a : Continuous (fun z : ι → ℝ => z i) := continuous_apply i
  exact (continuous_const.mul (continuous_const.max (a.sub continuous_const))).sub
    ((c i).comp_continuous (continuous_const.max a.neg) (fun z => show (0:ℝ) ≤ max 0 (-z i) from le_max_left _ _))

private theorem extra_order {w : ℝ} {f : ℝ → ℝ} (hw : 0 < w)
    (hf : StrictMonoOn f (Set.Ici 0)) {x y : ℝ} (h : x ≤ y) :
    extra w f x ≤ extra w f y ∧
    (x < y → clip x = clip y → extra w f x < extra w f y) := by
  have a := mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h 1) :
    max 0 (x-1) ≤ max 0 (y-1)) hw.le
  have b := hf.monotoneOn (le_max_left 0 (-y)) (le_max_left 0 (-x))
    (max_le_max le_rfl (neg_le_neg h))
  refine ⟨sub_le_sub a b,?_⟩
  intro lt eq
  unfold extra
  by_cases hx : x < 0
  · have k : max 0 (-y) < max 0 (-x) :=
      max_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have := hf (le_max_left 0 (-y)) (le_max_left 0 (-x)) k
    linarith
  have hy : 1 < y := by
    by_contra! bad
    unfold clip at eq
    rw [max_eq_right (le_of_not_gt hx),max_eq_right ((le_of_not_gt hx).trans h),
      min_eq_right bad,min_eq_right (h.trans bad)] at eq
    linarith
  have k : max 0 (x-1) < max 0 (y-1) :=
    max_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  linarith [mul_lt_mul_of_pos_left k hw]

theorem strict_U (h : Inc W) (h0 : W ∅ = 0)
    (s : ∀ i, StrictMonoOn (L i) (Set.Ici 0)) : StrictMono (U W L) := by
  intro x y xy
  have pos (i : ι) : 0 < W {i} := by simpa [h0] using h i ∅ (by simp)
  have cb (z : ι → ℝ) : Cube (fun i => clip (z i)) :=
    fun i => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have cl (i : ι) : clip (x i) ≤ clip (y i) :=
    min_le_min le_rfl (max_le_max le_rfl (xy.le i))
  have m := mix_order h (cb x) (cb y) cl Finset.univ.nodup_toList ∅ (by simp)
  have e (i : ι) := extra_order (pos i) (s i) (xy.le i)
  have ex : ∃ i, x i < y i := by
    by_contra! hn
    exact xy.not_ge hn
  obtain ⟨i,hi⟩ := ex
  unfold U
  rcases (cl i).eq_or_lt with eq|lt
  · exact add_lt_add_of_le_of_lt m.1 (Finset.sum_lt_sum (fun j _ => (e j).1)
      ⟨i,Finset.mem_univ i,(e i).2 hi eq⟩)
  exact add_lt_add_of_lt_of_le (m.2 i (by simp) lt) (Finset.sum_le_sum (fun j _ => (e j).1))

theorem at_trade (W : Finset ι → ℝ) (h : ∀ i, L i 0 = 0)
    (S : Finset ι) (j : ι) (hj : j ∉ S) {t : ℝ} (ht : 0 ≤ t) :
    U W L (trade S j t) = W S - L j t := by
  have e : (fun i => clip (trade S j t i)) = fun i => if i ∈ S then (1:ℝ) else 0 := by
    funext i
    by_cases ij : i = j
    · subst i; simp [clip,trade,hj,max_eq_left (neg_nonpos.mpr ht)]
    by_cases hi : i ∈ S <;> simp [clip,trade,ij,hi]
  unfold U
  rw [e,vertex,Finset.sum_eq_single j]
  · simp [extra,trade,max_eq_right ht,sub_eq_add_neg]
    exact Or.inr (by linarith)
  · intro i _ ij
    by_cases hi : i ∈ S <;> simp [extra,trade,ij,hi,h]
  · simp
theorem implementation (h : Inc W) (h0 : W ∅ = 0) (zero : ∀ i, L i 0 = 0)
    (c : ∀ i, ContinuousOn (L i) (Set.Ici 0))
    (s : ∀ i, StrictMonoOn (L i) (Set.Ici 0)) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧
      ∀ (S : Finset ι) (j : ι), j ∉ S → ∀ t : ℝ, 0 ≤ t →
        u (trade S j t) = W S - L j t := by
  refine ⟨U W L,continuous_U W c,strict_U h h0 s,?_,fun S j hj _ ht => at_trade W zero S j hj ht⟩
  have e : (fun i : ι => clip ((0 : ι → ℝ) i)) =
      fun i => if i ∈ (∅ : Finset ι) then (1:ℝ) else 0 := by funext i; simp [clip]
  unfold U
  rw [e,vertex]
  simp [extra,zero,h0]
end
end MSS.Utility
