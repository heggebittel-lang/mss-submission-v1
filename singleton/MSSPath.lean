import MSSBend
namespace MSS.Critical
open Kodd
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def mix (t x y : F) := (1-t)*x+t*y

theorem mix_nonneg {t x y : F} (l : 0 ≤ t) (u : t ≤ 1) (a : 0 ≤ x) (b : 0 ≤ y) :
    0 ≤ mix t x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr u) a) (mul_nonneg l b)

theorem mix_pos {t x y : F} (l : 0 ≤ t) (u : t ≤ 1) (a : 0 < x) (b : 0 < y) :
    0 < mix t x y := by
  rcases u.eq_or_lt with rfl|h
  · simpa [mix] using b
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) a) (mul_nonneg l b.le)

theorem mix_sign (τ : Ori) {t x y : F} (l : 0 ≤ t) (u : t ≤ 1)
    (a : compatibleEntry x τ) (b : compatibleEntry y τ) : compatibleEntry (mix t x y) τ := by
  cases τ with
  | plus => exact mix_nonneg l u a b
  | minus =>
    change x ≤ 0 at a
    change y ≤ 0 at b
    change mix t x y ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) a)
      (mul_nonpos_of_nonneg_of_nonpos l b)

theorem firstZero {I : Type*} [Fintype I] (x y : I → F) (p : ∀ i, 0 < x i) :
    ∃ s : F, 0 < s ∧ s ≤ 1 ∧
      (∀ t : F, 0 ≤ t → t ≤ s → ∀ i, 0 ≤ mix t (x i) (y i)) ∧
      (∀ t : F, 0 ≤ t → t < s → ∀ i, 0 < mix t (x i) (y i)) ∧
      (s = 1 ∨ ∃ i, mix s (x i) (y i) = 0) := by
  classical
  let B := Finset.univ.filter fun i => y i ≤ 0
  let r (i) := x i/(x i-y i)
  let C := insert (1:F) (B.image r)
  have ne : C.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let s := C.min' ne
  have su : s ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have den (i) (h : i ∈ B) : 0 < x i-y i := sub_pos.mpr
    (lt_of_le_of_lt (Finset.mem_filter.mp h).2 (p i))
  have sm : s ∈ C := Finset.min'_mem _ _
  have cut (i) (h : i ∈ B) : s*(x i-y i) ≤ x i :=
    (le_div_iff₀ (den i h)).mp (Finset.min'_le C (r i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  refine ⟨s,?_,su,?_,?_,?_⟩
  · rcases Finset.mem_insert.mp sm with e|h
    · rw [e]; exact zero_lt_one
    obtain ⟨i,m,e⟩ := Finset.mem_image.mp h
    rw [← e]; exact div_pos (p i) (den i m)
  · intro t l u i
    by_cases h : y i ≤ 0
    · have m : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      unfold mix
      linarith [(mul_le_mul_of_nonneg_right u (den i m).le).trans (cut i m)]
    exact mix_nonneg l (u.trans su) (p i).le (le_of_not_ge h)
  · intro t l u i
    by_cases h : y i ≤ 0
    · have m : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      unfold mix
      linarith [(mul_lt_mul_of_pos_right u (den i m)).trans_le (cut i m)]
    exact mix_pos l (u.le.trans su) (p i) (lt_of_not_ge h)
  · rcases Finset.mem_insert.mp sm with e|h
    · exact Or.inl e
    obtain ⟨i,m,e⟩ := Finset.mem_image.mp h
    right
    refine ⟨i,?_⟩
    have q : x i = s*(x i-y i) := (div_eq_iff (den i m).ne').mp e
    unfold mix
    linarith

theorem keepOrder {t a b A B : F} (l : 0 ≤ t) (u : t ≤ 1) (h : a < b) (k : A < B) :
    mix t a A < mix t b B := by
  have := mix_pos l u (sub_pos.mpr h) (sub_pos.mpr k)
  unfold mix at *
  linarith

theorem keepTrade (τ : Ori) {t x z X Z c : F} (l : 0 ≤ t) (u : t ≤ 1)
    (h : compatibleEntry (x-c*z) τ) (e : X = c*Z) :
    compatibleEntry (mix t x X-c*mix t z Z) τ := by
  rw [show mix t x X-c*mix t z Z = mix t (x-c*z) 0 by rw [e]; unfold mix; ring]
  exact mix_sign τ l u h (by cases τ <;> exact le_rfl)

def delta (t a b A B : F) := mix t b B - mix t a A

theorem stop {K : ℕ} {J : Type*} (k : 1 ≤ K) (τ : Ori)
    (a b A B : Fin (K+1) → F) (h : F) (outside : J → F)
    (tail : F → J → List F) (short : ∀ t j, (tail t j).length ≤ 1)
    (first : compatibleEntry h τ) (ext : ∀ j, compatibleEntry (outside j) τ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) (ne : ∀ i, b i ≠ a i)
    (up : ∀ i, a i < b i → 0 < A i) (down : ∀ i, b i < a i → 0 < B i) :
    ∃ s : F, 0 < s ∧ s ≤ 1 ∧
      (∀ t : F, 0 ≤ t → t ≤ s → ∀ i, 0 < mix t (a i) (A i) ∧ 0 < mix t (b i) (B i)) ∧
      (∀ t : F, 0 ≤ t → t < s → ∀ i, delta t (a i) (b i) (A i) (B i) ≠ 0) ∧
      ∃ σ : Ori, reversalAtMost σ K (mix s h 0 ::
        List.ofFn (fun i => delta s (a i) (b i) (A i) (B i))) ∧
        ∀ j, reversalAtMost σ K (mix s (outside j) 0 :: tail s j) := by
  let x i := (b i-a i)*(b i-a i)
  let y i := (b i-a i)*(B i-A i)
  have eq (t : F) (i) : mix t (x i) (y i) =
      (b i-a i)*delta t (a i) (b i) (A i) (B i) := by
    unfold x y delta mix
    ring
  obtain ⟨s,p,u,r,w,z⟩ := firstZero x y (fun i => mul_self_pos.mpr (sub_ne_zero.mpr (ne i)))
  refine ⟨s,p,u,?_,?_,?_⟩
  · intro t l v i
    have q := r t l v i
    rw [eq] at q
    unfold delta at q
    rcases (ne i).lt_or_gt with e|e
    · have f := mix_pos l (v.trans u) (pb i) (down i e)
      exact ⟨lt_of_lt_of_le f (by nlinarith),f⟩
    · have f := mix_pos l (v.trans u) (pa i) (up i e)
      exact ⟨f,lt_of_lt_of_le f (by nlinarith)⟩
  · intro t l v i e
    have q := w t l v i
    rw [eq,e,mul_zero] at q
    exact lt_irrefl _ q
  · let ds := List.ofFn (fun i => delta s (a i) (b i) (A i) (B i))
    have len : ds.length ≤ K+1 := by simp [ds]
    rcases z with one|⟨i,m⟩
    · obtain ⟨σ,f⟩ := zero_head_direction K ds len
      refine ⟨σ,?_,?_⟩
      · rw [show mix s h 0 = 0 by simp [mix,one]]
        exact f
      intro j
      apply (saturated_cons _ _ _ _ ((short s j).trans k)).mpr
      cases σ <;> simp [mix,one,compatibleEntry]
    · rw [eq] at m
      have d := (mul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr (ne i))
      have zero : compatibleEntry (0:F) τ := by cases τ <;> exact le_rfl
      refine ⟨τ,reversal_of_internal_zero τ K _ ds (mix_sign τ p.le u first zero) ?_ len,?_⟩
      · exact List.mem_ofFn.mpr ⟨i,d⟩
      intro j
      exact (saturated_cons _ _ _ _ ((short s j).trans k)).mpr (mix_sign τ p.le u (ext j) zero)

end
end MSS.Critical
#check MSS.Critical.firstZero
#print axioms MSS.Critical.firstZero
#check MSS.Critical.stop
#print axioms MSS.Critical.stop
#check MSS.Critical.keepOrder
#print axioms MSS.Critical.keepOrder
#check MSS.Critical.keepTrade
#print axioms MSS.Critical.keepTrade
