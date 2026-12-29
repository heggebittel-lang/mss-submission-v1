import MSSEndpoint

namespace MSS.Critical
open Kodd
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {I : Type*}

/-- After grouping 1 and J, at most one arrow reaches another changing source.
The value z is the original target gain, d converts the paired coordinate. -/
theorem singles (τ : Ori) (x c z d : I → F) (target : I → Option I)
    (pc : ∀ i, 0 < c i) (pz : ∀ i, 0 < z i) (pd : ∀ i, 0 < d i)
    (orig : ∀ i, compatibleEntry (x i-c i*z i) τ)
    (transfer : ∀ i j, target i = some j → compatibleEntry (z i-d i*x j) τ)
    (loopless : ∀ i, target i ≠ some i)
    (unique : ∀ i j, target i ≠ none → target j ≠ none → i = j) :
    ∃ β Z : I → F, (∀ i, 0 < β i ∧ compatibleEntry (x i-β i) τ ∧ β i = c i*Z i) ∧
      (∀ i, target i = none → Z i = z i) ∧
      (∀ i j, target i = some j → target j = none ∧ Z i = d i*β j) := by
  let Z i := match target i with
    | none => z i
    | some j => d i*(c j*z j)
  have fixed (i) (e : target i = none) : Z i = z i := by simp [Z,e]
  refine ⟨fun i => c i*Z i,Z,?_,fixed,?_⟩
  · intro i
    dsimp only
    have h := orig i
    cases e : target i with
    | none => rw [fixed i e]; exact ⟨mul_pos (pc i) (pz i),h,rfl⟩
    | some j =>
      have f := transfer i j e
      have g := orig j
      have q : Z i = d i*(c j*z j) := by simp [Z,e]
      rw [q]
      refine ⟨mul_pos (pc i) (mul_pos (pd i) (mul_pos (pc j) (pz j))),?_,rfl⟩
      have a := pc i
      have b := mul_pos a (pd i)
      cases τ with
      | plus =>
        simp only [compatibleEntry] at h f g ⊢
        linarith [mul_nonneg a.le f,mul_nonneg b.le g]
      | minus =>
        simp only [compatibleEntry] at h f g ⊢
        linarith [mul_nonpos_of_nonneg_of_nonpos a.le f,mul_nonpos_of_nonneg_of_nonpos b.le g]
  · intro i j e
    have w : target j = none := by
      by_contra l
      have eq := unique i j (by simp [e]) l
      subst j
      exact loopless i e
    exact ⟨w,by simp [Z,e,w]⟩

theorem tied (τ : Ori) {b c z x H : F} (hb : 0 < b)
    (p : compatibleEntry (x-b*H) τ) (q : compatibleEntry (H-c*z) τ) :
    compatibleEntry (x-b*(c*z)) τ ∧
    ∀ t y : F, H = y → mix t H (c*z) = mix t y (c*z) ∧
      mix t H (c*z)-c*z = (1-t)*(H-c*z) := by
  constructor
  · cases τ <;> simp only [compatibleEntry] at * <;> nlinarith
  · rintro t y rfl
    exact ⟨rfl,by unfold mix; ring⟩

theorem protect {l x r L X R h k : F} (hh : 0 < h) (hk : 0 < k)
    (a : l < x) (b : x < r)
    (left : (x-l)/h < (r-x)/k → L ≤ l ∧ x ≤ X)
    (right : (r-x)/k < (x-l)/h → X ≤ x ∧ r ≤ R) :
    ((x-l)/h < (r-x)/k → 0 < (X-L)/h) ∧
    ((r-x)/k < (x-l)/h → 0 < (R-X)/k) ∧
    ∀ t : F, (mix t r R-mix t x X)/k-(mix t x X-mix t l L)/h =
      delta t ((x-l)/h) ((r-x)/k) ((X-L)/h) ((R-X)/k) := by
  refine ⟨fun m => div_pos (sub_pos.mpr ((left m).1.trans_lt (a.trans_le (left m).2))) hh,
    fun m => div_pos (sub_pos.mpr ((right m).1.trans_lt (b.trans_le (right m).2))) hk,?_⟩
  intro t
  unfold delta mix
  ring
end
end MSS.Critical
#check MSS.Critical.singles
#print axioms MSS.Critical.singles
#check MSS.Critical.tied
#print axioms MSS.Critical.tied
#check MSS.Critical.protect
#print axioms MSS.Critical.protect
#check Kodd.OrderedReport.ordered_normal_form_exists
#print axioms Kodd.OrderedReport.ordered_normal_form_exists
#check Kodd.OrderedReport.normal_focal_unique_high
#print axioms Kodd.OrderedReport.normal_focal_unique_high
#check Kodd.OrderedReport.ordered_exact_tie_shape
#print axioms Kodd.OrderedReport.ordered_exact_tie_shape
#check Kodd.OrderedReport.two_query_shape
#print axioms Kodd.OrderedReport.two_query_shape
