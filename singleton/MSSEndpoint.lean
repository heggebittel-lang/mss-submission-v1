import MSSPath
namespace MSS.Critical
open Kodd
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem feedback (τ : Ori) {b c x H T : F}
    (hb : 0 < b) (_hc : 0 < c) (hx : 0 < x) (ht : 0 < T)
    (first : compatibleEntry (x-b*H) τ) (other : compatibleEntry (H-c*x) τ) :
    compatibleEntry (T-c*(b*T)) τ ∧ b*T-b*T = 0 := by
  refine ⟨?_,sub_self _⟩
  cases τ <;> simp only [compatibleEntry] at *
  · have h : c*b ≤ 1 := (mul_le_mul_iff_left₀ hx).mp (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  · have h : 1 ≤ c*b := (mul_le_mul_iff_left₀ hx).mp (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right h ht.le]

def later (τ : Ori) (x z : F) := if τ = .plus then x else max x z + 1

inductive Rule (I F : Type*) where
  | fixed
  | link (j : I) (c : F)
  | second (j : I)

variable {I : Type*}

def valid (τ : Ori) (x : I → F) (rank : I → ℕ) (i : I) : Rule I F → Prop
  | .fixed => True
  | .link j c => rank j < rank i ∧ 0 < c ∧ compatibleEntry (x i-c*x j) τ
  | .second j => rank j < rank i ∧ x j < x i

def update (τ : Ori) (x y : I → F) (i : I) : Rule I F → F
  | .fixed => x i
  | .link j c => c*y j
  | .second j => later τ (x i) (y j)

def stage (τ : Ori) (x : I → F) (r : I → Rule I F) : ℕ → I → F
  | 0 => x
  | k+1 => fun i => update τ x (stage τ x r k) i (r i)

theorem endpoint (τ : Ori) (x : I → F) (r : I → Rule I F) (rank : I → ℕ)
    (p : ∀ i, 0 < x i) (h : ∀ i, valid τ x rank i (r i)) :
    ∃ β : I → F, (∀ i, 0 < β i ∧ compatibleEntry (x i-β i) τ) ∧
      (∀ i, r i = .fixed → β i = x i) ∧
      (∀ i j c, r i = .link j c → β i = c*β j) ∧
      (∀ i j, r i = .second j → β i = later τ (x i) (β j) ∧ β j < β i) ∧
      (∀ k i, rank i ≤ k → stage τ x r k i = β i) := by
  have safe (k : ℕ) (i) : 0 < stage τ x r k i ∧ compatibleEntry (x i-stage τ x r k i) τ := by
    induction k generalizing i with
    | zero => cases τ <;> simp [stage,compatibleEntry,p]
    | succ k ih =>
      have v := h i
      simp only [stage]
      cases e : r i with
      | fixed => cases τ <;> simp [update,compatibleEntry,p]
      | link j c =>
        rw [e] at v
        obtain ⟨_,pos,f⟩ := v
        obtain ⟨a,b⟩ := ih j
        refine ⟨mul_pos pos a,?_⟩
        cases τ <;> simp only [update,compatibleEntry] at * <;> nlinarith
      | second j =>
        cases τ <;> simp [update,later,compatibleEntry,p]
        all_goals have q := le_max_left (x i) (stage .minus x r k j); have l := p i; constructor <;> linarith
  have stable (i) (k : ℕ) (l : rank i ≤ k) : stage τ x r (k+1) i = stage τ x r k i := by
    induction k generalizing i with
    | zero =>
      have v := h i
      cases e : r i <;> simp [stage,e,update] <;> rw [e] at v <;> simp [valid] at v <;> omega
    | succ k ih =>
      have v := h i
      change update τ x (stage τ x r (k+1)) i (r i) = update τ x (stage τ x r k) i (r i)
      cases e : r i with
      | fixed => rfl
      | link j c =>
        rw [e] at v
        have := v.1
        simp only [update]
        rw [ih j (by omega)]
      | second j =>
        rw [e] at v
        have := v.1
        simp only [update]
        rw [ih j (by omega)]
  let β i := stage τ x r (rank i) i
  have settled (k i) (l : rank i ≤ k) : stage τ x r k i = β i := by
    induction k, l using Nat.le_induction with
    | base => rfl
    | succ k l ih => exact (stable i k l).trans ih
  have step (i) : β i = update τ x (stage τ x r (rank i)) i (r i) :=
    (stable i (rank i) le_rfl).symm
  refine ⟨β,fun i => safe _ i,?_,?_,?_,settled⟩
  · intro i e
    rw [step,e]; rfl
  · intro i j c e
    have v := h i
    rw [e] at v
    rw [step,e,update,settled _ j v.1.le]
  · intro i j e
    have v := h i
    rw [e] at v
    have f := step i
    rw [e,update,settled _ j v.1.le] at f
    refine ⟨f,?_⟩
    rw [f]
    have q : compatibleEntry (x j-β j) τ := (safe _ j).2
    have u := v.2
    cases τ with
    | plus => simp only [compatibleEntry] at q; simp [later]; linarith
    | minus => simp [later]; linarith [le_max_right (x i) (β j)]
end
end MSS.Critical
#check MSS.Critical.endpoint
#print axioms MSS.Critical.endpoint
#check MSS.Critical.feedback
#print axioms MSS.Critical.feedback
