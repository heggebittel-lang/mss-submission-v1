import MSS
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace MSS
variable {ι : Type} [DecidableEq ι]

def Marg (W : Finset ι → ℝ) (i : ι) (S : Finset ι) := W (insert i S) - W S

structure Gain (γ : ℝ) (W : Finset ι → ℝ) : Prop where
  zero : W ∅ = 0
  pos : ∀ i S, i ∉ S → 0 < Marg W i S
  sub : ∀ i S T, S ⊆ T → i ∉ T → Marg W i T ≤ Marg W i S
  floor : ∀ i T, i ∉ T → γ * W {i} ≤ Marg W i T

structure Trio (A B C : ι) : Prop where
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C

variable {A B C : ι} {γ q p r y : ℝ}

def weight (A B C i : ι) (q p r y : ℝ) : ℝ :=
  if i = A then r else if i = B then q else if i = C then q+p+r-y else 1

def offer (A B C : ι) (q p r y : ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, weight A B C i q p r y) - if A ∈ S ∧ C ∈ S then r-y else 0

theorem offer_gain (t : Trio A B C) (hq : 0 < q) (hp : 0 < p)
    (hu : γ ≤ 1) (h : Pair γ q p r y) : Gain γ (offer A B C q p r y) := by
  obtain ⟨hr,hy,hyr,_,ha,hc⟩ := h
  have ma (S : Finset ι) (hn : A ∉ S) :
      Marg (offer A B C q p r y) A S = if C ∈ S then y else r := by
    simp [Marg, offer, Finset.sum_insert hn, hn, t.ac.symm, weight]
    split <;> linarith
  have mc (S : Finset ι) (hn : C ∉ S) :
      Marg (offer A B C q p r y) C S = if A ∈ S then q+p else q+p+r-y := by
    simp [Marg, offer, Finset.sum_insert hn, hn, t.ac, t.ac.symm, t.bc.symm, weight]
    split <;> linarith
  have mo (i : ι) (ia : i ≠ A) (ic : i ≠ C) (S : Finset ι) (hn : i ∉ S) :
      Marg (offer A B C q p r y) i S = if i = B then q else 1 := by
    simp [Marg, offer, Finset.sum_insert hn, ia, ic, ia.symm, ic.symm, weight]

  have zero : offer A B C q p r y ∅ = 0 := by simp [offer]
  have both (i : ι) (S : Finset ι) (hn : i ∉ S) :
      0 < Marg (offer A B C q p r y) i S ∧
      γ * offer A B C q p r y {i} ≤ Marg (offer A B C q p r y) i S := by
    have e : offer A B C q p r y {i} = Marg (offer A B C q p r y) i ∅ := by
      simp [Marg, zero]
    rw [e]
    by_cases ia : i = A
    · subst i
      rw [ma S hn, ma ∅ (by simp), if_neg (show C ∉ (∅ : Finset ι) by simp)]
      split <;> constructor <;> linarith
    by_cases ic : i = C
    · subst i
      rw [mc S hn, mc ∅ (by simp), if_neg (show A ∉ (∅ : Finset ι) by simp)]
      split <;> constructor <;> linarith
    rw [mo i ia ic S hn, mo i ia ic ∅ (by simp)]
    split <;> constructor <;> nlinarith
  refine ⟨zero, fun i S hn => (both i S hn).1, ?_, fun i S hn => (both i S hn).2⟩
  intro i S T st hn
  have ns : i ∉ S := fun h => hn (st h)
  by_cases ia : i = A
  · subst i
    rw [ma S ns, ma T hn]
    split <;> split <;> first | linarith | exact False.elim (by apply ‹C ∉ T›; exact st ‹C ∈ S›)
  by_cases ic : i = C
  · subst i
    rw [mc S ns, mc T hn]
    split <;> split <;> first | linarith | exact False.elim (by apply ‹A ∉ T›; exact st ‹A ∈ S›)
  rw [mo i ia ic S ns, mo i ia ic T hn]

theorem levels (t : Trio A B C) (q p r y : ℝ) :
    let W := offer A B C q p r y
    W {A} = r ∧ W {A,B} = r+q ∧ W {A,C} = r+q+p ∧ W {B,C} = r+q+p+(q-y) := by
  simp [offer, weight, t.ab, t.ac, t.bc, t.ab.symm, t.ac.symm, t.bc.symm]
  constructor <;> linarith
end MSS

