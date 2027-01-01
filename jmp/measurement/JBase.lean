import MSSDirectVotes
import MSSRawFour
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}

set_option maxHeartbeats 800000
-- Generalization of MSSGain.offer_gain to allow either order of the singleton values.
theorem discounted {γ q p r y : ℝ} (t : Trio A B C) (hq : 0 < q) (hp : 0 < q+p)
    (hu : γ ≤ 1) (hr : 0 < r) (hy : 0 < y) (hyr : y ≤ r)
    (ha : γ*r ≤ y) (hc : γ*(q+p+r-y) ≤ q+p) : Gain γ (offer A B C q p r y) := by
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


theorem make (t : Trio A B C) (u : g ≤ 1) {a b c d : ℝ}
    (a0 : 0 < a) (b0 : 0 < b) (_c0 : 0 < c) (d0 : 0 ≤ d)
    (da : d < a) (dc : d < c) (ga : g*a ≤ a-d) (gc : g*c ≤ c-d) :
    ∃ W, Gain g W ∧ W {A} = a ∧ W {B} = b ∧ W {A,B} = a+b ∧ W {A,C} = a+c-d ∧ W {B,C} = b+c := by
  refine ⟨offer A B C b (c-d-b) a (a-d),discounted t b0 (by linarith) u a0
    (by linarith) (by linarith) ga (by linarith),?_⟩
  simp [offer,weight,t.ab,t.ac,t.bc,t.ab.symm,t.ac.symm,t.bc.symm]
  linarith

theorem curve {ps : List (ℝ × ℝ)} (s : strictPoints 0 0 ps) :
    ∃ L, Loss L ∧ PL.Fits L ps := by
  obtain ⟨c,m,z,v⟩ := interpolate_spec 0 0 1 ps zero_lt_one s
  exact ⟨_,⟨c.continuousOn,m.strictMonoOn _,z,unbounded _ _ _ _ zero_lt_one s⟩,v⟩
end MSS.JMP
