import MSSFixed
import Mathlib.Logic.Relation
namespace MSS.Unit
open Relation

variable {V : Type} [Fintype V]

structure Graph (V : Type) where
  weak : V → V → Prop
  strict : V → V → Prop
  strict_weak : ∀ {x y}, strict x y → weak x y

def Fits (G : Graph V) (u : V → ℝ) :=
  (∀ v, 0 < u v) ∧ (∀ x y, G.weak x y → u x ≤ u y) ∧
    ∀ x y, G.strict x y → u x < u y

abbrev Reach (G : Graph V) := ReflTransGen G.weak

omit [Fintype V] in
theorem respects {G : Graph V} {u : V → ℝ} (h : Fits G u) {x y : V} (p : Reach G x y) :
    u x ≤ u y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (h.2.1 _ _ e)

theorem rank_fit (G : Graph V) (ok : ∀ a b, G.strict a b → ¬ Reach G b a) :
    ∃ u, Fits G u := by
  classical
  let A := fun y : V => Finset.univ.filter (fun x => Reach G x y)
  have sub {a b : V} (e : Reach G a b) : A a ⊆ A b := by
    intro x hx
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact hx.trans e
  refine ⟨fun y => ((A y).card : ℝ) + 1,fun y => by positivity,?_,?_⟩
  · intro a b e
    dsimp only
    exact_mod_cast Nat.add_le_add_right (Finset.card_le_card (sub (.single e))) 1
  intro a b e
  have strict : A a ⊂ A b := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub (.single (G.strict_weak e)),?_⟩
    intro eq
    have h : b ∈ A b := by simp [A,ReflTransGen.refl]
    rw [← eq] at h
    exact ok a b e ((Finset.mem_filter.mp h).2)
  dsimp only
  exact_mod_cast Nat.add_lt_add_right (Finset.card_lt_card strict) 1

omit [Fintype V] in
theorem forceWeak {G : Graph V} {u : V → ℝ} (h : Fits G u) {x y : V} :
    (∀ v, Fits G v → v x ≤ v y) ↔ Reach G x y := by
  refine ⟨?_,fun e _ hv => respects hv e⟩
  intro all
  by_contra n
  classical
  let v := fun a => u a + if Reach G x a then u y + 1 else 0
  have inc (a b : V) (e : G.weak a b) :
      (if Reach G x a then u y+1 else 0) ≤ (if Reach G x b then u y+1 else 0) := by
    by_cases p : Reach G x a
    · simp [p,p.tail e]
    simp only [p,if_false]
    split <;> linarith [h.1 y]
  have k : Fits G v := by
    refine ⟨fun a => ?_,fun a b e => add_le_add (h.2.1 a b e) (inc a b e),
      fun a b e => add_lt_add_of_lt_of_le (h.2.2 a b e) (inc a b (G.strict_weak e))⟩
    unfold v
    split <;> linarith [h.1 a,h.1 y]
  have e := all v k
  simp only [v,if_pos (ReflTransGen.refl : Reach G x x),if_neg n] at e
  linarith [h.1 x]

omit [Fintype V] in
theorem mix {G : Graph V} {u v : V → ℝ} (h : Fits G u) (k : Fits G v)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    Fits G (fun a => (1-p)*u a+p*v a) := by
  have m := sub_nonneg.mpr hq
  refine ⟨?_,fun a b e => add_le_add (mul_le_mul_of_nonneg_left (h.2.1 _ _ e) m)
    (mul_le_mul_of_nonneg_left (k.2.1 _ _ e) hp),?_⟩
  · intro a
    rcases hp.eq_or_lt with e|e
    · subst p; simpa using h.1 a
    exact add_pos_of_nonneg_of_pos (mul_nonneg m (h.1 a).le) (mul_pos e (k.1 a))
  intro a b e
  rcases hp.eq_or_lt with f|f
  · subst p; simpa using h.2.2 a b e
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h.2.2 a b e).le m)
    (mul_lt_mul_of_pos_left (k.2.2 a b e) f)

omit [Fintype V] in
theorem choices {G : Graph V} {u : V → ℝ} (h : Fits G u) {x y : V}
    (n : ¬ Reach G x y) (m : ¬ Reach G y x) :
    (∃ v, Fits G v ∧ v x < v y) ∧ (∃ v, Fits G v ∧ v y < v x) ∧
      ∃ v, Fits G v ∧ v x = v y := by
  have a := mt (forceWeak h (x := y) (y := x)).mp m
  have b := mt (forceWeak h (x := x) (y := y)).mp n
  push Not at a b
  obtain ⟨l,hl,lt⟩ := a
  obtain ⟨r,hr,rt⟩ := b
  refine ⟨⟨l,hl,lt⟩,⟨r,hr,rt⟩,?_⟩
  let d := l y-l x
  let e := r x-r y
  have dp : 0 < d := sub_pos.mpr lt
  have ep : 0 < e := sub_pos.mpr rt
  have de := add_pos dp ep
  refine ⟨_,mix hl hr (div_nonneg dp.le de.le) ((div_le_one de).mpr (by linarith)),?_⟩
  field_simp [de.ne']
  dsimp [d,e]
  ring

omit [Fintype V] in
theorem strictPath {G : Graph V} {u : V → ℝ} (h : Fits G u) {x y : V}
    (p : ∃ a b, Reach G x a ∧ G.strict a b ∧ Reach G b y) : u x < u y := by
  obtain ⟨a,b,l,s,r⟩ := p
  exact (respects h l).trans_lt ((h.2.2 a b s).trans_le (respects h r))
end MSS.Unit


