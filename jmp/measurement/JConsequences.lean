import JBridge
import JTable

namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] (F : Four ι) (r : Times4)
variable {g d M : ℝ}
set_option maxHeartbeats 800000

theorem decomposition {W : Finset ι → ℝ} {L : ℝ → ℝ} (h : Match F r g W L) :
    Ratio (L r.a) (L r.b) (L r.c) (L r.d) =
      Marg W F.A {F.B,F.C} / W {F.A} +
      (Marg W F.B {F.A} - Marg W F.B {F.A,F.C}) / W {F.A} ∧
      0 ≤ Marg W F.B {F.A} - Marg W F.B {F.A,F.C} := by
  constructor
  · obtain ⟨a,b,c,e⟩ := h.2.2
    unfold Ratio Marg
    rw [← a, ← b, ← c, ← e]
    rw [show insert F.B {F.A} = ({F.A,F.B} : Finset ι) from Finset.pair_comm _ _,
        show insert F.B {F.A,F.C} = ({F.A,F.B,F.C} : Finset ι) from Finset.insert_comm _ _ _]
    ring
  · exact sub_nonneg.mpr (h.1.sub F.B {F.A} {F.A,F.C} (by simp)
      (by simp [F.t.ab.symm,F.t.bc]))

theorem required_scale (lo : 0 ≤ g) (u : g < 1) {W : Finset ι → ℝ} {L : ℝ → ℝ}
    (h : Match F r g W L) (v : Ratio (L r.a) (L r.b) (L r.c) (L r.d) = d) :
    (d-1)/(1-g) ≤ (L r.b-L r.a)/L r.a ∧ (L r.b-L r.a)/L r.a ≤ W {F.B}/W {F.A} := by
  have p := (ordered r h.2.1).1
  have b := (upper F.t h.1 lo).1
  rw [h.2.2.1,h.2.2.2.1] at b
  have t := (necessary F.t h.1 lo h.2.2).2.2
  rw [Ratio, div_eq_iff p.ne'] at v
  rw [h.2.2.1]
  exact ⟨(div_le_div_iff₀ (sub_pos.mpr u) p).mpr (by nlinarith),
    div_le_div_of_nonneg_right b p.le⟩

theorem unbounded (lo : 0 ≤ g) (u : g < 1) (B : ℝ) :
    ∃ d, B < d ∧ Range F r g d (fun _ _ => True) := by
  refine ⟨max B 1 + 1, by linarith [le_max_left B (1:ℝ)], (sharp F r lo u.le).mpr ?_⟩
  have a := le_max_right B (1:ℝ)
  exact ⟨by linarith, by linarith, fun e => False.elim (u.ne e)⟩

theorem uniform_stability (hM : 1 < M) (ε : ℝ) (p : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : ℝ, 0 ≤ g → g ≤ 1 → 1-η < g →
      Range F r g 1 (fun b a => b ≤ M*a) ∧
      ∀ d, Range F r g d (fun b a => b ≤ M*a) → |d-1| < ε := by
  have m : 0 < M := by linarith
  refine ⟨ε/M, div_pos p m, ?_⟩
  intro g lo u hg
  have small : (1-g)*M < ε := (lt_div_iff₀ m).mp (by linarith)
  have pos := mul_nonneg (sub_nonneg.mpr u) m.le
  refine ⟨(capped F r lo u).mpr ⟨zero_lt_one,u,hM,by linarith⟩, ?_⟩
  intro d H
  obtain ⟨_,b,_,c⟩ := (capped F r lo u).mp H
  exact abs_lt.mpr ⟨by nlinarith,by linarith⟩

theorem unit_cap_endpoint (lo : 0 ≤ g) (u : g ≤ 1) :
    ¬ Range F r g 1 (fun b a => b ≤ 1*a) := by
  intro H
  exact lt_irrefl _ ((capped F r lo u).mp H).2.2.1

theorem reversal {W : Finset ι → ℝ} {L : ℝ → ℝ} (h : Match F r g W L)
    (refuse : W {F.B} ≤ L r.a) :
    W {F.B} ≤ W {F.A} ∧ W {F.A,F.C} < W {F.B,F.C} ∧ g ≠ 1 := by
  obtain ⟨a,b,c,e⟩ := h.2.2
  rw [a,c,e]
  refine ⟨refuse,(ordered r h.2.1).2.2.2,?_⟩
  intro eq
  subst g
  have t := (necessary F.t h.1 zero_le_one h.2.2).2.1
  have w := (upper F.t h.1 zero_le_one).1
  rw [a,b] at w
  linarith [(ordered r h.2.1).2.2.2]
end MSS.JMP
