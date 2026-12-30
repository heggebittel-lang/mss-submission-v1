import Kodd.AlternatingClosed
import Kodd.ZeroHead
import Kodd.ChordUpdate

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

def affineGains (t : F) (α β : Row n F) : Row n F := fun i => affineAt t (α i) (β i)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem affineGains_ties (st : Star n F) (t : F) (α β : Row n F)
    (ha : ties st α) (hb : ties st β) : ties st (affineGains t α β) := by
  intro k hk r hr
  change rowEval r (fun i => affineAt t (α i) (β i)) =
    rowEval k.rep (fun i => affineAt t (α i) (β i))
  rw [rowEval_affineAt, rowEval_affineAt, ha k hk r hr, hb k hk r hr]

theorem increasingFrom_affineGains (t : F) (α β : Row n F) (x y : F)
    (ks : List (Knot n F)) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : increasingFrom x (ks.map fun k => rowEval k.rep α))
    (hb : increasingFrom y (ks.map fun k => rowEval k.rep β)) :
    increasingFrom (affineAt t x y) (ks.map fun k => rowEval k.rep (affineGains t α β)) := by
  induction ks generalizing x y with
  | nil => trivial
  | cons k ks ih =>
    change affineAt t x y < rowEval k.rep (affineGains t α β) ∧
      increasingFrom (rowEval k.rep (affineGains t α β))
        (ks.map fun q => rowEval q.rep (affineGains t α β))
    have heval := rowEval_affineAt k.rep α β t
    change rowEval k.rep (affineGains t α β) = _ at heval
    rw [heval]
    refine ⟨?_, ih _ _ ha.2 hb.2⟩
    have hpos := affineAt_positive t (rowEval k.rep α-x) (rowEval k.rep β-y)
      ht ht1 (sub_pos.mpr ha.1) (sub_pos.mpr hb.1)
    unfold affineAt at *
    linarith

theorem directionNonnegative_mul (τ : Ori) (t x : F) (ht : 0 ≤ t)
    (hx : directionNonnegative τ x) : directionNonnegative τ (t*x) := by
  cases τ with
  | plus => exact mul_nonneg ht hx
  | minus => exact mul_nonpos_of_nonneg_of_nonpos ht hx

theorem oddMovement_affineGains (τ : Ori) (t : F) (α β : Row n F)
    (ks : List (Knot n F)) (ht : 0 ≤ t) (hm : oddMovement τ α β ks) :
    oddMovement τ α (affineGains t α β) ks := by
  have hmove : ∀ k : Knot n F,
      directionNonnegative τ (rowEval k.rep α-rowEval k.rep β) →
      directionNonnegative τ (rowEval k.rep α-rowEval k.rep (affineGains t α β)) := by
    intro k hk
    have heval := rowEval_affineAt k.rep α β t
    change rowEval k.rep (affineGains t α β) = _ at heval
    have heq : rowEval k.rep α-rowEval k.rep (affineGains t α β) =
        t*(rowEval k.rep α-rowEval k.rep β) := by rw [heval]; unfold affineAt; ring
    rw [heq]
    exact directionNonnegative_mul τ t _ ht hk
  induction ks using List.twoStepInduction with
  | nil => trivial
  | singleton k => exact hmove k hm
  | cons_cons k c ks ih =>
    refine ⟨hmove k hm.1, ?_, ih hm.2.2⟩
    have heval := rowEval_affineAt c.rep α β t
    change rowEval c.rep (affineGains t α β) = _ at heval
    rw [heval, hm.2.1]
    unfold affineAt
    ring

theorem headCompatible_affine_zero (st : Star n F) (τ : Ori) (t : F) (α β : Row n F)
    (ht1 : t ≤ 1) (ha : headCompatible τ (curvature st α))
    (hb : zeroHead (curvature st β)) :
    headCompatible τ (curvature st (affineGains t α β)) := by
  have hea := eval_curvatureRows st α
  have heb := eval_curvatureRows st β
  have heg := eval_curvatureRows st (affineGains t α β)
  rw [← hea] at ha
  rw [← heb] at hb
  rw [← heg]
  cases hr : curvatureRows st with
  | nil => simp [headCompatible]
  | cons r rs =>
    have hbr : rowEval r β = 0 := by
      rcases hb with hnil | ⟨xs, hxs⟩
      · simp [hr] at hnil
      · rw [hr, List.map_cons] at hxs
        exact (List.cons.inj hxs).1
    have har : compatibleEntry (rowEval r α) τ := by simpa [hr, headCompatible] using ha
    simp only [List.map_cons, headCompatible]
    change compatibleEntry (rowEval r (fun i => affineAt t (α i) (β i))) τ
    rw [rowEval_affineAt, hbr]
    have hmult : 0 ≤ 1-t := sub_nonneg.mpr ht1
    cases τ with
    | plus => simpa [affineAt, compatibleEntry] using mul_nonneg hmult har
    | minus => simpa [affineAt, compatibleEntry] using mul_nonpos_of_nonneg_of_nonpos hmult har

end Kodd
