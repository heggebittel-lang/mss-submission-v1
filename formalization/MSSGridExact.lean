import MSSGrid
import Mathlib.Data.Finset.Sort
namespace MSS.Variation
open PL
noncomputable section

theorem grid_pair {s : List ℝ} {a : ℝ} (h : Grid a s) :
    s.Pairwise (· < ·) ∧ ∀ b ∈ s, a < b := by
  induction s generalizing a with
  | nil => simp
  | cons b s ih =>
    obtain ⟨p,q⟩ := ih h.2
    refine ⟨List.pairwise_cons.mpr ⟨q,p⟩,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact h.1
    exact h.1.trans (q t e)

theorem grid_of_pair {s : List ℝ} {a : ℝ} (h : s.Pairwise (· < ·)) (p : ∀ b ∈ s, a < b) :
    Grid a s := by
  induction s generalizing a with
  | nil => trivial
  | cons b s ih =>
    exact ⟨p b (by simp), ih (List.pairwise_cons.mp h).2 (List.pairwise_cons.mp h).1⟩

theorem commonGrid {s t : List ℝ} {a : ℝ} (hs : Grid a s) (ht : Grid a t) :
    ∃ u, Grid a u ∧ s.Sublist u ∧ t.Sublist u := by
  classical
  let f := s.toFinset ∪ t.toFinset
  let u := f.sort (· ≤ ·)
  have p := f.pairwise_sort (· ≤ ·)
  have n := f.sort_nodup (· ≤ ·)
  have strict : u.Pairwise (· < ·) := (p.and n).imp (fun k => lt_of_le_of_ne k.1 k.2)
  have mem (x : ℝ) : x ∈ u ↔ x ∈ s ∨ x ∈ t := by simp [u,f]
  have gs := grid_pair hs
  have gt := grid_pair ht
  refine ⟨u,grid_of_pair strict (fun x e => ((mem x).mp e).elim (gs.2 x) (gt.2 x)),?_,?_⟩
  · exact List.sublist_of_subperm_of_pairwise
      (gs.1.nodup.subperm (fun x hx => (mem x).mpr (Or.inl hx))) (gs.1.imp LT.lt.le) p
  exact List.sublist_of_subperm_of_pairwise
    (gt.1.nodup.subperm (fun x hx => (mem x).mpr (Or.inr hx))) (gt.1.imp LT.lt.le) p

theorem slopesSame (L M : ℝ → ℝ) (a : ℝ) (s : List ℝ)
    (h : L a = M a) (k : ∀ t ∈ s, L t = M t) :
    slopes L a s = slopes M a s := by
  induction s generalizing a with
  | nil => rfl
  | cons b s ih =>
    have e := k b (by simp)
    simp only [slopes,secant,h,e,List.cons.injEq,true_and]
    exact ih b e (fun t ht => k t (by simp [ht]))

theorem affineSlopes (L : ℝ → ℝ) (s : List ℝ) (a k : ℝ) (g : Grid a s)
    (f : ∀ b ∈ s, L b - L a = k*(b-a)) :
    slopes L a s = List.replicate s.length k := by
  induction s generalizing a with
  | nil => rfl
  | cons b s ih =>
    have e := f b (by simp)
    simp only [slopes,List.length_cons,List.replicate_succ,List.cons.injEq]
    refine ⟨by unfold secant; rw [e,mul_div_cancel_right₀ _ (sub_pos.mpr g.1).ne'], ?_⟩
    exact ih b g.2 (fun c hc => by linarith [f c (by simp [hc])])

theorem slopesAppend (L : ℝ → ℝ) (s t : List ℝ) (a b : ℝ) :
    slopes L a (s ++ b::t) = slopes L a (s ++ [b]) ++ slopes L b t := by
  induction s generalizing a with
  | nil => rfl
  | cons c s ih => simp [slopes,ih]

theorem repeatSteps (k : ℝ) (n : ℕ) (s : List ℝ) :
    steps k (List.replicate n k ++ s) = steps k s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,steps,edge,ih]

theorem repeatInitial (a k : ℝ) (n : ℕ) (s : List ℝ) :
    steps a (List.replicate (n+1) k ++ s) = steps a (k::s) := by
  simp [List.replicate_succ,steps,repeatSteps]
end
end MSS.Variation
