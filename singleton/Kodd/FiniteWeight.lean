import Kodd.OrderedSourceForcing

set_option autoImplicit false

namespace Kodd
open OrderedReport

variable {A : Type*} [DecidableEq A]

theorem sum_filter_outside (xs : List A) (a : A) (w : A → Nat)
    (hnd : xs.Nodup) (ha : a ∈ xs) :
    ((xs.filter (fun x => decide (x ≠ a))).map w).sum = (xs.map w).sum-w a := by
  classical
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp ha
  have hn := nodup_selected_not_mem pre post a hnd
  have hpre : pre.filter (fun x => decide (x ≠ a)) = pre := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using (show x ≠ a from fun h => hn (by simp [← h, hx]))
  have hpost : post.filter (fun x => decide (x ≠ a)) = post := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using (show x ≠ a from fun h => hn (by simp [← h, hx]))
  rw [List.filter_append, hpre, List.filter_cons]
  have hf : decide (a ≠ a) = false := by simp
  rw [hf]
  change ((pre ++ post.filter (fun x => decide (x ≠ a))).map w).sum = _
  rw [hpost]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

omit [DecidableEq A] in
theorem one_extra_weight (w : A → Nat) : ∀ xs : List A,
    (∀ x ∈ xs, 1 ≤ w x) → (xs.map w).sum = xs.length+1 →
      ∃ a ∈ xs, w a = 2 ∧ ∀ b ∈ xs, b ≠ a → w b = 1
  | [], _, hs => by simp at hs
  | a::as, hpos, hsum => by
    have ha := hpos a (by simp)
    have htail := length_le_sum_positive (as.map w) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hpos x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map] at hsum htail
    have hcases : w a = 1 ∨ w a = 2 := by omega
    rcases hcases with haone | hatwo
    · have hsumtail : (as.map w).sum = as.length+1 := by omega
      obtain ⟨b, hb, hbtwo, hrest⟩ := one_extra_weight w as (fun x hx => hpos x (by simp [hx])) hsumtail
      refine ⟨b, by simp [hb], hbtwo, ?_⟩
      intro c hc hcb
      rcases List.mem_cons.mp hc with rfl | hc
      · exact haone
      · exact hrest c hc hcb
    · have hsumtail : (as.map w).sum = (as.map w).length := by simp only [List.length_map]; omega
      have hall := all_one_of_sum_eq_length (as.map w) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact hpos x (by simp [hx])) hsumtail
      refine ⟨a, by simp, hatwo, ?_⟩
      intro b hb hba
      have hb' := (List.mem_cons.mp hb).resolve_left hba
      exact hall _ (List.mem_map.mpr ⟨b, hb', rfl⟩)

end Kodd
