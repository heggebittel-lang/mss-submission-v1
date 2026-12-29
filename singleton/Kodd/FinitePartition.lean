import Mathlib.Data.List.Perm.Basic

set_option autoImplicit false

namespace Kodd

/-- Sorting/grouping a query list is a permutation, including repeated slots. -/
theorem partition_by_keys_perm {A B : Type*} [DecidableEq B]
    (f : A → B) (keys : List B) (xs : List A) (hnd : keys.Nodup)
    (hcover : ∀ x ∈ xs, f x ∈ keys) :
    xs.Perm (keys.flatMap fun key => xs.filter (fun x => decide (f x = key))) := by
  classical
  induction keys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => have h := hcover x (by simp); simp at h
  | cons a keys ih =>
    let rest := xs.filter (fun x => decide (f x ≠ a))
    have hrest : ∀ x ∈ rest, f x ∈ keys := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have hne : f x ≠ a := of_decide_eq_true hx'.2
      rcases List.mem_cons.mp (hcover x hx'.1) with h | h
      · exact (hne h).elim
      · exact h
    have hp := ih rest (List.nodup_cons.mp hnd).2 hrest
    have heq : (keys.flatMap fun key => rest.filter (fun x => decide (f x = key))) =
        keys.flatMap (fun key => xs.filter (fun x => decide (f x = key))) := by
      simp only [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro key hk
      have hka : key ≠ a := by
        intro h
        exact (List.nodup_cons.mp hnd).1 (h ▸ hk)
      simp only [rest, List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hfx : f x = key
      · have hne : f x ≠ a := by simpa only [hfx] using hka
        simp [hfx, hne, hka]
      · simp [hfx]
    rw [heq] at hp
    have hsplit : xs.Perm ((xs.filter (fun x => decide (f x = a))) ++ rest) := by
      simpa [rest] using (List.filter_append_perm (fun x => decide (f x = a)) xs).symm
    exact hsplit.trans ((List.Perm.refl _).append hp)

end Kodd
