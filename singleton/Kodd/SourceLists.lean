import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Kodd

variable {A B : Type*}

def everyOther : List A → List A
  | [] => []
  | [a] => [a]
  | a::_::as => a::everyOther as

theorem everyOther_cons (a : A) (xs : List A) :
    everyOther (a::xs) = a::everyOther xs.tail := by cases xs <;> rfl

theorem everyOther_mem : ∀ (xs : List A) (x : A), x ∈ everyOther xs → x ∈ xs
  | [], _, h => by simp [everyOther] at h
  | [a], x, h => h
  | a::b::xs, x, h => by
    rcases List.mem_cons.mp h with hx | hx
    · exact List.mem_cons.mpr (Or.inl hx)
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (everyOther_mem xs x hx))

theorem everyOther_length : ∀ xs : List A, (everyOther xs).length = (xs.length+1)/2
  | [] => by simp [everyOther]
  | [a] => by simp [everyOther]
  | a::b::xs => by
    simp only [everyOther, List.length_cons, everyOther_length xs]
    omega

theorem everyOther_nodup : ∀ (xs : List A), xs.Nodup → (everyOther xs).Nodup
  | [], _ => by simp [everyOther]
  | [a], _ => by simp [everyOther]
  | a::b::xs, h => by
    have hnot := (List.nodup_cons.mp h).1
    have htail := (List.nodup_cons.mp (List.nodup_cons.mp h).2).2
    apply List.Nodup.cons
    · intro ha
      exact hnot (List.mem_cons_of_mem b (everyOther_mem xs a ha))
    · exact everyOther_nodup xs htail

theorem everyOther_map (f : A → B) : ∀ xs : List A,
    (everyOther xs).map f = everyOther (xs.map f)
  | [] => rfl
  | [a] => rfl
  | a::b::xs => by simp only [everyOther, List.map_cons, everyOther_map f xs]

theorem everyOther_partition : ∀ xs : List A, (everyOther xs ++ everyOther xs.tail).Perm xs
  | [] => by simp [everyOther]
  | [a] => by simp [everyOther]
  | a::b::xs => by
    simp only [everyOther, List.tail_cons, everyOther_cons, List.cons_append]
    exact (List.perm_middle.trans ((everyOther_partition xs).cons b)).cons a

theorem everyOther_disjoint_tail (xs : List A) (h : xs.Nodup) :
    (everyOther xs).Disjoint (everyOther xs.tail) := by
  have hnd := (everyOther_partition xs).nodup_iff.mpr h
  exact (List.nodup_append'.mp hnd).2.2

end Kodd
