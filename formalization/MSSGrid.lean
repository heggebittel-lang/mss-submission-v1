import MSSBlocks
namespace MSS.Variation
noncomputable section

def secant (L : ℝ → ℝ) (a b : ℝ) := (L b-L a)/(b-a)
def slopes (L : ℝ → ℝ) (a : ℝ) : List ℝ → List ℝ
  | [] => []
  | b::s => secant L a b :: slopes L b s

def Grid (a : ℝ) : List ℝ → Prop
  | [] => True
  | b::s => a < b ∧ Grid b s

theorem grid_shift {a b : ℝ} (h : a ≤ b) {s : List ℝ} (g : Grid b s) : Grid a s := by
  cases s with
  | nil => trivial
  | cons c s => exact ⟨h.trans_lt g.1,g.2⟩

theorem grid_sub {s t : List ℝ} (h : s.Sublist t) (a : ℝ) (g : Grid a t) : Grid a s := by
  induction h generalizing a with
  | slnil => trivial
  | cons b h ih => exact grid_shift g.1.le (ih b g.2)
  | cons_cons b h ih => exact ⟨g.1,ih b g.2⟩

theorem secant_average (L : ℝ → ℝ) {a b c : ℝ} (h : a < b) (k : b < c) :
    avg [(secant L a b,b-a),(secant L b c,c-b)] = secant L a c := by
  have hab := (sub_pos.mpr h).ne'
  have hbc := (sub_pos.mpr k).ne'
  simp only [avg,total,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    secant,div_mul_cancel₀ _ hab,div_mul_cancel₀ _ hbc]
  congr 1 <;> ring

theorem deleteKnot (L : ℝ → ℝ) (a b : ℝ) (s p : List ℝ) (g : Grid a (b::s)) :
    ν (p ++ slopes L a s) ≤ ν (p ++ slopes L a (b::s)) := by
  cases s with
  | nil => exact count_sub (erase p (secant L a b) []) none
  | cons c s =>
    have h : Valid [(secant L a b,b-a),(secant L b c,c-b)] := by
      simp [Valid,sub_pos.mpr g.1,sub_pos.mpr g.2.1]
    simpa only [secant_average L g.1 g.2.1,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,slopes] using compress h p (slopes L c s)

theorem coarse_prefix (L : ℝ → ℝ) {s t : List ℝ} (h : s.Sublist t)
    (a : ℝ) (p : List ℝ) (g : Grid a t) :
    ν (p ++ slopes L a s) ≤ ν (p ++ slopes L a t) := by
  induction h generalizing a p with
  | slnil => exact le_rfl
  | cons b h ih => exact (ih a p (grid_shift g.1.le g.2)).trans (deleteKnot L a b _ p g)
  | cons_cons b h ih =>
    simpa only [slopes,List.append_assoc,List.singleton_append] using ih b (p++[secant L a b]) g.2

theorem coarse (L : ℝ → ℝ) {s t : List ℝ} (h : s.Sublist t) {a : ℝ} (g : Grid a t) :
    ν (slopes L a s) ≤ ν (slopes L a t) := coarse_prefix L h a [] g
end
end MSS.Variation
#check MSS.Variation.coarse
#print axioms MSS.Variation.coarse
