import MSSLoss

/-! Interpolation for a sequence of indexed observations. This form of
the finite test uses all pairs of successive secant indices. -/

namespace MSS.PL.Indexed
open Set
noncomputable section
variable (T Y : ℕ → ℝ)

def chain (k : ℕ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | n+1 => (T (k+1),Y (k+1)) :: chain (k+1) n

def ratio (i : ℕ) := (Y (i+1)-Y i)/(T (i+1)-T i)

theorem sorted (k n : ℕ) (h : ∀ i, k ≤ i → i < k+n → T i < T (i+1)) :
    Times (T k) (chain T Y k n) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    exact ⟨h k le_rfl (by omega),ih (k+1) (fun i u v => h i (by omega) (by omega))⟩

theorem strict (k n : ℕ) (h : ∀ i, k ≤ i → i < k+n → T i < T (i+1)) :
    strictPoints (T k) (Y k) (chain T Y k n) ↔
      ∀ i, k ≤ i → i < k+n → Y i < Y (i+1) := by
  induction n generalizing k with
  | zero => exact ⟨fun _ i a b => by omega,fun _ => trivial⟩
  | succ n ih =>
    rw [chain,strictPoints]
    dsimp only
    rw [ih (k+1) (fun i u v => h i (by omega) (by omega))]
    constructor
    · rintro ⟨_,p,q⟩ i a b
      rcases a.eq_or_lt with rfl|u
      · exact p
      exact q i u (by omega)
    intro p
    exact ⟨h k le_rfl (by omega),p k le_rfl (by omega),fun i a b => p i (by omega) (by omega)⟩

theorem fitted (L : ℝ → ℝ) (k n : ℕ) :
    Fits L (chain T Y k n) ↔ ∀ i, k ≤ i → i < k+n → L (T (i+1)) = Y (i+1) := by
  induction n generalizing k with
  | zero => simp [Fits,chain]; omega
  | succ n ih =>
    rw [chain]
    constructor
    · intro p i a b
      rcases a.eq_or_lt with rfl|u
      · exact p _ (List.mem_cons_self ..)
      exact (ih (k+1)).mp (fun z e => p z (List.mem_cons_of_mem _ e)) i u (by omega)
    intro p z e
    rcases List.mem_cons.mp e with rfl|e
    · exact p k le_rfl (by omega)
    exact (ih (k+1)).mpr (fun i a b => p i (by omega) (by omega)) z e

theorem run (σ d : ℝ) (k n : ℕ) :
    Run σ (T k) (Y k) d (chain T Y k n) ↔
      (∀ i, k ≤ i → i < k+n → σ*d ≤ σ*ratio T Y i) ∧
      ∀ i j, k ≤ i → i < j → j < k+n → σ*ratio T Y i ≤ σ*ratio T Y j := by
  induction n generalizing d k with
  | zero => exact ⟨fun _ => ⟨fun i a b => by omega,fun i j a b c => by omega⟩,fun _ => trivial⟩
  | succ n ih =>
    change (σ*d ≤ σ*ratio T Y k ∧ Run σ (T (k+1)) (Y (k+1)) (ratio T Y k)
      (chain T Y (k+1) n)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨b,h,q⟩
      constructor
      · intro i a c
        rcases a.eq_or_lt with rfl|u
        · exact b
        exact b.trans (h i u (by omega))
      intro i j a l c
      rcases a.eq_or_lt with rfl|u
      · exact h j l (by omega)
      exact q i j u l (by omega)
    rintro ⟨p,q⟩
    exact ⟨p k le_rfl (by omega),fun i a b => q k i le_rfl a (by omega),
      fun i j a l c => q i j (by omega) l (by omega)⟩

theorem fromFirst (σ : ℝ) (k n : ℕ) :
    Run σ (T k) (Y k) (start (T k) (Y k) (chain T Y k n)) (chain T Y k n) ↔
      ∀ i j, k ≤ i → i < j → j < k+n → σ*ratio T Y i ≤ σ*ratio T Y j := by
  rw [run]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  intro i a b
  cases n with
  | zero => omega
  | succ n =>
    change σ*ratio T Y k ≤ σ*ratio T Y i
    rcases a.eq_or_lt with rfl|u
    · exact le_rfl
    exact p _ _ le_rfl u b

theorem curve (σ : ℝ) (m : ℕ) (a : T 0 = 0) (b : Y 0 = 0)
    (p : ∀ i < m, T i < T (i+1)) :
    (∃ L, Loss L ∧ (∀ i < m, L (T (i+1)) = Y (i+1)) ∧
      ConvexOn ℝ (Ici 0) (fun t => σ * L t)) ↔
    (∀ i < m, Y i < Y (i+1)) ∧
      ∀ i j, i < j → j < m → σ*ratio T Y i ≤ σ*ratio T Y j := by
  have s : ∀ i, 0 ≤ i → i < 0+m → T i < T (i+1) := by simpa
  have ts := sorted T Y 0 m s
  rw [a] at ts
  have e := finite_test ts σ
  unfold Test at e
  have k := strict T Y 0 m s
  have q := fromFirst T Y σ 0 m
  rw [a,b] at k q
  rw [k,q] at e
  simpa only [fitted,zero_add,Nat.zero_le,forall_const] using e.symm

end
end MSS.PL.Indexed
#check MSS.PL.Indexed.curve
#print axioms MSS.PL.Indexed.curve
