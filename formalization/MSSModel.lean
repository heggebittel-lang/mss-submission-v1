import MSSSeven
namespace MSS.Three

abbrev Values := Finset (Fin 3) → ℝ
structure Data where
  d : Row
  e : Row
  f : Row

noncomputable def Data.cost (D : Data) := D.d.cost + D.e.cost + D.f.cost
def Data.orders (D : Data) (W : Values) :=
  D.d.order (W {1}) (W {2}) (W {1,2}) ∧
  D.e.order (W {2}) (W {0}) (W {0,2}) ∧
  D.f.order (W {0}) (W {1}) (W {0,1})

def Data.shapes (D : Data) (W : Values) :=
  D.d.shape (W {1}) (W {2}) (W {1,2}) ∧
  D.e.shape (W {2}) (W {0}) (W {0,2}) ∧
  D.f.shape (W {0}) (W {1}) (W {0,1})

def Data.reject (D : Data) (γ : ℝ) :=
  (∃ W, Gain γ W ∧ D.orders W) ∧ ¬ ∃ W, Gain γ W ∧ D.orders W ∧ D.shapes W

variable {γ : ℝ} {W : Values}

theorem unitPos (h : Gain γ W) (i : Fin 3) : 0 < W {i} := by
  simpa [Marg,h.zero] using h.pos i ∅ (by simp)

theorem bundle (h : Gain γ W) (i j : Fin 3) (ij : i ≠ j) :
    W {i} < W {i,j} ∧ W {j} < W {i,j} := by
  have a := h.pos j {i} (by simp [ij.symm])
  have b := h.pos i {j} (by simp [ij])
  unfold Marg at a b
  rw [show ({j,i} : Finset (Fin 3)) = {i,j} by ext; simp; tauto] at a
  exact ⟨sub_pos.mp a,sub_pos.mp b⟩

theorem implement (D : Data) (hu : γ ≤ 1) (s : Solved D.d D.e D.f) :
    ∃ V, Gain γ V ∧ D.orders V ∧ D.shapes V := by
  obtain ⟨x,y,z,hx,hy,hz,⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := s
  let g := fun i : Fin 3 => if i = 0 then z else if i = 1 then x else y
  let V : Values := fun S => ∑ i ∈ S, g i
  have k : Gain 1 V := (additive_iff V).mpr ⟨g,by
    intro i
    unfold g
    split
    · exact hz
    split <;> assumption,fun _ => rfl⟩
  have m : Gain γ V := by
    refine ⟨k.zero,k.pos,k.sub,?_⟩
    intro i T hi
    exact (mul_le_mul_of_nonneg_right hu (unitPos k i).le).trans (k.floor i T hi)
  refine ⟨V,m,?_⟩
  have e₁ : (1 : Fin 3) ≠ 2 := by decide
  have e₂ : (0 : Fin 3) ≠ 2 := by decide
  have e₃ : (0 : Fin 3) ≠ 1 := by decide
  simp [Data.orders,Data.shapes,V,g,e₁,e₂,e₃,e₁.symm,e₂.symm,e₃.symm,add_comm z y]
  exact ⟨⟨a,c,e⟩,b,d,f⟩

theorem lower (D : Data) (hu : γ ≤ 1) (h : D.reject γ) : 8 ≤ D.cost := by
  obtain ⟨⟨V,k,a,b,c⟩,n⟩ := h
  by_contra! hq
  unfold Data.cost at hq
  have x := unitPos k 1
  have y := unitPos k 2
  have z := unitPos k 0
  obtain ⟨i,j⟩ := bundle k 1 2 (by decide)
  obtain ⟨l,m⟩ := bundle k 0 2 (by decide)
  obtain ⟨o,p⟩ := bundle k 0 1 (by decide)
  apply n
  exact implement D hu (seven (by omega) x y z
    (Row.adapt a i j x y (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩))
    (Row.adapt b m l y z (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩))
    (Row.adapt c o p z x (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)))
end MSS.Three
