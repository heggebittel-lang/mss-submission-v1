import MSSGraphRows

/-! Outside incidences as finite sets of directed trades with the labels of Appendix H.
Good zero denotes J. Thresholds and numerical gains are not part of an incidence. -/

namespace MSS.Incidence
open Function Fintype
open scoped Classical
noncomputable section
variable {t r n ell : ℕ}

abbrev Trades := Finset (ℕ × ℕ)

def source (h : Bool) (i : Src t) := if h = true ∧ i = 0 then 0 else 2*i.val+1

def SourceLabel (t : ℕ) (h : Bool) (x : ℕ) :=
  x = (if h then 0 else 1) ∨ 3 ≤ x ∧ x ≤ 2*t+1 ∧ x % 2 = 1

theorem source_inj (h : Bool) : Injective (source (t := t) h) := by
  intro i j q
  apply Fin.ext
  cases h <;> simp only [source,Bool.false_eq_true,false_and,true_and,if_false] at q
  · omega
  by_cases a : i = 0 <;> by_cases b : j = 0 <;> simp [a,b] at q ⊢
  omega

theorem source_iff (t : ℕ) (h : Bool) (x : ℕ) :
    SourceLabel t h x ↔ ∃ i : Src t, source h i = x := by
  constructor
  · rintro (p|⟨a,b,c⟩)
    · exact ⟨0,by cases h <;> simp [source,p]⟩
    refine ⟨⟨x/2,by omega⟩,?_⟩
    have hi : (⟨x/2,by omega⟩ : Src t) ≠ 0 := by simp [Fin.ext_iff]; omega
    simp [source,hi]
    omega
  rintro ⟨i,rfl⟩
  by_cases q : i = 0
  · left; subst i; cases h <;> simp [source]
  right
  have hi := Fin.pos_of_ne_zero q
  simp only [source,q,and_false,if_false]
  omega

/-- There is exactly one outgoing trade per prescribed source, with no
self-payments or payments to J. The first r positive even goods are covered. -/
def Critical (t r n : ℕ) (E : Trades) : Prop :=
  (∃ h : Bool, ∀ x, (∃ y, (x,y) ∈ E) ↔ SourceLabel t h x) ∧
  (∀ x y z, (x,y) ∈ E → (x,z) ∈ E → y = z) ∧
  (∀ x y, (x,y) ∈ E → 0 < y ∧ y ≤ n ∧ y ≠ x) ∧
  ∀ y, 0 < y → y ≤ r → ∃ x, (x,2*y) ∈ E

def ValidTargets (t r n : ℕ) (h : Bool) (f : Src t → ℕ) :=
  (∀ i, 0 < f i ∧ f i ≤ n ∧ f i ≠ source h i) ∧
  ∀ y : Fin r, ∃ i, f i = 2*y.val+2

abbrev Assign (t r n : ℕ) := Σ h : Bool, {f // ValidTargets t r n h f}

def trades (h : Bool) (f : Src t → ℕ) : Trades :=
  Finset.univ.image fun i => (source h i,f i)

theorem mem_trades (h : Bool) (f : Src t → ℕ) (x y : ℕ) :
    (x,y) ∈ trades h f ↔ ∃ i, source h i = x ∧ f i = y := by
  simp [trades]

theorem dom_trades (h : Bool) (f : Src t → ℕ) (x : ℕ) :
    (∃ y, (x,y) ∈ trades h f) ↔ SourceLabel t h x := by
  rw [source_iff]
  constructor
  · rintro ⟨y,p⟩
    obtain ⟨i,a,_⟩ := (mem_trades h f x y).mp p
    exact ⟨i,a⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,(mem_trades h f _ _).mpr ⟨i,rfl,rfl⟩⟩

theorem trades_valid {h : Bool} {f : Src t → ℕ} (l : ValidTargets t r n h f) :
    Critical t r n (trades h f) := by
  refine ⟨⟨h,dom_trades h f⟩,?_,?_,?_⟩
  · intro x y z p q
    obtain ⟨i,a,rfl⟩ := (mem_trades h f _ _).mp p
    obtain ⟨j,b,rfl⟩ := (mem_trades h f _ _).mp q
    exact congrArg f (source_inj h (a.trans b.symm))
  · intro x y p
    obtain ⟨i,rfl,rfl⟩ := (mem_trades h f _ _).mp p
    exact l.1 i
  intro y p q
  obtain ⟨i,a⟩ := l.2 ⟨y-1,by omega⟩
  exact ⟨_,(mem_trades h f _ _).mpr ⟨i,rfl,by simp only at a; omega⟩⟩

def sets (t r n : ℕ) : Assign t r n ≃ {E // Critical t r n E} := by
  refine Equiv.ofBijective (fun w => ⟨trades w.1 w.2.val,trades_valid w.2.property⟩) ⟨?_,?_⟩
  · rintro ⟨h,f,l⟩ ⟨k,g,m⟩ eq
    have a : trades h f = trades k g := congrArg Subtype.val eq
    have q : SourceLabel t h 0 ↔ SourceLabel t k 0 := by rw [← dom_trades h f,a,dom_trades]
    have hk : h = k := by cases h <;> cases k <;> first | rfl | norm_num [SourceLabel] at q
    subst k
    have fg : f = g := by
      funext i
      have p := (mem_trades h f _ _).mpr ⟨i,rfl,rfl⟩
      rw [a,mem_trades] at p
      obtain ⟨j,b,c⟩ := p
      exact (c.symm.trans (congrArg g (source_inj h b)))
    subst g
    rfl
  rintro ⟨E,⟨h,d⟩,u,b,c⟩
  have ex (i : Src t) : ∃ y, (source h i,y) ∈ E :=
    (d _).mpr ((source_iff t h _).mpr ⟨i,rfl⟩)
  choose f hf using ex
  have cover (y : Fin r) : ∃ i, f i = 2*y.val+2 := by
    obtain ⟨x,a⟩ := c (y.val+1) (by omega) (by omega)
    obtain ⟨i,rfl⟩ := (source_iff t h _).mp ((d _).mp ⟨_,a⟩)
    exact ⟨i,(u _ _ _ (hf i) a).trans (by omega)⟩
  refine ⟨⟨h,f,(fun i => b _ _ (hf i)),cover⟩,Subtype.ext ?_⟩
  change trades h f = E
  ext ⟨x,y⟩
  rw [mem_trades]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    exact hf i
  intro a
  obtain ⟨i,rfl⟩ := (source_iff t h _).mp ((d _).mp ⟨_,a⟩)
  exact ⟨i,rfl,u _ _ _ (hf i) a⟩

theorem tradeCount {E : Trades} (l : Critical t r n E) : E.card = t+1 := by
  obtain ⟨⟨h,f,m⟩,eq⟩ := (sets t r n).surjective ⟨E,l⟩
  have p : trades h f = E := congrArg Subtype.val eq
  rw [← p,trades,Finset.card_image_of_injective _ (fun i j q => source_inj h (congrArg Prod.fst q))]
  simp [Src]

def target : Fin t ⊕ Extra t ell → ℕ
  | .inl y => 2*y.val+2
  | .inr (.inl i) => 2*i.val+1
  | .inr (.inr z) => 2*t+2+z.val

theorem target_inj (t ell : ℕ) : Injective (target (t := t) (ell := ell)) := by
  rintro (a|a|a) (b|b|b) p <;> simp only [target,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Fin.ext_iff] at p ⊢ <;> omega

theorem target_bounds (z : Fin t ⊕ Extra t ell) : 0 < target z ∧ target z ≤ 2*t+1+ell := by
  rcases z with y|i|z <;> simp only [target] <;> omega

theorem target_exists (t ell y : ℕ) (a : 0 < y) (b : y ≤ 2*t+1+ell) :
    ∃ z : Fin t ⊕ Extra t ell, target z = y := by
  by_cases q : 2*t+1 < y
  · exact ⟨.inr (.inr ⟨y-(2*t+2),by omega⟩),by simp only [target]; omega⟩
  by_cases e : y % 2 = 0
  · exact ⟨.inl ⟨y/2-1,by omega⟩,by simp only [target]; omega⟩
  exact ⟨.inr (.inl ⟨y/2,by omega⟩),by simp only [target]; omega⟩

theorem allowed_iff (h : Bool) (i : Src t) (x : Extra t ell) :
    allowed t ell h i x ↔ target (.inr x) ≠ source h i := by
  rcases x with j|z <;> unfold allowed source <;> split_ifs <;>
    simp only [target,ne_eq,Sum.inl.injEq,reduceCtorEq] <;> grind


theorem target_legal (h : Bool) (f : Edges t (Extra t ell)) :
    Legal (allowed t ell h) f ↔ ValidTargets t t (2*t+1+ell) h (target ∘ f) := by
  constructor
  · rintro ⟨c,b⟩
    constructor
    · intro i
      refine ⟨(target_bounds (f i)).1,(target_bounds (f i)).2,?_⟩
      simp only [comp_apply]
      cases p : f i with
      | inl y => simp only [target,source]; split_ifs <;> omega
      | inr x => exact (allowed_iff h i x).mp (b i x p)
    intro y
    obtain ⟨i,p⟩ := c y
    exact ⟨i,by simp [p,target]⟩
  rintro ⟨b,c⟩
  constructor
  · intro y
    obtain ⟨i,p⟩ := c y
    exact ⟨i,target_inj t ell p⟩
  intro i x p
  apply (allowed_iff h i x).mpr
  rw [← p]
  exact (b i).2.2

def oddLabels (t ell : ℕ) : Graphs t ell ≃ Assign t t (2*t+1+ell) := by
  apply Equiv.sigmaCongrRight
  intro h
  refine Equiv.ofBijective (fun f => ⟨target ∘ f.val,(target_legal h f.val).mp f.property⟩) ⟨?_,?_⟩
  · intro f g p
    exact Subtype.ext (funext fun i => target_inj t ell (congrFun (congrArg Subtype.val p) i))
  rintro ⟨f,l⟩
  choose g hg using fun i => target_exists t ell (f i) (l.1 i).1 (l.1 i).2.1
  have q : target ∘ g = f := funext hg
  exact ⟨⟨g,(target_legal h g).mpr (q.symm ▸ l)⟩,Subtype.ext q⟩

def oddTrades (t ell : ℕ) : Graphs t ell ≃ {E // Critical t t (2*t+1+ell) E} :=
  (oddLabels t ell).trans (sets _ _ _)

theorem oddTradeCount (t ell : ℕ) : Nat.card {E // Critical t t (2*t+1+ell) E} =
    (3*t^2+3*t+1+2*ell*(t+1))*t.factorial := by
  rw [← Nat.card_congr (oddTrades t ell),Nat.card_eq_fintype_card,labeledOdd]


def evenTargets (e : Equiv.Perm (Src t)) (i : Src t) := 2*(e i).val+2

theorem evenValid (h : Bool) (ell : ℕ) (e : Equiv.Perm (Src t)) :
    ValidTargets t (t+1) (2*t+2+ell) h (evenTargets e) := by
  constructor
  · intro i
    have v := (e i).isLt
    unfold evenTargets source
    split_ifs <;> omega
  intro y
  exact ⟨e.symm y,by simp [evenTargets]⟩

def evenLabels (t ell : ℕ) : Even t ≃ Assign t (t+1) (2*t+2+ell) := by
  refine Equiv.ofBijective
    (fun w => ⟨w.1,evenTargets w.2,evenValid w.1 ell w.2⟩) ⟨?_,?_⟩
  · rintro ⟨h,e⟩ ⟨k,g⟩ p
    have q : h = k := congrArg Sigma.fst p
    subst k
    have fg : evenTargets e = evenTargets g := by simpa using p
    have eq : e = g := by
      ext i
      have z := congrFun fg i
      unfold evenTargets at z
      omega
    subst g
    rfl
  rintro ⟨h,f,l⟩
  choose g hg using l.2
  have inj : Injective g := by
    intro i j p
    have q := hg i
    rw [p,hg j] at q
    apply Fin.ext
    omega
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩)
  have eq : evenTargets e.symm = f := by
    funext i
    have p : f (e (e.symm i)) = 2*(e.symm i).val+2 := hg _
    simpa [evenTargets] using p.symm
  refine ⟨(h,e.symm),?_⟩
  exact congrArg (Sigma.mk h) (Subtype.ext eq)

def evenTrades (t ell : ℕ) : Even t ≃ {E // Critical t (t+1) (2*t+2+ell) E} :=
  (evenLabels t ell).trans (sets _ _ _)

theorem evenTradeCount (t ell : ℕ) : Nat.card {E // Critical t (t+1) (2*t+2+ell) E} =
    2*(t+1).factorial := by
  rw [← Nat.card_congr (evenTrades t ell),Nat.card_eq_fintype_card,evenCount]

end
end MSS.Incidence

#check MSS.Incidence.tradeCount
#print axioms MSS.Incidence.tradeCount
#check MSS.Incidence.oddTrades
#print axioms MSS.Incidence.oddTrades
#check MSS.Incidence.oddTradeCount
#print axioms MSS.Incidence.oddTradeCount
#check MSS.Incidence.evenTrades
#print axioms MSS.Incidence.evenTrades
#check MSS.Incidence.evenTradeCount
#print axioms MSS.Incidence.evenTradeCount
