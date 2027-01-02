module

public import Formalized.P0025.Degrees.Constants

/-!
# P0025: the models of the theory with constants for definable elements

Let `N` be a structure for the language `{0, S, +, ·, <, c₀, c₁, …}`. We write `con N k` for the
value of the constant `cₖ`. If the theory `P0025.defTheory` is true in `N`, then `N` is a model of
`PA⁻`, the element `con N 0` is larger than all standard elements, and `con N (p + 1)` is the
smallest `y` with `φ(con N 0, y)`, for all formulas `φ` with the code `p` for which there is such a
`y` (`P0025.defTheory_consequences`). We also show that the theory is satisfiable
(`P0025.isSatisfiable_defTheory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

open Question

section Semantics

variable (N : Type) [langC.Structure N]

/-- The structure for the language `{0, S, +, ·, <}`. -/
abbrev baseStr : lang.Structure N := liftC.reduct N

/-- The value of the constant `cₖ`. -/
def con (k : ℕ) : N := funMap (L := langC) (CFunc.const k) ![]

variable {N}

theorem realize_cT {n : ℕ} (k : ℕ) (v : Empty ⊕ Fin n → N) : (cT k).realize v = con N k :=
  congrArg (funMap (L := langC) (CFunc.const k)) (Subsingleton.elim _ _)

theorem realize_numT {n : ℕ} (k : ℕ) (v : Empty ⊕ Fin n → N) :
    (numT k).realize v = @num N (baseStr N) k := by
  induction k with
  | zero => exact congrArg (funMap (L := langC) (CFunc.base Func.zero)) (Subsingleton.elim _ _)
  | succ k ih =>
    change funMap (L := langC) (CFunc.base Func.succ) (fun i => (![numT k] i).realize v) = _
    have h : (fun i => (![numT (n := n) k] i).realize v) = ![(numT (n := n) k).realize v] := by
      funext i; fin_cases i; rfl
    rw [h, ih]
    rfl

theorem realize_lift {n : ℕ} (φ : lang.BoundedFormula Empty n) (xs : Fin n → N) :
    (liftC.onBoundedFormula φ).Realize default xs ↔
      @BoundedFormula.Realize lang N (baseStr N) Empty n φ default xs :=
  let _ := baseStr N
  LHom.realize_onBoundedFormula liftC φ

theorem realize_ltC {n : ℕ} (s t : langC.Term (Empty ⊕ Fin n)) (xs : Fin n → N) :
    (ltC s t).Realize default xs ↔ @opLt N (baseStr N) (s.realize (Sum.elim default xs))
      (t.realize (Sum.elim default xs)) := by
  change RelMap (L := langC) Rel.lt (fun i => (![s, t] i).realize (Sum.elim default xs)) ↔ _
  have h : (fun i => (![s, t] i).realize (Sum.elim default xs)) =
      ![s.realize (Sum.elim default xs), t.realize (Sum.elim default xs)] := by
    funext i; fin_cases i <;> rfl
  rw [h]
  rfl

omit [langC.Structure N] in
theorem snoc_snoc (x y : N) :
    (Fin.snoc (Fin.snoc (default : Fin 0 → N) x : Fin 1 → N) y : Fin 2 → N) = ![x, y] := by
  funext i
  fin_cases i <;> rfl

theorem models_axLarge {k : ℕ} :
    N ⊨ axLarge k ↔ @opLt N (baseStr N) (@num N (baseStr N) k) (con N 0) := by
  refine (realize_ltC _ _ _).trans ?_
  rw [realize_numT, realize_cT]

theorem models_axHolds {p : ℕ} {φ : langC.BoundedFormula Empty 2} : N ⊨ axHolds p φ ↔
    ((∃ y, φ.Realize default ![con N 0, y]) → φ.Realize default ![con N 0, con N (p + 1)]) := by
  have h : N ⊨ axHolds p φ ↔ ∀ x : N, x = con N 0 → (∃ y, φ.Realize default ![x, y]) →
      ∀ y, y = con N (p + 1) → φ.Realize default ![x, y] := by
    refine forall_congr' fun x => imp_congr ?_ (imp_congr ?_ (forall_congr' fun y =>
      imp_congr ?_ ?_))
    · change x = (cT 0).realize _ ↔ _
      rw [realize_cT]
    · refine BoundedFormula.realize_ex.trans (exists_congr fun y => ?_)
      rw [snoc_snoc]
    · change y = (cT (p + 1)).realize _ ↔ _
      rw [realize_cT]
    · rw [snoc_snoc]
  rw [h]
  exact ⟨fun h h' => h _ rfl h' _ rfl, fun h x hx h' y hy => by subst hx hy; exact h h'⟩

theorem models_axLeast {p : ℕ} {φ : langC.BoundedFormula Empty 2} : N ⊨ axLeast p φ ↔
    ∀ y, @opLt N (baseStr N) y (con N (p + 1)) → ¬ φ.Realize default ![con N 0, y] := by
  have h : N ⊨ axLeast p φ ↔ ∀ x : N, x = con N 0 → ∀ y,
      @opLt N (baseStr N) y (con N (p + 1)) → ¬ φ.Realize default ![x, y] := by
    refine forall_congr' fun x => imp_congr ?_ (forall_congr' fun y => imp_congr ?_ ?_)
    · change x = (cT 0).realize _ ↔ _
      rw [realize_cT]
    · refine (realize_ltC _ _ _).trans ?_
      rw [realize_cT]
      rfl
    · refine BoundedFormula.realize_not.trans ?_
      rw [snoc_snoc]
  rw [h]
  exact ⟨fun h => h _ rfl, fun h x hx => by subst hx; exact h⟩

theorem models_axZero {p : ℕ} {φ : langC.BoundedFormula Empty 2} : N ⊨ axZero p φ ↔
    ((¬ ∃ y, φ.Realize default ![con N 0, y]) → con N (p + 1) = @opZero N (baseStr N)) := by
  have h : N ⊨ axZero p φ ↔ ∀ x : N, x = con N 0 → (¬ ∃ y, φ.Realize default ![x, y]) →
      con N (p + 1) = @opZero N (baseStr N) := by
    refine forall_congr' fun x => imp_congr ?_ (imp_congr ?_ ?_)
    · change x = (cT 0).realize _ ↔ _
      rw [realize_cT]
    · refine BoundedFormula.realize_not.trans (not_congr (BoundedFormula.realize_ex.trans
        (exists_congr fun y => ?_)))
      rw [snoc_snoc]
    · change (cT (p + 1)).realize _ = (numT 0).realize _ ↔ _
      rw [realize_cT, realize_numT]
      rfl
  rw [h]
  exact ⟨fun h => h _ rfl, fun h x hx => by subst hx; exact h⟩

theorem models_axTrue : N ⊨ axTrue := id

theorem models_lift_iff {σ : lang.Sentence} :
    N ⊨ liftC.onSentence σ ↔ @Sentence.Realize lang N (baseStr N) σ :=
  let _ := baseStr N
  LHom.realize_onSentence N liftC σ

theorem fmlOfCode_encode (φ : lang.BoundedFormula Empty 2)
    (h : isBoundedFormulaCode lang 2 (encodeBoundedFormula φ)) :
    fmlOfCode h = liftC.onBoundedFormula φ :=
  congrArg liftC.onBoundedFormula (encodeBoundedFormula_injective h.choose_spec)

/-- What the theory says about a structure. -/
theorem defTheory_consequences (hN : N ⊨ defTheory) :
    @IsModelPAMinus N (baseStr N) ∧
    (∀ k : ℕ, @opLt N (baseStr N) (@num N (baseStr N) k) (con N 0)) ∧
    (∀ φ : lang.BoundedFormula Empty 2,
      ((∃ y, @BoundedFormula.Realize lang N (baseStr N) _ _ φ default ![con N 0, y]) →
        @BoundedFormula.Realize lang N (baseStr N) _ _ φ default
          ![con N 0, con N (encodeBoundedFormula φ + 1)]) ∧
      ∀ y, @opLt N (baseStr N) y (con N (encodeBoundedFormula φ + 1)) →
        ¬ @BoundedFormula.Realize lang N (baseStr N) _ _ φ default ![con N 0, y]) ∧
    ∀ p : ℕ, con N (p + 1) = @opZero N (baseStr N) ∨ ∃ φ : lang.BoundedFormula Empty 2,
      encodeBoundedFormula φ = p ∧
        ∃ y, @BoundedFormula.Realize lang N (baseStr N) _ _ φ default ![con N 0, y] := by
  have hmem {σ : langC.Sentence} (h : σ ∈ defTheory) : N ⊨ σ := hN.realize_of_mem σ h
  refine ⟨?_, fun k => ?_, fun φ => ⟨fun h => ?_, fun y hy => ?_⟩, fun p => ?_⟩
  · let _ := baseStr N
    exact isModelPAMinus_of_axioms fun i => models_lift_iff.1 (hmem (.inl (.inl ⟨i, rfl⟩)))
  · exact models_axLarge.1 (hmem (.inr ⟨k, rfl⟩))
  · have hp : isBoundedFormulaCode lang 2 (encodeBoundedFormula φ) := ⟨φ, rfl⟩
    have h₁ := hmem (.inl (.inr (.inl ⟨encodeBoundedFormula φ, rfl⟩)))
    rw [defHolds, dite_eq_left hp, models_axHolds, fmlOfCode_encode] at h₁
    simp only [realize_lift] at h₁
    exact h₁ h
  · have hp : isBoundedFormulaCode lang 2 (encodeBoundedFormula φ) := ⟨φ, rfl⟩
    have h₁ := hmem (.inl (.inr (.inr (.inl ⟨encodeBoundedFormula φ, rfl⟩))))
    rw [defLeast, dite_eq_left hp, models_axLeast, fmlOfCode_encode] at h₁
    simp only [realize_lift] at h₁
    exact h₁ y hy
  · have h₁ := hmem (.inl (.inr (.inr (.inr ⟨p, rfl⟩))))
    by_cases hp : isBoundedFormulaCode lang 2 p
    · obtain ⟨φ, rfl⟩ := id hp
      rw [defZero, dite_eq_left hp, models_axZero, fmlOfCode_encode] at h₁
      simp only [realize_lift] at h₁
      by_cases h : ∃ y, @BoundedFormula.Realize lang N (baseStr N) _ _ φ default ![con N 0, y]
      · exact .inr ⟨φ, rfl, h⟩
      · exact .inl (h₁ h)
    · rw [defZero, dite_eq_right hp] at h₁
      have h₂ : (cT (p + 1)).realize (Sum.elim default default : Empty ⊕ Fin 0 → N) =
          (numT 0).realize (Sum.elim default default) := h₁
      rw [realize_cT, realize_numT] at h₂
      exact .inl h₂

end Semantics

/-! ### The theory is satisfiable -/

/-- The empty family of natural numbers. -/
abbrev noV : Empty → ℕ := fun i => i.elim

open Classical in
/-- The values of the constants in `ℕ`, if `c₀ = K`. -/
noncomputable def natCon (K : ℕ) : ℕ → ℕ
  | 0 => K
  | p + 1 =>
    if h : ∃ φ : lang.BoundedFormula Empty 2, encodeBoundedFormula φ = p ∧
        ∃ y, φ.Realize noV ![K, y] then Nat.find h.choose_spec.2 else 0

/-- The structure `ℕ` with the constants. -/
noncomputable abbrev natStr (K : ℕ) : langC.Structure ℕ where
  funMap
    | .base f, v => funMap (L := lang) f v
    | .const k, _ => natCon K k
  RelMap r v := RelMap (L := lang) r v

theorem baseStr_natStr (K : ℕ) : @baseStr ℕ (natStr K) = instStructureNat := by
  refine Language.Structure.ext ?_ ?_
  · funext n f v; rfl
  · funext n r v; rfl

theorem natStr_models (K : ℕ) : let _ := natStr K
    ℕ ⊨ baseTheory ∪ axLarge '' Set.Iio K := by
  classical
  intro _
  have hfind {φ : lang.BoundedFormula Empty 2} (h : ∃ y, φ.Realize noV ![K, y]) :
      φ.Realize noV ![K, natCon K (encodeBoundedFormula φ + 1)] ∧
        ∀ y < natCon K (encodeBoundedFormula φ + 1), ¬ φ.Realize noV ![K, y] := by
    have h₁ : ∃ ψ : lang.BoundedFormula Empty 2, encodeBoundedFormula ψ = encodeBoundedFormula φ ∧
        ∃ y, ψ.Realize noV ![K, y] := ⟨φ, rfl, h⟩
    have h₂ : h₁.choose = φ := encodeBoundedFormula_injective h₁.choose_spec.1
    have h₃ := Nat.find_spec h₁.choose_spec.2
    have h₄ := fun y => Nat.find_min (m := y) h₁.choose_spec.2
    rw [natCon, dite_eq_left h₁]
    generalize Nat.find h₁.choose_spec.2 = m at h₃ h₄ ⊢
    rw [h₂] at h₃ h₄
    exact ⟨h₃, h₄⟩
  have hnone {φ : lang.BoundedFormula Empty 2} (h : ¬ ∃ y, φ.Realize noV ![K, y]) :
      natCon K (encodeBoundedFormula φ + 1) = 0 := by
    rw [natCon, dite_eq_right]
    rintro ⟨ψ, h₁, h₂⟩
    exact h (encodeBoundedFormula_injective h₁ ▸ h₂)
  have hreal {n : ℕ} (φ : lang.BoundedFormula Empty n) (xs : Fin n → ℕ) :
      (liftC.onBoundedFormula φ).Realize (@default (Empty → ℕ) Unique.instInhabited) xs ↔
        φ.Realize noV xs := by
    refine (realize_lift φ xs).trans ?_
    rw [baseStr_natStr, Subsingleton.elim noV (@default (Empty → ℕ) Unique.instInhabited)]
  refine (Theory.model_iff _).2 fun σ hσ => ?_
  rcases hσ with (⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, hk, rfl⟩
  · refine models_lift_iff.2 ?_
    rw [baseStr_natStr]
    exact (paAxiom_mem i).1
  · by_cases hp : isBoundedFormulaCode lang 2 p
    · obtain ⟨φ, rfl⟩ := id hp
      rw [defHolds, dite_eq_left hp, models_axHolds, fmlOfCode_encode]
      simp only [hreal]
      exact fun h => (hfind h).1
    · rw [defHolds, dite_eq_right hp]
      exact models_axTrue
  · by_cases hp : isBoundedFormulaCode lang 2 p
    · obtain ⟨φ, rfl⟩ := id hp
      rw [defLeast, dite_eq_left hp, models_axLeast, fmlOfCode_encode]
      simp only [hreal]
      intro y hy h
      exact (hfind ⟨y, h⟩).2 y hy h
    · rw [defLeast, dite_eq_right hp]
      exact models_axTrue
  · by_cases hp : isBoundedFormulaCode lang 2 p
    · obtain ⟨φ, rfl⟩ := id hp
      rw [defZero, dite_eq_left hp, models_axZero, fmlOfCode_encode]
      simp only [hreal]
      exact fun h => hnone h
    · rw [defZero, dite_eq_right hp]
      change (cT (p + 1)).realize _ = (numT 0).realize _
      rw [realize_cT, realize_numT]
      change natCon K (p + 1) = 0
      rw [natCon, dite_eq_right]
      rintro ⟨φ, h₁, -⟩
      exact hp ⟨φ, h₁⟩
  · refine models_axLarge.2 ?_
    have hnum : ∀ k : ℕ, @num ℕ (@baseStr ℕ (natStr K)) k = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (· + 1) ih
    rw [hnum]
    exact hk

theorem isSatisfiable_defTheory : defTheory.IsSatisfiable := by
  have h₁ : defTheory = ⋃ K : ℕ, (baseTheory ∪ axLarge '' Set.Iio K) := by
    have h₂ : ⋃ K : ℕ, Set.Iio K = Set.univ :=
      Set.iUnion_eq_univ_iff.2 fun k => ⟨k + 1, Nat.lt_succ_self k⟩
    rw [← Set.union_iUnion, ← Set.image_iUnion, h₂, Set.image_univ]
    rfl
  have h₂ : Monotone fun K : ℕ => baseTheory ∪ axLarge '' Set.Iio K := fun K K' h =>
    Set.union_subset_union_right _ (Set.image_mono (Set.Iio_subset_Iio h))
  rw [h₁, Theory.isSatisfiable_directed_union_iff h₂.directed_le]
  intro K
  let _ := natStr K
  have := natStr_models K
  exact ⟨Theory.ModelType.of _ ℕ⟩

end P0025
