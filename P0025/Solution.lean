module

public import Formalized.P0025.MainTheorems

/-!
# The theory `∀E₁(ℕ)` has no nonstandard computable model

The theorems of `P0025.Challenge` with their proofs. The definition of computable models is repeated
here. The other definitions come from `Formalized.P0025.Language`,
`Formalized.P0025.Dichotomy.Defs` and `Formalized.P0025`, and most of the proofs from
`Formalized.P0025.MainTheorems`. The comparison of the two files checks that the definitions are the
same as in `P0025.Challenge`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

open Question

/-- The model `M` is **computable** (or *recursive*): its elements can be numbered by a bijection
`e` with `ℕ` in such a way that the successor function, the addition and the multiplication of `M`
become computable functions on `ℕ`, and the order becomes a decidable relation on `ℕ`. (P. D'Aquino,
Definition 1.1, for the addition and the multiplication.) -/
def IsComputable (M : Type) [lang.Structure M] : Prop :=
  ∃ e : M ≃ ℕ,
    (Computable fun m : ℕ => e (opSucc (e.symm m))) ∧
    (Computable₂ fun m n : ℕ => e (e.symm m +ₘ e.symm n)) ∧
    (Computable₂ fun m n : ℕ => e (e.symm m ·ₘ e.symm n)) ∧
    ComputablePred fun p : ℕ × ℕ => e.symm p.1 <ₘ e.symm p.2

/-! ### Theorems 1.2 and 1.3, and Corollaries 1.4 and 1.5 -/

theorem exists_formula_dichotomy : ∃ Φ : lang.BoundedFormula Empty 1, IsDelta0 Φ ∧
    ∀ (M : Type u) [lang.Structure M], IsModelPAMinus M → IsNonstandard M →
      Xor (HasPASegment M) (DefinesStandard Φ M) :=
  ⟨phi, isDelta0_phi, fun M _ hM h => dichotomy M hM h⟩

theorem exists_sentence_hasPASegment : ∃ τ ∈ Question.trueForallE₁,
    ∀ (M : Type u) [lang.Structure M], IsModelPAMinus M → M ⊨ τ → IsNonstandard M →
      HasPASegment M :=
  ⟨tau, tau_mem, fun M _ hM hτ h => hasPASegment_of_models_tau M hM hτ h⟩

theorem hasPASegment_of_models_trueForallE₁ (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) (h : IsNonstandard M) : HasPASegment M :=
  hasPASegment_of_trueForallE₁ M hM h

theorem not_exists_nonstandard_computable_model :
    ¬ ∃ (M : Type) (_ : lang.Structure M),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ IsComputable M := by
  rintro ⟨M, _, hM, h, e, -, hadd, -⟩
  exact (not_computable_of_hasPASegment (isModelPAMinus_of_trueForallE₁ hM)
    (hasPASegment_of_trueForallE₁ M hM h) e).1 hadd

theorem hasPASegment_of_models_IE₁Minus (M : Type u) [lang.Structure M]
    (hM : IsModelIE₁Minus M) (h : IsNonstandard M) : HasPASegment M :=
  hasPASegment_of_isModelIE₁Minus M hM h

theorem not_exists_nonstandard_computable_model_IE₁Minus :
    ¬ ∃ (M : Type) (_ : lang.Structure M),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ IsComputable M := by
  rintro ⟨M, _, hM, h, e, -, hadd, -⟩
  exact (not_computable_of_hasPASegment hM.paMinus (hasPASegment_of_isModelIE₁Minus M hM h) e).1 hadd

theorem tfae_oracle_trueForallE₁ (B : Set ℕ) : List.TFAE [
    IsPADegreeOver B haltingSet,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ AddComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ MulComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ ComputableFrom e B] :=
  tfae_isPADegreeOver B

theorem tfae_oracle_IE₁Minus (B : Set ℕ) : List.TFAE [
    IsPADegree B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ AddComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ MulComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ ComputableFrom e B] :=
  tfae_isPADegree B

/-! ### Checks of the definitions -/

section Nat

variable {M : Type u} [PAMinus M]

/-- The natural numbers as a substructure of a model of `PA⁻`. -/
def natEmbedding (M : Type u) [PAMinus M] : @Language.Embedding lang ℕ M _ (lstr M) :=
  let _ := lstr M
  { toFun := Nat.cast
    inj' := Nat.cast_injective
    map_fun' := fun f x => by
      cases f
      exacts [Nat.cast_zero, Nat.cast_succ _, Nat.cast_add _ _, Nat.cast_mul _ _]
    map_rel' := fun r x => by
      cases r
      exact Nat.cast_lt }

/-- Bounded existential formulas have the same truth values in `ℕ` and in `M` for natural
numbers. -/
theorem realize_natCast {n : ℕ} {φ : lang.BoundedFormula Empty n} (hφ : Question.IsE₁ φ) :
    ∀ v : Fin n → ℕ, @BoundedFormula.Realize lang M (lstr M) Empty n φ default
      (fun i => (v i : M)) ↔ φ.Realize default v := by
  let _ := lstr M
  have hd : natEmbedding M ∘ (default : Empty → ℕ) = default := Subsingleton.elim _ _
  induction hφ with
  | of_isQF h =>
    intro v
    rw [← hd]
    exact h.realize_embedding (natEmbedding M)
  | @exLt n t φ _ ih =>
    intro v
    have ht : t.realize (Sum.elim default fun i => (v i : M)) =
        ((t.realize (Sum.elim default v) : ℕ) : M) := by
      have h₁ := HomClass.realize_term (natEmbedding M) (t := t) (v := Sum.elim default v)
      rw [Sum.comp_elim, hd] at h₁
      exact h₁
    rw [realize_exLt', realize_exLt, ht]
    have hs (x : ℕ) : (Fin.snoc (fun i => (v i : M)) (x : M) : Fin (n + 1) → M) =
        fun i => ((Fin.snoc v x : Fin (n + 1) → ℕ) i : M) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨x, _, rfl⟩ := exists_natCast_of_le hx.le
      exact ⟨x, Nat.cast_lt.1 hx, (ih _).1 (hs x ▸ h)⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, Nat.cast_lt.2 hx, hs x ▸ (ih _).2 h⟩

end Nat

theorem isNonstandard_iff_isEmpty_equiv {M : Type u} [lang.Structure M] (hM : IsModelPAMinus M) :
    IsNonstandard M ↔ IsEmpty (ℕ ≃[lang] M) := by
  obtain ⟨i, rfl⟩ := exists_paMinus hM
  let _ := lstr M
  refine ⟨fun h => ⟨fun e => ?_⟩, fun h => (isNonstandard_iff M).2
    (exists_nonstandard_of_isEmpty_equiv h)⟩
  obtain ⟨x, hx⟩ := h
  have h₁ (n : ℕ) : num M n = e n := by
    induction n with
    | zero =>
      exact (congrArg (funMap zeroSymb) (Subsingleton.elim _ _)).trans
        (e.map_fun zeroSymb ![]).symm
    | succ n ih =>
      refine (congrArg (funMap succSymb) (funext fun i => ?_)).trans (e.map_fun succSymb ![n]).symm
      fin_cases i
      exact ih
  exact hx ⟨e.symm x, (h₁ _).trans (e.apply_symm_apply x)⟩

theorem isModelIE₁Minus_of_models_trueForallE₁ (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) : IsModelIE₁Minus M := by
  refine ⟨isModelPAMinus_of_trueForallE₁ hM, fun φ hφ a h0 hs y => ?_⟩
  obtain ⟨i, rfl⟩ := exists_paMinus (isModelPAMinus_of_trueForallE₁ hM)
  let _ := lstr M
  have hsnoc (x : M) : (Fin.snoc a x : Fin (0 + 1) → M) = fun _ => x := by
    funext i
    fin_cases i
    rfl
  simp only [hsnoc] at h0 hs ⊢
  -- the formula is true for all standard elements
  have h₁ (k : ℕ) : φ.Realize default fun _ => (k : M) := by
    induction k with
    | zero => exact (Nat.cast_zero (R := M)).symm ▸ h0
    | succ k ih => exact (Nat.cast_succ (R := M) k).symm ▸ hs k ih
  -- so it is true for all natural numbers
  have h₂ : φ.alls ∈ Question.trueForallE₁ := by
    refine ⟨BoundedFormula.realize_alls.2 fun v => ?_, 1, φ, hφ, rfl⟩
    have h₃ : (fun i => (v i : M)) = fun _ => (v 0 : M) :=
      funext fun i => by fin_cases i; rfl
    convert (realize_natCast hφ v).1 (h₃ ▸ h₁ (v 0))
  convert BoundedFormula.realize_alls.1 (hM.realize_of_mem _ h₂) fun _ => y

theorem exists_nonstandard_model_equiv_nat :
    ∃ (M : Type) (_ : lang.Structure M),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ Nonempty (M ≃ ℕ) := by
  obtain ⟨M, i, h₁, h₂, h₃⟩ := exists_nonstandard_model
  exact ⟨M, i, h₂, (isNonstandard_iff_isEmpty_equiv (isModelPAMinus_of_trueForallE₁ h₂)).2 h₃, h₁⟩

/-! ### The halting problem, Corollary 1.6, Theorem 1.7 and Proposition 2.3 -/

theorem haltingSet_turingReducible_add_and_mul {M : Type} [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) (h : IsNonstandard M) (e : M ≃ ℕ) :
    TuringReducible (haltingSet.indicator 1 : ℕ → ℕ)
        (fun n => e (e.symm n.unpair.1 +ₘ e.symm n.unpair.2) : ℕ → ℕ) ∧
      TuringReducible (haltingSet.indicator 1 : ℕ → ℕ)
        (fun n => e (e.symm n.unpair.1 ·ₘ e.symm n.unpair.2) : ℕ → ℕ) :=
  have h' := (isNonstandard_iff_isEmpty_equiv (isModelPAMinus_of_trueForallE₁ hM)).1 h
  ⟨haltingSet_turingReducible_add hM h' e, haltingSet_turingReducible_mul hM h' e⟩

/-- The structure `(M, +)`: the symbol `+` has the same meaning as in `M`. -/
@[instance_reducible]
def additiveStructure (M : Type u) [lang.Structure M] : addLang.Structure M where
  funMap
    | .add, v => funMap addSymb v

theorem additiveStructure_eq (M : Type u) [lang.Structure M] :
    additiveStructure M = addStructure M := by
  refine Language.Structure.ext ?_ ?_
  · funext n f v
    cases f
    exact funMap_two addSymb v
  · funext n r
    exact r.elim

theorem isRecursivelySaturated_add (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁ ∨ IsModelIE₁Minus M) (h : IsNonstandard M) :
    @IsRecursivelySaturated M (additiveStructure M) := by
  rw [additiveStructure_eq]
  exact hM.elim (fun hM => isRecursivelySaturated_of_trueForallE₁ M hM h)
    fun hM => isRecursivelySaturated_of_isModelIE₁Minus M hM h

theorem exists_E₁_function : ∃ (γ : ℝ) (g : ℕ → ℕ) (C : ℝ), 0 < γ ∧
    (∃ φ : lang.BoundedFormula Empty 2, Question.IsE₁ φ ∧
      ∀ x u : ℕ, φ.Realize default ![x, u] ↔ u = g x) ∧
    ∀ x : ℕ, 1 ≤ x → |(g x : ℝ) - γ * √(Real.log x)| ≤ C :=
  exists_slow_function

theorem not_computable_add_and_mul {M : Type} [lang.Structure M] (hM : IsModelPAMinus M)
    (h : HasPASegment M) (e : M ≃ ℕ) :
    ¬ (Computable₂ fun m n : ℕ => e (e.symm m +ₘ e.symm n)) ∧
      ¬ (Computable₂ fun m n : ℕ => e (e.symm m ·ₘ e.symm n)) :=
  not_computable_of_hasPASegment hM h e

end P0025
