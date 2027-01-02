module

public import Formalized.P0025.Dichotomy.Defs

/-!
# P0025: the axioms of `PA⁻` as sentences

We write the axioms of `PA⁻` as sentences of the language `{0, S, +, ·, <}` (`P0025.paAxiom`). They
belong to the theory `∀E₁(ℕ)` (`P0025.paAxiom_mem`), and a structure in which they are true is a
model of `PA⁻` (`P0025.isModelPAMinus_of_axioms`). In particular, every model of the theory `∀E₁(ℕ)`
is a model of `PA⁻` (`P0025.isModelPAMinus_of_trueForallE₁`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

open Question

variable {M : Type u} [lang.Structure M]

theorem funMap_two (f : lang.Functions 2) (v : Fin 2 → M) : funMap f v = funMap f ![v 0, v 1] :=
  congrArg (funMap f) (funext fun i => by fin_cases i <;> rfl)

theorem funMap_one (f : lang.Functions 1) (v : Fin 1 → M) : funMap f v = funMap f ![v 0] :=
  congrArg (funMap f) (funext fun i => by fin_cases i; rfl)

theorem funMap_zero' (f : lang.Functions 0) (v : Fin 0 → M) : funMap f v = funMap f ![] :=
  congrArg (funMap f) (Subsingleton.elim _ _)

theorem relMap_two (r : lang.Relations 2) (v : Fin 2 → M) : RelMap r v ↔ RelMap r ![v 0, v 1] :=
  iff_of_eq (congrArg (RelMap r) (funext fun i => by fin_cases i <;> rfl))

/-- The formula `s < t`. -/
abbrev ltF {n : ℕ} (s t : lang.Term (Empty ⊕ Fin n)) : lang.BoundedFormula Empty n :=
  .rel ltSymb ![s, t]

/-- The term `s + t`. -/
abbrev addT {n : ℕ} (s t : lang.Term (Empty ⊕ Fin n)) : lang.Term (Empty ⊕ Fin n) :=
  .func addSymb ![s, t]

/-- The term `s · t`. -/
abbrev mulT {n : ℕ} (s t : lang.Term (Empty ⊕ Fin n)) : lang.Term (Empty ⊕ Fin n) :=
  .func mulSymb ![s, t]

/-- The term `S(t)`. -/
abbrev succT {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) : lang.Term (Empty ⊕ Fin n) :=
  .func succSymb ![t]

/-- The term `0`. -/
abbrev zeroT {n : ℕ} : lang.Term (Empty ⊕ Fin n) := .func zeroSymb ![]

/-- The variable with the number `i`. -/
abbrev x' {n : ℕ} (i : Fin n) : lang.Term (Empty ⊕ Fin n) := .var (.inr i)

theorem isQF_eq {n : ℕ} (s t : lang.Term (Empty ⊕ Fin n)) :
    (BoundedFormula.equal s t).IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF

theorem isQF_ltF {n : ℕ} (s t : lang.Term (Empty ⊕ Fin n)) : (ltF s t).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

/-- A formula together with the number of its free variables. -/
abbrev AxiomFml : Type := Σ n : ℕ, lang.BoundedFormula Empty n

/-- The axioms of `PA⁻`, with the numbers `0, …, 17`. The universal quantifiers in front of the
formulas are omitted. -/
def paAxiom : ℕ → AxiomFml
  | 0 => ⟨3, .equal (addT (addT (x' 0) (x' 1)) (x' 2)) (addT (x' 0) (addT (x' 1) (x' 2)))⟩
  | 1 => ⟨2, .equal (addT (x' 0) (x' 1)) (addT (x' 1) (x' 0))⟩
  | 2 => ⟨3, .equal (mulT (mulT (x' 0) (x' 1)) (x' 2)) (mulT (x' 0) (mulT (x' 1) (x' 2)))⟩
  | 3 => ⟨2, .equal (mulT (x' 0) (x' 1)) (mulT (x' 1) (x' 0))⟩
  | 4 => ⟨3, .equal (mulT (x' 0) (addT (x' 1) (x' 2)))
      (addT (mulT (x' 0) (x' 1)) (mulT (x' 0) (x' 2)))⟩
  | 5 => ⟨1, .equal (addT (x' 0) zeroT) (x' 0)⟩
  | 6 => ⟨1, .equal (mulT (x' 0) zeroT) zeroT⟩
  | 7 => ⟨1, .equal (mulT (x' 0) (succT zeroT)) (x' 0)⟩
  | 8 => ⟨1, .equal (succT (x' 0)) (addT (x' 0) (succT zeroT))⟩
  | 9 => ⟨1, (ltF (x' 0) (x' 0)).not⟩
  | 10 => ⟨3, (ltF (x' 0) (x' 1)).imp ((ltF (x' 1) (x' 2)).imp (ltF (x' 0) (x' 2)))⟩
  | 11 => ⟨2, (ltF (x' 0) (x' 1)).not.imp
      ((BoundedFormula.equal (x' 0) (x' 1)).not.imp (ltF (x' 1) (x' 0)))⟩
  | 12 => ⟨3, (ltF (x' 0) (x' 1)).imp (ltF (addT (x' 0) (x' 2)) (addT (x' 1) (x' 2)))⟩
  | 13 => ⟨3, (ltF zeroT (x' 2)).imp ((ltF (x' 0) (x' 1)).imp
      (ltF (mulT (x' 0) (x' 2)) (mulT (x' 1) (x' 2))))⟩
  | 14 => ⟨2, exLt (succT (x' 1)) ((ltF (x' 0) (x' 1)).imp (.equal (addT (x' 0) (x' 2)) (x' 1)))⟩
  | 15 => ⟨1, (ltF zeroT (x' 0)).not.imp (.equal zeroT (x' 0))⟩
  | 16 => ⟨1, (ltF zeroT (x' 0)).imp ((ltF (succT zeroT) (x' 0)).not.imp
      (.equal (succT zeroT) (x' 0)))⟩
  | _ => ⟨0, ltF zeroT (succT zeroT)⟩

/-- The axioms of `PA⁻` as sentences. -/
def paSentence (i : ℕ) : lang.Sentence := (paAxiom i).2.alls

/-- The axioms of `PA⁻` are true `∀E₁` sentences. -/
theorem paAxiom_mem (i : ℕ) : paSentence i ∈ Question.trueForallE₁ := by
  have qf {n : ℕ} {φ : lang.BoundedFormula Empty n} (hφ : φ.IsQF)
      (h : ∀ xs : Fin n → ℕ, φ.Realize default xs) : φ.alls ∈ Question.trueForallE₁ :=
    ⟨BoundedFormula.realize_alls.2 fun xs => by convert h xs, n, φ, .of_isQF hφ, rfl⟩
  match i with
  | 0 => exact qf (isQF_eq _ _) fun xs => Nat.add_assoc _ _ _
  | 1 => exact qf (isQF_eq _ _) fun xs => Nat.add_comm _ _
  | 2 => exact qf (isQF_eq _ _) fun xs => Nat.mul_assoc _ _ _
  | 3 => exact qf (isQF_eq _ _) fun xs => Nat.mul_comm _ _
  | 4 => exact qf (isQF_eq _ _) fun xs => Nat.mul_add _ _ _
  | 5 => exact qf (isQF_eq _ _) fun xs => Nat.add_zero _
  | 6 => exact qf (isQF_eq _ _) fun xs => Nat.mul_zero _
  | 7 => exact qf (isQF_eq _ _) fun xs => Nat.mul_one _
  | 8 => exact qf (isQF_eq _ _) fun xs => rfl
  | 9 =>
    exact qf (isQF_ltF _ _).not (by
      intro (xs : Fin 1 → ℕ)
      exact (show ¬ xs 0 < xs 0 from Nat.lt_irrefl _))
  | 10 =>
    exact qf ((isQF_ltF _ _).imp ((isQF_ltF _ _).imp (isQF_ltF _ _)))
      (by
        intro (xs : Fin 3 → ℕ)
        exact (show xs 0 < xs 1 → xs 1 < xs 2 → xs 0 < xs 2 from Nat.lt_trans))
  | 11 =>
    exact qf ((isQF_ltF _ _).not.imp ((isQF_eq _ _).not.imp (isQF_ltF _ _)))
      (by
        intro (xs : Fin 2 → ℕ)
        exact (show ¬ xs 0 < xs 1 → ¬ xs 0 = xs 1 → xs 1 < xs 0 from fun h h' =>
        (Nat.lt_or_gt_of_ne h').resolve_left h))
  | 12 =>
    exact qf ((isQF_ltF _ _).imp (isQF_ltF _ _))
      (by
        intro (xs : Fin 3 → ℕ)
        exact (show xs 0 < xs 1 → xs 0 + xs 2 < xs 1 + xs 2 from fun h =>
        Nat.add_lt_add_right h _))
  | 13 =>
    exact qf ((isQF_ltF _ _).imp ((isQF_ltF _ _).imp (isQF_ltF _ _)))
      (by
        intro (xs : Fin 3 → ℕ)
        exact (show 0 < xs 2 → xs 0 < xs 1 → xs 0 * xs 2 < xs 1 * xs 2 from
        fun h h' => Nat.mul_lt_mul_of_pos_right h' h))
  | 14 =>
    refine ⟨BoundedFormula.realize_alls.2 fun (xs : Fin 2 → ℕ) => (realize_exLt _ _ _ _).2
      ⟨xs 1 - xs 0, ?_, fun h => ?_⟩, 2, _, .exLt _ (.of_isQF ((isQF_ltF _ _).imp (isQF_eq _ _))),
        rfl⟩
    · exact Nat.lt_succ_of_le (Nat.sub_le _ _)
    · exact Nat.add_sub_cancel' (Nat.le_of_lt h)
  | 15 =>
    exact qf ((isQF_ltF _ _).not.imp (isQF_eq _ _))
      (by intro (xs : Fin 1 → ℕ); exact (show ¬ 0 < xs 0 → 0 = xs 0 from fun h =>
        (Nat.eq_zero_of_not_pos h).symm))
  | 16 =>
    exact qf ((isQF_ltF _ _).imp ((isQF_ltF _ _).not.imp (isQF_eq _ _)))
      (by intro (xs : Fin 1 → ℕ); exact (show 0 < xs 0 → ¬ 1 < xs 0 → 1 = xs 0 from fun h h' =>
        Nat.le_antisymm h (Nat.le_of_not_lt h')))
  | _ + 17 => exact qf (isQF_ltF _ _) fun xs => Nat.zero_lt_one

/-- A structure in which the axioms of `PA⁻` are true is a model of `PA⁻`. -/
theorem isModelPAMinus_of_axioms (hM : ∀ i, M ⊨ paSentence i) : IsModelPAMinus M := by
  have key (i : ℕ) {n : ℕ} {φ : lang.BoundedFormula Empty n} (hi : paAxiom i = ⟨n, φ⟩)
      (xs : Fin n → M) : φ.Realize default xs := by
    have h := hM i
    rw [paSentence, hi] at h
    exact BoundedFormula.realize_alls.1 h xs
  exact
  { add_assoc x y z := by
      have h := key 0 rfl ![x, y, z]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two] using h
    add_comm x y := by
      have h := key 1 rfl ![x, y]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two] using h
    mul_assoc x y z := by
      have h := key 2 rfl ![x, y, z]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two] using h
    mul_comm x y := by
      have h := key 3 rfl ![x, y]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two] using h
    mul_add x y z := by
      have h := key 4 rfl ![x, y, z]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two] using h
    add_zero x := by
      have h := key 5 rfl ![x]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two, funMap_zero'] using h
    mul_zero x := by
      have h := key 6 rfl ![x]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two, funMap_zero'] using h
    mul_one x := by
      have h := key 7 rfl ![x]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two, funMap_one,
        funMap_zero'] using h
    succ_eq x := by
      have h := key 8 rfl ![x]
      simpa [BoundedFormula.Realize, Term.realize, funMap_two, funMap_one,
        funMap_zero'] using h
    lt_irrefl x := by
      have h := key 9 rfl ![x]
      simpa [BoundedFormula.Realize, Term.realize, relMap_two] using h
    lt_trans x y z := by
      have h := key 10 rfl ![x, y, z]
      simpa [BoundedFormula.Realize, Term.realize, relMap_two] using h
    lt_trichotomy x y := by
      have h := key 11 rfl ![x, y]
      have h : ¬ x <ₘ y → ¬ x = y → y <ₘ x := by
        simpa [BoundedFormula.Realize, Term.realize, relMap_two] using h
      tauto
    add_lt_add x y z := by
      have h := key 12 rfl ![x, y, z]
      simpa [BoundedFormula.Realize, Term.realize, relMap_two, funMap_two] using h
    mul_lt_mul x y z := by
      have h := key 13 rfl ![x, y, z]
      simpa [BoundedFormula.Realize, Term.realize, relMap_two, funMap_two,
        funMap_zero'] using h
    exists_add_eq x y := by
      obtain ⟨z, _, hz⟩ := (realize_exLt _ _ _ _).1 (key 14 rfl ![x, y])
      refine fun hxy => ⟨z, ?_⟩
      have h₁ : (Fin.snoc ![x, y] z : Fin 3 → M) = ![x, y, z] := by
        funext i; fin_cases i <;> rfl
      have h₂ : x <ₘ y → x +ₘ z = y := by
        simpa [BoundedFormula.Realize, Term.realize, relMap_two, funMap_two, h₁] using hz
      exact h₂ hxy
    zero_le x := by
      have h := key 15 rfl ![x]
      have h : ¬ opZero M <ₘ x → opZero M = x := by
        simpa [BoundedFormula.Realize, Term.realize, relMap_two, funMap_zero'] using h
      tauto
    zero_lt_one := by
      have h := key 17 rfl ![]
      simpa [BoundedFormula.Realize, Term.realize, relMap_two, funMap_one,
        funMap_zero'] using h
    one_le x := by
      have h := key 16 rfl ![x]
      have h : opZero M <ₘ x → ¬ opSucc (opZero M) <ₘ x → opSucc (opZero M) = x := by
        simpa [BoundedFormula.Realize, Term.realize, relMap_two, funMap_one,
          funMap_zero'] using h
      tauto }

/-- The models of `∀E₁(ℕ)` are models of `PA⁻`. -/
theorem isModelPAMinus_of_trueForallE₁ (hM : M ⊨ Question.trueForallE₁) : IsModelPAMinus M :=
  isModelPAMinus_of_axioms fun i => hM.realize_of_mem _ (paAxiom_mem i)

end P0025
