module

public import Formalized.Common.PeanoInduction
public import Formalized.Common.PeanoMathlib.Formula

/-!
# Models of Peano arithmetic in Mathlib and in Foundation

* `PA.definable_iff`: a relation on `M` is definable with parameters in the sense of Mathlib if and
  only if it is definable with parameters in the sense of Foundation.
* `PA.models_peano`: a model of Peano arithmetic in the sense of `PA.Model` satisfies the axioms
  `𝗣𝗔` of Foundation.
* `PA.modelOfPeano`: a structure that satisfies the axioms `𝗣𝗔` of Foundation is a model of Peano
  arithmetic in the sense of `PA.Model`, with the same operations and the same relation `<`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open FFL.FirstOrder (Semiterm Semiformula Semisentence Rew Rewriting)
open FFL (ORingStructure)

namespace PA

/-! ### Definable relations -/

section

variable {M : Type*} [ORingStructure M] {k : ℕ}

/-- The notions of a definable relation, with parameters, agree. -/
theorem definable_iff {S : Set (Fin k → M)} :
    (Set.univ : Set M).Definable lang S ↔ (ℒₒᵣ).Definable fun v : Fin k → M => v ∈ S := by
  rw [Set.definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨ψ, rfl⟩ := toFormula_surjective (n := 0) χ
    let ω : Rew ℒₒᵣ ((Set.univ : Set M) ⊕ Fin k) 0 M k :=
      Rew.bind (fun i => i.elim0) (Sum.elim (fun a => .fvar a.1) fun i => .bvar i)
    refine ⟨Rewriting.app ω ψ, fun v => ?_⟩
    refine (Semiformula.eval_rew ω ψ).trans ((realize_toFormula_true ψ _ _).symm.trans ?_)
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize _) ?_ (Subsingleton.elim _ _))
    funext x
    obtain x | x := x <;> simp [ω]
  · rintro ⟨φ, hφ⟩
    refine ⟨(toFormula φ true).toFormula.relabel (Sum.map (fun a => ⟨a, trivial⟩) Fin.rev), ?_⟩
    ext v
    refine (hφ v).symm.trans ((realize_toFormula_true φ _ _).symm.trans ?_)
    rw [Set.mem_ofPred_eq, Formula.realize_relabel, BoundedFormula.realize_toFormula]
    exact Iff.rfl

/-- The notions of a definable set of elements agree. -/
theorem definable₁_iff {S : Set M} :
    (Set.univ : Set M).Definable₁ lang S ↔ (ℒₒᵣ).DefinablePred fun x : M => x ∈ S :=
  definable_iff

/-- The notions of a definable set of pairs agree. -/
theorem definable₂_iff {S : Set (M × M)} :
    (Set.univ : Set M).Definable₂ lang S ↔ (ℒₒᵣ).DefinableRel fun x y : M => (x, y) ∈ S :=
  definable_iff

end

/-! ### The axioms of Peano arithmetic -/

section

variable {M : Type*}

/-- A discretely ordered commutative semiring in which `x ≤ y` means that `x + z = y` for some `z`
satisfies the axioms `𝗣𝗔⁻` of Foundation. -/
theorem models_peanoMinus [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    [CanonicallyOrderedAdd M] (h1 : ∀ x : M, 0 < x → 1 ≤ x) : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ⟨by
  intro σ h
  rcases h <;> simp [Semiformula.eval_bexsLTSucc]
  case equal h =>
    have : M↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : FFL.FirstOrder.ArithmeticTheory) := inferInstance
    exact FFL.FirstOrder.models_theory_iff.mp this _ h
  case addAssoc => exact add_assoc
  case addComm => exact add_comm
  case addEqOfLt =>
    intro x y h
    obtain ⟨z, rfl⟩ := exists_add_of_le h.le
    exact ⟨z, (le_add_self : z ≤ x + z).trans_lt (lt_add_one _), rfl⟩
  case oneLeOfZeroLt => exact h1
  case mulAssoc => exact mul_assoc
  case mulComm => exact mul_comm
  case mulLtMul => exact fun x y z h hz => mul_lt_mul_of_pos_right h hz
  case distr => exact mul_add
  case ltTrans => exact fun x y z => lt_trans
  case ltTri => exact lt_trichotomy⟩

/-- There is no element between `0` and `1` in a model of Peano arithmetic. -/
theorem Model.one_le_of_pos [Model M] {x : M} (hx : 0 < x) : 1 ≤ x := by
  have h : ∀ x : M, x = 0 ∨ x = 1 ∨ 1 < x := by
    refine Model.induction {x | x = 0 ∨ x = 1 ∨ 1 < x}
      (definable₁_iff.mpr ⟨“x. x = 0 ∨ x = 1 ∨ 1 < x”, fun v => by simp⟩) (.inl rfl) ?_
    rintro x -
    obtain h | h := (le_add_self : 1 ≤ x + 1).eq_or_lt
    · exact .inr (.inl h.symm)
    · exact .inr (.inr h)
  obtain h | h | h := h x
  · exact absurd h hx.ne'
  · exact h.ge
  · exact h.le

/-- A model of Peano arithmetic satisfies the axioms `𝗣𝗔` of Foundation. -/
theorem models_peano (M : Type*) [Model M] : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  refine FFL.Semantics.ModelsSet.union_iff.mpr
    ⟨models_peanoMinus fun x => Model.one_le_of_pos, FFL.Semantics.modelsSet_iff.mpr ?_⟩
  rintro _ ⟨φ, -, rfl⟩
  have key : ∀ f : ℕ → M, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f := fun f => by
    refine Model.induction {x | φ.Eval ![x] f} (definable₁_iff.mpr ⟨Rew.rewriteMap f ▹ φ, ?_⟩)
    intro v
    rw [Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
    rfl
  simpa [FFL.FirstOrder.Arithmetic.succInd, Matrix.constant_eq_singleton] using key

open scoped FFL.FirstOrder.Arithmetic in
/-- A structure that satisfies the axioms `𝗣𝗔` of Foundation is a model of Peano arithmetic, with
the same operations and the same relation `<`. -/
@[instance_reducible]
noncomputable def modelOfPeano (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Model M where
  toCommSemiring := inferInstance
  toLinearOrder := inferInstance
  toIsStrictOrderedRing := inferInstance
  toCanonicallyOrderedAdd := inferInstance
  induction S hS h0 hs :=
    FFL.FirstOrder.Arithmetic.definable_induction (P := fun x => x ∈ S) (definable₁_iff.mp hS) h0 hs

/-- The two ways to see such a structure as a structure for the language of Mathlib agree. -/
theorem instStructure_modelOfPeano (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    (letI := modelOfPeano M; instStructure M) = instStructure M := rfl

end

end PA
