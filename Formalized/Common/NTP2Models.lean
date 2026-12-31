module

public import Formalized.Common.Forking
import Mathlib.ModelTheory.Skolem
import TauCeti.ModelTheory.Substructures

/-!
# The tree property of the second kind in other models

The tree property of the second kind (TP₂) and NTP₂ theories are defined in
`Formalized.Common.Forking`. Here we show that one may change the model. For other languages see
`Formalized.Common.NTP2`.

* `FirstOrder.Language.Formula.commonSolution`: the formula that says that finitely many formulas
  `φ(x; yᵢ)` have a common solution.
* `FirstOrder.Language.ElementaryEmbedding.exists_forall_realize_iff`: finitely many formulas with
  parameters in a structure `M` have a common solution in `M` if and only if they have one in an
  elementary extension.
* `FirstOrder.Language.Formula.HasTreePropertyTwoIn.of_elementaryEmbedding`: a formula with TP₂ in
  `M` has TP₂ in every elementary extension of `M`.
* `FirstOrder.Language.Formula.HasTreePropertyTwoIn.hasTreePropertyTwo`: a formula has TP₂ in the
  theory `T` if it has TP₂ in a model of `T` in any universe.
-/

@[expose] public section

universe u v w w' u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Common solutions of finitely many formulas -/

/-- The formula `φ(x; yᵢ)` in the variables `x` and `yⱼ` for all `j ∈ ι` is true for the tuples `a`
and `bⱼ` if and only if `φ(a; bᵢ)` is true. -/
theorem Formula.realize_relabel_row {φ : L.Formula (α ⊕ β)} {ι : Type*} {M : Type*} [L.Structure M]
    {a : α → M} {b : ι × β → M} {i : ι} :
    (φ.relabel (Sum.elim .inr fun y => .inl (i, y)) : L.Formula ((ι × β) ⊕ α)).Realize
      (Sum.elim b a) ↔ φ.Realize (Sum.elim a fun y => b (i, y)) := by
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun x => ?_))
  cases x <;> rfl

/-- For a formula `φ(x; y)` and a finite type `ι`, the formula `∃ x, ⋀ i, φ(x; yᵢ)` in the variables
`yᵢ` for `i ∈ ι`: the formulas `φ(x; yᵢ)` have a common solution. -/
noncomputable def Formula.commonSolution [Finite α] (φ : L.Formula (α ⊕ β)) (ι : Type*) [Finite ι] :
    L.Formula (ι × β) :=
  Formula.iExs α (Formula.iInf fun i : ι => φ.relabel (Sum.elim .inr fun y => .inl (i, y)))

/-- The meaning of the formula `FirstOrder.Language.Formula.commonSolution`. -/
theorem Formula.realize_commonSolution [Finite α] {φ : L.Formula (α ⊕ β)} {ι : Type*} [Finite ι]
    {M : Type*} [L.Structure M] {b : ι × β → M} : (φ.commonSolution ι).Realize b ↔
      ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a fun y => b (i, y)) := by
  simp only [commonSolution, Formula.realize_iExs, Formula.realize_iInf, realize_relabel_row]

/-! ### Change of the model and of the language -/

/-- Finitely many formulas `φ(x; bᵢ)` with parameters in `M` have a common solution in `M` if and
only if they have one in an elementary extension. -/
theorem ElementaryEmbedding.exists_forall_realize_iff [Finite α] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (φ : L.Formula (α ⊕ β)) {ι : Type*} [Finite ι]
    (b : ι → β → M) : (∃ a : α → N, ∀ i, φ.Realize (Sum.elim a fun y => e (b i y))) ↔
      ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) :=
  (Formula.realize_commonSolution (b := e ∘ fun x : ι × β => b x.1 x.2)).symm.trans
    ((e.map_formula (φ.commonSolution ι) _).trans Formula.realize_commonSolution)

/-- An array of tuples in `M` has the properties that are required for TP₂ in `M` if and only if it
has them in an elementary extension. -/
theorem ElementaryEmbedding.treePropertyTwo_array_iff [Finite α] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (φ : L.Formula (α ⊕ β)) (k : ℕ)
    (b : ℕ → ℕ → β → M) :
    ((∀ (i : ℕ) (J : Finset ℕ), J.card = k →
        ¬ ∃ a : α → N, ∀ j ∈ J, φ.Realize (Sum.elim a fun y => e (b i j y))) ∧
      ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → N, ∀ i < m,
        φ.Realize (Sum.elim a fun y => e (b i (f i) y))) ↔
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
        ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
      ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i))) := by
  have h₁ (i : ℕ) (J : Finset ℕ) := e.exists_forall_realize_iff φ fun j : J => b i j
  have h₂ (f : ℕ → ℕ) (m : ℕ) := e.exists_forall_realize_iff φ fun i : Fin m => b i (f i)
  simp only [Subtype.forall] at h₁
  simp only [Fin.forall_iff] at h₂
  simp only [h₁, h₂]

/-- If `φ(x; y)` has the tree property of the second kind in `M`, then also in every elementary
extension of `M`. -/
theorem Formula.HasTreePropertyTwoIn.of_elementaryEmbedding [Finite α] {φ : L.Formula (α ⊕ β)}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (h : φ.HasTreePropertyTwoIn M)
    (e : M ↪ₑ[L] N) : φ.HasTreePropertyTwoIn N := by
  obtain ⟨k, b, hb⟩ := h
  exact ⟨k, fun i j y => e (b i j y), (e.treePropertyTwo_array_iff φ k b).2 hb⟩

/-- By definition, the formula `φ(x; y)` has the tree property of the second kind in the theory `T`
if it has this property in a model of `T` in the least universe that contains the language and the
variables. It suffices to find a model in any universe, because an elementary submodel is generated
by the array. -/
theorem Formula.HasTreePropertyTwoIn.hasTreePropertyTwo [Finite α] {T : L.Theory}
    {φ : L.Formula (α ⊕ β)} {N : Type w} [L.Structure N] [Nonempty N] [N ⊨ T]
    (h : φ.HasTreePropertyTwoIn N) : T.HasTreePropertyTwo φ := by
  obtain ⟨k, b, hb⟩ := h
  -- the elementary substructure that the array generates in the language with Skolem functions
  let S₁ : (L.sum L.skolem₁).Substructure N :=
    Substructure.closure _ (Set.range fun x : ℕ × ℕ × β => b x.1 x.2.1 x.2.2)
  let S : L.ElementarySubstructure N := S₁.elementarySkolem₁Reduct
  have : Small.{max u v u₁ u₂} S := by
    have : Small.{max u v u₁ u₂} ((L.sum L.skolem₁).Term (ℕ × ℕ × β)) :=
      small_max.{u₁, max u v u₂} _
    refine small_of_surjective (f := fun t : (L.sum L.skolem₁).Term (ℕ × ℕ × β) =>
      (⟨_, Substructure.mem_closure_range_iff_exists_term.2 ⟨t, rfl⟩⟩ : S)) fun x => ?_
    obtain ⟨t, ht⟩ := Substructure.mem_closure_range_iff_exists_term.1 x.2
    exact ⟨t, Subtype.ext ht⟩
  let e : S ≃ Shrink.{max u v u₁ u₂} S := equivShrink S
  let _ : L.Structure (Shrink.{max u v u₁ u₂} S) := e.inducedStructure
  let f : Shrink.{max u v u₁ u₂} S ↪ₑ[L] N :=
    S.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding
  let b' (i j : ℕ) (y : β) : Shrink.{max u v u₁ u₂} S :=
    e ⟨b i j y, Substructure.subset_closure ⟨(i, j, y), rfl⟩⟩
  have hb' (i j : ℕ) (y : β) : f (b' i j y) = b i j y :=
    congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨_, _, f.elementarilyEquivalent.nonempty_iff.2 ‹_›,
    f.elementarilyEquivalent.theory_model_iff.2 ‹_›, k, b',
    (f.treePropertyTwo_array_iff φ k b').1 ?_⟩
  simpa only [hb'] using hb

/-- A theory that contains an NTP₂ theory is NTP₂. -/
theorem Theory.IsNTP2.mono {T T' : L.Theory} (h : T.IsNTP2) (hT : T ⊆ T') : T'.IsNTP2 := by
  rintro m n φ ⟨M, _, _, hM, hφ⟩
  exact h m n φ ⟨M, inferInstance, inferInstance, hM.mono hT, hφ⟩

end FirstOrder.Language
