module

public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.ModelTheory.PartialEquiv
public import Mathlib.ModelTheory.Skolem
public import TauCeti.ModelTheory.QuantifierElimination.Embeddings
public import TauCeti.ModelTheory.QuantifierElimination.Models
public import TauCeti.ModelTheory.Satisfiability
public import Formalized.Common.UniversalClass

/-!
# Model completions of universal classes with a local extension property

Let `K` be a universal class of structures, for example the class of all models of a universal
theory `T₀`. Suppose that `K` has the *local extension property*: whenever `φ (x, y)` is a
quantifier-free formula and `φ (a, b)` holds in a member of `K`, there is a quantifier-free formula
`γ (x)` that is true at `a` and has the following property. If `a'` is a tuple in a member `M` of
`K` and `γ (a')` holds, then `M` has an extension in `K` in which `φ (a', y)` has a solution.

We prove that `K` has a model completion. This is a theory with quantifier elimination whose models
belong to `K` and such that every nonempty member of `K` embeds into one of its models. It consists
of the universal theory of `K` and of the sentences `∀ x, (γ (x) → ∃ y, φ (x, y))` for all pairs
`(γ, φ)` as above.

## Main definitions

* `FirstOrder.Language.Embedding.IsExistentiallyClosed`: existentially closed embeddings.
* `FirstOrder.Language.Theory.ecAxioms T₀`: the theory described above.
* `FirstOrder.Language.Theory.HasLocalExtensions`: the local extension property for the models of a
  theory `T₀`. For classes see `FirstOrder.Language.LocalExtensionProperty`.
* `FirstOrder.Language.Theory.IsModelCompletionOf`: a theory is a model completion of a class.

## Main results

* `FirstOrder.Language.Theory.exists_embedding_ecAxioms`: every model of a universal theory `T₀`, in
  any universe, embeds into a model of `T₀.ecAxioms`.
* `FirstOrder.Language.Theory.HasLocalExtensions.hasQuantifierElimination` and
  `FirstOrder.Language.Theory.HasLocalExtensions.isExistentiallyClosed`: under the local extension
  property `T₀.ecAxioms` has quantifier elimination, and its models are existentially closed in all
  models of `T₀` that contain them. So it is the model companion of `T₀`; see
  `Formalized.Common.Rounded.Companion`.
* `FirstOrder.Language.IsUniversalClass.isModelCompletionOf`: if `K` is a universal class with the
  local extension property, then `(universalTheory K).ecAxioms` is a model completion of `K`.
* `FirstOrder.Language.Theory.IsModelCompletionOf.model_iff`: the models of a model completion of
  `K` are exactly the existentially closed members of `K`.
* `FirstOrder.Language.Theory.IsModelCompletionOf.isComplete` and
  `FirstOrder.Language.Theory.IsModelCompletionOf.isComplete_of_isEmpty`: a model completion is
  complete if `K` has the joint embedding property. This property is not needed if the language has
  no constant symbols and no relation symbols of arity `0`.
* `FirstOrder.Language.IsUniversalClass.exists_modelCompletion` and
  `FirstOrder.Language.Theory.exists_modelCompletion`: the results for classes and for theories in
  one statement.

## Implementation notes

In the local extension property only one variable `y` is considered. Several new elements can be
added one after the other, and existential closedness for tuples follows from quantifier
elimination.

The condition on `γ` and `φ` in the definition of `Theory.ecAxioms` refers to models in the universe
of the language. So the theory does not depend on a further universe. The condition then holds in
all universes, by `FirstOrder.Language.Theory.EnsuresSolution.exists_embedding`.

## References

The definition of `Theory.ecAxioms` and the construction of its models as unions of chains are taken
from the project compact-lascar by A. Chernikov (<https://github.com/archernikov/compact-lascar>,
Apache-2.0), files `ExistentialAxioms.lean`, `ECChain.lean`, `ECElimination.lean` and
`ModelCompletionCore.lean` in `CompactLascarProof`. The proofs given here use the libraries Mathlib
and TauCeti.
-/

@[expose] public section

open Cardinal

namespace FirstOrder.Language

universe u v w w' x

variable {L : Language.{u, v}}

/-! ### Formulas -/

namespace Formula

variable {α : Type*}

/-- Renaming the two groups of variables of a formula separately. -/
theorem realize_relabel_sumMap {β α' β' M : Type*} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {f : α → α'} {g : β → β'} {a : α' → M} {b : β' → M} :
    (φ.relabel (Sum.map f g)).Realize (Sum.elim a b) ↔ φ.Realize (Sum.elim (a ∘ f) (b ∘ g)) := by
  rw [Formula.realize_relabel, Sum.elim_comp_map]

/-- A formula that begins with one existential quantifier. -/
theorem realize_iExs_fin_one {M : Type*} [L.Structure M] {φ : L.Formula (α ⊕ Fin 1)} {a : α → M} :
    (φ.iExs (Fin 1)).Realize a ↔ ∃ b : M, φ.Realize (Sum.elim a fun _ => b) := by
  rw [Formula.realize_iExs]
  refine ⟨fun ⟨b, hb⟩ => ⟨b 0, ?_⟩, fun ⟨b, hb⟩ => ⟨_, hb⟩⟩
  rwa [show (fun _ => b 0) = b from funext fun i => congrArg b (Subsingleton.elim 0 i)]

end Formula

/-! ### Existentially closed embeddings -/

/-- An embedding `f : M ↪ N` is *existentially closed* if every quantifier-free formula with
parameters from `M` that has a solution in `N` has a solution in `M`. One also says that `M` is
existentially closed in `N`. -/
def Embedding.IsExistentiallyClosed {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) : Prop :=
  ∀ ⦃n : ℕ⦄ (φ : L.Formula (M ⊕ Fin n)), φ.IsQF → (∃ b : Fin n → N, φ.Realize (Sum.elim f b)) →
    ∃ c : Fin n → M, φ.Realize (Sum.elim id c)

/-- The definition of an existentially closed embedding for a formula in arbitrary variables and a
tuple of parameters. -/
theorem Embedding.IsExistentiallyClosed.exists_realize {M N : Type*} [L.Structure M]
    [L.Structure N] {f : M ↪[L] N} (h : f.IsExistentiallyClosed) {α β : Type*} [Finite β]
    {φ : L.Formula (α ⊕ β)} (hφ : φ.IsQF) {a : α → M} {b : β → N}
    (hb : φ.Realize (Sum.elim (f ∘ a) b)) : ∃ c : β → M, φ.Realize (Sum.elim a c) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  obtain ⟨c, hc⟩ := h (φ.relabel (Sum.map a e)) (hφ.relabel _) ⟨b ∘ e.symm, by
    rw [Formula.realize_relabel_sumMap, Function.comp_assoc, e.symm_comp_self]
    exact hb⟩
  exact ⟨c ∘ e, (Formula.realize_relabel_sumMap (a := id) (b := c)).1 hc⟩

/-! ### Two ways to construct extensions -/

/-- The union of a chain of embeddings: all structures `G n` embed into one structure `W` in a
compatible way, and every finite subset of `W` lies in the image of some `G n`. -/
theorem exists_embedding_of_chain (G : ℕ → Type w) [∀ n, L.Structure (G n)]
    (g : ∀ n, G n ↪[L] G (n + 1)) :
    ∃ (W : Type w) (_ : L.Structure W) (e : ∀ n, G n ↪[L] W),
      (∀ n x, e (n + 1) (g n x) = e n x) ∧
      ∀ s : Set W, s.Finite → ∃ n, s ⊆ Set.range (e n) := by
  refine ⟨DirectLimit G (DirectedSystem.natLERec g), inferInstance, DirectLimit.of L ℕ G _,
    fun n x => ?_, fun s hs => ?_⟩
  · have := DirectLimit.of_f (f := DirectedSystem.natLERec g) (hij := Nat.le_succ n) (x := x)
    rwa [DirectedSystem.natLERec, Nat.leRecOn_succ le_rfl, Nat.leRecOn_self,
      Embedding.comp_refl] at this
  · have := hs.to_subtype
    obtain ⟨n, y, hy⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G _ fun x : s => x.1
    exact ⟨n, fun x hx => ⟨y ⟨x, hx⟩, (congrFun hy ⟨x, hx⟩).symm⟩⟩

namespace Theory

/-- A formula that is realized in some model of `T` is realized in a model of `T` in the universe
of the language. -/
theorem exists_modelType_realize {T : L.Theory} {α : Type*} {M : Type w} [L.Structure M]
    [M ⊨ T] [Nonempty M] {φ : L.Formula α} {x : α → M} (h : φ.Realize x) :
    ∃ (N : ModelType.{u, v, max u v} T) (y : α → N), φ.Realize y := by
  by_contra hN
  push Not at hN
  have hT : T ⊨ᵇ φ.not.allClosure := models_sentence_iff.2 fun N =>
    Formula.realize_allClosure.2 fun y => Formula.realize_not.2 (hN N y)
  exact Formula.realize_not.1 (Formula.realize_allClosure.1 (hT.realize_sentence M) x) h

/-- **Compactness over a structure.** Let `Ψ` be a set of formulas with parameters from a structure
`M` and with further variables from `β`. Suppose that, for every quantifier-free formula `ψ` that
is true in `M`, every finite part of `Ψ` is realized together with `ψ` in some model of `T`. Then
`M` embeds into a model of `T` in which all of `Ψ` is realized by a single assignment of `β`. -/
theorem exists_embedding_forall_realize {T : L.Theory} {M : Type w} [L.Structure M] {β : Type w'}
    (Ψ : Set (L.Formula (M ⊕ β)))
    (h : ∀ ψ : L.Formula M, ψ.IsQF → ψ.Realize id → ∀ s : Finset (L.Formula (M ⊕ β)), ↑s ⊆ Ψ →
      ∃ (P : ModelType.{u, v, x} T) (a : M → P) (b : β → P),
        ψ.Realize a ∧ ∀ φ ∈ s, φ.Realize (Sum.elim a b)) :
    ∃ (N : ModelType.{u, v, max u v w w'} T) (f : M ↪[L] N) (b : β → N),
      ∀ φ ∈ Ψ, φ.Realize (Sum.elim f b) := by
  classical
  let D : Set (L.Formula M) := {ψ | ψ.IsQF ∧ ψ.Realize id}
  let i : L.Formula M → L.Formula (M ⊕ β) := Formula.relabel Sum.inl
  obtain ⟨N, x, hx⟩ := exists_modelType_forall_realize_of_finset (T := T) (i '' D ∪ Ψ)
      fun s hs => by
    obtain ⟨t, htD, hts⟩ := Finset.subset_set_image_iff.1
      (show ((s.filter (· ∈ i '' D) : Finset _) : Set _) ⊆ i '' D from fun φ hφ =>
        (Finset.mem_filter.1 hφ).2)
    obtain ⟨P, a, b, ha, hb⟩ := h (Formula.iInf fun θ : t => θ.1)
      (BoundedFormula.IsQF.iInf fun θ => (htD θ.2).1)
      (Formula.realize_iInf.2 fun θ => (htD θ.2).2) (s.filter (· ∈ Ψ)) fun φ hφ =>
        (Finset.mem_filter.1 hφ).2
    refine ⟨P, Sum.elim a b, fun φ hφ => ?_⟩
    by_cases hφ' : φ ∈ i '' D
    · obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 (hts ▸ Finset.mem_filter.2 ⟨hφ, hφ'⟩)
      exact Formula.realize_relabel.2 (Formula.realize_iInf.1 ha ⟨θ, hθ⟩)
    · exact hb φ (Finset.mem_filter.2 ⟨hφ, (hs hφ).resolve_left hφ'⟩)
  obtain ⟨f, hf⟩ := exists_embedding_eq_of_isQF_realize (z := x ∘ Sum.inl) fun ψ h1 h2 =>
    Formula.realize_relabel.1 (hx (i ψ) (Or.inl ⟨ψ, ⟨h1, h2⟩, rfl⟩))
  refine ⟨N, f, x ∘ Sum.inr, fun φ hφ => ?_⟩
  rw [hf, Sum.elim_comp_inl_inr]
  exact hx φ (Or.inr hφ)

/-! ### Conditions that ensure the existence of solutions -/

/-- `T₀.EnsuresSolution γ φ` says that the condition `γ` on a tuple `a` of a model `M` of `T₀`
ensures that `φ (a, y)` has a solution `y` in some model of `T₀` that extends `M`. The models are
taken in the universe of the language; the statement then holds in all universes, see
`EnsuresSolution.exists_embedding` and `EnsuresSolution.of_universe`. -/
def EnsuresSolution (T₀ : L.Theory) {α : Type*} (γ : L.Formula α) (φ : L.Formula (α ⊕ Fin 1)) :
    Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T₀] (a : α → M), γ.Realize a →
    ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : N ⊨ T₀) (f : M ↪[L] N) (b : N),
      φ.Realize (Sum.elim (f ∘ a) fun _ => b)

variable {T₀ : L.Theory} {α : Type*} {γ : L.Formula α} {φ : L.Formula (α ⊕ Fin 1)}

/-- If `γ` ensures a solution of `φ`, then this holds for models in an arbitrary universe. -/
theorem EnsuresSolution.exists_embedding (h : T₀.EnsuresSolution γ φ) {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T₀] {a : α → M} (ha : γ.Realize a) :
    ∃ (N : ModelType.{u, v, max u v w} T₀) (f : M ↪[L] N) (b : N),
      φ.Realize (Sum.elim (f ∘ a) fun _ => b) := by
  obtain ⟨N, f, b, hb⟩ := exists_embedding_forall_realize (T := T₀) (M := M) (β := Unit)
    {φ.relabel (Sum.map a fun _ => ())} fun ψ hψ h1 s hs => by
      obtain ⟨P, x, hx⟩ := exists_modelType_realize (T := T₀) (φ := ψ ⊓ γ.relabel a) (x := id)
        (Formula.realize_inf.2 ⟨h1, Formula.realize_relabel.2 ha⟩)
      obtain ⟨hx1, hx2⟩ := Formula.realize_inf.1 hx
      obtain ⟨N, _, _, f, b, hb⟩ := h P (x ∘ a) (Formula.realize_relabel.1 hx2)
      have : Nonempty N := ⟨b⟩
      refine ⟨ModelType.of T₀ N, f ∘ x, fun _ => b, (hψ.realize_formula_embedding f).2 hx1,
        fun θ hθ => ?_⟩
      rw [hs hθ]
      exact Formula.realize_relabel_sumMap.2 hb
  exact ⟨N, f, b (), Formula.realize_relabel_sumMap.1 (hb _ rfl)⟩

/-- It suffices to check that `γ` ensures a solution of `φ` for models in a larger universe. -/
theorem EnsuresSolution.of_universe
    (h : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T₀] (a : α → M), γ.Realize a →
      ∃ (N : Type x) (_ : L.Structure N) (_ : N ⊨ T₀) (f : M ↪[L] N) (b : N),
        φ.Realize (Sum.elim (f ∘ a) fun _ => b)) : T₀.EnsuresSolution γ φ := by
  intro M _ _ _ a ha
  let M' := ModelType.ulift.{u, v, max u v, w} (ModelType.of T₀ M)
  let e : M ≃[L] M' := Equiv.inducedStructureEquiv _
  obtain ⟨N, _, _, f, b, hb⟩ := h M' (e ∘ a) ((StrongHomClass.realize_formula e γ).2 ha)
  have : Nonempty N := ⟨b⟩
  obtain ⟨P, g, c, hc⟩ := exists_embedding_forall_realize (T := T₀) (M := M) (β := Unit)
    {φ.relabel (Sum.map a fun _ => ())} fun ψ hψ h1 s hs => by
      refine ⟨ModelType.of T₀ N, f.comp e.toEmbedding, fun _ => b,
        (hψ.realize_formula_embedding (f.comp e.toEmbedding)).2 h1, fun θ hθ => ?_⟩
      rw [hs hθ]
      exact Formula.realize_relabel_sumMap.2 hb
  exact ⟨P, inferInstance, inferInstance, g, c (), Formula.realize_relabel_sumMap.1 (hc _ rfl)⟩

/-- Finitely many solutions that are ensured by true conditions exist in one extension. -/
theorem EnsuresSolution.exists_embedding_finset {ι : Type*} {α : ι → Type*}
    {γ : ∀ i, L.Formula (α i)} {φ : ∀ i, L.Formula (α i ⊕ Fin 1)}
    (h : ∀ i, T₀.EnsuresSolution (γ i) (φ i)) (hγ : ∀ i, (γ i).IsQF) (hφ : ∀ i, (φ i).IsQF)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T₀] {a : ∀ i, α i → M}
    (ha : ∀ i, (γ i).Realize (a i)) (s : Finset ι) :
    ∃ (N : ModelType.{u, v, max u v w} T₀) (f : M ↪[L] N) (b : ι → N),
      ∀ i ∈ s, (φ i).Realize (Sum.elim (f ∘ a i) fun _ => b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ModelType.ulift.{u, v, w, max u v} (ModelType.of T₀ M),
      (Equiv.inducedStructureEquiv _).toEmbedding, fun _ => Classical.arbitrary _, by simp⟩
  | insert i s hi ih =>
    obtain ⟨N, f, b, hb⟩ := ih
    obtain ⟨P, g, c, hc⟩ := (h i).exists_embedding (a := f ∘ a i)
      (((hγ i).realize_formula_embedding f).2 (ha i))
    refine ⟨P, g.comp f, Function.update (g ∘ b) i c, fun j hj => ?_⟩
    obtain rfl | hji := eq_or_ne j i
    · rw [Function.update_self]
      exact hc
    · have := ((hφ j).realize_formula_embedding g).2
        (hb j ((Finset.mem_insert.1 hj).resolve_left hji))
      rw [Sum.comp_elim] at this
      rw [Function.update_of_ne hji]
      exact this

/-- All solutions that are ensured by true conditions exist in one extension. -/
theorem EnsuresSolution.exists_embedding_forall {ι : Type w'} {α : ι → Type*}
    {γ : ∀ i, L.Formula (α i)} {φ : ∀ i, L.Formula (α i ⊕ Fin 1)}
    (h : ∀ i, T₀.EnsuresSolution (γ i) (φ i)) (hγ : ∀ i, (γ i).IsQF) (hφ : ∀ i, (φ i).IsQF)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T₀] {a : ∀ i, α i → M}
    (ha : ∀ i, (γ i).Realize (a i)) :
    ∃ (N : ModelType.{u, v, max u v w w'} T₀) (f : M ↪[L] N) (b : ι → N),
      ∀ i, (φ i).Realize (Sum.elim (f ∘ a i) fun _ => b i) := by
  classical
  let Φ : ι → L.Formula (M ⊕ ι) := fun i => (φ i).relabel (Sum.map (a i) fun _ => i)
  obtain ⟨N, f, b, hb⟩ := exists_embedding_forall_realize (T := T₀) (Set.range Φ)
    fun ψ hψ h1 s hs => by
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (hs.trans Set.image_univ.superset)
      obtain ⟨N, f, b, hb⟩ := EnsuresSolution.exists_embedding_finset h hγ hφ ha t
      refine ⟨N, f, b, (hψ.realize_formula_embedding f (v := id)).2 h1, fun θ hθ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hθ
      exact Formula.realize_relabel_sumMap.2 (hb i hi)
  exact ⟨N, f, b, fun i => Formula.realize_relabel_sumMap.1 (hb _ ⟨i, rfl⟩)⟩

/-! ### The axioms -/

/-- The theory `T₀` together with the axioms which say that every solution that is ensured by a
quantifier-free condition on the parameters exists already: for all quantifier-free formulas
`γ (x)` and `φ (x, y)` such that `γ` ensures a solution of `φ`, we add the sentence
`∀ x, (γ (x) → ∃ y, φ (x, y))`. -/
def ecAxioms (T₀ : L.Theory) : L.Theory :=
  T₀ ∪ {σ | ∃ (k : ℕ) (γ : L.Formula (Fin k)) (φ : L.Formula (Fin k ⊕ Fin 1)), γ.IsQF ∧ φ.IsQF ∧
    T₀.EnsuresSolution γ φ ∧ σ = (γ.imp (φ.iExs (Fin 1))).allClosure}

variable (T₀) in
/-- The theory `T₀.ecAxioms` extends `T₀`. -/
theorem subset_ecAxioms : T₀ ⊆ T₀.ecAxioms :=
  Set.subset_union_left

/-- The models of `T₀.ecAxioms` are the models of `T₀` in which all solutions exist that are
ensured by quantifier-free conditions. -/
theorem model_ecAxioms_iff {M : Type w} [L.Structure M] [Nonempty M] :
    M ⊨ T₀.ecAxioms ↔ M ⊨ T₀ ∧ ∀ ⦃k : ℕ⦄ ⦃γ : L.Formula (Fin k)⦄ ⦃φ : L.Formula (Fin k ⊕ Fin 1)⦄,
      γ.IsQF → φ.IsQF → T₀.EnsuresSolution γ φ → ∀ a : Fin k → M, γ.Realize a →
        ∃ b : M, φ.Realize (Sum.elim a fun _ => b) := by
  have key {k : ℕ} {γ : L.Formula (Fin k)} {φ : L.Formula (Fin k ⊕ Fin 1)} :
      M ⊨ (γ.imp (φ.iExs (Fin 1))).allClosure ↔
        ∀ a : Fin k → M, γ.Realize a → ∃ b : M, φ.Realize (Sum.elim a fun _ => b) := by
    rw [Formula.realize_allClosure]
    exact forall_congr' fun a => by rw [Formula.realize_imp, Formula.realize_iExs_fin_one]
  rw [ecAxioms, model_union_iff]
  refine and_congr_right fun _ => ⟨fun h k γ φ hγ hφ hs => key.1 ?_, fun h => ⟨?_⟩⟩
  · exact h.realize_of_mem _ ⟨k, γ, φ, hγ, hφ, hs, rfl⟩
  · rintro _ ⟨k, γ, φ, hγ, hφ, hs, rfl⟩
    exact key.2 (h hγ hφ hs)

/-- Every model of a universal theory `T₀` embeds into a model of `T₀.ecAxioms`. The model is the
union of a chain of models of `T₀`, each of which contains all solutions that are ensured by
conditions on parameters in the preceding one. -/
theorem exists_embedding_ecAxioms (T₀ : L.Theory) [T₀.IsUniversal] (M : Type w) [L.Structure M]
    [Nonempty M] [M ⊨ T₀] :
    ∃ N : ModelType.{u, v, max u v w} T₀.ecAxioms, Nonempty (M ↪[L] N) := by
  have hstep (P : ModelType.{u, v, max u v w} T₀) :
      ∃ (Q : ModelType.{u, v, max u v w} T₀) (f : P ↪[L] Q),
        ∀ (k : ℕ) (γ : L.Formula (Fin k)) (φ : L.Formula (Fin k ⊕ Fin 1)), γ.IsQF → φ.IsQF →
          T₀.EnsuresSolution γ φ → ∀ a : Fin k → P, γ.Realize a →
            ∃ b : Q, φ.Realize (Sum.elim (f ∘ a) fun _ => b) := by
    let ι := {r : Σ k, L.Formula (Fin k) × L.Formula (Fin k ⊕ Fin 1) × (Fin k → P) //
      r.2.1.IsQF ∧ r.2.2.1.IsQF ∧ T₀.EnsuresSolution r.2.1 r.2.2.1 ∧ r.2.1.Realize r.2.2.2}
    obtain ⟨Q, f, b, hb⟩ := EnsuresSolution.exists_embedding_forall (T₀ := T₀) (M := P) (ι := ι)
      (fun i => i.2.2.2.1) (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2.2)
    exact ⟨Q, f, fun k γ φ hγ hφ h a ha => ⟨_, hb ⟨⟨k, γ, φ, a⟩, hγ, hφ, h, ha⟩⟩⟩
  obtain ⟨G, f, g, hg⟩ : ∃ (G : ℕ → ModelType.{u, v, max u v w} T₀) (_ : M ↪[L] G 0)
      (g : ∀ n, G n ↪[L] G (n + 1)),
        ∀ (n k : ℕ) (γ : L.Formula (Fin k)) (φ : L.Formula (Fin k ⊕ Fin 1)), γ.IsQF → φ.IsQF →
          T₀.EnsuresSolution γ φ → ∀ a : Fin k → G n, γ.Realize a →
            ∃ b : G (n + 1), φ.Realize (Sum.elim (g n ∘ a) fun _ => b) := by
    choose next step hnext using hstep
    exact ⟨fun n => Nat.rec (ModelType.ulift.{u, v, w, max u v} (ModelType.of T₀ M))
      (fun _ P => next P) n, (Equiv.inducedStructureEquiv _).toEmbedding, fun n => step _,
      fun n => hnext _⟩
  obtain ⟨W, _, e, he, hW⟩ := exists_embedding_of_chain (fun n => (G n).Carrier) g
  have : Nonempty W := (inferInstance : Nonempty (G 0)).map (e 0)
  have hT₀ : W ⊨ T₀ :=
    ⟨fun σ hσ => (IsUniversal.isUniversal_of_mem hσ).realize_sentence_of_forall_embedding e
      (fun s => hW s s.finite_toSet) fun n => T₀.realize_sentence_of_mem hσ⟩
  have hW' : W ⊨ T₀.ecAxioms := model_ecAxioms_iff.2 ⟨hT₀, fun k γ φ hγ hφ h x hx => by
    obtain ⟨n, hn⟩ := hW _ (Set.finite_range x)
    obtain ⟨a, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 hn
    obtain ⟨b, hb⟩ := hg n k γ φ hγ hφ h a ((hγ.realize_formula_embedding (e n)).1 hx)
    refine ⟨e (n + 1) b, ?_⟩
    have := (hφ.realize_formula_embedding (e (n + 1))).2 hb
    rw [Sum.comp_elim, show e (n + 1) ∘ g n ∘ a = e n ∘ a from
      funext fun i => he n (a i)] at this
    exact this⟩
  exact ⟨ModelType.of _ W, ⟨(e 0).comp f⟩⟩

/-- A model of `T` that contains a structure `M` can be replaced by a model that contains `M` and
is not larger than necessary (Löwenheim–Skolem). -/
theorem ModelType.exists_embedding_card_le {T : L.Theory} (N : ModelType.{u, v, max u v w} T)
    {M : Type w} [L.Structure M] (f : M ↪[L] N) :
    ∃ N' : ModelType.{u, v, max u v w} T, Nonempty (M ↪[L] N') ∧
      #N' ≤ max (max ℵ₀ (Cardinal.lift.{max u v} #M)) (Cardinal.lift.{w} L.card) := by
  set κ := max (max ℵ₀ (Cardinal.lift.{max u v} #M)) (Cardinal.lift.{w} L.card) with hκ
  rcases le_total #N κ with h | h
  · exact ⟨N, ⟨f⟩, h⟩
  · have h2 : #(Set.range f) ≤ κ := by
      have := Cardinal.mk_range_le_lift (f := f)
      rw [Cardinal.lift_id'.{w, max u v w}, Cardinal.lift_umax.{w, max u v}] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq L (Set.range f) κ
      ((le_max_left _ _).trans (le_max_left _ _)) (Cardinal.lift_le.2 h2) (by
        rw [Cardinal.lift_id'.{max u v, max u v w} κ, Cardinal.lift_umax.{max u v, w}]
        exact le_max_right _ _) (Cardinal.lift_le.2 h)
    refine ⟨S.toModel T, ⟨f.codRestrict S.toSubstructure fun x => hS ⟨x, rfl⟩⟩, ?_⟩
    exact (Cardinal.lift_inj.1 hcard).le

/-! ### Quantifier elimination -/

/-- Let `M` and `P` be models of a theory with quantifier elimination. If `N` lies between `M` and
`P`, then `M` is existentially closed in `N`. -/
theorem HasQuantifierElimination.isExistentiallyClosed {T : L.Theory}
    (h : HasQuantifierElimination.{w} T) {M N P : Type*} [L.Structure M] [L.Structure N]
    [L.Structure P] [M ⊨ T] [P ⊨ T] [Nonempty M] (f : M ↪[L] N) (g : N ↪[L] P) :
    f.IsExistentiallyClosed := by
  rintro n φ hφ ⟨b, hb⟩
  have : Nonempty P := .map (g.comp f) ‹_›
  refine Formula.realize_iExs.1 ((h.realize_embedding (g.comp f) (φ.iExs (Fin n)) id).1
    (Formula.realize_iExs.2 ⟨g ∘ b, ?_⟩))
  have := (hφ.realize_formula_embedding g).2 hb
  rwa [Sum.comp_elim] at this

/-- The local extension condition for the models of `T₀`: whenever a quantifier-free formula
`φ (x, y)` in one variable `y` has a solution over a tuple `a` in a model of `T₀`, this is ensured
by a quantifier-free condition that holds at `a`. -/
def HasLocalExtensions (T₀ : L.Theory) : Prop :=
  ∀ ⦃k : ℕ⦄ (φ : L.Formula (Fin k ⊕ Fin 1)), φ.IsQF →
    ∀ (N : Type (max u v)) [L.Structure N] [N ⊨ T₀] (a : Fin k → N) (b : N),
      φ.Realize (Sum.elim a fun _ => b) →
        ∃ γ : L.Formula (Fin k), γ.IsQF ∧ γ.Realize a ∧ T₀.EnsuresSolution γ φ

namespace HasLocalExtensions

/-- Under the local extension condition the theory `T₀.ecAxioms` has quantifier elimination. -/
theorem hasQuantifierElimination (h : T₀.HasLocalExtensions) :
    HasQuantifierElimination.{w} T₀.ecAxioms := by
  refine hasQuantifierElimination_of_exists_realize_of_embeddings
    fun {α} _ φ hφ M N A _ _ _ hM hN _ _ f g a ⟨b, hb⟩ => ?_
  rw [Fin.snoc_zero] at hb
  simp only [Fin.snoc_zero]
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have := (model_ecAxioms_iff.1 hM).1
  let ψ : L.Formula (Fin k ⊕ Fin 1) := φ.relabel (Sum.map e id)
  have hψ : ψ.IsQF := hφ.relabel _
  have key {P : Type (max u v)} [L.Structure P] (x : α → P) (y : P) :
      ψ.Realize (Sum.elim (x ∘ e.symm) fun _ => y) ↔ φ.Realize (Sum.elim x fun _ => y) := by
    rw [Formula.realize_relabel_sumMap, Function.comp_assoc, e.symm_comp_self]
    rfl
  obtain ⟨γ, hγ, hγa, hs⟩ := h ψ hψ M ((f ∘ a) ∘ e.symm) b ((key _ _).2 hb)
  obtain ⟨c, hc⟩ := (model_ecAxioms_iff.1 hN).2 hγ hψ hs ((g ∘ a) ∘ e.symm)
    ((hγ.realize_formula_embedding g (v := a ∘ e.symm)).2
      ((hγ.realize_formula_embedding f (v := a ∘ e.symm)).1 hγa))
  exact ⟨c, (key _ _).1 hc⟩

/-- Under the local extension condition every model of `T₀.ecAxioms` is existentially closed in
every model of `T₀` that contains it. -/
theorem isExistentiallyClosed [T₀.IsUniversal] (h : T₀.HasLocalExtensions) {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] [M ⊨ T₀.ecAxioms] [N ⊨ T₀]
    (f : M ↪[L] N) : f.IsExistentiallyClosed := by
  have : Nonempty N := .map f ‹_›
  obtain ⟨P, ⟨g⟩⟩ := exists_embedding_ecAxioms T₀ N
  exact h.hasQuantifierElimination.{_, _, 0}.isExistentiallyClosed f g

end HasLocalExtensions

end Theory

/-! ### Model completions of classes -/

/-- The local extension property of the class `K` of all models of `T₀` in some universe gives the
local extension condition for `T₀`. -/
theorem LocalExtensionProperty.hasLocalExtensions
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop} (h : LocalExtensionProperty K)
    {T₀ : L.Theory} (hK : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T₀ ↔ K M) :
    T₀.HasLocalExtensions := by
  intro k φ hφ N _ _ a b hb
  have : Nonempty N := ⟨b⟩
  let N' := (Theory.ModelType.of T₀ N).ulift.{u, v, max u v, w}
  let e : N ≃[L] N' := Equiv.inducedStructureEquiv _
  obtain ⟨γ, hγ, hγa, hs⟩ := h φ hφ N' ((hK N').1 inferInstance) (e ∘ a) (e b) (by
    have := (StrongHomClass.realize_formula e φ).2 hb
    rwa [Sum.comp_elim] at this)
  refine ⟨γ, hγ, (StrongHomClass.realize_formula e γ).1 hγa,
    Theory.EnsuresSolution.of_universe.{u, v, w} fun M _ _ hM a' ha' => ?_⟩
  obtain ⟨M', _, f, b', hM', hb'⟩ := hs M ((hK M).1 hM) a' ha'
  have : Nonempty M' := ⟨b'⟩
  exact ⟨M', _, (hK M').2 hM', f, b', hb'⟩

/-- A theory `T` is a **model completion** of a universal class `K` if all its models belong to `K`,
every nonempty member of `K` embeds into a model of `T`, and `T` has quantifier elimination.

Quantifier elimination says that, for every substructure `A` of a model of `T`, the theory `T`
together with the diagram of `A` is complete. For nonempty `A` this is the usual condition for a
model completion, because the nonempty substructures of the models of `T` are the nonempty members
of `K`. If the language has no constant symbols, then `A` may also be empty. -/
structure Theory.IsModelCompletionOf (T : L.Theory)
    (K : ∀ (M : Type (max u v w)) [L.Structure M], Prop) : Prop where
  /-- Every model of `T` belongs to `K`. -/
  of_model : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T], K M
  /-- Every nonempty member of `K` embeds into a model of `T`. -/
  exists_embedding : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], K M →
    ∃ N : Theory.ModelType.{u, v, max u v w} T, Nonempty (M ↪[L] N)
  /-- `T` has quantifier elimination. -/
  hasQuantifierElimination : Theory.HasQuantifierElimination.{0} T

namespace Theory.IsModelCompletionOf

variable {T : L.Theory} {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop}

/-- Every nonempty member `M` of `K` embeds into a model of `T` that has at most
`|M| + |L| + ℵ₀` elements. -/
theorem exists_embedding_card_le (h : T.IsModelCompletionOf K) (M : Type (max u v w))
    [L.Structure M] [Nonempty M] (hM : K M) :
    ∃ N : ModelType.{u, v, max u v w} T, Nonempty (M ↪[L] N) ∧
      #N ≤ max (max ℵ₀ #M) (Cardinal.lift.{w} L.card) := by
  obtain ⟨N, ⟨f⟩⟩ := h.exists_embedding M hM
  have := ModelType.exists_embedding_card_le.{u, v, max u v w} N f
  rwa [Cardinal.lift_id', Cardinal.lift_umax.{max u v, w}] at this

/-- Every model of `T` is existentially closed in every member of `K` that contains it. -/
theorem isExistentiallyClosed (h : T.IsModelCompletionOf K) {M N : Type (max u v w)}
    [L.Structure M] [L.Structure N] [Nonempty M] [M ⊨ T] (hN : K N) (f : M ↪[L] N) :
    f.IsExistentiallyClosed := by
  have : Nonempty N := .map f ‹_›
  obtain ⟨P, ⟨g⟩⟩ := h.exists_embedding N hN
  exact h.hasQuantifierElimination.isExistentiallyClosed f g

/-- The models of a model completion of `K` are exactly the existentially closed members
of `K`. -/
theorem model_iff (h : T.IsModelCompletionOf K) {M : Type (max u v w)} [L.Structure M]
    [Nonempty M] : M ⊨ T ↔ K M ∧ ∀ (N : Type (max u v w)) [L.Structure N], K N →
      ∀ f : M ↪[L] N, f.IsExistentiallyClosed := by
  refine ⟨fun _ => ⟨h.of_model M, fun N _ hN f => h.isExistentiallyClosed hN f⟩,
    fun ⟨hM, hec⟩ => ?_⟩
  obtain ⟨N, ⟨f⟩⟩ := h.exists_embedding M hM
  -- by the Tarski–Vaught test the embedding `f` is elementary
  let e : M ↪ₑ[L] N := f.toElementaryEmbedding fun n φ x b hb => by
    obtain ⟨ψ, hψ, hφψ⟩ :=
      (h.hasQuantifierElimination.isQFEquivalent φ.toFormula).exists_representative
    let χ : L.Formula (Fin n ⊕ Fin 1) :=
      Formula.relabel (Sum.elim Empty.elim (Fin.snoc Sum.inl (Sum.inr 0))) ψ
    have hχ : χ.IsQF := hψ.relabel _
    have key (c : N) : χ.Realize (Sum.elim (f ∘ x) fun _ => c) ↔
        φ.Realize default (Fin.snoc (f ∘ x) c : _ → N) := by
      rw [Formula.realize_relabel, ← hφψ.realize_iff, BoundedFormula.realize_toFormula]
      refine iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    obtain ⟨c, hc⟩ := (hec N (h.of_model N) f).exists_realize hχ ((key b).2 hb)
    refine ⟨c 0, (key _).1 ?_⟩
    have := (hχ.realize_formula_embedding f).2 hc
    rwa [Sum.comp_elim, show f ∘ c = fun _ => f (c 0) from
      funext fun j => congrArg (f ∘ c) (Subsingleton.elim j 0)] at this
  exact e.elementarilyEquivalent.theory_model_iff.2 inferInstance

/-- Every nonempty model of `T`, in any universe, is a model of the universal theory of `K`. By
`exists_embedding_ultraproduct` it embeds into an ultraproduct of members of `K`. -/
theorem model_universalTheory (h : T.IsModelCompletionOf K) {M : Type w'} [L.Structure M]
    [Nonempty M] (hM : M ⊨ T) : M ⊨ universalTheory K := by
  refine ⟨fun σ hσ => ?_⟩
  have hT : T ⊨ᵇ σ := models_sentence_iff.2 fun N => by
    let e : N ≃[L] N.ulift.{u, v, max u v, w} := Equiv.inducedStructureEquiv _
    exact (e.toElementaryEmbedding.map_sentence σ).2 (hσ.2 _ (h.of_model N.ulift))
  exact hT.realize_sentence M

/-- A model completion of a class with a nonempty member is satisfiable. -/
theorem isSatisfiable (h : T.IsModelCompletionOf K)
    (hne : ∃ (M : Type (max u v w)) (_ : L.Structure M), Nonempty M ∧ K M) : T.IsSatisfiable := by
  obtain ⟨M, _, _, hM⟩ := hne
  obtain ⟨N, -⟩ := h.exists_embedding M hM
  exact Model.isSatisfiable N

/-- A model completion of a class with the joint embedding property is complete. -/
theorem isComplete (h : T.IsModelCompletionOf K)
    (hne : ∃ (M : Type (max u v w)) (_ : L.Structure M), Nonempty M ∧ K M)
    (hjoint : JointEmbeddingProperty K) : T.IsComplete := by
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2
    ⟨h.isSatisfiable hne, fun M N => ?_⟩
  let i : M ≃[L] M.ulift.{u, v, max u v, w} := Equiv.inducedStructureEquiv _
  let j : N ≃[L] N.ulift.{u, v, max u v, w} := Equiv.inducedStructureEquiv _
  obtain ⟨P, _, hP, ⟨f⟩, ⟨g⟩⟩ := hjoint _ _ (h.of_model M.ulift) (h.of_model N.ulift)
  have : Nonempty P := .map f inferInstance
  obtain ⟨Q, ⟨e⟩⟩ := h.exists_embedding P hP
  have hqe := h.hasQuantifierElimination
  exact (hqe.toElementaryEmbedding ((e.comp f).comp i.toEmbedding)).elementarilyEquivalent.trans
    (hqe.toElementaryEmbedding ((e.comp g).comp j.toEmbedding)).elementarilyEquivalent.symm

/-- If the language has no constant symbols and no relation symbols of arity `0`, then a model
completion of a class with a nonempty member is complete. The joint embedding property is not
needed. -/
theorem isComplete_of_isEmpty [IsEmpty L.Constants] [IsEmpty (L.Relations 0)]
    (h : T.IsModelCompletionOf K)
    (hne : ∃ (M : Type (max u v w)) (_ : L.Structure M), Nonempty M ∧ K M) : T.IsComplete := by
  refine h.hasQuantifierElimination.isComplete (h.isSatisfiable hne) fun M N _ _ _ _ _ _ => ?_
  let e : L.PartialEquiv M N := (default : L.FGEquiv M N).1
  exact ⟨e.dom, inferInstance, ⟨Substructure.subtype _⟩, ⟨e.toEmbedding⟩⟩

/-- If a complete theory is a model completion of a class with an infinite member, then all its
models are infinite. -/
theorem infinite (h : T.IsModelCompletionOf K) (hT : T.IsComplete)
    (hinf : ∃ (M : Type (max u v w)) (_ : L.Structure M), Infinite M ∧ K M) (M : Type w')
    [L.Structure M] [Nonempty M] [M ⊨ T] : Infinite M := by
  obtain ⟨M₀, _, _, hM₀⟩ := hinf
  obtain ⟨N, ⟨f⟩⟩ := h.exists_embedding M₀ hM₀
  have : Infinite N := .of_injective f f.injective
  exact (hT.models_elementarily_equivalent N M).infinite

/-- If every finite nonempty member of `K` has a proper extension in `K`, then all models of the
model completion are infinite. -/
theorem infinite_of_proper_extension (h : T.IsModelCompletionOf K)
    (hproper : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [Finite M], K M →
      ∃ (N : Type (max u v w)) (_ : L.Structure N) (f : M ↪[L] N), K N ∧ ¬Function.Surjective f)
    (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T] : Infinite M := by
  by_contra hM
  rw [not_infinite_iff_finite] at hM
  obtain ⟨N, _, f, hN, hf⟩ := hproper M (h.of_model M)
  obtain ⟨b, hb⟩ := not_forall.1 hf
  -- the formula which says that `y` is different from all elements of `M`
  let φ : L.Formula (M ⊕ Fin 1) := Formula.iInf fun m : M =>
    ((Term.var (Sum.inl m)).equal (Term.var (Sum.inr 0))).not
  have hφ : φ.IsQF := BoundedFormula.IsQF.iInf fun m => (Formula.isAtomic_equal _ _).isQF.not
  obtain ⟨c, hc⟩ := h.isExistentiallyClosed hN f φ hφ ⟨fun _ => b, by
    simpa [φ] using fun m => not_exists.1 hb m⟩
  simp [φ] at hc

end Theory.IsModelCompletionOf

/-! ### The main theorems -/

/-- Let `T₀` be a universal theory with the local extension condition, and let `K` be the class of
its models in some universe. Then `T₀.ecAxioms` is a model completion of `K`. -/
theorem Theory.HasLocalExtensions.isModelCompletionOf {T₀ : L.Theory} [T₀.IsUniversal]
    (h : T₀.HasLocalExtensions) {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop}
    (hK : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T₀ ↔ K M) :
    T₀.ecAxioms.IsModelCompletionOf K where
  of_model M _ _ hM := (hK M).1 (Theory.model_ecAxioms_iff.1 hM).1
  exists_embedding M _ _ hM := by
    have := (hK M).2 hM
    exact Theory.exists_embedding_ecAxioms.{u, v, max u v w} T₀ M
  hasQuantifierElimination := h.hasQuantifierElimination

/-- A universal class `K` with the local extension property has a model completion. -/
theorem IsUniversalClass.isModelCompletionOf
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop} (hK : IsUniversalClass K)
    (hext : LocalExtensionProperty K) :
    (universalTheory K).ecAxioms.IsModelCompletionOf K :=
  (hext.hasLocalExtensions fun _ _ _ => hK.model_universalTheory_iff).isModelCompletionOf
    fun _ _ _ => hK.model_universalTheory_iff

/-- **The model completion of a universal class.** Let `K` be a universal class with the joint
embedding property and the local extension property, and suppose that `K` has an infinite member.
Then there is a complete theory `T` with quantifier elimination such that
* all models of `T` are infinite and belong to `K`;
* every nonempty member `M` of `K` embeds into a model of `T` with at most `|M| + |L| + ℵ₀`
  elements;
* every model of `T` is existentially closed in every member of `K` that contains it. -/
theorem IsUniversalClass.exists_modelCompletion
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop} (hK : IsUniversalClass K)
    (hinf : ∃ (M : Type (max u v w)) (_ : L.Structure M), Infinite M ∧ K M)
    (hjoint : JointEmbeddingProperty K) (hext : LocalExtensionProperty K) :
    ∃ T : L.Theory, T.IsComplete ∧ Theory.HasQuantifierElimination.{0} T ∧
      (∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M ∧ K M) ∧
      (∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], K M →
        ∃ N : Theory.ModelType.{u, v, max u v w} T, Nonempty (M ↪[L] N) ∧
          #N ≤ max (max ℵ₀ #M) (Cardinal.lift.{w} L.card)) ∧
      ∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M] [M ⊨ T]
        (f : M ↪[L] N), K N → f.IsExistentiallyClosed := by
  have h := hK.isModelCompletionOf hext
  have hT := h.isComplete (by
    obtain ⟨M, _, _, hM⟩ := hinf
    exact ⟨M, _, inferInstance, hM⟩) hjoint
  exact ⟨_, hT, h.hasQuantifierElimination, fun M _ _ _ => ⟨h.infinite hT hinf M, h.of_model M⟩,
    h.exists_embedding_card_le, fun M N _ _ _ _ f hN => h.isExistentiallyClosed hN f⟩

/-- **The model completion of a universal theory.** Let `T₀` be a universal theory with an infinite
model. Suppose that any two models of `T₀` embed into a third one and that the class of the models
of `T₀` has the local extension property. Then there is a complete theory `T ⊇ T₀` with quantifier
elimination such that
* all models of `T` are infinite;
* every model `M` of `T₀` embeds into a model of `T` with at most `|M| + |L| + ℵ₀` elements;
* every model of `T` is existentially closed in every model of `T₀` that contains it. -/
theorem Theory.exists_modelCompletion (T₀ : L.Theory) [T₀.IsUniversal]
    (hinf : ∃ (M : Type (max u v w)) (_ : L.Structure M), Infinite M ∧ M ⊨ T₀)
    (hjoint : JointEmbeddingProperty fun (M : Type (max u v w)) [L.Structure M] => M ⊨ T₀)
    (hext : LocalExtensionProperty fun (M : Type (max u v w)) [L.Structure M] => M ⊨ T₀) :
    ∃ T : L.Theory, T₀ ⊆ T ∧ T.IsComplete ∧ HasQuantifierElimination.{0} T ∧
      (∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M) ∧
      (∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T₀],
        ∃ N : ModelType.{u, v, max u v w} T, Nonempty (M ↪[L] N) ∧
          #N ≤ max (max ℵ₀ #M) (Cardinal.lift.{w} L.card)) ∧
      ∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M] [M ⊨ T] [N ⊨ T₀]
        (f : M ↪[L] N), f.IsExistentiallyClosed := by
  have h := (hext.hasLocalExtensions fun _ _ _ => Iff.rfl).isModelCompletionOf fun _ _ _ => Iff.rfl
  have hT := h.isComplete (by
    obtain ⟨M, _, _, hM⟩ := hinf
    exact ⟨M, _, inferInstance, hM⟩) hjoint
  exact ⟨_, T₀.subset_ecAxioms, hT, h.hasQuantifierElimination, fun M _ _ _ => h.infinite hT hinf M,
    fun M _ _ hM => h.exists_embedding_card_le M hM, fun M N _ _ _ _ hN f =>
      h.isExistentiallyClosed hN f⟩

end FirstOrder.Language
