module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Skolem
public import Mathlib.ModelTheory.Ultraproducts
public import Formalized.Vendor.TauCeti.ModelTheory.Supplement
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Universal classes of structures

A class `K` of `L`-structures is given by a predicate `K : ∀ (M : Type w) [L.Structure M], Prop`. It
is called a *universal class* if it is axiomatized by universal sentences. As usual for theories,
only nonempty structures are considered here: the class `K` may contain empty structures, but the
statements say nothing about them.

## Main definitions

* `FirstOrder.Language.universalTheory K`: the set of all universal sentences that are true in all
  nonempty members of `K`.
* `FirstOrder.Language.IsUniversalClass K`: every nonempty model of `universalTheory K` belongs to
  `K`. By `FirstOrder.Language.isUniversalClass_iff_exists` this means that there is a set of
  universal sentences whose nonempty models are the nonempty members of `K`.
* `FirstOrder.Language.JointEmbeddingProperty K` and
  `FirstOrder.Language.LocalExtensionProperty K`: two properties that are used for the construction
  of a model completion in `Formalized.Common.ModelCompanion`.

## Main results

* `FirstOrder.Language.exists_embedding_ultraproduct`: every nonempty model of `universalTheory K`,
  in any universe, embeds into an ultraproduct of nonempty members of `K`.
* `FirstOrder.Language.isUniversalClass_of_ultraproduct`: a class is universal if it is closed under
  isomorphisms, substructures and ultraproducts.
* `FirstOrder.Language.isUniversalClass_of_finset`: a class is universal if it contains every
  structure of which every finite part looks like a finite part of a member of the class.
* `FirstOrder.Language.model_universalTheory_of_forall_elementaryEmbedding`: a structure in any
  universe is a model of `universalTheory K` if all structures that embed elementarily into it
  belong to `K`.
* `FirstOrder.Language.LocalExtensionProperty.of_finset` and
  `FirstOrder.Language.LocalExtensionProperty.of_boundedFormula`: two ways to verify the local
  extension property.

Three tools may be of independent use.

* `FirstOrder.Language.Formula.allClosure`: the universal closure of a formula, the counterpart of
  `FirstOrder.Language.Formula.exClosure` in Mathlib.
* `FirstOrder.Language.Formula.exists_isQF_forall_realize_iff`: a quantifier-free formula which says
  that a tuple satisfies the same formulas as a given one, among finitely many quantifier-free
  formulas.
* `FirstOrder.Language.BoundedFormula.IsQF.exists_finset_isAtomic`: the truth of a quantifier-free
  formula is determined by the truth of finitely many atomic formulas.

## References

The characterization of universal classes by ultraproducts is also proved in the project
compact-lascar by A. Chernikov (<https://github.com/archernikov/compact-lascar>, Apache-2.0), file
`CompactLascarProof/UniversalClass.lean`. The proof given here has the same structure, but it uses
the libraries Mathlib and TauCeti.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w w'

variable {L : Language.{u, v}}

/-! ### Tools for formulas -/

section Formula

variable {α : Type*}

open Classical in
/-- The universal closure of a formula: the sentence which says that the formula holds for all
values of its free variables. It is the counterpart of `Formula.exClosure`. -/
noncomputable def Formula.allClosure (φ : L.Formula α) : L.Sentence :=
  iAlls φ.freeVarFinset (Formula.relabel Sum.inr (φ.restrictFreeVar id))

/-- In a nonempty structure the universal closure of a formula is true if and only if the formula
holds at all tuples. -/
theorem Formula.realize_allClosure {φ : L.Formula α} {M : Type*} [L.Structure M] [Nonempty M] :
    M ⊨ φ.allClosure ↔ ∀ x : α → M, φ.Realize x := by
  classical
  simp only [allClosure, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  refine ⟨fun h x => ?_, fun h y => ?_⟩
  · exact (BoundedFormula.realize_restrictFreeVar (v := fun a : φ.freeVarFinset => x a) x
      (fun _ => rfl)).1 (h fun a => x a)
  · refine (BoundedFormula.realize_restrictFreeVar (f := id) (v := y)
      (fun a => if ha : a ∈ φ.freeVarFinset then y ⟨a, ha⟩ else Classical.arbitrary M)
      (fun a => ?_)).2 (h _)
    simp

/-- The universal closure of a quantifier-free formula is a universal sentence. -/
theorem BoundedFormula.IsQF.isUniversal_allClosure {φ : L.Formula α} (h : φ.IsQF) :
    φ.allClosure.IsUniversal := by
  classical
  exact ((h.restrictFreeVar _).relabel _).isUniversal_iAlls

/-- Let `s` be a finite set of quantifier-free formulas and let `a` be a tuple in a structure `N`.
There is a quantifier-free formula which says about a tuple `x` in any structure that `x` satisfies
the same formulas from `s` as `a`. -/
theorem Formula.exists_isQF_forall_realize_iff (s : Finset (L.Formula α)) (hs : ∀ θ ∈ s, θ.IsQF)
    {N : Type w'} [L.Structure N] (a : α → N) :
    ∃ γ : L.Formula α, γ.IsQF ∧ γ.Realize a ∧ ∀ {M : Type w} [L.Structure M] {x : α → M},
      γ.Realize x ↔ ∀ θ ∈ s, (θ.Realize x ↔ θ.Realize a) := by
  classical
  let γ : s → L.Formula α := fun θ => if θ.1.Realize a then θ.1 else θ.1.not
  have hγ (θ : s) : (γ θ).IsQF := by
    dsimp only [γ]
    split_ifs
    exacts [hs _ θ.2, (hs _ θ.2).not]
  refine ⟨Formula.iInf γ, BoundedFormula.IsQF.iInf hγ, Formula.realize_iInf.2 fun θ => ?_,
    fun {M _ x} => ?_⟩
  · dsimp only [γ]
    split_ifs with h
    exacts [h, Formula.realize_not.2 h]
  · rw [Formula.realize_iInf, Subtype.forall]
    refine forall₂_congr fun θ hθ => ?_
    dsimp only [γ]
    split_ifs with h
    · exact (iff_true_right h).symm
    · rw [Formula.realize_not]
      exact (iff_false_right h).symm

/-- The truth of a quantifier-free formula at a tuple is determined by the truth of finitely many
atomic formulas. -/
theorem BoundedFormula.IsQF.exists_finset_isAtomic {φ : L.Formula α} (hφ : φ.IsQF) :
    ∃ s : Finset (L.Formula α), (∀ θ ∈ s, θ.IsAtomic) ∧
      ∀ {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {x : α → M} {y : α → N},
        (∀ θ ∈ s, (θ.Realize x ↔ θ.Realize y)) → (φ.Realize x ↔ φ.Realize y) := by
  classical
  induction hφ with
  | falsum => exact ⟨∅, by simp, fun _ => Iff.rfl⟩
  | of_isAtomic h => exact ⟨{_}, by simpa using h, fun h => h _ (Finset.mem_singleton_self _)⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨s, hs, hs'⟩ := ih₁
    obtain ⟨t, ht, ht'⟩ := ih₂
    exact ⟨s ∪ t, fun θ hθ => (Finset.mem_union.1 hθ).elim (hs θ) (ht θ), fun h => imp_congr
      (hs' fun θ hθ => h θ (Finset.mem_union_left _ hθ))
      (ht' fun θ hθ => h θ (Finset.mem_union_right _ hθ))⟩

end Formula

/-! ### Universal classes -/

/-- The universal theory of a class `K` of `L`-structures: the set of all universal sentences that
are true in all nonempty members of `K`. -/
def universalTheory (K : ∀ (M : Type w) [L.Structure M], Prop) : L.Theory :=
  {σ | σ.IsUniversal ∧ ∀ (M : Type w) [L.Structure M] [Nonempty M], K M → M ⊨ σ}

instance universalTheory.isUniversal (K : ∀ (M : Type w) [L.Structure M], Prop) :
    (universalTheory K).IsUniversal :=
  ⟨fun _ h => h.1⟩

/-- A class `K` of `L`-structures is a **universal class** if it is axiomatized by universal
sentences: every nonempty structure in which all universal sentences hold that are true in the
nonempty members of `K` belongs to `K`. -/
def IsUniversalClass (K : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ universalTheory K → K M

section Class

variable {K : ∀ (M : Type w) [L.Structure M], Prop}

/-- Every nonempty member of `K` is a model of the universal theory of `K`. -/
theorem model_universalTheory {M : Type w} [L.Structure M] [Nonempty M] (h : K M) :
    M ⊨ universalTheory K :=
  ⟨fun _ hσ => hσ.2 M h⟩

/-- The nonempty models of the universal theory of a universal class `K` are the nonempty members of
`K`. -/
theorem IsUniversalClass.model_universalTheory_iff (hK : IsUniversalClass K) {M : Type w}
    [L.Structure M] [Nonempty M] : M ⊨ universalTheory K ↔ K M :=
  ⟨hK M, model_universalTheory⟩

/-- A class is universal if and only if there is a set of universal sentences whose nonempty models
are the nonempty members of the class. -/
theorem isUniversalClass_iff_exists : IsUniversalClass K ↔ ∃ T₀ : L.Theory, T₀.IsUniversal ∧
    ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T₀ ↔ K M := by
  refine ⟨fun h => ⟨universalTheory K, inferInstance, fun M _ _ => h.model_universalTheory_iff⟩, ?_⟩
  rintro ⟨T₀, hT₀, h⟩ M _ _ hM
  exact (h M).1 ⟨fun σ hσ => hM.realize_of_mem σ ⟨hT₀.isUniversal_of_mem hσ, fun N _ _ hN =>
    ((h N).2 hN).realize_of_mem σ hσ⟩⟩

/-- If `M` is a model of the universal theory of `K`, then every quantifier-free formula that is
true in `M` is realized in a member of `K`. The structure `M` may live in any universe. -/
theorem exists_realize_of_model_universalTheory {M : Type w'} [L.Structure M] [Nonempty M]
    (hM : M ⊨ universalTheory K) {ψ : L.Formula M} (hψ : ψ.IsQF) (h : ψ.Realize id) :
    ∃ (N : Type w) (_ : L.Structure N) (x : M → N), K N ∧ ψ.Realize x := by
  by_contra! hN
  have hσ : ψ.not.allClosure ∈ universalTheory K := ⟨hψ.not.isUniversal_allClosure, fun N _ _ hKN =>
    Formula.realize_allClosure.2 fun x => Formula.realize_not.2 (hN N _ x hKN)⟩
  exact Formula.realize_not.1 (Formula.realize_allClosure.1 (hM.realize_of_mem _ hσ) id) h

/-- Every finite part of a model `M` of the universal theory of `K` looks like a finite part of a
member of `K`: for every finite set `s` of quantifier-free formulas in variables from `M` there is a
map `x` from `M` to a member of `K` that satisfies the same formulas from `s` as the identity map
of `M`. The structure `M` may live in any universe. -/
theorem exists_forall_realize_iff_of_model_universalTheory {M : Type w'} [L.Structure M]
    [Nonempty M] (hM : M ⊨ universalTheory K) (s : Finset (L.Formula M)) (hs : ∀ θ ∈ s, θ.IsQF) :
    ∃ (N : Type w) (_ : L.Structure N) (x : M → N), K N ∧
      ∀ θ ∈ s, (θ.Realize x ↔ θ.Realize id) := by
  obtain ⟨γ, hγ, hγM, hγN⟩ := Formula.exists_isQF_forall_realize_iff s hs (id : M → M)
  obtain ⟨N, _, x, hN, hx⟩ := exists_realize_of_model_universalTheory hM hγ hγM
  exact ⟨N, _, x, hN, hγN.1 hx⟩

/-- A class `K` is universal if it contains every nonempty structure `M` with the following
property: for every finite set `s` of quantifier-free formulas in variables from `M` there is a map
`x` from `M` to a member of `K` such that `x` satisfies the same formulas from `s` as the identity
map of `M`. In other words, every finite part of `M` looks like a finite part of a member
of `K`. -/
theorem isUniversalClass_of_finset
    (h : ∀ (M : Type w) [L.Structure M] [Nonempty M],
      (∀ s : Finset (L.Formula M), (∀ θ ∈ s, θ.IsQF) →
        ∃ (N : Type w) (_ : L.Structure N) (x : M → N), K N ∧
          ∀ θ ∈ s, (θ.Realize x ↔ θ.Realize id)) → K M) :
    IsUniversalClass K :=
  fun M _ _ hM => h M (exists_forall_realize_iff_of_model_universalTheory hM)

/-- **Embedding into an ultraproduct.** Every nonempty model `M` of the universal theory of `K`
embeds into an ultraproduct of nonempty members of `K`. The structure `M` may live in any universe,
independently of the universe of the members of `K`. -/
theorem exists_embedding_ultraproduct {M : Type w'} [L.Structure M] [Nonempty M]
    (hM : M ⊨ universalTheory K) :
    ∃ (ι : Type (max u v w')) (U : Ultrafilter ι) (N : ι → Type w) (_ : ∀ i, L.Structure (N i))
      (_ : ∀ i, Nonempty (N i)),
        (∀ i, K (N i)) ∧ Nonempty (M ↪[L] (U : Filter ι).Product N) := by
  classical
  -- the index set consists of the finite sets of quantifier-free formulas in variables from `M`
  let D := {ψ : L.Formula M // ψ.IsQF}
  have hD (s : Finset D) : ∃ (N : Type w) (_ : L.Structure N) (x : M → N), K N ∧
      ∀ ψ ∈ s, (ψ.1.Realize x ↔ ψ.1.Realize id) := by
    obtain ⟨N, _, x, hN, hx⟩ := exists_forall_realize_iff_of_model_universalTheory hM
      (s.map (Function.Embedding.subtype _)) (by simp +contextual)
    exact ⟨N, _, x, hN, fun ψ hψ => hx _ (Finset.mem_map_of_mem _ hψ)⟩
  choose N _ x hN hx using hD
  have hne (s : Finset D) : Nonempty (N s) := ⟨x s (Classical.arbitrary M)⟩
  let U : Ultrafilter (Finset D) := Ultrafilter.of Filter.atTop
  obtain ⟨f, -⟩ := exists_embedding_eq_of_isQF_realize (L := L) (M := M)
    (N := (U : Filter (Finset D)).Product N) (z := fun m => ((fun s => x s m : ∀ s, N s) : _))
    fun ψ h1 h2 => (Ultraproduct.realize_formula_cast ψ fun m s => x s m).2 <|
      (Ultrafilter.of_le Filter.atTop) <| Filter.mem_of_superset
        (Filter.mem_atTop ({⟨ψ, h1⟩} : Finset D)) fun s hs =>
          (hx s _ (Finset.singleton_subset_iff.1 hs)).2 h2
  exact ⟨Finset D, U, N, _, hne, hN, ⟨f⟩⟩

end Class

/-- **Universal classes and ultraproducts.** A class of structures is universal if it is closed
under ultraproducts of nonempty structures and contains every nonempty structure that embeds into
one of its members. The latter means that it is closed under isomorphisms and nonempty
substructures. -/
theorem isUniversalClass_of_ultraproduct {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop}
    (hsub : ∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M],
      (M ↪[L] N) → K N → K M)
    (hultra : ∀ (ι : Type (max u v w)) (U : Ultrafilter ι) (N : ι → Type (max u v w))
      [∀ i, L.Structure (N i)] [∀ i, Nonempty (N i)], (∀ i, K (N i)) →
        K ((U : Filter ι).Product N)) :
    IsUniversalClass K := by
  intro M _ _ hM
  obtain ⟨ι, U, N, _, _, hN, ⟨f⟩⟩ := exists_embedding_ultraproduct hM
  exact hsub _ _ f (hultra ι U N hN)

/-- A nonempty structure `M` is a model of the universal theory of `K` if all structures that embed
elementarily into `M` belong to `K`. The structure `M` may live in any universe.

Let a class be given in all universes that contain the language, and suppose that it is closed under
substructures and ultraproducts. By this theorem and `exists_embedding_ultraproduct`, its universal
theory does not depend on the universe from which the members are taken, and in each of these
universes the nonempty models of this theory are the nonempty members of the class. -/
theorem model_universalTheory_of_forall_elementaryEmbedding
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop} {M : Type w'} [L.Structure M] [Nonempty M]
    (h : ∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N], (N ↪ₑ[L] M) → K N) :
    M ⊨ universalTheory K := by
  obtain ⟨S, _⟩ := exists_small_elementarySubstructure L M
  have : Small.{max u v w} S := small_lift.{_, w, max u v} S
  let e : S ≃ Shrink.{max u v w} S := equivShrink S
  let _ : L.Structure (Shrink.{max u v w} S) := e.inducedStructure
  let f : Shrink.{max u v w} S ↪ₑ[L] M :=
    S.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding
  have : Nonempty (Shrink.{max u v w} S) := f.elementarilyEquivalent.nonempty_iff.2 ‹_›
  exact ⟨fun σ hσ => (f.map_sentence σ).1 (hσ.2 _ (h _ f))⟩

/-! ### The joint embedding property and the local extension property -/

/-- The joint embedding property of a class `K`: any two nonempty members of `K` embed into a
third one. -/
def JointEmbeddingProperty (K : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N], K M → K N →
    ∃ (P : Type w) (_ : L.Structure P), K P ∧ Nonempty (M ↪[L] P) ∧ Nonempty (N ↪[L] P)

/-- The local extension property of a class `K`. Let `φ (x, y)` be a quantifier-free formula in a
tuple `x` and one variable `y`, and let `a` and `b` in a member `N` of `K` satisfy `φ (a, b)`. Then
there is a quantifier-free formula `γ (x)` that holds at `a` and ensures a solution of `φ`: whenever
`γ` holds at a tuple `a'` of a member `M` of `K`, then `M` has an extension `M'` in `K` which
contains an element `b'` with `φ (a', b')`. -/
def LocalExtensionProperty (K : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ∀ ⦃k : ℕ⦄ (φ : L.Formula (Fin k ⊕ Fin 1)), φ.IsQF →
    ∀ (N : Type w) [L.Structure N], K N → ∀ (a : Fin k → N) (b : N),
      φ.Realize (Sum.elim a fun _ => b) →
        ∃ γ : L.Formula (Fin k), γ.IsQF ∧ γ.Realize a ∧
          ∀ (M : Type w) [L.Structure M] [Nonempty M], K M → ∀ a' : Fin k → M, γ.Realize a' →
            ∃ (M' : Type w) (_ : L.Structure M') (f : M ↪[L] M') (b' : M'),
              K M' ∧ φ.Realize (Sum.elim (f ∘ a') fun _ => b')

/-- A criterion for the local extension property in which only finite sets of formulas are
considered. Let `a` and `b` be given in a member `N` of `K`, and let `Φ` be a finite set of atomic
formulas in `(x, y)`. Suppose that there is a finite set `Ψ` of quantifier-free formulas in `x` with
the following property: if a tuple `a'` of a member `M` of `K` satisfies the same formulas from `Ψ`
as `a`, then `M` has an extension in `K` with an element `b'` such that `(a', b')` satisfies the
same formulas from `Φ` as `(a, b)`. Then `K` has the local extension property. -/
theorem LocalExtensionProperty.of_finset {K : ∀ (M : Type w) [L.Structure M], Prop}
    (h : ∀ ⦃k : ℕ⦄ (Φ : Finset (L.Formula (Fin k ⊕ Fin 1))), (∀ θ ∈ Φ, θ.IsAtomic) →
      ∀ (N : Type w) [L.Structure N], K N → ∀ (a : Fin k → N) (b : N),
        ∃ Ψ : Finset (L.Formula (Fin k)), (∀ ψ ∈ Ψ, ψ.IsQF) ∧
          ∀ (M : Type w) [L.Structure M] [Nonempty M], K M → ∀ a' : Fin k → M,
            (∀ ψ ∈ Ψ, (ψ.Realize a' ↔ ψ.Realize a)) →
              ∃ (M' : Type w) (_ : L.Structure M') (f : M ↪[L] M') (b' : M'), K M' ∧
                ∀ θ ∈ Φ, (θ.Realize (Sum.elim (f ∘ a') fun _ => b') ↔
                  θ.Realize (Sum.elim a fun _ => b))) :
    LocalExtensionProperty K := by
  intro k φ hφ N _ hN a b hb
  obtain ⟨Φ, hΦ, hφΦ⟩ := hφ.exists_finset_isAtomic
  obtain ⟨Ψ, hΨ, hs⟩ := h Φ hΦ N hN a b
  obtain ⟨γ, hγ, hγa, hγΨ⟩ := Formula.exists_isQF_forall_realize_iff Ψ hΨ a
  refine ⟨γ, hγ, hγa, fun M _ _ hM a' ha' => ?_⟩
  obtain ⟨M', _, f, b', hM', hb'⟩ := hs M hM a' (hγΨ.1 ha')
  exact ⟨M', _, f, b', hM', (hφΦ hb').2 hb⟩

/-- The local extension property may be checked for formulas `φ (x, y)` in which `y` is a bound
variable in the sense of `BoundedFormula`. -/
theorem LocalExtensionProperty.of_boundedFormula {K : ∀ (M : Type w) [L.Structure M], Prop}
    (h : ∀ ⦃k : ℕ⦄ (φ : L.BoundedFormula (Fin k) 1), φ.IsQF →
      ∀ (N : Type w) [L.Structure N], K N → ∀ (a : Fin k → N) (b : Fin 1 → N), φ.Realize a b →
        ∃ γ : L.Formula (Fin k), γ.IsQF ∧ γ.Realize a ∧
          ∀ (M : Type w) [L.Structure M] [Nonempty M], K M → ∀ a' : Fin k → M, γ.Realize a' →
            ∃ (M' : Type w) (_ : L.Structure M') (f : M ↪[L] M') (b' : Fin 1 → M'),
              K M' ∧ φ.Realize (f ∘ a') b') :
    LocalExtensionProperty K := by
  intro k φ hφ N _ hN a b hb
  let φ' : L.BoundedFormula (Fin k) 1 := BoundedFormula.relabel id φ
  have hφ' : φ'.IsQF := hφ.relabel _
  have key {P : Type w} [L.Structure P] (x : Fin k → P) (y : Fin 1 → P) :
      φ'.Realize x y ↔ Formula.Realize φ (Sum.elim x y) := by
    rw [BoundedFormula.realize_relabel, Formula.Realize]
    exact iff_of_eq (congrArg₂ _ rfl (Subsingleton.elim _ _))
  obtain ⟨γ, hγ, hγa, hγM⟩ := h φ' hφ' N hN a (fun _ => b) ((key _ _).2 hb)
  refine ⟨γ, hγ, hγa, fun M _ _ hM a' ha' => ?_⟩
  obtain ⟨M', _, f, b', hM', hb'⟩ := hγM M hM a' ha'
  refine ⟨M', _, f, b' 0, hM', ?_⟩
  rwa [key, show b' = fun _ => b' 0 from funext fun i => congrArg b' (Subsingleton.elim i 0)] at hb'

end FirstOrder.Language
