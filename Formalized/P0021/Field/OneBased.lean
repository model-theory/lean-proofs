module

public import Formalized.Common.Trichotomy.Defs
public import Mathlib.ModelTheory.ElementaryMaps
public import PaperLib.ModelTheory.Stability.DefinableClosure

/-!
# Structures that are not 1-based: definitions

Corollary 1.3 of the paper on P0021 is about structures of finite Morley rank. Such a structure is
*1-based* if in each of its elementary extensions every strongly minimal set is locally modular,
with the structure that is induced on it. Here the strongly minimal sets may also be quotients of
definable sets by definable equivalence relations.

* `Trichotomy.InducedReduct L R L' S` says that the set `S` is interpretable in the structure `R`,
  such that the relations of the structure `S` are definable in `R`. So `S` is the quotient of a
  definable set by a definable equivalence relation.
* `Trichotomy.InducedReduct.IsFull`: moreover, every relation on `S` that is definable in `R` is
  definable in the structure `S`. So the structure `S` is the one that `R` induces on this set.
* `P0021.OneBased L N`: for every elementary extension `N₁` of `N` and every set `S` that is
  interpretable in `N₁`, if `S` with the structure that is induced by `N₁` is strongly minimal, then
  this structure is locally modular.

If `S` is a strongly minimal set in `N₁`, that is, all definable subsets of `S` are finite or
cofinite also in the elementary extensions of `N₁`, then the structure that is induced on `S` is
strongly minimal. For structures of finite Morley rank the converse is also true, because definable
sets in a stable structure are stably embedded. So this is the definition of the paper. It makes
sense for all structures.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w w₁ u' v' w'

/-- Let `S` be interpreted in the structure `R`. The structure of `S` is *the induced one* if every
relation on `S` that is definable in `R` is definable in `S`. Here a relation on `S` is definable in
`R` if the corresponding relation between representatives is definable. -/
def Trichotomy.InducedReduct.IsFull {L : Language.{u, v}} {R : Type w} [L.Structure R]
    {L' : Language.{u', v'}} {S : Type w'} [L'.Structure S]
    (Q : Trichotomy.InducedReduct L R L' S) : Prop :=
  ∀ (k : ℕ) (X : Set (Fin k → S)), (univ : Set R).Definable L {z : Fin k × Fin Q.n → R |
    (∀ i, (fun j => z (i, j)) ∈ Q.carrier) ∧ (fun i => Q.proj fun j => z (i, j)) ∈ X} →
      (univ : Set S).Definable L' X

namespace P0021

/-- The structure `N` is *1-based*: in every elementary extension `N₁` of `N`, every definable set
`S`, possibly a quotient, that is strongly minimal with the structure induced by `N₁` is locally
modular with this structure.

The elementary extensions, the sets and their languages are taken from arbitrary universes, which
are parameters of the definition. -/
def OneBased (L : Language.{u, v}) (N : Type w) [L.Structure N] : Prop :=
  ∀ (N₁ : Type w₁) [L.Structure N₁], Nonempty (N ↪ₑ[L] N₁) →
    ∀ (L' : Language.{u', v'}) (S : Type w') [L'.Structure S]
      (Q : Trichotomy.InducedReduct L N₁ L' S),
      Q.IsFull → L'.IsStronglyMinimal S → Trichotomy.IsLocallyModular L' S

end P0021
