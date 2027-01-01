module

public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0021.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# The interpreted field and its isomorphism: definitions

Let `K` be a field with the valuation ring `V`, let `M` be a structure that is interpreted in the
valued field `K` (`Trichotomy.InducedReduct`), and let `F` be a ring that is interpreted in `M`
(`Trichotomy.InterpRing`). An element of `F` is represented by a tuple of elements of `M`, and each
of these elements is represented by a tuple of elements of `K`. So an element of `F` is represented
by a tuple of tuples from `K` (`P0021.Represents`). This file has the notions that occur in Theorem
1.2 (ii) of the paper.

* `P0021.EmbedsInField V I` and `P0021.EmbedsInResidueField V I`: there is an injective map from the
  universe of `M` to a power of `K`, or to a power of the residue field `k`, that is definable in
  the valued field `K`. These are the two cases of Theorem 1.2 (i) (`P0021.exists_embedding`).
* `P0021.IsDefinableToField V I D e` and `P0021.IsDefinableToResidueField V I D e`: the map `e` from
  `F` to `K`, or to `k`, is definable in the valued field `K`.
* `Trichotomy.InterpRing.IsDefinable D S`: the subset `S` of a power of `F` is definable in `M`.

*Definable* means definable with parameters. Elements of the residue field are represented by
elements of `V`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w' w

/-- Let `F` be a ring that is interpreted in the structure `M`. A subset `S` of a power of `F` is
*definable in `M`* if the set of the tuples from `M` that represent the elements of `S` is definable
in `M`. -/
def Trichotomy.InterpRing.IsDefinable {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]
    {F : Type w} [Ring F] (D : Trichotomy.InterpRing L' M F) {m : ℕ} (S : Set (Fin m → F)) : Prop :=
  (univ : Set M).Definable L' {z : Fin m × Fin D.n → M |
    (∀ i, (fun j => z (i, j)) ∈ D.carrier) ∧ (fun i => D.proj fun j => z (i, j)) ∈ S}

namespace P0021

variable {K : Type u} [Field K] (V : ValuationSubring K) {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M]

/-- There is an injective map from the universe of `M` to a power of `K` that is definable in the
valued field `K`. -/
def EmbedsInField (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M) : Prop :=
  letI := V.valStructure
  ∃ (n : ℕ) (e : M → Fin n → K), Function.Injective e ∧
    (univ : Set K).Definable valLang {z : Fin I.n ⊕ Fin n → K |
      z ∘ .inl ∈ I.carrier ∧ e (I.proj (z ∘ .inl)) = z ∘ .inr}

/-- There is an injective map from the universe of `M` to a power of the residue field that is
definable in the valued field `K`. -/
def EmbedsInResidueField (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M) :
    Prop :=
  letI := V.valStructure
  ∃ (n : ℕ) (e : M → Fin n → IsLocalRing.ResidueField V), Function.Injective e ∧
    (univ : Set K).Definable valLang {z : Fin I.n ⊕ Fin n → K |
      z ∘ .inl ∈ I.carrier ∧ ∃ h : ∀ i, z (.inr i) ∈ V,
        e (I.proj (z ∘ .inl)) = fun i => IsLocalRing.residue V ⟨z (.inr i), h i⟩}

variable {V} {F : Type w} [Ring F]

/-- The structure `M` is interpreted in the valued field `K`, and the ring `F` is interpreted in
`M`. The family `z` of tuples from `K` *represents* the element `x` of `F`: every tuple `z (i, ·)`
represents an element of `M`, and the tuple of these elements of `M` represents `x`. -/
def Represents (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (D : Trichotomy.InterpRing L' M F) (z : letI := V.valStructure; Fin D.n × Fin I.n → K) (x : F) :
    Prop :=
  letI := V.valStructure
  (∀ i, (fun j => z (i, j)) ∈ I.carrier) ∧
    (fun i => I.proj fun j => z (i, j)) ∈ D.carrier ∧ D.proj (fun i => I.proj fun j => z (i, j)) = x

variable (V)

/-- The map `e` from the interpreted ring `F` to `K` is definable in the valued field `K`. -/
def IsDefinableToField (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (D : Trichotomy.InterpRing L' M F) (e : F → K) : Prop :=
  letI := V.valStructure
  (univ : Set K).Definable valLang {z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K |
    ∃ x, Represents I D (z ∘ .inl) x ∧ e x = z (.inr 0)}

/-- The map `e` from the interpreted ring `F` to the residue field is definable in the valued field
`K`. -/
def IsDefinableToResidueField (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (D : Trichotomy.InterpRing L' M F) (e : F → IsLocalRing.ResidueField V) : Prop :=
  letI := V.valStructure
  (univ : Set K).Definable valLang {z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K |
    ∃ x, Represents I D (z ∘ .inl) x ∧
      ∃ h : z (.inr 0) ∈ V, e x = IsLocalRing.residue V ⟨z (.inr 0), h⟩}

end P0021
