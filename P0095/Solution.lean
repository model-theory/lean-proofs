module

public import Formalized.P0095
public import Formalized.P0095.Arithmetic
public import Formalized.P0095.Converse
public import Formalized.P0095.CuttingOut
public import Formalized.P0095.FewSets
public import Formalized.P0095.LocallyFinite
public import Formalized.P0095.Rings
public import Formalized.P0095.Sorts.Codes
public import Formalized.P0095.Sorts.Several
public import Formalized.P0095.Sorts.Wild

/-!
# Minimal fields are algebraically closed

The theorems of `P0095.Challenge` with their proofs. The definitions come from
`Formalized.P0095.DefTools`, `Formalized.P0095.Structures`, `Formalized.P0095.CutPos`,
`Formalized.P0095.Arithmetic`, `Formalized.P0095.Sorts.Defs`, `Formalized.P0095.Sorts.Codes` and
`Formalized.P0095.Sorts.Wild`. The proof of Podewski's conjecture is in `Formalized.P0095`, and the
other proofs are in the files that are imported here. The comparison of the two files checks that
the definitions there and those in `P0095.Challenge` are the same.

A field that is one of the sorts of a structure is regarded here as a definable subset of a
structure with one sort. The files `Formalized.P0095.Sorts.Coding` and
`Formalized.P0095.Sorts.Several` justify this: they define structures with several sorts and their
definable sets directly, they show that the definable sets are the same, and they prove the theorem
on arithmetic for these structures themselves.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Set

universe u v w w'

namespace P0095

theorem isMinimal_iff_isAlgClosed (K : Type u) [Field K] [CompatibleRing K] :
    Language.ring.IsMinimal K ↔ IsAlgClosed K :=
  ⟨isAlgClosed_of_isMinimal K, fun _ => isMinimal_of_isAlgClosed K⟩

theorem isAlgClosed_of_isMinimal_expansion (K : Type w) [Field K] (L : Language.{u, v})
    [L.Structure K] [DefinesRing L K] (h : L.IsMinimal K) : IsAlgClosed K :=
  isAlgClosed_of_isMinimal_of_definesRing K L h

theorem partial_order_definable_from_equality {L : Language.{u, v}} {K : Type w} [Field K]
    [L.Structure K] [DefinesRing L K] [Language.empty.Structure K] (h : L.IsMinimal K)
    (r : K → K → Prop) [IsStrictOrder K r]
    (hr : (univ : Set K).Definable L {v : Fin 2 → K | r (v 0) (v 1)}) :
    (univ : Set K).Definable Language.empty {v : Fin 2 → K | r (v 0) (v 1)} :=
  definable_empty_of_isStrictOrder_of_isMinimal h r hr

theorem isMinimal_ring_dichotomy (R : Type w) [inst : NonUnitalRing R] (L : Language.{u, v})
    [L.Structure R] [DefinesRing L R] (h : L.IsMinimal R) :
    (∀ x y : R, x * y = 0) ∨
      ∃ F : Field R, F.toRing.toNonUnitalRing = inst ∧ IsAlgClosed R :=
  mul_eq_zero_or_isAlgClosed R L h

theorem not_isLocallyFinite_iff_cutting_out (K : Type u) [Field K] :
    ¬ IsLocallyFinite K ↔
      ∀ B : Finset K, ∃ Ω : Finset K, ∀ S : Finset K, Ω ⊆ S → ∀ A ⊆ B, ∃ a b c d : K,
        a * d - b * c ≠ 0 ∧ (∀ x ∈ B, c * x + d ≠ 0) ∧
          ∀ x ∈ B, (x ∈ A ↔ (a * x + b) / (c * x + d) ∈ S) :=
  cuttingOut_iff K

theorem arithmetic_of_cofinal_family {L : Language.{u, v}} {K : Type w} [Field K]
    [L.Structure K] [DefinesRing L K] (hK : ¬ IsLocallyFinite K) (h : HasCofinalFamily L K) :
    IsUniformlyDefinable L {S : Set K | S.Finite} ∧
      ((CharZero K → (univ : Set K).Definable₁ L (range (Nat.cast : ℕ → K))) ∧
        ∀ θ : K, Transcendental (⊥ : Subfield K) θ →
          (univ : Set K).Definable₁ L (range fun n : ℕ => θ ^ n)) ∧
      DefinesNat L K :=
  arithmetic_of_hasCofinalFamily hK h

theorem arithmetic_of_cofinal_family_of_part {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {K : Type w'} [Field K] {e : K → M}
    (he : IsDefinableRing L e) (hK : ¬ IsLocallyFinite K) (h : HasCofinalFamilyOn L (range e)) :
    IsUniformlyDefinable L {S : Set M | S.Finite ∧ S ⊆ range e} ∧
      ((CharZero K → (univ : Set M).Definable₁ L (range fun n : ℕ => e n)) ∧
        ∀ θ : K, Transcendental (⊥ : Subfield K) θ →
          (univ : Set M).Definable₁ L (range fun n : ℕ => e (θ ^ n))) ∧
      DefinesNat L M :=
  he.arithmetic_of_hasCofinalFamilyOn hK h

theorem finite_subsets_definable_of_cofinal_family {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {K : Type w'} [Field K] [Infinite K] {e : K → M}
    (he : IsDefinableRing L e) (h : HasCofinalFamilyOn L (range e)) :
    IsUniformlyDefinable L {S : Set M | S.Finite ∧ S ⊆ range e} :=
  he.isUniformlyDefinable_finite_of_infinite h

theorem undecidable_of_cofinal_family {L : Language.{0, 0}} [Finite L.Symbols] {M : Type w}
    [L.Structure M] {K : Type w'} [Field K] {e : K → M} (he : IsDefinableRing L e)
    (hK : ¬ IsLocallyFinite K) (h : HasCofinalFamilyOn L (range e)) : HasUndecidableTheory L M :=
  have : Finite (Σ n, L.Functions n) := .of_injective (β := L.Symbols) Sum.inl Sum.inl_injective
  have : Finite (Σ n, L.Relations n) := .of_injective (β := L.Symbols) Sum.inr Sum.inr_injective
  he.hasUndecidableTheory hK h

theorem wild_of_cofinal_family {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type w'}
    [Field K] {e : K → M} (he : IsDefinableRing L e) (hK : ¬ IsLocallyFinite K)
    (h : HasCofinalFamilyOn L (range e)) :
    (∃ D ⊆ range e, (univ : Set M).Definable₁ L D ∧ D.Infinite ∧ (range e \ D).Infinite) ∧
    (∃ (N : ℕ) (ψ : L.Formula (Fin 1 ⊕ Fin N)), HasIndependencePropertyOn (range e) ψ ∧
      HasStrictOrderPropertyOn (range e) ψ ∧ HasTreePropertyTwoOn (range e) ψ) ∧
    grothendieckRelations L M = ⊤ := by
  obtain ⟨D, -, -, hD, -, hDe, hD₁, hD₂, -⟩ := he.exists_definable_shift hK h
  obtain ⟨N, ψ, -, hψ⟩ := he.exists_formula_patterns hK h
  exact ⟨⟨D, hDe, hD, hD₁, hD₂⟩, ⟨N, ψ, hψ⟩, he.grothendieckRelations_eq_top hK h⟩

theorem isMinimal_of_finitely_many_classes {L : Language.{u, v}} {K : Type w} [Field K] [Infinite K]
    [L.Structure K] [DefinesRing L K]
    (h : ∃ 𝒞 : Set (Set K), 𝒞.Finite ∧ ∀ D : Set K, (univ : Set K).Definable₁ L D →
      ∃ C ∈ 𝒞, (symmDiff D C).Finite) : L.IsMinimal K ∧ IsAlgClosed K := by
  have h' := (finite_classes_iff (𝓕 := {X : Set K | (univ : Set K).Definable₁ L X})).2 h
  exact ⟨isMinimal_of_finite_classes h', isAlgClosed_of_finite_classes h'⟩

end P0095
