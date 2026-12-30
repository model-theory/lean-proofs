module

public import Formalized.P0095
public import Formalized.P0095.Arithmetic
public import Formalized.P0095.Converse
public import Formalized.P0095.CuttingOut
public import Formalized.P0095.LocallyFinite
public import Formalized.P0095.Rings

/-!
# Minimal fields are algebraically closed

The theorems of `P0095.Challenge` with their proofs. The definitions come from
`Formalized.P0095.DefTools`, `Formalized.P0095.Structures`, `Formalized.P0095.CutPos` and
`Formalized.P0095.Arithmetic`. The proof of Podewski's conjecture is in `Formalized.P0095`, and the
other proofs are in the files that are imported here. The comparison of the two files checks that
the definitions there and those in `P0095.Challenge` are the same.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Set

universe u v w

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

end P0095
