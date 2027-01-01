module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Differentially closed fields: definitions

A differential ring is a commutative ring `R` with a derivation `δ : R → R`. Here the derivation is
an explicit argument `δ : Derivation ℤ R R`. A derivation that is linear over a larger ring of
constants gives such a derivation by `Derivation.restrictScalars`.

* `IsDifferentiallyClosed δ`: the field with the derivation `δ` is a differentially closed field of
  characteristic zero. This is Blum's axiom scheme.
* `FirstOrder.Language.diffLang`: the first-order language of differential rings, that is, the
  language of rings with a symbol for the derivation.
* `FirstOrder.Language.diffStructure δ`: the ring with the derivation `δ`, as a structure in this
  language.

This file has only the definitions, so that statements about differentially closed fields can use
them without the theory. The theory is in the other files of this directory.

## References

* D. Marker, *Model theory of differential fields*, in: *Model theory, algebra, and geometry*, Math.
  Sci. Res. Inst. Publ. 39, Cambridge Univ. Press, 2000, 53–63.
-/

@[expose] public section

/-- The field `𝕌` with the derivation `δ` is a **differentially closed field** of characteristic
zero, by Blum's axioms. Let `p` be a differential polynomial of order `n`, that is, a polynomial in
`x, δ x, …, δⁿ x` in which the last variable occurs, and let `q ≠ 0` be a differential polynomial of
order less than `n`. Then there is `b` with `p(b) = 0` and `q(b) ≠ 0`. For `n = 0`, `q` is a nonzero
element of `𝕌`, and the condition says that `𝕌` is algebraically closed. -/
structure IsDifferentiallyClosed {𝕌 : Type*} [Field 𝕌] (δ : Derivation ℤ 𝕌 𝕌) : Prop where
  /-- The characteristic is zero. -/
  charZero : CharZero 𝕌
  /-- Every differential polynomial `p` has a zero that is not a zero of the differential polynomial
  `q`, if the order of `q` is less than the order of `p`. -/
  exists_root : ∀ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) 𝕌) (q : MvPolynomial (Fin n) 𝕌),
    0 < p.degreeOf (Fin.last n) → q ≠ 0 →
      ∃ b : 𝕌, MvPolynomial.eval (fun i : Fin (n + 1) => (⇑δ)^[i] b) p = 0 ∧
        MvPolynomial.eval (fun i : Fin n => (⇑δ)^[i] b) q ≠ 0

namespace FirstOrder.Language

/-- The additional function symbol of the language of differential rings. -/
inductive DerivFunc : ℕ → Type
  /-- The symbol for the derivation. -/
  | deriv : DerivFunc 1

/-- The language of differential rings: the language of rings with a unary function symbol. -/
abbrev diffLang : Language.{0, 0} := Language.ring.sum ⟨DerivFunc, fun _ => Empty⟩

/-- A commutative ring with a derivation, as a structure in the language of differential rings. -/
@[instance_reducible]
def diffStructure {R : Type*} [CommRing R] (δ : Derivation ℤ R R) : diffLang.Structure R :=
  @sumStructure Language.ring ⟨DerivFunc, fun _ => Empty⟩ R
    (FirstOrder.Ring.compatibleRingOfRing R).toStructure
    { funMap := fun {n} f x => match n, f with | _, .deriv => δ (x 0) }

end FirstOrder.Language
