module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# P0086: tame valued fields

A valued field is given by a field `K` and a valuation ring `V : ValuationSubring K`. The value
group is written multiplicatively, `V.valuation x ≤ 1` means that `x` belongs to `V`, and smaller
values belong to elements that are closer to `0`.

* `ValuationSubring.IsImmediate V W`: the valued field `(L, W)` is an *immediate* extension of
  `(K, V)`, that is, the value group and the residue field remain the same.
* `ValuationSubring.IsAlgebraicallyMaximal V`: the valued field `(K, V)` has no proper immediate
  algebraic extension.
* `ValuationSubring.IsTame V`: the valued field `(K, V)` is *tame*. If the residue field has
  characteristic `0`, this means that `(K, V)` is henselian. If the residue field has characteristic
  `p > 0`, it means that `(K, V)` is algebraically maximal, that the value group is `p`-divisible,
  and that the residue field is perfect.

See F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*, J. Reine Angew. Math. 719
(2016), 1–43. Theorem 3.2 there says that this definition agrees with the one that uses the finite
extensions of the field.
-/

@[expose] public section

open IsLocalRing

universe u

namespace ValuationSubring

/-- The valued field `(L, W)` is an immediate extension of `(K, V)`: the valuation ring `W` lies
over `V`, every value of an element of `L` is the value of an element of `K`, and every element of
`W` has the same residue as some element of `K`. -/
structure IsImmediate {K L : Type*} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K)
    (W : ValuationSubring L) : Prop where
  /-- The valuation ring `W` lies over `V`. -/
  comap_eq : W.comap (algebraMap K L) = V
  /-- The value group remains the same. -/
  exists_valuation_eq (y : L) : ∃ x : K, W.valuation (algebraMap K L x) = W.valuation y
  /-- The residue field remains the same. -/
  exists_valuation_sub_lt_one (y : L) : y ∈ W → ∃ x : K, W.valuation (y - algebraMap K L x) < 1

/-- The valued field `(K, V)` is algebraically maximal: it has no proper immediate algebraic
extension. -/
def IsAlgebraicallyMaximal {K : Type u} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (W : ValuationSubring L),
    V.IsImmediate W → Function.Surjective (algebraMap K L)

/-- The valued field `(K, V)` is tame. If its residue field has characteristic `0`, this means that
it is henselian. If its residue field has characteristic `p > 0`, it means that it is algebraically
maximal, its value group is `p`-divisible, and its residue field is perfect. The value group is
written multiplicatively. -/
structure IsTame {K : Type u} [Field K] (V : ValuationSubring K) : Prop where
  /-- In residue characteristic `0` the field is henselian. -/
  henselianLocalRing : CharZero (ResidueField V) → HenselianLocalRing V
  /-- In residue characteristic `p` the field is algebraically maximal. -/
  isAlgebraicallyMaximal (p : ℕ) : p.Prime → CharP (ResidueField V) p → V.IsAlgebraicallyMaximal
  /-- In residue characteristic `p` the value group is `p`-divisible. -/
  exists_pow_eq (p : ℕ) : p.Prime → CharP (ResidueField V) p →
    ∀ γ : V.ValueGroup, ∃ δ : V.ValueGroup, δ ^ p = γ
  /-- In residue characteristic `p` the residue field is perfect. -/
  perfectField (p : ℕ) : p.Prime → CharP (ResidueField V) p → PerfectField (ResidueField V)

end ValuationSubring
