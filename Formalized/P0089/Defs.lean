module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# P0089: definitions

* `P0089.IsPAC k`: the field `k` is pseudo-algebraically closed.
* `P0089.ContainsAlgClosurePrimeField k`: the field `k` contains the algebraic closure of its prime
  field.
* `P0089.ElemEquiv k k'`: two fields are elementarily equivalent in the language of rings.
* `P0089.Defines k φ`: the formula `φ(x)` of the language of rings, which has no parameters, defines
  the valuation ring in all henselian valued fields whose residue field is elementarily equivalent
  to `k`.
* `P0089.Good κ f`: the properties of a polynomial `f` with integer coefficients that are needed in
  the residue field `κ`. This notion is only used in the proof.

The language of fields and the class of formulas that occurs in the negative answer are defined in
the file `Formalized.P0089.FieldLanguage`.
-/

@[expose] public section

open FirstOrder FirstOrder.Ring IsLocalRing Polynomial

universe u v

namespace P0089

/-- A field `k` is *pseudo-algebraically closed* if every geometrically integral variety over `k`
has a `k`-rational point. Every such variety contains a nonempty affine open subvariety, which is
again geometrically integral. So it is enough to consider affine varieties, and in terms of ideals
the condition says the following: if an ideal `I` of a polynomial ring `k[X₁, …, Xₙ]` generates a
prime ideal over the algebraic closure of `k`, then `I` has a zero in `kⁿ`. The theorem
`P0089.isPAC_iff_forall_scheme` shows that this is equivalent to the definition with varieties. -/
def IsPAC (k : Type*) [Field k] : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
    (I.map (MvPolynomial.map (algebraMap k (AlgebraicClosure k)))).IsPrime →
      ∃ x : Fin n → k, ∀ h ∈ I, MvPolynomial.eval x h = 0

/-- A field `k` *contains the algebraic closure of its prime field* if the elements of `k` that are
algebraic over the prime field form an algebraically closed field. The prime field is the smallest
subfield `⊥` of `k`. -/
def ContainsAlgClosurePrimeField (k : Type*) [Field k] : Prop :=
  IsAlgClosed (algebraicClosure (⊥ : Subfield k) k)

/-- The fields `k` and `k'` are *elementarily equivalent* in the language of rings: the same
sentences of this language are true in `k` and in `k'`. -/
def ElemEquiv (k : Type u) (k' : Type v) [Field k] [Field k'] : Prop :=
  letI := compatibleRingOfRing k
  letI := compatibleRingOfRing k'
  k ≅[Language.ring] k'

/-- The formula `φ(x)` of the language of rings, without parameters, defines the valuation ring in
all henselian valued fields whose residue field is elementarily equivalent to `k`.

A valued field is given by a field `K` and its valuation ring `O`. It is henselian if `O` is a
henselian local ring, that is, if Hensel's lemma holds. There is no condition on the characteristic
of `K` or on the value group, and the valuation may be trivial.

The fields `K` are taken from one universe. This is no restriction, because by the Löwenheim–Skolem
theorem it is enough to consider countable fields `K`. -/
def Defines (k : Type u) [Field k] (φ : Language.ring.Formula (Fin 1)) : Prop :=
  ∀ (K : Type v) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
    ElemEquiv (ResidueField O) k →
      letI := compatibleRingOfRing K
      ∀ x : K, φ.Realize (fun _ => x) ↔ x ∈ O

/-- What the polynomial `f` has to satisfy in the residue field `κ`: its leading coefficient does
not vanish, it has no zero, and for every `c` the equation `c f(a) f(b) = b` has a solution at which
Hensel's lemma can be applied to the variable `b`. All this can be expressed by a first-order
sentence. -/
structure Good (κ : Type*) [Field κ] (f : ℤ[X]) : Prop where
  /-- The leading coefficient of `f` is not zero in `κ`. -/
  lead : (f.leadingCoeff : κ) ≠ 0
  /-- The polynomial `f` has no zero in `κ`. -/
  noZero : ∀ x : κ, aeval x f ≠ 0
  /-- For every `c` there is a suitable solution of `c f(a) f(b) = b`. -/
  point : ∀ c : κ, ∃ a b : κ,
    c * aeval a f * aeval b f = b ∧ c * aeval a f * aeval b (derivative f) ≠ 1

end P0089
