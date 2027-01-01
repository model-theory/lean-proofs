module

public import Formalized.P0071.Abelian
public import Formalized.P0071.Minimal
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# P0071: a C-minimal group that is not abelian-by-finite

A *C-relation* is a ternary relation `C(x; y, z)` with the basic properties of the relation
`v (x - y) < v (y - z)` in a valued field. A group with a C-relation that is invariant under left
and right multiplication is *C-minimal* if, in every elementarily equivalent structure, each
definable set in one variable is a Boolean combination of instances of the C-relation and of the
equality.
D. Macpherson and C. Steinhorn introduced these notions (*On variants of o-minimality*, Ann. Pure
Appl. Logic 79 (1996), 165–209) and asked whether there is a C-minimal group that has no abelian
subgroup of finite index.

**There is such a group.** This is a theorem of P. Simonetta, *An example of a C-minimal group which
is not abelian-by-finite*, Proc. Amer. Math. Soc. 131 (2003), 3913–3917
(<https://doi.org/10.1090/s0002-9939-03-06969-7>).

* `P0071.main`: the example. Let `K` be an algebraically closed field of characteristic `p > 0` with
  a valuation ring `V`, and let `t ≠ 0` be a non-unit of `V`. The group is the set `V / t²V` with
  the group law `a ⋆ b = a + b + t a^p b`, and `C(x; y, z)` holds if `y - z` does not divide `x - y`
  in the ring `V / t²V`. This group is C-minimal, its commutators lie in the centre, and no subgroup
  of finite index is abelian.
* `P0071.answer`: the answer to the question.

## Proof

* `Formalized.P0071.Defs`: the group law, the C-relation, and the structure.
* `Formalized.P0071.Relation`: the axioms of a C-relation and the invariance under multiplication.
* `Formalized.P0071.Abelian`: no subgroup of finite index is abelian. The residue map is a
  homomorphism onto the additive group of the residue field `k`, and for commuting elements the
  residues satisfy `α^p β = β^p α`.
* `Formalized.P0071.Minimal`: C-minimality. The group is interpretable in the valued field `K`, and
  by A. Robinson's theorem on quantifier elimination (`Formalized.Common.ValuedFieldQE`) definable
  subsets of `K` are Boolean combinations of balls, uniformly in the parameters
  (`Formalized.Common.ValuedFieldBalls`). Balls in `V` correspond to instances of the C-relation in
  the group. By the uniformity this carries over to all elementarily equivalent structures
  (`Formalized.Common.CMinimal`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language IsLocalRing

universe u w

namespace P0071

/-- If a valuation ring has a non-unit `t ≠ 0`, then it is not the whole field. -/
theorem ne_top_of_mem_maximalIdeal {K : Type*} [Field K] {V : ValuationSubring K} {t : V}
    (ht₀ : t ≠ 0) (ht : t ∈ maximalIdeal V) : V ≠ ⊤ := by
  rintro rfl
  refine (mem_maximalIdeal t).1 ht (.of_mul_eq_one ⟨(t : K)⁻¹, trivial⟩ (Subtype.ext ?_))
  exact mul_inv_cancel₀ fun h => ht₀ (Subtype.ext h)

/-- For every prime number `p` there is an algebraically closed field of characteristic `p` with a
valuation ring that has a non-unit `t ≠ 0`. -/
theorem exists_valuationSubring (p : ℕ) [Fact p.Prime] : ∃ (K : Type) (_ : Field K)
    (_ : IsAlgClosed K) (_ : CharP K p) (V : ValuationSubring K) (t : V),
      t ≠ 0 ∧ t ∈ maximalIdeal V := by
  let K := AlgebraicClosure (LaurentSeries (ZMod p))
  let f : PowerSeries (ZMod p) →+* K :=
    (algebraMap (LaurentSeries (ZMod p)) K).comp (algebraMap _ _)
  have hf : Function.Injective f :=
    (algebraMap (LaurentSeries (ZMod p)) K).injective.comp (IsFractionRing.injective _ _)
  have : CharP K p := charP_of_injective_ringHom (f := f.comp PowerSeries.C)
    (hf.comp PowerSeries.C_injective) p
  obtain ⟨V, h, hV⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨K, inferInstance, inferInstance, this, V, ⟨f PowerSeries.X, h _⟩, fun h₀ => ?_, ?_⟩
  · exact PowerSeries.X_ne_zero (hf ((congrArg Subtype.val h₀).trans (map_zero f).symm))
  · refine (mem_maximalIdeal _).2 fun hu => ?_
    have hX : IsUnit (PowerSeries.X : PowerSeries (ZMod p)) := hV.map_nonunit _ hu
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at hX
    exact not_isUnit_zero hX

/-- **The example of Simonetta.** Let `K` be an algebraically closed field of characteristic `p > 0`
with a valuation ring `V`, and let `t ≠ 0` be a non-unit of `V`. There is a group `G` on the set
`V / t²V` with the group law `a ⋆ b = a + b + t a^p b`. (The bijection `e` identifies the elements
of `G` with those of `V / t²V`.) Let `C(x; y, z)` say that `y - z` does not divide `x - y` in the
ring `V / t²V`. This has the following properties.

* `C` is a C-relation, and it is invariant under multiplication from the left and from the right.
* The structure `(G, 1, ⁻¹, ⋆, C)` is C-minimal.
* The group `G` is nilpotent of class at most 2: every commutator lies in the centre.
* No subgroup of finite index in `G` is abelian. -/
theorem main {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (V : ValuationSubring K) (t : V) (ht₀ : t ≠ 0) (ht : t ∈ maximalIdeal V) :
    ∃ (G : Type u) (_ : Group G) (e : G ≃ V ⧸ Ideal.span {t ^ 2}) (C : G → G → G → Prop),
      (∀ a b : G, e (a * b) = e a + e b + Ideal.Quotient.mk _ t * e a ^ p * e b) ∧
      (∀ x y z : G, C x y z ↔ ¬ e y - e z ∣ e x - e y) ∧
      IsCRelation C ∧
      (∀ g x y z : G, (C (g * x) (g * y) (g * z) ↔ C x y z) ∧
        (C (x * g) (y * g) (z * g) ↔ C x y z)) ∧
      (letI := cGroupStructure G C; IsCMinimal.{0, 0, u, w} cFormula G) ∧
      commutator G ≤ Subgroup.center G ∧
      ∀ A : Subgroup G, A.FiniteIndex → ¬ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a :=
  have hV := ne_top_of_mem_maximalIdeal ht₀ ht
  ⟨SimonettaGroup V t p, inferInstance, ⟨SimonettaGroup.val, .mk, fun _ => rfl, fun _ => rfl⟩,
    SimonettaGroup.cRel, SimonettaGroup.val_mul, fun _ _ _ => Iff.rfl,
    SimonettaGroup.isCRelation_cRel hV,
    fun g x y z => ⟨SimonettaGroup.cRel_mul_left g x y z, SimonettaGroup.cRel_mul_right g x y z⟩,
    SimonettaGroup.isCMinimal hV, SimonettaGroup.commutator_le_center,
    fun A _ => SimonettaGroup.not_forall_mul_comm ht₀ ht A⟩

/-- **P0071, the answer to the question of Macpherson and Steinhorn.** There are a group `G` and a
ternary relation `C` on `G` with the following properties. The relation `C` is a C-relation, and it
is invariant under left and right multiplication. The structure `(G, 1, ⁻¹, ·, C)` is C-minimal. No
subgroup of finite index in `G` is abelian. -/
theorem answer : ∃ (G : Type) (_ : Group G) (C : G → G → G → Prop), IsCRelation C ∧
    (∀ g x y z : G, C x y z → C (g * x) (g * y) (g * z) ∧ C (x * g) (y * g) (z * g)) ∧
    (letI := cGroupStructure G C; IsCMinimal.{0, 0, 0, w} cFormula G) ∧
    ∀ A : Subgroup G, A.FiniteIndex → ¬ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, _, _, _, V, t, ht₀, ht⟩ := exists_valuationSubring 2
  obtain ⟨G, _, -, C, -, -, h₁, h₂, h₃, -, h₄⟩ := main.{0, w} (p := 2) V t ht₀ ht
  exact ⟨G, _, C, h₁, fun g x y z h => ⟨(h₂ g x y z).1.2 h, (h₂ g x y z).2.2 h⟩, h₃, h₄⟩

end P0071
