module

public import Formalized.P0037.Galois
public import Formalized.P0037.Descent
public import Formalized.P0037.WeightTypes
public import Formalized.P0037.Example

/-!
# P0037. Stable fields of finite generic weight

An infinite stable field, possibly with extra structure, is separably closed if its
additive generic has finite weight. This answers Conjecture 0.3 of Krupiński and Pillay,
*On stable fields and weight*. The proof adapts the argument for Theorem 1 of
*Generic weight and cohomological dimension of stable fields in characteristic zero*
(11 December 2026), using one argument in every characteristic.

Theorem `answer_weight` states the conjecture as the implication from the cardinal
inequality `fieldWeight L κ K < ℵ₀` to `IsSepClosed K`. Theorem `answer_small` treats
arbitrary fields by taking the weight in an elementary monster extension.

It suffices to use one realization `a` over a small base `C`. Genericity is the
independence criterion for the additive group, and finite weight bounds independent
families of finite tuples forking with `a` after nonforking base extensions. All
independence relations refer to the full language `L`. For expansions of the ring
language we prove that such a generic exists, has a unique type, and is equivalently
characterized by finite coverings of the field by translates of definable sets.
It also agrees with the generic of the multiplicative group.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] [FieldStructure L K] [Infinite K]
  {C : Set K} [SmallerThan κ C] {a : K}

/-- A stable field with an additive generic of finite weight is separably closed. -/
theorem answer (ht : (L.completeTheory K).IsStable) (ha : Generic L C a)
    (hw : FiniteWeight L κ C {a}) : IsSepClosed K :=
  isSepClosed_of_surjectiveMaps (surjectiveMaps ht ha hw)

/-- In characteristic zero the field is algebraically closed. -/
theorem answer_charZero [CharZero K] (ht : (L.completeTheory K).IsStable)
    (ha : Generic L C a) (hw : FiniteWeight L κ C {a}) : IsAlgClosed K := by
  have := answer ht ha hw
  infer_instance

omit [FieldStructure L K] in
/-- The same result with the finite-cover definition of an additive generic. -/
theorem answer_formula [FirstOrder.Ring.CompatibleRing K] (φ : Language.ring →ᴸ L)
    [φ.IsExpansionOn K] (ht : (L.completeTheory K).IsStable) (ha : FormulaGeneric L C a)
    (hw : FiniteWeight L κ C {a}) : IsSepClosed K := by
  have : FieldStructure L K := FieldStructure.of_expansion φ
  exact answer ht (ha.generic φ ht) hw

omit [FieldStructure L K] in
/-- Conjecture 0.3. An infinite stable field of weight less than `ℵ₀` is separably closed. -/
theorem answer_weight [FirstOrder.Ring.CompatibleRing K] (φ : Language.ring →ᴸ L)
    [φ.IsExpansionOn K] (ht : (L.completeTheory K).IsStable)
    (hw : fieldWeight L κ K < ℵ₀) : IsSepClosed K := by
  obtain ⟨a, ha, ha'⟩ := (fieldWeight_lt_aleph0 φ ht).1 hw
  exact answer_formula φ ht ha ha'

omit [FieldStructure L K] in
/-- Explicit form with finite covers of definable sets and independent families of
arbitrary sets. No weight bound on other types is needed. -/
theorem answer_explicit [FirstOrder.Ring.CompatibleRing K] (φ : Language.ring →ᴸ L)
    [φ.IsExpansionOn K] (ht : (L.completeTheory K).IsStable)
    (ha : ∀ D : Set K, C.Definable₁ L D → a ∈ D →
      ∃ s : Finset K, ∀ x : K, ∃ t ∈ s, x + t ∈ D)
    (hw : ∃ d : ℕ, ∀ B : Set K, SmallerThan κ B → C ⊆ B → L.ForkIndep C {a} B →
      ∀ (ι : Type w') (b : ι → Set K), L.IndepFam B b →
        (∀ i, ¬ L.ForkIndep B {a} (b i)) → Nonempty (ι ↪ Fin d)) :
    IsSepClosed K :=
  answer_formula φ ht ha (finiteWeight_iff.2 hw)

section Elementary

variable {k : Type w'} [Field k] [L.Structure k] [FirstOrder.Ring.CompatibleRing k]
  [Infinite k]

omit [FieldStructure L K] [Infinite K] in
/-- For a field of any size, compute the weight in an elementary monster extension. -/
theorem answer_of_extension [FirstOrder.Ring.CompatibleRing K] (φ : Language.ring →ᴸ L)
    [φ.IsExpansionOn k] [φ.IsExpansionOn K] (e : k ↪ₑ[L] K)
    (ht : (L.completeTheory k).IsStable) (ha : Generic L C a)
    (hw : FiniteWeight L κ C {a}) : IsSepClosed k := by
  have : Infinite K := Infinite.of_injective e e.injective
  have : FieldStructure L K := FieldStructure.of_expansion φ
  have he : L.completeTheory k = L.completeTheory K := e.elementarilyEquivalent
  have := answer (he ▸ ht) ha hw
  exact descent_expansion φ e

/-- Finite weight of the additive generic for a field not assumed to be saturated.
The type and the forking witnesses are taken in an elementary monster extension. -/
def HasFiniteWeightGeneric (φ : Language.ring →ᴸ L) (k : Type w') [L.Structure k] : Prop :=
  ∃ (K : Type w) (_ : Field K) (_ : FirstOrder.Ring.CompatibleRing K) (_ : L.Structure K)
    (_ : φ.IsExpansionOn K) (_ : k ↪ₑ[L] K) (κ : Cardinal.{w})
    (_ : BigMonster L κ K) (_ : RegularUncountable κ)
    (C : Set K) (_ : SmallerThan κ C) (a : K), FormulaGeneric L C a ∧ FiniteWeight L κ C {a}

omit [Field k] [FirstOrder.Ring.CompatibleRing k] in
/-- Equivalently, require the cardinal inequality in an elementary monster extension. -/
theorem hasFiniteWeightGeneric_iff (φ : Language.ring →ᴸ L)
    (ht : (L.completeTheory k).IsStable) :
    HasFiniteWeightGeneric.{u, v, w, w'} φ k ↔
      ∃ (K : Type w) (_ : Field K) (_ : FirstOrder.Ring.CompatibleRing K) (_ : L.Structure K)
        (_ : φ.IsExpansionOn K) (_ : k ↪ₑ[L] K) (κ : Cardinal.{w})
        (_ : BigMonster L κ K) (_ : RegularUncountable κ), fieldWeight L κ K < ℵ₀ := by
  constructor
  · rintro ⟨K, _, _, _, _, e, κ, hm, hr, C, _, a, ha, hw⟩
    have : Infinite K := Infinite.of_injective e e.injective
    have he : L.completeTheory k = L.completeTheory K := e.elementarilyEquivalent
    refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, e, κ, hm, hr, ?_⟩
    rwa [fieldWeight_eq φ (he ▸ ht) ha, typeWeight_lt_aleph0]
  rintro ⟨K, _, _, _, _, e, κ, hm, hr, hw⟩
  have : Infinite K := Infinite.of_injective e e.injective
  have he : L.completeTheory k = L.completeTheory K := e.elementarilyEquivalent
  obtain ⟨a, ha, hw⟩ := (fieldWeight_lt_aleph0 φ (he ▸ ht)).1 hw
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, e, κ, hm, hr,
    ∅, inferInstance, a, ha, hw⟩

/-- Krupiński–Pillay's conjecture for an arbitrary infinite stable field in any
expansion of the ring language. -/
theorem answer_small (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k]
    (ht : (L.completeTheory k).IsStable) (hw : HasFiniteWeightGeneric φ k) :
    IsSepClosed k := by
  obtain ⟨K, _, _, _, _, e, κ, _, _, C, _, a, ha, hw⟩ := hw
  have : Infinite K := Infinite.of_injective e e.injective
  have he : L.completeTheory k = L.completeTheory K := e.elementarilyEquivalent
  exact answer_of_extension φ e ht (ha.generic φ (he ▸ ht)) hw

/-- The characteristic-zero case for fields of arbitrary size. -/
theorem answer_small_charZero [CharZero k] (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k]
    (ht : (L.completeTheory k).IsStable) (hw : HasFiniteWeightGeneric φ k) :
    IsAlgClosed k := by
  have := answer_small φ ht hw
  infer_instance

end Elementary

/-- Algebraically closed fields in the pure ring language satisfy the complete
hypothesis, including existence of the extension, genericity and finite weight. -/
theorem acf_example (k : Type w') [Field k] [FirstOrder.Ring.CompatibleRing k]
    [IsAlgClosed k] : Infinite k ∧ (Language.ring.completeTheory k).IsStable ∧
      HasFiniteWeightGeneric.{0, 0, w', w'} (LHom.id Language.ring) k := by
  obtain ⟨F, _, _, e, μ, hm, hr, a, ha, hw⟩ := acf_weight_example k
  exact ⟨inferInstance, acf_stable k, F, inferInstance, inferInstance, inferInstance,
    inferInstance, e, μ, hm, hr, ∅, inferInstance, a, ha, hw⟩

end P0037
