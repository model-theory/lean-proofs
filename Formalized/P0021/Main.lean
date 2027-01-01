module

public import Formalized.Common.Trichotomy.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import PaperLib.ModelTheory.Stability.DefinableClosure
public import TauCeti.ModelTheory.Algebra.ValuedField.Theory
import Formalized.P0021.Embedding
import Formalized.P0021.Fields
import Formalized.P0021.QuotientSorts

/-!
# The embedding of the universe, and structures on `K/O`

Let `K` be an algebraically closed field with a nontrivial valuation, let `O` be the valuation ring
and `k` the residue field. This file contains the theorem on the embedding of the universe, the
first of the two steps by which the question of P0021 is answered, and two theorems on structures on
`K/O`. The answer itself is in `Formalized.P0021.Subsets.Answer`. The question, the notions, the
proof and the differences from the paper are explained in `Formalized.P0021`.

* `P0021.isLocallyModular_of_quotient`: if the universe of a strongly minimal structure is a
  definable subset of a power of `K/O`, then the structure is locally modular.
* `P0021.finite_of_field`: no infinite field is definable in a power of `K/O`.
* `P0021.exists_embedding`, Theorem 1.2 (i) of the paper: if a strongly minimal structure `M` is
  interpretable in the valued field `K` and is not locally modular, then there is a definable
  embedding of the universe of `M` in a power of `K` or in a power of `k`.

In the other files `M`, `K/O` and `k` are sorts of `K` in the sense of
`Formalized.Common.DefinableSort`. Here the theorems are stated with definable sets of tuples from
`K`, which represent the elements of these sorts.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [IsAlgClosed K] (V : ValuationSubring K)

/-- The quotient `K/O` of the additive group of the field `K` by the valuation ring `O`. -/
abbrev KmodO : Type u := K ⧸ V.toSubring.toAddSubgroup

/-- **No infinite field is definable in a power of `K/O`.** Let `K` be an algebraically closed field
with a nontrivial valuation. Let `F` be a field and `e` an injective map from `F` to `(K/O) ^ n`
such that the graphs of the addition and of the multiplication are definable, as sets of triples of
elements of `(K/O) ^ n`, which are represented by tuples from `K`. Then `F` is finite. -/
theorem finite_of_field (hV : V ≠ ⊤) {F : Type w'} [Field F] {n : ℕ} (e : F → Fin n → KmodO V)
    (he : Function.Injective e)
    (hadd : letI := V.valStructure; (univ : Set K).Definable valLang {z : Fin 3 × Fin n → K |
      ∃ x y : F, (∀ i, (z (0, i) : KmodO V) = e x i) ∧ (∀ i, (z (1, i) : KmodO V) = e y i) ∧
        ∀ i, (z (2, i) : KmodO V) = e (x + y) i})
    (hmul : letI := V.valStructure; (univ : Set K).Definable valLang {z : Fin 3 × Fin n → K |
      ∃ x y : F, (∀ i, (z (0, i) : KmodO V) = e x i) ∧ (∀ i, (z (1, i) : KmodO V) = e y i) ∧
        ∀ i, (z (2, i) : KmodO V) = e (x * y) i}) : Finite F := by
  let : ValuedField K := ⟨V, hV⟩
  exact finite_of_field_quotient e he (definableOver_iff_definable.2 hadd)
    (definableOver_iff_definable.2 hmul)

variable {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

/-- **Strongly minimal structures on `K/O`.** Let `K` be an algebraically closed field with a
nontrivial valuation, and let `M` be a strongly minimal structure whose universe is a definable
subset of a power of `K/O` and whose definable relations are definable in the valued field `K`. Then
`M` is locally modular.

The hypothesis `hI` says that two tuples represent the same element of `M` if and only if their
entries differ by elements of `O`. So the elements of `M` correspond to elements of a power of
`K/O`. -/
theorem isLocallyModular_of_quotient (hV : V ≠ ⊤) (hM : L'.IsStronglyMinimal M)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (hI : letI := V.valStructure;
      ∀ u ∈ I.carrier, ∀ w ∈ I.carrier, I.proj u = I.proj w ↔ ∀ i, u i - w i ∈ V) :
    Trichotomy.IsLocallyModular L' M := by
  by_contra hlm
  let : ValuedField K := ⟨V, hV⟩
  have : Infinite M := hM.1
  let := interpPlotSpace I
  have := interp_isSort I
  obtain ⟨E⟩ := exists_planeFamily hM hlm
  have hC := defSet_carrier I
  have hp := def_interpProj I
  -- the elements of `M` correspond to elements of a power of `K/O`
  refine not_corr_of_infinite (S := D K) E (defSet_pairs_of_definable I E.definable)
    (A := (univ : Set M)) (.const_prop True) infinite_univ ⟨Fin I.n, inferInstance, 1,
      {p | ∃ z : Fin I.n → K, z ∈ I.carrier ∧ interpProj I z = p.1 ∧ (fun i => mkD (z i)) = p.2},
      ?_, fun m => ?_, fun d => ?_, fun m _ => ?_⟩
  · refine .exists_tuple (.and (by fun_prop (disch := assumption)) (.and ?_ ?_))
    · exact .eq_sort (hp.comp .snd) (by fun_prop)
    · exact .eq_sort (by fun_prop) (by fun_prop)
  · rw [Nat.cast_one, encard_le_one_iff]
    rintro _ _ ⟨z, hz, hzm, rfl⟩ ⟨z', hz', hzm', rfl⟩
    have h : I.proj z = I.proj z' := by
      rw [← interpProj_of_mem I hz, ← interpProj_of_mem I hz']
      exact hzm.trans hzm'.symm
    refine funext fun i => mkD_eq_mkD.2 ?_
    exact (V.valuation_le_one_iff _).2 ((hI z hz z' hz').1 h i)
  · rw [Nat.cast_one, encard_le_one_iff]
    rintro _ _ ⟨z, hz, rfl, hzd⟩ ⟨z', hz', rfl, hzd'⟩
    rw [interpProj_of_mem I hz, interpProj_of_mem I hz', hI z hz z' hz']
    intro i
    refine (V.valuation_le_one_iff _).1 (mkD_eq_mkD (K := K).1 ?_)
    exact (congrFun hzd i).trans (congrFun hzd' i).symm
  · obtain ⟨z, hz, hzm⟩ := exists_interpProj_eq I m
    exact ⟨fun i => mkD (z i), z, hz, hzm, rfl⟩

/-- **Theorem 1.2 (i) of the paper.** Let `K` be an algebraically closed field with a nontrivial
valuation, with the valuation ring `O` and the residue field `k`. Let `M` be a strongly minimal
structure that is interpreted in `K`. If `M` is not locally modular, then there is a definable
injective map from the universe of `M` to a power of `K` or to a power of `k`.

*Definable* means here that the composition of the map with the projection `I.proj`, from the tuples
that represent the elements of `M`, is definable in the valued field `K`. In the second case the
elements of `k` are represented by elements of `O`. -/
theorem exists_embedding (hV : V ≠ ⊤) (hM : L'.IsStronglyMinimal M)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M) :
    letI := V.valStructure
    ∃ n : ℕ, (∃ e : M → Fin n → K, Function.Injective e ∧
        (univ : Set K).Definable valLang {z : Fin I.n ⊕ Fin n → K |
          z ∘ .inl ∈ I.carrier ∧ e (I.proj (z ∘ .inl)) = z ∘ .inr}) ∨
      ∃ e : M → Fin n → IsLocalRing.ResidueField V, Function.Injective e ∧
        (univ : Set K).Definable valLang {z : Fin I.n ⊕ Fin n → K |
          z ∘ .inl ∈ I.carrier ∧ ∃ h : ∀ i, z (.inr i) ∈ V,
            e (I.proj (z ∘ .inl)) = fun i => IsLocalRing.residue V ⟨z (.inr i), h i⟩} := by
  let : ValuedField K := ⟨V, hV⟩
  have : Infinite M := hM.1
  let := interpPlotSpace I
  have := interp_isSort I
  have hC := defSet_carrier I
  have hp := def_interpProj I
  have hproj {n : ℕ} {z : Fin I.n ⊕ Fin n → K} (hz : (fun i => z (.inl i)) ∈ I.carrier) :
      (interpProj I fun i => z (.inl i)) = I.proj (z ∘ .inl) := interpProj_of_mem I hz
  obtain ⟨n, ⟨e, he, hedef⟩ | ⟨e, he, hedef⟩⟩ := exists_definable_embedding hM I hlm
  · refine ⟨n, .inl ⟨e, he, definableOver_iff_definable.1 ?_⟩⟩
    have h : Def[K] fun z : Fin I.n ⊕ Fin n → K => (fun i => z (.inl i)) ∈ I.carrier ∧
        ∀ i, e (interpProj I fun i => z (.inl i)) i = z (.inr i) := by
      fun_prop (disch := assumption)
    refine (congrArg Def[K] (funext fun z => propext (and_congr_right fun hz => ?_))).mp h
    rw [hproj hz]
    exact funext_iff.symm
  · refine ⟨n, .inr ⟨e, he, definableOver_iff_definable.1 ?_⟩⟩
    have h : Def[K] fun z : Fin I.n ⊕ Fin n → K => (fun i => z (.inl i)) ∈ I.carrier ∧
        (∀ i, v (z (.inr i)) ≤ 1) ∧
          ∀ i, e (interpProj I fun i => z (.inl i)) i = rs (z (.inr i)) := by
      fun_prop (disch := assumption)
    refine (congrArg Def[K] (funext fun z => propext (and_congr_right fun hz => ?_))).mp h
    rw [hproj hz]
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₃ (i) : z (.inr i) ∈ V := (V.valuation_le_one_iff _).1 (h₁ i)
      exact ⟨h₃, funext fun i => (h₂ i).trans (rs_of_le (h₁ i))⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ (i) : v (z (.inr i)) ≤ 1 := (V.valuation_le_one_iff _).2 (h₁ i)
      exact ⟨h₃, fun i => (congrFun h₂ i).trans (rs_of_le (h₃ i)).symm⟩

end P0021
