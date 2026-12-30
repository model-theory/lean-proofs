module

public import Formalized.P0102.PropertyU.Reembed.LexValuation
public import Formalized.P0102.PropertyU.Reembed.Extend
public import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# A valuation ring for an embedding tuple

Let `K` be algebraically closed, `R` a finitely generated `K`-algebra without zero divisors, `F`
its field of fractions, of transcendence degree `d`, and `a` an embedding tuple.

* `P0102.Reembed.exists_isTranscendenceBasis_div`: for every index `i₀` there is a transcendence
  basis `z_1, …, z_d` of `F` among the quotients `a_i / a_{i₀}`, because these quotients generate
  the field `F` (`P0102.Reembed.adjoin_range_div_eq_top`).
* `P0102.Reembed.exists_isFlag_of_isTranscendenceBasis`: for every finite transcendence basis `z`
  of a finitely generated extension `F` of `K` there is a valuation ring of `F` as in
  `P0102.Reembed.IsFlag`. Proof: `F` is a finite extension of the field of rational functions in
  `z`; take there the valuation ring of the lexicographic degree
  (`P0102.Reembed.exists_isFlag_fractionRing`) and extend it to `F`
  (`P0102.Reembed.exists_isFlag_of_finite`).
* `P0102.Reembed.exists_isFlag`: both together. There are an index `i₀`, elements `z_1, …, z_d`
  among the quotients `a_i / a_{i₀}`, and a valuation ring of `F` as in `P0102.Reembed.IsFlag` for
  them.
* `P0102.Reembed.exists_le_finrank_pow_mul`: the dimension count for all `l ≥ 1` prime to one
  number `q ≥ 1`: `dim (V ^ l * W_{(d + 1) l}) ≥ l ^ d dim V` for every subspace `V` of finite
  dimension.
-/

@[expose] public noncomputable section

universe w

namespace P0102.Reembed

section Basis

variable {K : Type w} [Field K] {F : Type*} [Field F] [Algebra K F] {ι : Type*}

/-- The quotients of the entries of an embedding tuple by one of the entries generate the
field. -/
theorem adjoin_range_div_eq_top {a : ι → F} (ha : IsEmb K a) (i₀ : ι) :
    IntermediateField.adjoin K (Set.range fun i => a i / a i₀) = ⊤ := by
  rw [eq_top_iff, ← ha.2.2, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  have h (k : ι) : a k / a i₀ ∈ IntermediateField.adjoin K (Set.range fun i => a i / a i₀) :=
    IntermediateField.subset_adjoin K _ ⟨k, rfl⟩
  rw [← div_div_div_cancel_right₀ (ha.2.1 i₀) (a i) (a j)]
  exact div_mem (h i) (h j)

/-- Among the quotients of the entries of an embedding tuple by one of the entries there is a
transcendence basis of the field. -/
theorem exists_isTranscendenceBasis_div [Finite ι] {a : ι → F} (ha : IsEmb K a) (i₀ : ι) :
    ∃ z : Fin (dimF K F) → F, IsTranscendenceBasis K z ∧ ∀ i, ∃ j, z i = a j / a i₀ := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun i => a i / a i₀)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, adjoin_range_div_eq_top ha i₀,
      Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, hts, ht⟩ :=
    exists_isTranscendenceBasis_subset (R := K) (Set.range fun i => a i / a i₀)
  have : Finite t := (Set.finite_range _).subset hts
  have hcard : Nat.card t = dimF K F := by
    rw [dimF, ← ht.cardinalMk_eq_trdeg]
    rfl
  let e : Fin (dimF K F) ≃ t := (Finite.equivFinOfCardEq hcard).symm
  refine ⟨fun i => e i, (isTranscendenceBasis_equiv e).2 ht, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hts (e i).2
  exact ⟨j, hj.symm⟩

/-- Let `z` be a finite transcendence basis of a finitely generated extension `F` of an
algebraically closed field `K`. There is a valuation ring of `F` with residue field `K` whose
values are generated, up to a finite index, by the independent values of the `z_i`. -/
theorem exists_isFlag_of_isTranscendenceBasis [IsAlgClosed K] [Algebra.EssFiniteType K F] {d : ℕ}
    {z : Fin d → F} (hz : IsTranscendenceBasis K z) :
    ∃ (O : ValuationSubring F) (q : ℕ), IsFlag K O z q := by
  obtain ⟨O₀, h₀⟩ := exists_isFlag_fractionRing K d
  -- the field `E` of rational functions, and its map to `F` with `X_i ↦ z_i`
  let E := FractionRing (MvPolynomial (Fin d) K)
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) z) :=
    algebraicIndependent_iff_injective_aeval.1 hz.1
  let f : E →ₐ[K] F := IsFractionRing.liftAlgHom hinj
  have hf (i : Fin d) : f (algebraMap (MvPolynomial (Fin d) K) E (MvPolynomial.X i)) = z i :=
    (IsFractionRing.lift_algebraMap hinj _).trans (MvPolynomial.aeval_X z i)
  -- `F` is a finite extension of `E`: it is algebraic and finitely generated
  let : Algebra E F := f.toRingHom.toAlgebra
  have : IsScalarTower K E F := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.EssFiniteType E F := .of_comp K E F
  have : Algebra.IsAlgebraic E F := hz.isAlgebraic_iff.2 fun i => by
    rw [← hf i]
    exact isAlgebraic_algebraMap (R := E) (A := F) _
  have : FiniteDimensional E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨O, q, h⟩ := exists_isFlag_of_finite (L := F) h₀
  refine ⟨O, q, ?_⟩
  convert h using 2 with i
  exact (hf i).symm

end Basis

variable {K : Type w} [Field K] [IsAlgClosed K] (R : Type w) [CommRing R] [IsDomain R]
  [Algebra K R] [Algebra.FiniteType K R] {ι : Type*} [Finite ι]

/-- A valuation ring with residue field `K` whose values are generated, up to a finite index, by
the independent values of `d` quotients of entries of the tuple. -/
theorem exists_isFlag {a : ι → FractionRing R} (ha : IsEmb K a) :
    ∃ (O : ValuationSubring (FractionRing R)) (z : Fin (dimF K (FractionRing R)) → FractionRing R)
      (q : ℕ) (i₀ : ι), IsFlag K O z q ∧ ∀ i, z i * a i₀ ∈ W K a 1 := by
  obtain ⟨i₀⟩ := ha.1
  have : Algebra.EssFiniteType R (FractionRing R) := .of_isLocalization _ (nonZeroDivisors R)
  have : Algebra.EssFiniteType K (FractionRing R) := .comp K R _
  obtain ⟨z, hz, hza⟩ := exists_isTranscendenceBasis_div ha i₀
  obtain ⟨O, q, h⟩ := exists_isFlag_of_isTranscendenceBasis hz
  refine ⟨O, z, q, i₀, h, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hza i
  rw [hj, div_mul_cancel₀ _ (ha.2.1 i₀)]
  exact Submodule.subset_span ⟨fun _ => j, by simp [tpow]⟩

/-- The dimension count of the re-embedding lemma. -/
theorem exists_le_finrank_pow_mul {a : ι → FractionRing R} (ha : IsEmb K a) :
    ∃ q : ℕ, 0 < q ∧ ∀ l : ℕ, 0 < l → l.Coprime q → ∀ (V : Submodule K (FractionRing R))
      [FiniteDimensional K V], Module.finrank K V * l ^ dimF K (FractionRing R) ≤
        Module.finrank K ↥(V ^ l * W K a ((dimF K (FractionRing R) + 1) * l)) := by
  obtain ⟨O, z, q, i₀, hO, hz⟩ := exists_isFlag R ha
  exact ⟨q, hO.2.2.1, fun l hl0 hl V _ => le_finrank_pow_mul hO (ha.2.1 i₀) hz hl0 hl V⟩

end P0102.Reembed
