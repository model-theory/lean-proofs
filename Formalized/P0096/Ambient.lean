module

public import Formalized.P0096.Support
public import Formalized.P0096.Hypergraph
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Data.Rat.Encodable

/-!
# P0096: a countable algebraically closed field with many independent elements

## Main statement

* `P0096.exists_ground`: for every `n` there are a countable algebraically closed field of
  characteristic zero and a ground structure in it (`P0096.Ground`), together with infinitely many
  further elements such that all elements are algebraically independent over the constants.
-/

@[expose] public section

namespace P0096

open MvPolynomial

/-- The images of the variables under an injective homomorphism are algebraically independent. -/
theorem algebraicIndependent_of_injective {S Ω : Type} [Field Ω] [CharZero Ω]
    (j : MvPolynomial S ℚ →+* Ω) (hj : Function.Injective j) :
    AlgebraicIndependent ℚ fun s ↦ j (X s) := by
  have h1 : (aeval (fun s ↦ j (X s)) : MvPolynomial S ℚ →ₐ[ℚ] Ω).toRingHom = j :=
    MvPolynomial.ringHom_ext (fun r ↦ (aeval_C _ r).trans
      ((eq_ratCast (algebraMap ℚ Ω) r).trans (eq_ratCast (j.comp C) r).symm)) fun s ↦ by simp
  have h2 : ∀ p, aeval (fun s ↦ j (X s)) p = j p := fun p ↦ congrArg (fun f ↦ f p) h1
  intro p q hpq
  exact hj (by rw [← h2, ← h2]; exact hpq)

/-- The field of the algebraic numbers in a field of characteristic zero. -/
theorem exists_constants {S Ω : Type} [Field Ω] [CharZero Ω] {Z : S → Ω}
    (hZ : AlgebraicIndependent ℚ Z) :
    ∃ k : Subfield Ω, (∀ x, IsAlgebraic k x → x ∈ k) ∧ AlgebraicIndependent k Z := by
  let k := algebraicClosure ℚ Ω
  have h1 : AlgebraicIndependent k Z := hZ.extendScalars k
  refine ⟨k.toSubfield, fun x hx ↦ ?_, h1⟩
  have hx' : IsAlgebraic k x := hx
  exact mem_algebraicClosure_iff.2 (hx'.restrictScalars ℚ)

open Cardinal in
/-- There is a countable algebraically closed field of characteristic zero that contains a given
countable number of algebraically independent elements. -/
theorem exists_ambient (S : Type) [Countable S] : ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (_ : IsAlgClosed Ω) (_ : Countable Ω) (k : Subfield Ω) (Z : S → Ω),
      (∀ x, IsAlgebraic k x → x ∈ k) ∧ AlgebraicIndependent k Z := by
  let F := FractionRing (MvPolynomial S ℚ)
  let Ω := AlgebraicClosure F
  let j : MvPolynomial S ℚ →+* Ω := (algebraMap F Ω).comp (algebraMap (MvPolynomial S ℚ) F)
  have hj : Function.Injective j :=
    (algebraMap F Ω).injective.comp (IsFractionRing.injective (MvPolynomial S ℚ) F)
  have hΩ : CharZero Ω := charZero_of_injective_ringHom hj
  have hcF : Countable F := by
    rw [← mk_le_aleph0_iff, Cardinal.mk_fractionRing]
    refine MvPolynomial.cardinalMk_le_max.trans ?_
    exact max_le (max_le (mk_le_aleph0_iff.2 inferInstance) (mk_le_aleph0_iff.2 inferInstance))
      le_rfl
  have hcΩ : Countable Ω := by
    rw [← mk_le_aleph0_iff]
    refine (Algebra.IsAlgebraic.cardinalMk_le_max F Ω).trans ?_
    exact max_le (mk_le_aleph0_iff.2 hcF) le_rfl
  obtain ⟨k, hk, hZ⟩ := exists_constants (algebraicIndependent_of_injective j hj)
  exact ⟨Ω, inferInstance, hΩ, inferInstance, hcΩ, k, _, hk, hZ⟩

/-- The data from which the construction starts exist in a countable field. -/
theorem exists_ground (n : ℕ) : ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Countable Ω) (D : Ground n Ω) (ζ : ℕ → Ω),
      AlgebraicIndependent D.k₀ (Sum.elim D.z ζ) := by
  obtain ⟨Ω, _, _, _, _, k, Z, hk, hZ⟩ := exists_ambient (Ix n ⊕ ℕ)
  obtain ⟨E₀, hE₀⟩ := exists_hypergraph n
  choose y hy using fun s : Ix n ↦
    IsAlgClosed.exists_pow_nat_eq (Z (Sum.inl s) ^ 10 - 1) (n := 2) (by norm_num)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨k, E₀, fun s ↦ Z (Sum.inl s), y, hk, hZ.comp _ Sum.inl_injective, hy, hE₀⟩,
    fun i ↦ Z (Sum.inr i), ?_⟩
  convert hZ using 1
  funext s
  rcases s with s | s <;> rfl

end P0096
