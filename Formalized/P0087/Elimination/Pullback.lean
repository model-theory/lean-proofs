module

public import Formalized.Common.HahnField.FrobeniusLift
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Fields with two embeddings

* `P0087.exists_field_of_forall_eq_zero_iff`: if two homomorphisms of a ring `R` into fields have
  the same kernel, then they come from two embeddings of one field `L`, the field of fractions of
  the quotient of `R` by this kernel.
* `P0087.exists_algEquiv_apply_eq_apply`: let `Ω` be an algebraic closure of `L`, and let `ψ` be an
  embedding of `Ω` into a field `A`. An automorphism `τ` of `A` that fixes the elements of `L`
  restricts to an automorphism of `Ω` over `L`. If `τ` preserves a valuation ring of `A` and induces
  the map `x ↦ x ^ q` on the residue field, then the restriction has the same property.
-/

public section

open Polynomial HahnField

universe u v w

namespace P0087

/-- Let `ε₁` and `ε₂` be homomorphisms of a ring `R` into fields that have the same kernel. Then
there are a field `L`, a homomorphism `π` of `R` into `L` and embeddings `l₁` and `l₂` of `L` into
the two fields such that `ε₁ = l₁ ∘ π` and `ε₂ = l₂ ∘ π`. Every element of `L` is a quotient of
elements of the image of `π`. -/
theorem exists_field_of_forall_eq_zero_iff {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
    [Field A₁] [Field A₂] (ε₁ : R →+* A₁) (ε₂ : R →+* A₂) (h : ∀ r, ε₁ r = 0 ↔ ε₂ r = 0) :
    ∃ (L : Type u) (_ : Field L) (π : R →+* L) (l₁ : L →+* A₁) (l₂ : L →+* A₂),
      (∀ r, l₁ (π r) = ε₁ r) ∧ (∀ r, l₂ (π r) = ε₂ r) ∧
        ∀ a, ∃ r s, π s ≠ 0 ∧ a = π r / π s := by
  let I := RingHom.ker ε₁
  have hI : I.IsPrime := RingHom.ker_isPrime ε₁
  let D := R ⧸ I
  let e₁ : D →+* A₁ := Ideal.Quotient.lift I ε₁ fun a ha => ha
  let e₂ : D →+* A₂ := Ideal.Quotient.lift I ε₂ fun a ha => (h a).1 ha
  have he₁ : Function.Injective e₁ := (injective_iff_map_eq_zero e₁).2 fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun ha => Ideal.Quotient.eq_zero_iff_mem.2 ha
  have he₂ : Function.Injective e₂ := (injective_iff_map_eq_zero e₂).2 fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun ha => Ideal.Quotient.eq_zero_iff_mem.2 ((h a).2 ha)
  refine ⟨FractionRing D, inferInstance, (algebraMap D (FractionRing D)).comp (Ideal.Quotient.mk I),
    IsFractionRing.lift he₁, IsFractionRing.lift he₂, fun r => ?_, fun r => ?_, fun a => ?_⟩
  · exact IsFractionRing.lift_algebraMap he₁ _
  · exact IsFractionRing.lift_algebraMap he₂ _
  · obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := D) a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hs : algebraMap D (FractionRing D) (Ideal.Quotient.mk I s) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    exact ⟨r, s, hs, rfl⟩

/-- Let `ψ` be an embedding of an algebraically closed field `Ω` into a field `A`. The zeros in `A`
of a nonzero polynomial over `Ω` lie in the image of `ψ`. -/
theorem exists_apply_eq_of_eval_map_eq_zero {Ω A : Type*} [Field Ω] [IsAlgClosed Ω] [Field A]
    (ψ : Ω →+* A) {P : Ω[X]} (hP : P ≠ 0) {a : A} (h : (P.map ψ).eval a = 0) : ∃ x, ψ x = a := by
  have h1 : a ∈ (P.map ψ).roots := (mem_roots (Polynomial.map_ne_zero hP)).2 h
  rw [(IsAlgClosed.splits P).roots_map, Multiset.mem_map] at h1
  obtain ⟨x, -, hx⟩ := h1
  exact ⟨x, hx⟩

/-- **Restriction to the algebraic closure of a subfield.** Let `Ω` be an algebraic closure of `L`,
and let `ψ` be an embedding of `Ω` into a field `A` with a valuation ring `V`. Let `τ` be an
automorphism of `A` that preserves `V`, induces the map `x ↦ x ^ q` on the residue field and fixes
the elements of `L`. Then there is an automorphism `σ` of `Ω` over `L` with `ψ ∘ σ = τ ∘ ψ`, and it
has the same properties for the restriction of the valuation ring. -/
theorem exists_algEquiv_apply_eq_apply {L Ω A : Type*} [Field L] [Field Ω] [Algebra L Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [Field A] {q : ℕ} {V : ValuationSubring A}
    {τ : A ≃+* A} (hτ : IsFrobeniusLift q V τ) (ψ : Ω →+* A)
    (hfix : ∀ a : L, τ (ψ (algebraMap L Ω a)) = ψ (algebraMap L Ω a)) :
    ∃ σ : Ω ≃ₐ[L] Ω, (∀ x, ψ (σ x) = τ (ψ x)) ∧
      IsFrobeniusLift q (V.comap ψ) (σ : Ω ≃+* Ω) := by
  have key (x : Ω) : ∃ y, ψ y = τ (ψ x) := by
    have hx : IsIntegral L x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    refine exists_apply_eq_of_eval_map_eq_zero ψ
      (P := (minpoly L x).map (algebraMap L Ω)) (Polynomial.map_ne_zero (minpoly.ne_zero hx)) ?_
    have h1 : (τ : A →+* A).comp (ψ.comp (algebraMap L Ω)) = ψ.comp (algebraMap L Ω) :=
      RingHom.ext hfix
    have h2 := hom_eval₂ (minpoly L x) (ψ.comp (algebraMap L Ω)) (τ : A →+* A) (ψ x)
    rw [h1, ← hom_eval₂ (minpoly L x) (algebraMap L Ω) ψ x, ← aeval_def, minpoly.aeval, map_zero,
      map_zero] at h2
    rw [Polynomial.map_map, eval_map]
    exact h2.symm
  choose s hs using key
  let σ : Ω →ₐ[L] Ω :=
    { toFun := s
      map_one' := ψ.injective (by rw [hs, map_one, map_one])
      map_mul' := fun x y => ψ.injective (by rw [hs, map_mul, map_mul, map_mul, hs, hs])
      map_zero' := ψ.injective (by rw [hs, map_zero, map_zero])
      map_add' := fun x y => ψ.injective (by rw [hs, map_add, map_add, map_add, hs, hs])
      commutes' := fun a => ψ.injective (by rw [hs, hfix]) }
  refine ⟨AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ), hs, ?_⟩
  exact hτ.comap ψ _ hs

end P0087
