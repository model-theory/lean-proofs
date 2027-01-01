module

public import Formalized.P0086.Tame.StabilityFunctionField
public import PaperLib.RingTheory.Henselian.Valuation
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# P0086: the degree over a henselian field

Let `Ω` be a field with a valuation, let `H` and `N` be intermediate fields of `Ω / F` such that `H`
is henselian and `N` is a finite normal extension of `F`, and let `g` be the number of conjugates of
the valuation of `N`. Then `g * [H N : H] ≤ [N : F]`
(`ValuationSubring.finrank_adjoin_mul_card_conjugates_le`). To see this, we map the tensor product
of `H` and `N` over `F` to `H N` by the homomorphisms that belong to representatives of the
conjugates. Their kernels are different maximal ideals, so the Chinese remainder theorem gives a
surjection from the tensor product to the product of `g` copies of `H N`.
-/

@[expose] public section

open IsLocalRing Module IntermediateField TensorProduct

namespace ValuationSubring

section Abstract

variable {H E R : Type*} [Field H] [Field E] [Algebra H E] [CommRing R] [Algebra H R]

/-- An endomorphism of an algebraic extension of a henselian field preserves the valuation. -/
theorem comap_algHom_eq [Algebra.IsAlgebraic H E] {A : ValuationSubring H} [HenselianLocalRing A]
    {W : ValuationSubring E} (hW : W.comap (algebraMap H E) = A) (α : E →ₐ[H] E) :
    W.comap (α : E →+* E) = W := by
  have h1 : (W.comap (α : E →+* E)).comap (algebraMap H E) = A := by
    rw [comap_comap, AlgHom.comp_algebraMap_of_tower, hW]
  rw [(A.eq_algebraicExtension_iff).2 h1, (A.eq_algebraicExtension_iff).2 hW]

/-- Two homomorphisms onto an algebraic extension of a henselian field that have the same kernel
give the same valuation. -/
theorem mem_iff_mem_of_ker_eq [Algebra.IsAlgebraic H E] {A : ValuationSubring H}
    [HenselianLocalRing A] {W : ValuationSubring E} (hW : W.comap (algebraMap H E) = A)
    {φ ψ : R →ₐ[H] E} (hφ : Function.Surjective φ) (h : ∀ x, φ x = 0 ↔ ψ x = 0) (x : R) :
    φ x ∈ W ↔ ψ x ∈ W := by
  let α : E →ₐ[H] E := φ.liftOfSurjective hφ ψ fun x hx =>
    RingHom.mem_ker.2 ((h x).1 (RingHom.mem_ker.1 hx))
  have hα : α (φ x) = ψ x := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have h1 : φ x ∈ W.comap (α : E →+* E) ↔ φ x ∈ W := by rw [comap_algHom_eq hW]
  rw [← h1, ← hα]
  rfl

/-- **Chinese remainder theorem.** If `S` is a finite set of homomorphisms from `R` onto `E` with
different kernels, then `[E : H] * |S| ≤ [R : H]`. -/
theorem finrank_mul_card_le [FiniteDimensional H R] {S : Type*} [Fintype S] (φ : S → R →ₐ[H] E)
    (hφ : ∀ s, Function.Surjective (φ s))
    (hne : ∀ s s', (∀ x, φ s x = 0 ↔ φ s' x = 0) → s = s') :
    finrank H E * Fintype.card S ≤ finrank H R := by
  classical
  let I (s : S) : Ideal R := RingHom.ker (φ s : R →+* E)
  have hI (s : S) (x : R) : x ∈ I s ↔ φ s x = 0 := Iff.rfl
  have hmax (s : S) : (I s).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (hφ s)
  have hcop : Pairwise (Function.onFun IsCoprime I) := fun s s' hss' =>
    Ideal.isCoprime_of_isMaximal fun h => hss' (hne s s' fun x => by rw [← hI, ← hI, h])
  let Φ : R →ₗ[H] S → E := LinearMap.pi fun s => (φ s).toLinearMap
  have hΦ : Function.Surjective Φ := fun z => by
    choose x hx using fun s => hφ s (z s)
    obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop fun s => Ideal.Quotient.mk (I s) (x s)
    refine ⟨r, funext fun s => ?_⟩
    have h1 : r - x s ∈ I s := Ideal.Quotient.eq.1 (hr s)
    rw [hI, map_sub, sub_eq_zero, hx] at h1
    exact h1
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
  · rw [Fintype.card_eq_zero, mul_zero]
    exact Nat.zero_le _
  have hfin : FiniteDimensional H E := Module.Finite.of_surjective (φ s).toLinearMap (hφ s)
  have h1 := LinearMap.finrank_le_finrank_of_surjective hΦ
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1

end Abstract

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {H N : IntermediateField F Ω}

/-- The homomorphism from the tensor product of `H` and `N` to `Ω` that belongs to an automorphism
of `N`. -/
noncomputable def tensorHom (H : IntermediateField F Ω) (σ : N ≃ₐ[F] N) : H ⊗[F] N →ₐ[H] Ω :=
  Algebra.TensorProduct.lift (Algebra.ofId H Ω) (N.val.comp (σ : N →ₐ[F] N))
    fun _ _ => Commute.all _ _

theorem tensorHom_tmul (σ : N ≃ₐ[F] N) (h : H) (n : N) :
    tensorHom H σ (h ⊗ₜ n) = h * (σ n : Ω) := by
  rw [tensorHom, Algebra.TensorProduct.lift_tmul]
  rfl

/-- All these homomorphisms are maps onto the compositum. -/
theorem range_tensorHom [FiniteDimensional F N] (σ : N ≃ₐ[F] N) :
    (tensorHom H σ).range = (adjoin H (N : Set Ω)).toSubalgebra := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul h n =>
      change tensorHom H σ (h ⊗ₜ n) ∈ _
      rw [tensorHom_tmul]
      exact (adjoin H (N : Set Ω)).mul_mem ((adjoin H (N : Set Ω)).algebraMap_mem h)
        (subset_adjoin _ _ (σ n).2)
    | add x y hx hy =>
      rw [map_add]
      exact (adjoin H (N : Set Ω)).add_mem hx hy
  · rw [adjoin_toSubalgebra_of_isAlgebraic]
    · refine Algebra.adjoin_le fun n hn => ⟨1 ⊗ₜ σ.symm ⟨n, hn⟩, ?_⟩
      change tensorHom H σ _ = n
      rw [tensorHom_tmul, AlgEquiv.apply_symm_apply]
      simp
    · intro n hn
      have h1 : IsAlgebraic F (⟨n, hn⟩ : N) := Algebra.IsAlgebraic.isAlgebraic _
      exact IsAlgebraic.tower_top H h1.algebraMap

/-- The homomorphism from the tensor product onto the compositum. -/
noncomputable def tensorHomTo [FiniteDimensional F N] (H : IntermediateField F Ω)
    (σ : N ≃ₐ[F] N) : H ⊗[F] N →ₐ[H] adjoin H (N : Set Ω) :=
  (tensorHom H σ).codRestrict (adjoin H (N : Set Ω)).toSubalgebra fun x =>
    range_tensorHom (H := H) σ ▸ ⟨x, rfl⟩

theorem coe_tensorHomTo [FiniteDimensional F N] (σ : N ≃ₐ[F] N) (x : H ⊗[F] N) :
    (tensorHomTo H σ x : Ω) = tensorHom H σ x := rfl

theorem tensorHomTo_surjective [FiniteDimensional F N] (σ : N ≃ₐ[F] N) :
    Function.Surjective (tensorHomTo H σ) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ : y ∈ (tensorHom H σ).range := by
    rw [range_tensorHom]
    exact hy
  exact ⟨x, Subtype.ext hx⟩

/-- The bound on the degree for an abstract field `E` in the place of the compositum. -/
theorem finrank_mul_card_conjugates_le_aux [FiniteDimensional F N] [Normal F N]
    (O : ValuationSubring Ω) [HenselianLocalRing (O.comap (algebraMap H Ω))] {E : Type*} [Field E]
    [Algebra H E] [Algebra E Ω] [IsScalarTower H E Ω] [Algebra.IsAlgebraic H E]
    (ρ : (N ≃ₐ[F] N) → H ⊗[F] N →ₐ[H] E) (hρ : ∀ σ, Function.Surjective (ρ σ))
    (hρ' : ∀ σ n, algebraMap E Ω (ρ σ ((1 : H) ⊗ₜ n)) = (σ n : Ω)) :
    finrank H E * ((O.comap (algebraMap N Ω)).conjugates F).card ≤ finrank F N := by
  classical
  choose f hf using fun W : (O.comap (algebraMap N Ω)).conjugates F => mem_conjugates_iff.1 W.2
  have hW : (O.comap (algebraMap E Ω)).comap (algebraMap H E) = O.comap (algebraMap H Ω) := by
    rw [comap_comap, ← IsScalarTower.algebraMap_eq]
  have hne (W W' : (O.comap (algebraMap N Ω)).conjugates F)
      (h : ∀ x, ρ (f W) x = 0 ↔ ρ (f W') x = 0) : W = W' := by
    refine Subtype.ext ?_
    rw [← hf W, ← hf W']
    ext n
    have h2 := mem_iff_mem_of_ker_eq (R := H ⊗[F] N) hW (hρ (f W)) h ((1 : H) ⊗ₜ n)
    rw [mem_comap, mem_comap, hρ', hρ'] at h2
    exact h2
  have h1 := finrank_mul_card_le (H := H) (E := E) (R := H ⊗[F] N)
    (fun W : (O.comap (algebraMap N Ω)).conjugates F => ρ (f W)) (fun W => hρ (f W)) hne
  rwa [Module.finrank_baseChange, Fintype.card_coe] at h1

/-- **The number of conjugates times the degree over a henselian field.** -/
theorem finrank_adjoin_mul_card_conjugates_le [FiniteDimensional F N] [Normal F N]
    (O : ValuationSubring Ω) [HenselianLocalRing (O.comap (algebraMap H Ω))] :
    finrank H (adjoin H (N : Set Ω)) * ((O.comap (algebraMap N Ω)).conjugates F).card ≤
      finrank F N := by
  have hint : ∀ n ∈ (N : Set Ω), IsIntegral H n := fun n hn => by
    have h1 : IsAlgebraic F (⟨n, hn⟩ : N) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IsAlgebraic.tower_top H h1.algebraMap).isIntegral
  have : Algebra.IsAlgebraic H (adjoin H (N : Set Ω)) := isAlgebraic_adjoin hint
  refine finrank_mul_card_conjugates_le_aux O (tensorHomTo H) tensorHomTo_surjective fun σ n => ?_
  change tensorHom H σ ((1 : H) ⊗ₜ n) = _
  rw [tensorHom_tmul]
  simp

end ValuationSubring
