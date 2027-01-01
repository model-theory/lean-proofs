module

public import Formalized.P0089.Defs
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Formalized.P0089.PACExtension
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0089: pseudo-algebraically closed fields, defined with varieties

A field `k` is pseudo-algebraically closed if every geometrically integral variety over `k` has a
`k`-rational point. The definition `P0089.IsPAC` says the same in terms of ideals of polynomial
rings. Here we prove that the two definitions agree.

* `P0089.isPAC_iff_forall_scheme`: the field `k` is pseudo-algebraically closed if and only if every
  geometrically integral, separated scheme `X` of finite type over `k` has a `k`-rational point,
  that is, a section of the morphism `X ⟶ Spec k`.
* `P0089.isPAC_iff_forall_algebra`: the same with algebras. The field `k` is pseudo-algebraically
  closed if and only if every finitely generated `k`-algebra `A` that stays a domain under every
  extension of the field `k` has a homomorphism of `k`-algebras `A → k`.

The rest of the proof does not use these theorems. They only show that the definition is the usual
one.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u

namespace P0089

/-- **The definition with algebras.** A field `k` is pseudo-algebraically closed if and only if for
every geometrically integral `k`-algebra `A` of finite type there is a homomorphism of `k`-algebras
`A → k`. Here `A` is geometrically integral if `A ⊗[k] L` is a domain for every extension field `L`
of `k`. -/
theorem isPAC_iff_forall_algebra (k : Type u) [Field k] :
    IsPAC k ↔ ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A],
      (∀ (L : Type u) [Field L] [Algebra k L], IsDomain (A ⊗[k] L)) → Nonempty (A →ₐ[k] k) := by
  refine ⟨fun h A _ _ _ hA => ?_, fun h n I hI => ?_⟩
  · obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k A›
    obtain ⟨I, ⟨e⟩⟩ : ∃ I : Ideal (MvPolynomial (Fin n) k),
        Nonempty ((MvPolynomial (Fin n) k ⧸ I) ≃ₐ[k] A) :=
      ⟨_, ⟨Ideal.quotientKerAlgEquivOfSurjective hf⟩⟩
    have := hA (AlgebraicClosure k)
    have h₁ : IsDomain ((MvPolynomial (Fin n) k ⧸ I) ⊗[k] AlgebraicClosure k) :=
      (Algebra.TensorProduct.congr e
        (AlgEquiv.refl : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)).toMulEquiv.isDomain
    obtain ⟨x, hx⟩ := h n I ((isPrime_map_iff I).2 h₁)
    exact ⟨(Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) fun a ha => by
      rw [MvPolynomial.aeval_eq_eval]; exact hx a ha).comp e.symm.toAlgHom⟩
  · have := (isPrime_map_iff I).1 hI
    obtain ⟨φ⟩ := h (MvPolynomial (Fin n) k ⧸ I) fun L _ _ =>
      TauCeti.isDomain_tensorProduct_of_isDomain_tensorProduct_isAlgClosed (AlgebraicClosure k) L
    -- the images of the variables form a zero of `I`
    refine ⟨fun s => φ (Ideal.Quotient.mk _ (MvPolynomial.X s)), fun g hg => ?_⟩
    have h₂ : φ.comp (Ideal.Quotient.mkₐ k I) =
      MvPolynomial.aeval fun s => φ (Ideal.Quotient.mk _ (MvPolynomial.X s)) :=
        MvPolynomial.aeval_unique _
    rw [← MvPolynomial.aeval_eq_eval, ← h₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hg, map_zero]

/-- Let `A` be a `k`-algebra such that `A ⊗[k] L` is a domain for every extension field `L` of `k`.
Then the morphism `Spec A ⟶ Spec k` is geometrically integral. -/
theorem geometricallyIntegral_spec {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (hA : ∀ (L : Type u) [Field L] [Algebra k L], IsDomain (A ⊗[k] L)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Y fst snd hY => ?_⟩
  have := hA L
  let e : Y ≅ Spec (.of (A ⊗[k] L)) := hY.isoPullback ≪≫ pullbackSpecIso k A L
  exact IsIntegral.of_isIso e.inv

/-- Let `X` be a geometrically integral scheme over `k`, and let `Spec R ⟶ X` be an open immersion,
where `R` is not the zero ring. Then `R ⊗[k] L` is a domain for every extension field `L`
of `k`. -/
theorem isDomain_tensorProduct_of_isOpenImmersion {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [GeometricallyIntegral f] {R : Type u} [CommRing R] [Nontrivial R]
    [Algebra k R] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) (L : Type u) [Field L]
    [Algebra k L] : IsDomain (R ⊗[k] L) := by
  let g : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsIntegral (pullback f g) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral L g
  -- `Spec (R ⊗[k] L)` is an open subscheme of the integral scheme `X ×[k] L`
  let e : pullback j (pullback.fst f g) ≅ Spec (.of (R ⊗[k] L)) :=
    pullbackRightPullbackFstIso f g j ≪≫ pullback.congrHom hj rfl ≪≫ pullbackSpecIso k R L
  have : Nonempty (Spec (.of (R ⊗[k] L))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (R ⊗[k] L)))
  have : IsIntegral (Spec (.of (R ⊗[k] L))) :=
    isIntegral_of_isOpenImmersion (e.inv ≫ pullback.snd j (pullback.fst f g))
  exact (affine_isIntegral_iff _).1 this

/-- **The definition with varieties.** A field `k` is pseudo-algebraically closed if and only if
every geometrically integral, separated scheme `X` of finite type over `k` has a `k`-rational point.
Here a scheme over `k` is of finite type if it is locally of finite type and quasi-compact. -/
theorem isPAC_iff_forall_scheme (k : Type u) [Field k] :
    IsPAC k ↔ ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
      [IsSeparated f] [GeometricallyIntegral f], ∃ x : Spec (.of k) ⟶ X, x ≫ f = 𝟙 _ := by
  rw [isPAC_iff_forall_algebra]
  refine ⟨fun h X f _ _ _ _ => ?_, fun h A _ _ _ hA => ?_⟩
  · -- `X` contains an affine open subscheme `Spec R` that is not empty
    obtain ⟨x, -⟩ := f.surjective (default : Spec (.of k))
    obtain ⟨R, j, hj, ⟨y, -⟩, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (X := X) (x := x) (U := ⊤) trivial
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
    let : Algebra k R := φ.hom.toAlgebra
    have : Algebra.FiniteType k R := by
      have : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
      exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
    have : Nontrivial R := PrimeSpectrum.nontrivial y
    obtain ⟨ψ⟩ := h R fun L _ _ => isDomain_tensorProduct_of_isOpenImmersion f j hφ.symm L
    refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j, ?_⟩
    rw [Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    exact ψ.commutes r
  · let f : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
    have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_algebraMap (A := k) (B := A)).2 inferInstance)
    have : GeometricallyIntegral f := geometricallyIntegral_spec hA
    obtain ⟨x, hx⟩ := h _ f
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective x
    rw [← Spec.map_comp, ← Spec.map_id] at hx
    have hψ := Spec.map_injective hx
    exact ⟨{ ψ.hom with commutes' := fun r => congr($(hψ).hom r) }⟩

end P0089
