module

public import Formalized.P0102.V4.Basic
public import Formalized.P0102.Field
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.FiniteType

/-!
# Property (U) in terms of function fields, with a constant

Property (U) of a globally valued field `K` (`P0102.GVFHeight.PropertyU`) speaks about a point
`z` of an extension `L` of `K` and about the points over `K` of the locus of `z`. Here we state it
for a finitely generated `K`-algebra `R` without zero divisors and a global height on the field
of fractions of `R` that extends the height of `K`: the height of a tuple of elements of `R` is
approximated from above by the heights of its values at the points of `R` over `K`, outside any
given hypersurface. This is Definition 3.6 of the paper on P0102 for an affine variety.

Both forms are stated with a constant `c`: the points `x` satisfy `h(B(x)) < c * h(B(z)) + ε`.
For `c = 1` this is property (U).

* `P0102.GVFHeight.PropertyUc c`: property (U) with the constant `c`, for the locus of a tuple.
* `P0102.GVFHeight.GeomUc c`: property (U) with the constant `c`, for affine varieties.
* `P0102.GVFHeight.GeomUc.propertyUc`: the second form implies the first one: take for `R` the
  image of the polynomial ring in `L`.
* `P0102.GVFHeight.propertyUc_one_iff`: for `c = 1` the first form is property (U).

In `Formalized.P0102.PropertyU.Main` the second form is proved with the constant `3`, for countable
algebraically closed fields with an element of positive height and with condition (S). The step from
an arbitrary constant to the constant `1` is `P0102.GVFHeight.PropertyUc.propertyU`
(`Formalized.P0102.PropertyU.Bootstrap`).
-/

@[expose] public section

open MvPolynomial

universe w

namespace P0102

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- Property (U) with a constant `c`: as `P0102.GVFHeight.PropertyU`, but the point `x` over `K`
satisfies only `h(B(x)) < c * h(B(z)) + ε`. -/
def PropertyUc (c : ℝ) : Prop :=
  ∀ (L : Type w) [Field L] (H' : GVFHeight e L) (f : K →+* L),
    (∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) →
    ∀ (q n : ℕ) (z : Fin q → L) (B : Fin n → MvPolynomial (Fin q) K) (g : MvPolynomial (Fin q) K)
      (ε : ℝ), 0 < ε → g.eval₂ f z ≠ 0 → (∃ i, (B i).eval₂ f z ≠ 0) →
      ∃ x : Fin q → K, (∀ p : MvPolynomial (Fin q) K, p.eval₂ f z = 0 → p.eval x = 0) ∧
        g.eval x ≠ 0 ∧ (∃ i, (B i).eval x ≠ 0) ∧
          H.height (fun i => (B i).eval x) < c * H'.height (fun i => (B i).eval₂ f z) + ε

/-- Property (U) with the constant `1` is property (U). -/
theorem propertyUc_one_iff : H.PropertyUc 1 ↔ H.PropertyU := by
  simp only [PropertyUc, PropertyU, one_mul]

/-- Property (U) with a constant `c` for affine varieties: for every finitely generated
`K`-algebra `R` without zero divisors, every global height `ℓ` on its field of fractions that
extends the height of `K`, every tuple `B` of elements of `R` that is not zero and every `g ≠ 0`
in `R` there are points `φ` of `R` over `K` with `φ g ≠ 0`, `φ ∘ B ≠ 0` and
`h(φ ∘ B) < c * ℓ(B) + ε`. -/
def GeomUc (c : ℝ) : Prop :=
  ∀ (R : Type w) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (ℓ : GVFHeight e (FractionRing R)),
    (∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x) →
    ∀ (n : ℕ) (B : Fin n → R) (g : R) (ε : ℝ), 0 < ε → g ≠ 0 → (∃ i, B i ≠ 0) →
      ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ (∃ i, φ (B i) ≠ 0) ∧
        H.height (fun i => φ (B i)) <
          c * ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) + ε

variable {H}

/-- Property (U) with a constant for affine varieties implies property (U) with the same
constant. -/
theorem GeomUc.propertyUc {c : ℝ} (hG : H.GeomUc c) : H.PropertyUc c := by
  intro L _ H' f hf q n z B g ε hε hg hB
  let ev : MvPolynomial (Fin q) K →+* L := eval₂Hom f z
  let I : Ideal (MvPolynomial (Fin q) K) := RingHom.ker ev
  have hI : I.IsPrime := RingHom.ker_isPrime ev
  let R := MvPolynomial (Fin q) K ⧸ I
  let ψ : R →+* L := RingHom.kerLift ev
  have hψ : Function.Injective ψ := RingHom.kerLift_injective ev
  have hψmk (p : MvPolynomial (Fin q) K) : ψ (Ideal.Quotient.mk I p) = p.eval₂ f z := rfl
  let Ψ : FractionRing R →+* L := IsFractionRing.lift hψ
  have hΨ (r : R) : Ψ (algebraMap R (FractionRing R) r) = ψ r := IsFractionRing.lift_algebraMap hψ r
  have hK (c : K) : Ψ (algebraMap K (FractionRing R) c) = f c := by
    rw [IsScalarTower.algebraMap_apply K R (FractionRing R), hΨ]
    change ψ (Ideal.Quotient.mk I (C c)) = f c
    rw [hψmk, eval₂_C]
  have : Algebra.FiniteType K R :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I)
  obtain ⟨φ, hφg, hφB, hlt⟩ := hG R (H'.comap Ψ)
    (fun x => (congrArg H'.toFun (funext fun i => hK (x i))).trans (hf x)) n
    (fun i => Ideal.Quotient.mk I (B i)) (Ideal.Quotient.mk I g) ε hε
    (fun h => hg (by rw [← hψmk, h, map_zero]))
    (hB.imp fun i hi h => hi (by rw [← hψmk, h, map_zero]))
  let x : Fin q → K := fun i => φ (Ideal.Quotient.mk I (X i))
  have hx (p : MvPolynomial (Fin q) K) : φ (Ideal.Quotient.mk I p) = p.eval x := by
    have h : (φ.comp (Ideal.Quotient.mkₐ K I)) = aeval x :=
      MvPolynomial.algHom_ext fun i => by rw [aeval_X]; rfl
    exact (DFunLike.congr_fun h p).trans (DFunLike.congr_fun (coe_aeval_eq_eval x) p)
  refine ⟨x, fun p hp => ?_, by rwa [← hx], hφB.imp fun i hi => by rwa [← hx], ?_⟩
  · rw [← hx, show Ideal.Quotient.mk I p = 0 from hψ (by rw [hψmk, hp, map_zero]), map_zero]
  · have h1 : (H'.comap Ψ).height (fun i => algebraMap R (FractionRing R)
        (Ideal.Quotient.mk I (B i))) = H'.height (fun i => (B i).eval₂ f z) :=
      congrArg H'.toFun (funext fun i => by simp [hΨ, hψmk])
    rw [h1] at hlt
    exact lt_of_eq_of_lt (congrArg H.height (funext fun i => (hx _).symm)) hlt

end GVFHeight

end P0102
