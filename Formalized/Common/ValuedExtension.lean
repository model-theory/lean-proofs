module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.InfiniteGalois

/-!
# Embeddings of algebraically closed valued fields

A homomorphism between valued fields extends to algebraic closures: every extension of the
homomorphism can be corrected by an automorphism, because the extensions of a valuation to a normal
algebraic extension are conjugate.

## Main results

* `ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_normal`: valuation rings of a normal
  algebraic extension with the same restriction are conjugate.
* `ValuationSubring.exists_ringHom_comap_eq`: the extension of an embedding of valued fields to an
  algebraically closed algebraic extension.
* `AlgHom.exists_algEquiv_apply_eq`: two embeddings of an algebraically closed algebraic extension
  differ by an automorphism.
-/

@[expose] public section

/-- Two embeddings of a normal algebraic extension differ by an automorphism. -/
theorem AlgHom.exists_algEquiv_apply_eq {E A B : Type*} [Field E] [Field A] [Field B] [Algebra E A]
    [Algebra E B] [Normal E A] (χ₁ χ₂ : A →ₐ[E] B) : ∃ τ : A ≃ₐ[E] A, ∀ y, χ₁ y = χ₂ (τ y) := by
  let : Algebra A B := χ₂.toRingHom.toAlgebra
  have : IsScalarTower E A B := .of_algebraMap_eq fun x => (χ₂.commutes x).symm
  exact ⟨χ₁.restrictNormal' A, fun y => (χ₁.restrictNormal_commutes A y).symm⟩

open scoped Pointwise

namespace ValuationSubring

section Comap

variable {K L : Type*} [Field K] [Field L] (V : ValuationSubring L) (f : K →+* L) {x y : K}

/-- The values for the restriction of a valuation ring are compared in the larger field. -/
theorem valuation_comap_le_iff :
    (V.comap f).valuation x ≤ (V.comap f).valuation y ↔ V.valuation (f x) ≤ V.valuation (f y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [← div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hy)), ← map_div₀, valuation_le_one_iff,
      ← div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 ((map_ne_zero f).2 hy))), ← map_div₀,
      valuation_le_one_iff, mem_comap, map_div₀]

theorem valuation_comap_lt_iff :
    (V.comap f).valuation x < (V.comap f).valuation y ↔ V.valuation (f x) < V.valuation (f y) := by
  rw [← not_le, ← not_le, valuation_comap_le_iff]

theorem valuation_comap_eq_iff :
    (V.comap f).valuation x = (V.comap f).valuation y ↔ V.valuation (f x) = V.valuation (f y) := by
  simp only [le_antisymm_iff, valuation_comap_le_iff]

end Comap

/-- Two valuation rings of a normal algebraic extension that have the same restriction are
conjugate. -/
theorem exists_algEquiv_smul_eq_of_comap_eq_of_normal {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Normal K L] {A B : ValuationSubring L}
    (h : A.comap (algebraMap K L) = B.comap (algebraMap K L)) : ∃ σ : L ≃ₐ[K] L, σ • A = B := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_smul_eq_of_comap_eq_of_isGalois (K := K)
    (L := separableClosure K L) (A := A.comap (algebraMap (separableClosure K L) L))
    (A' := B.comap (algebraMap (separableClosure K L) L)) h
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := separableClosure K L) L σ
  refine ⟨τ, comap_injective_of_isPurelyInseparable (K := separableClosure K L) ?_⟩
  refine Eq.trans ?_ hσ
  ext x
  rw [mem_comap, mem_pointwise_smul_iff_inv_smul_mem, mem_pointwise_smul_iff_inv_smul_mem,
    mem_comap, ← map_inv]
  exact iff_of_eq (congrArg (· ∈ A)
    (AlgEquiv.restrictNormalHom_apply (separableClosure K L) τ⁻¹ x).symm)

/-- **Extension of embeddings of valued fields.** Let `A` and `B` be algebraically closed fields
with valuation rings `V` and `W`, and let `f` and `g` be homomorphisms from a ring `R` to `A` and
`B` that induce the same comparison of values on `R`. If `A` is algebraic over a subfield whose
elements are quotients of elements of the image of `f`, then there is an embedding `ψ` of the
valued field `A` into the valued field `B` with `ψ ∘ f = g`. -/
theorem exists_ringHom_comap_eq {R A B : Type*} [CommRing R] [Field A] [Field B] [IsAlgClosed A]
    [IsAlgClosed B] (V : ValuationSubring A) (W : ValuationSubring B) (f : R →+* A) (g : R →+* B)
    (h : ∀ r s, V.valuation (f r) ≤ V.valuation (f s) ↔ W.valuation (g r) ≤ W.valuation (g s))
    (K : Subfield A) [Algebra.IsAlgebraic K A] (hK : ∀ x ∈ K, ∃ r s, x = f r / f s) :
    ∃ ψ : A →+* B, (∀ r, ψ (f r) = g r) ∧ W.comap ψ = V := by
  -- it is enough to prove the statement for injective homomorphisms
  wlog hf : Function.Injective f generalizing R
  · have h0 (r : R) : f r = 0 ↔ g r = 0 := by
      simpa using h r 0
    obtain ⟨ψ, hψ, hψV⟩ := this (R := R ⧸ RingHom.ker f) (RingHom.kerLift f)
      (Ideal.Quotient.lift (RingHom.ker f) g fun r hr => (h0 r).1 hr)
      (fun r s => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
        simpa using h r s)
      (fun x hx => by
        obtain ⟨r, s, rfl⟩ := hK x hx
        exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.mk _ s, by simp⟩)
      (RingHom.kerLift_injective f)
    exact ⟨ψ, fun r => by simpa using hψ (Ideal.Quotient.mk _ r), hψV⟩
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun r hr =>
    (injective_iff_map_eq_zero f).1 hf r (by simpa [hr] using h r 0)
  have : IsDomain R := hf.isDomain f
  -- the field `Q` of quotients of elements of `R` in `A`
  let Q : Subfield A := Subfield.closure (Set.range f)
  have hfQ (r : R) : f r ∈ Q := Subfield.subset_closure ⟨r, rfl⟩
  have hKQ : K ≤ Q := fun x hx => by
    obtain ⟨r, s, rfl⟩ := hK x hx
    exact Q.div_mem (hfQ r) (hfQ s)
  have hQ (x : A) (hx : x ∈ Q) : ∃ r s, x = f r / f s := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
    rw [← RingHom.coe_range, Subring.closure_eq] at hy hz
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨s, rfl⟩ := hz
    exact ⟨r, s, rfl⟩
  let : Algebra K Q := (Subfield.inclusion hKQ).toAlgebra
  have : IsScalarTower K Q A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic Q A := Algebra.IsAlgebraic.tower_top (K := K) Q
  let : Algebra R A := f.toAlgebra
  let : Algebra R B := g.toAlgebra
  let : Algebra R Q := (f.codRestrict Q hfQ).toAlgebra
  have : IsScalarTower R Q A := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hf
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).2 hg
  have : FaithfulSMul R Q := (faithfulSMul_iff_algebraMap_injective R Q).2 fun r s hrs =>
    hf (congrArg Subtype.val hrs)
  have : IsFractionRing R Q := IsFractionRing.of_field R Q fun x => by
    obtain ⟨r, s, hrs⟩ := hQ x x.2
    exact ⟨r, s, Subtype.ext hrs⟩
  have : Algebra.IsAlgebraic R A := (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := Q)).2 ‹_›
  -- an arbitrary extension
  let ψ₀ : A →ₐ[R] B := IsAlgClosed.lift
  have hψ₀ (r : R) : ψ₀ (f r) = g r := ψ₀.commutes r
  have : IsAlgClosure Q A := ⟨inferInstance, inferInstance⟩
  obtain ⟨τ, hτ⟩ := exists_algEquiv_smul_eq_of_comap_eq_of_normal (K := Q)
    (A := W.comap ψ₀.toRingHom) (B := V) (by
      ext x
      obtain ⟨r, s, hrs⟩ := hQ x x.2
      have hx : algebraMap Q A x = f r / f s := hrs
      have hx' : ψ₀.toRingHom (algebraMap Q A x) = g r / g s := by
        rw [hx, map_div₀]
        exact congrArg₂ (· / ·) (hψ₀ r) (hψ₀ s)
      rw [mem_comap, mem_comap, mem_comap, hx', hx, ← valuation_le_one_iff, ← valuation_le_one_iff,
        map_div₀, map_div₀]
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · have hfs : f s ≠ 0 := (map_ne_zero_iff f hf).2 hs
        have hgs : g s ≠ 0 := (map_ne_zero_iff g hg).2 hs
        rw [div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hgs)),
          div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hfs)), h])
  refine ⟨ψ₀.toRingHom.comp (τ.symm : A →+* A), fun r => ?_, ?_⟩
  · have : τ.symm (f r) = f r := τ.symm.commutes ⟨f r, hfQ r⟩
    simp [this, hψ₀]
  · rw [← hτ]
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem]
    exact Iff.rfl

end ValuationSubring
