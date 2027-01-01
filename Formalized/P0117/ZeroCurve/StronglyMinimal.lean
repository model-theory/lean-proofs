module

public import Formalized.P0117.Defs
public import Formalized.P0117.Statement
public import Formalized.P0117.ZeroCurve.Statement
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
import Formalized.Common.DCF.Saturated
import Formalized.Common.StronglyMinimalSet
import Formalized.P0117.Solutions
import Formalized.P0117.ZeroCurve.FirstIntegral
import Formalized.P0117.ZeroCurve.GenericType
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# P0117: strongly minimal vector fields have minimal generic types

Let `D` be a strongly minimal vector field on an affine variety with the ring of functions `A` and
the field of rational functions `F`. This file connects the two notions of the paper on P0117.

* `P0117.IsStronglyMinimal.le_or_generic`: let `K` be an algebraically closed differential subfield
  of a differentially closed field `𝕌`. Every generic solution `a` of `D` in `𝕌` has all its values
  in `K`, or it is generic over `K`, that is, `a(F)` and `K` are linearly disjoint over `k`.
* `P0117.IsStronglyMinimal.hasMinimalGenericType`: the generic type of `D` is minimal.

The idea of the first proof: suppose that not all values of `a` are in `K`, and let `a'` be a
solution in an elementary extension of `𝕌` that is generic over `𝕌`. A definable set of solutions
over `K` that contains `a` is not finite. Since `D` is strongly minimal, its complement in the set
of all solutions is finite, and so it contains `a'`. Therefore `a` and `a'` have the same type over
`K`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v

namespace P0117

open MvPolynomial

variable {k : Type v} {F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  {D : Derivation k F F} {A : Type*} [CommRing A] [Algebra k A] [Algebra A F] [IsScalarTower k A F]
  [IsFractionRing A F] {DA : Derivation k A A}

omit [IsAlgClosed k] [CharZero k] in
/-- If the values of `a` at generators of the algebra `A` are in the field `K`, then all its values
are in `K`. -/
theorem fieldRange_le_of_forall_mem {𝕌 : Type*} [Field 𝕌] [Algebra k 𝕌] {a : F →ₐ[k] 𝕌}
    {K : IntermediateField k 𝕌} {m : ℕ} {g : Fin m → A} (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (h : ∀ i, a (algebraMap A F (g i)) ∈ K) : a.fieldRange ≤ K := by
  have h2 : Algebra.adjoin k (Set.range g) ≤
      (K.comap a).toSubalgebra.comap (IsScalarTower.toAlgHom k A F) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [hg] at h2
  rintro _ ⟨f, rfl⟩
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := A) f
  exact (K.comap a).div_mem (h2 (Algebra.mem_top (x := p))) (h2 (Algebra.mem_top (x := q)))

/-- **Solutions of a strongly minimal vector field are algebraic or generic.** -/
theorem IsStronglyMinimal.le_or_generic (h : IsStronglyMinimal.{u} DA) [Algebra.FiniteType k A]
    (hD : ∀ f, D (algebraMap A F f) = algebraMap A F (DA f)) {𝕌 : Type u} [Field 𝕌] [Algebra k 𝕌]
    {δ : Derivation k 𝕌 𝕌} (hδ : IsDifferentiallyClosed (δ.restrictScalars ℤ)) {a : F →ₐ[k] 𝕌}
    (ha : IsSolution D δ a) {K : IntermediateField k 𝕌} [IsAlgClosed K] (hK : Stable δ K) :
    a.fieldRange ≤ K ∨ Generic a K := by
  by_cases hle : a.fieldRange ≤ K
  · exact Or.inl hle
  right
  let _ := diffStructure (δ.restrictScalars ℤ)
  obtain ⟨m, g, hsurj⟩ : ∃ (m : ℕ) (g : Fin m → A),
      Function.Surjective (aeval g : MvPolynomial (Fin m) k →ₐ[k] A) := by
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
      (inferInstance : Algebra.FiniteType k A)
    exact ⟨n, f ∘ X, by rwa [← MvPolynomial.aeval_unique f]⟩
  have hg : Algebra.adjoin k (Set.range g) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, (AlgHom.range_eq_top _).2 hsurj]
  let ι : A →ₐ[k] F := IsScalarTower.toAlgHom k A F
  -- a generic solution in an elementary extension
  obtain ⟨N, _, _, δN, j, a', hN, hj, ha', hag', -⟩ :=
    exists_generic_extension (F := F) (D := D) hδ
  let _ := diffStructure (δN.restrictScalars ℤ)
  let e : 𝕌 ↪ₑ[diffLang] N := DCF.elementaryEmbedding hδ hN j.toRingHom hj
  have he : ⇑e = j := DCF.coe_elementaryEmbedding hδ hN j.toRingHom hj
  obtain ⟨σ, hσ⟩ := exists_formula_solSet.{u} DA g hg
  let σK : diffLang.Formula (K ⊕ Fin m) := σ.relabel (Sum.map (algebraMap k K) id)
  have hσK (x : Fin m → 𝕌) :
      σK.Realize (Sum.elim (fun c : K => (c : 𝕌)) x) ↔ x ∈ solSet DA δ g := by
    rw [← hσ 𝕌 δ x, Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  have hσN (x : Fin m → N) :
      σK.Realize (Sum.elim (fun c : K => j c) x) ↔ x ∈ solSet DA δN g := by
    rw [← hσ N δN x, Formula.realize_relabel, Sum.elim_comp_map]
    have h1 : (fun c : K => j c) ∘ algebraMap k K = algebraMap k N := funext fun c => j.commutes c
    rw [h1]
    rfl
  let x₀ : Fin m → 𝕌 := fun i => a (ι (g i))
  let x₁ : Fin m → N := fun i => a' (ι (g i))
  have hx₀ : x₀ ∈ solSet DA δ g := ⟨a.comp ι, fun f => (ha _).trans (congrArg a (hD f)), rfl⟩
  have hx₁ : x₁ ∈ solSet DA δN g := ⟨a'.comp ι, fun f => (ha' _).trans (congrArg a' (hD f)), rfl⟩
  -- the two solutions have the same type over `K`
  have hsame : diffLang.SameType (Sum.elim (fun c : K => (c : 𝕌)) x₀)
      (Sum.elim (fun c : K => j c) x₁) := by
    refine SameType.of_forall_imp fun φ hφ => ?_
    let Y : Set (Fin m → 𝕌) := {x | (σK ⊓ φ).Realize (Sum.elim (fun c : K => (c : 𝕌)) x)}
    have hY : (K : Set 𝕌).Definable diffLang Y :=
      Set.definable_iff_exists_formula_sum.2 ⟨σK ⊓ φ, rfl⟩
    have hYs : Y ⊆ solSet DA δ g := fun x hx => (hσK x).1 (Formula.realize_inf.1 hx).1
    have hxY : x₀ ∈ Y := Formula.realize_inf.2 ⟨(hσK x₀).2 hx₀, hφ⟩
    rcases (h 𝕌 δ hδ m g hg).2 Y hYs (hY.mono (Set.subset_univ _)) with h1 | h1
    · -- a finite set would make the solution algebraic over `K`
      exact absurd (fieldRange_le_of_forall_mem hg
        (mem_of_isAlgebraicOver hδ hK (x := x₀) ⟨Y, hY, h1, hxY⟩)) hle
    · by_contra hn
      -- otherwise the generic solution would be in `𝕌`
      let θ : diffLang.Formula (𝕌 ⊕ Fin m) :=
        (σK ⊓ φ.not).relabel (Sum.map (fun c : K => (c : 𝕌)) id)
      have hθ : {x : Fin m → 𝕌 | θ.Realize (Sum.elim id x)}.Finite := h1.subset fun x hx => by
        rw [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map, Formula.realize_inf,
          Formula.realize_not] at hx
        exact ⟨(hσK x).1 hx.1, fun hx' => hx.2 (Formula.realize_inf.1 hx').2⟩
      obtain ⟨y, hy⟩ := e.exists_eq_comp_of_finite hθ (x := x₁) (by
        rw [Formula.realize_relabel, Sum.elim_comp_map, Formula.realize_inf, Formula.realize_not,
          he]
        exact ⟨(hσN x₁).2 hx₁, hn⟩)
      have h2 : a'.fieldRange ≤ j.fieldRange := fieldRange_le_of_forall_mem hg fun i =>
        ⟨y i, (congrFun he _).symm.trans (congrFun hy i).symm⟩
      have h3 : a'.fieldRange = ⊥ := (hag'.mono h2).eq_bot_of_self
      refine hle ?_
      rintro _ ⟨f, rfl⟩
      have h4 : a' f ∈ a'.fieldRange := ⟨f, rfl⟩
      rw [h3] at h4
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h4
      have h5 : f = algebraMap k F c := a'.injective (hc.symm.trans (a'.commutes c).symm)
      change a f ∈ K
      rw [h5, a.commutes]
      exact K.algebraMap_mem c
  -- a linear relation for one solution is a linear relation for the other one
  classical
  have _ : IsDomain A := (IsFractionRing.injective A F).isDomain (algebraMap A F)
  let b := Module.Basis.ofVectorSpace k F
  refine .of_basis b (linearIndependent_iff'.2 fun s c hc i hi => ?_)
  obtain ⟨⟨q, hq⟩, hqs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (s.image b)
  have hP (i) : ∃ P : MvPolynomial (Fin m) k, i ∈ s → ι (aeval g P) = ι q * b i := by
    by_cases hi : i ∈ s
    · obtain ⟨y, hy⟩ := hqs _ (Finset.mem_image_of_mem _ hi)
      obtain ⟨P, rfl⟩ := hsurj y
      exact ⟨P, fun _ => hy.trans (Algebra.smul_def _ _)⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose P hP using hP
  let R : MvPolynomial (Fin m) K := ∑ i ∈ s, C (c i) * map (algebraMap k K) (P i)
  obtain ⟨t, ht⟩ := exists_term_aeval.{u} R
  let _ : Algebra K N := (j.toRingHom.comp (algebraMap K 𝕌)).toAlgebra
  have _ : IsScalarTower k K N := .of_algebraMap_eq fun c => (j.commutes c).symm
  have hR {M : Type u} [Field M] [Algebra k M] [Algebra K M] [IsScalarTower k K M]
      (x : F →ₐ[k] M) : aeval (fun i => x (ι (g i))) R =
        x (ι q) * ∑ i ∈ s, algebraMap K M (c i) * x (b i) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : aeval (fun i => x (ι (g i))) (P i) = x (ι (aeval g (P i))) :=
      (MvPolynomial.comp_aeval_apply g (x.comp ι) (P i)).symm
    rw [map_mul, aeval_C, aeval_map_algebraMap, h1, hP i hi, map_mul]
    ring
  have h0 : aeval x₁ R = 0 := by
    have h1 := (hsame (t.equal (Term.ofPoly 0 fun i : Empty => i.elim))).1 (by
      rw [Formula.realize_equal, realize_ofPoly, map_zero]
      refine (ht 𝕌 (δ.restrictScalars ℤ) x₀).trans ((hR a).trans ?_)
      exact mul_eq_zero_of_right _ hc)
    rw [Formula.realize_equal, realize_ofPoly, map_zero] at h1
    exact (ht N (δN.restrictScalars ℤ) x₁).symm.trans h1
  rw [show aeval x₁ R = _ from hR a'] at h0
  have hq0 : a' (ι q) ≠ 0 := fun h => nonZeroDivisors.ne_zero hq
    (IsFractionRing.injective A F ((a'.injective (h.trans (map_zero a').symm)).trans
      (map_zero _).symm))
  have h1 := linearIndependent_iff'.1 (hag'.linearIndependent b.linearIndependent) s
    (fun i => ⟨j (c i), c i, rfl⟩) ((mul_eq_zero.1 h0).resolve_left hq0) i hi
  exact Subtype.ext (j.injective ((congrArg Subtype.val h1).trans (map_zero j).symm))

/-- **Strongly minimal vector fields have minimal generic types.** -/
theorem IsStronglyMinimal.hasMinimalGenericType (h : IsStronglyMinimal.{u} DA)
    [Algebra.FiniteType k A] (hD : ∀ f, D (algebraMap A F f) = algebraMap A F (DA f))
    (hF : ∃ f : F, f ∉ (algebraMap k F).range) : HasMinimalGenericType.{u} D :=
  hasMinimalGenericType_of_le_or_generic D hF fun _ _ _ _ hδ _ _ _ ha hK =>
    h.le_or_generic hD hδ ha hK

end P0117
