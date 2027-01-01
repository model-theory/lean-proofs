module

public import Formalized.P0117.ZeroCurve.Scheme
import Formalized.P0117.Chart
import Formalized.P0117.Scheme
import Formalized.P0117.ZeroCurve.Construction
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# P0117: a multiple that vanishes along a curve

Let `X` be an integral scheme of dimension two that is locally of finite type over the algebraically
closed field `k` of characteristic zero, and let `v` be a rational vector field on `X` that has no
nonconstant rational first integrals.

* `P0117.exists_isTransversalEigenvalue_notMem`: some multiple `f • v` with a rational function
  `f ≠ 0` vanishes along a curve such that its transversal eigenvalue along this curve is not
  constant. So `P0117.hasMinimalGenericType_of_vanishesAlong` applies to `f • v`.

The multiple is the one of Proposition 4.1 of the paper on P0117
(`P0117.hasMinimalGenericType_smul`). The proof here chooses the open set, the curve and the
function that occur there.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace P0117

attribute [local instance] Scheme.algebraOfOver

section Algebra

variable {k F A : Type*} [Field k] [Field F] [Algebra k F] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]

/-- Let `A` be a finitely generated algebra with the field of fractions `F`. A derivation of `F`
maps `A` into a localization of `A` at one element. -/
theorem exists_mul_derivation_mem [Algebra.FiniteType k A] (v : Derivation k F F) :
    ∃ q : A, q ≠ 0 ∧ ∀ a : A, ∃ (n : ℕ) (b : A),
      algebraMap A F q ^ n * v (algebraMap A F a) = algebraMap A F b := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k A).out
  classical
  obtain ⟨⟨q, hq⟩, hqs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (s.image fun a => v (algebraMap A F a))
  refine ⟨q, nonZeroDivisors.ne_zero hq, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin k (s : Set A) := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨b, hb⟩ := hqs _ (Finset.mem_image_of_mem _ ha)
    exact ⟨1, b, by rw [pow_one, hb]; exact (Algebra.smul_def _ _).symm⟩
  | algebraMap c =>
    refine ⟨0, 0, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, v.map_algebraMap, mul_zero, map_zero]
  | add a b _ _ ha hb =>
    obtain ⟨m, a', ha'⟩ := ha
    obtain ⟨n, b', hb'⟩ := hb
    refine ⟨m + n, q ^ n * a' + q ^ m * b', ?_⟩
    rw [map_add, map_add, map_add, map_mul, map_mul, ← ha', ← hb', map_pow, map_pow]
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨m, a', ha'⟩ := ha
    obtain ⟨n, b', hb'⟩ := hb
    refine ⟨m + n, a * (q ^ m * b') + b * (q ^ n * a'), ?_⟩
    rw [map_mul, v.leibniz, map_add, map_mul, map_mul, map_mul, map_mul, ← ha', ← hb', map_pow,
      map_pow, smul_eq_mul, smul_eq_mul]
    ring

omit [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] in
/-- Let `k` be algebraically closed, and let `x` be an element of the finitely generated domain `A`
that is not in `k`. Then there is a prime ideal of height one that contains `x - c` for some `c` in
`k`. -/
theorem exists_isPrime_height_eq_one [IsAlgClosed k] [Algebra.FiniteType k A] {x : A}
    (hx : ∀ c : k, x ≠ algebraMap k A c) :
    ∃ (c : k) (p : Ideal A), p.IsPrime ∧ p.height = 1 ∧ x - algebraMap k A c ∈ p := by
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have _ : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (Ideal.Quotient.mk m x)
  have hxm : x - algebraMap k A c ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc]
    exact sub_self _
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem m).2 hxm)
  have hp' : p.IsPrime := hp.1.1
  have hxp : x - algebraMap k A c ∈ p := hp.1.2 (Ideal.mem_span_singleton_self _)
  refine ⟨c, p, hp', le_antisymm ?_ ?_, hxp⟩
  · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
  · refine (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 (hx c)))).trans (Ideal.height_mono ?_)
    exact (Ideal.span_singleton_le_iff_mem p).2 hxp

end Algebra

/-! ### The choice of the curve -/

/-- **A multiple that vanishes along a curve.** Let `v` be a rational vector field on the surface
`X` that has no nonconstant rational first integrals. There are a rational function `f ≠ 0` and a
curve on `X`, given by its generic point `γ`, such that `f • v` vanishes along this curve and its
transversal eigenvalue `l` along this curve is not constant. -/
theorem exists_isTransversalEigenvalue_notMem {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (v : Derivation k X.functionField X.functionField)
    (hv : ∀ f, v f = 0 → f ∈ Set.range (algebraMap k X.functionField)) :
    ∃ (f : X.functionField) (γ : X) (l : X.residueField γ), f ≠ 0 ∧ Order.coheight γ = 1 ∧
      VanishesAlong (f • v) γ ∧ IsTransversalEigenvalue (f • v) γ l ∧
        l ∉ Set.range (algebraMap k (X.residueField γ)) := by
  -- an affine open set `V`
  obtain ⟨y⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have _ : Nonempty V := ⟨⟨y, hyV⟩⟩
  replace hV : IsAffineOpen V := hV
  have _ := isScalarTower_functionField (k := k) V
  have _ := functionField_isFractionRing_of_isAffineOpen X V hV
  have _ : Algebra.FiniteType k Γ(X, V) :=
    TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType k X ⟨V, hV⟩
  -- a function `x` with `v(x) ≠ 0`
  obtain ⟨x, hx⟩ : ∃ x : Γ(X, V), v (algebraMap _ X.functionField x) ≠ 0 := by
    by_contra! h
    have _ : Algebra.IsAlgebraic k X.functionField := ⟨fun z => by
      obtain ⟨c, rfl⟩ := hv z (by
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, V)) z
        rw [v.leibniz_div, h, h, smul_zero, smul_zero, sub_self, smul_zero])
      exact isAlgebraic_algebraMap c⟩
    have h0 : Algebra.trdeg k X.functionField = 0 := trdeg_eq_zero
    exact two_ne_zero ((trdeg_functionField_eq_two hX).symm.trans h0)
  -- the open set `N`
  obtain ⟨q, hq0, hq⟩ := exists_mul_derivation_mem (A := Γ(X, V)) v
  obtain ⟨f₀, hf₀, hsmooth⟩ := exists_smooth_of_isLocalization_away (k := k) Γ(X, V)
  obtain ⟨p₀, q₀, hq₀, hpq⟩ := IsFractionRing.div_surjective (A := Γ(X, V))
    (v (algebraMap _ X.functionField x))
  have hq₀0 : q₀ ≠ 0 := nonZeroDivisors.ne_zero hq₀
  have hp₀0 : p₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hpq
    exact hx hpq.symm
  let r : Γ(X, V) := f₀ * (q * (p₀ * q₀))
  have hr : r ≠ 0 := mul_ne_zero hf₀ (mul_ne_zero hq0 (mul_ne_zero hp₀0 hq₀0))
  let N : X.Opens := X.basicOpen r
  have hN : IsAffineOpen N := hV.basicOpen r
  have _ : Nonempty N := by
    have h1 : X.basicOpen r ≠ ⊥ := fun h1 => hr ((basicOpen_eq_bot_iff r).1 h1)
    exact ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 h1).to_subtype
  have _ := isScalarTower_functionField (k := k) N
  have _ : IsScalarTower Γ(X, V) Γ(X, N) X.functionField :=
    .of_algebraMap_eq fun f => (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le r)) _ _ f).symm
  have hinj : Function.Injective (algebraMap Γ(X, N) X.functionField) :=
    X.germToFunctionField_injective N
  have _ : IsScalarTower k Γ(X, V) Γ(X, N) := .of_algebraMap_eq fun c => hinj (by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply])
  have _ : IsLocalization.Away r Γ(X, N) := hV.isLocalization_basicOpen r
  have _ : Algebra.Smooth k Γ(X, N) := hsmooth r (dvd_mul_right _ _) Γ(X, N)
  have _ : Algebra.FiniteType k Γ(X, N) :=
    TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType k X ⟨N, hN⟩
  have hunit {d : Γ(X, V)} (hd : d ∣ r) : IsUnit (algebraMap Γ(X, V) Γ(X, N) d) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit r)
  have hVN (a : Γ(X, V)) : algebraMap _ X.functionField (algebraMap Γ(X, V) Γ(X, N) a) =
      algebraMap _ X.functionField a := (IsScalarTower.algebraMap_apply _ _ _ a).symm
  -- the vector field is regular on `N`
  let S := (algebraMap Γ(X, N) X.functionField).range
  have hdiv {d : Γ(X, N)} (hd : IsUnit d) {z : X.functionField}
      (hz : algebraMap _ X.functionField d * z ∈ S) : z ∈ S := by
    obtain ⟨d, rfl⟩ := hd
    have h1 := mul_mem (⟨↑d⁻¹, rfl⟩ : algebraMap Γ(X, N) X.functionField ↑d⁻¹ ∈ S) hz
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h1
  have hvV (a : Γ(X, V)) : v (algebraMap _ X.functionField a) ∈ S := by
    obtain ⟨n, b, hb⟩ := hq a
    refine hdiv ((hunit (d := q) ((dvd_mul_right _ _).mul_left f₀)).pow n) ⟨algebraMap _ _ b, ?_⟩
    rw [map_pow, hVN, hVN, hb]
  have hvN (f : Γ(X, N)) : ∃ g : Γ(X, N), v (algebraMap _ X.functionField f) =
      algebraMap _ X.functionField g := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers r) f
    obtain ⟨g, hg⟩ : v (algebraMap _ X.functionField f) ∈ S := by
      refine hdiv (IsLocalization.map_units Γ(X, N) s) ?_
      have h1 := congrArg (fun z => v (algebraMap _ X.functionField z)) hs
      simp only [map_mul, v.leibniz, hVN, smul_eq_mul] at h1
      rw [hVN, eq_sub_iff_add_eq'.2 h1]
      exact sub_mem (hvV a) (mul_mem ⟨f, rfl⟩ (hvV s))
    exact ⟨g, hg.symm⟩
  -- and the function `v(x)` has no zeros on `N`
  obtain ⟨w, hw, hxw⟩ : ∃ w : Γ(X, N), IsUnit w ∧ v (algebraMap _ X.functionField
      (algebraMap Γ(X, V) Γ(X, N) x)) = algebraMap _ X.functionField w := by
    have hp : IsUnit (algebraMap Γ(X, V) Γ(X, N) p₀) :=
      hunit (((dvd_mul_right _ _).mul_left q).mul_left f₀)
    obtain ⟨u, hu⟩ : IsUnit (algebraMap Γ(X, V) Γ(X, N) q₀) :=
      hunit (((dvd_mul_left _ _).mul_left q).mul_left f₀)
    refine ⟨algebraMap Γ(X, V) Γ(X, N) p₀ * ↑u⁻¹, hp.mul u⁻¹.isUnit, ?_⟩
    rw [hVN, ← hpq, map_mul, map_units_inv, hu, hVN, hVN, div_eq_mul_inv]
  -- the curve
  obtain ⟨c, p, hp, hp1, hxp⟩ := exists_isPrime_height_eq_one (k := k)
    (x := algebraMap Γ(X, V) Γ(X, N) x) fun c hc => hx (by
      rw [← hVN, hc, ← IsScalarTower.algebraMap_apply, v.map_algebraMap])
  let γ : X := hN.fromSpec ⟨p, hp⟩
  have hγN : γ ∈ N := by
    have h1 : γ ∈ hN.fromSpec.opensRange := ⟨_, rfl⟩
    rwa [hN.opensRange_fromSpec] at h1
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨γ, hγN⟩
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk γ) p := hN.isLocalization_stalk' ⟨p, hp⟩ hγN
  have hγ : Order.coheight γ = 1 := by
    have h1 := ringKrullDim_stalk_eq_coheight γ
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (X.presheaf.stalk γ), hp1] at h1
    exact_mod_cast h1.symm
  have hev (f : Γ(X, N)) : X.evaluation N γ hγN f = 0 ↔ f ∈ p :=
    (IsLocalRing.residue_eq_zero_iff _).trans
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk γ) p f)
  have hxγ : X.evaluation N γ hγN (algebraMap Γ(X, V) Γ(X, N) x) =
      algebraMap k (X.residueField γ) c := by
    rw [← evaluation_algebraMap hγN c, ← sub_eq_zero, ← map_sub, hev]
    exact hxp
  -- a function that is not constant on the curve
  obtain ⟨h, hh⟩ : ∃ h : Γ(X, N), X.evaluation N γ hγN h ∉
      Set.range (algebraMap k (X.residueField γ)) := by
    by_contra! hall
    have _ : Algebra.IsAlgebraic k (X.residueField γ) := ⟨fun z => by
      obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective (R := X.presheaf.stalk γ) z
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl f
      have h1 : X.residue γ f * X.evaluation N γ hγN s = X.evaluation N γ hγN a :=
        (map_mul (X.residue γ).hom _ _).symm.trans (congrArg (X.residue γ) hs)
      have h2 : X.evaluation N γ hγN s ≠ 0 := (hev s).not.2 s.2
      obtain ⟨a', ha'⟩ := hall a
      obtain ⟨s', hs'⟩ := hall s
      have h3 : X.residue γ f = algebraMap k _ (a' / s') := by
        rw [map_div₀, ha', hs', eq_div_iff h2, h1]
      change IsAlgebraic k (X.residue γ f)
      rw [h3]
      exact isAlgebraic_algebraMap _⟩
    have h1 : Algebra.trdeg k (X.residueField γ) = 0 := trdeg_eq_zero
    have h2 := TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k γ
    have h3 := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k γ
    rw [hγ, h2, h1, hX, map_zero, Nat.cast_zero] at h3
    exact absurd (h3 : ((1 : ℕ∞) : WithBot ℕ∞) + ((0 : ℕ∞) : WithBot ℕ∞) = 2) (by decide)
  obtain ⟨h1, h2, -⟩ := hasMinimalGenericType_smul hX v hv N hN hvN _ w hw hxw c γ hγN hγ hxγ h hh
  refine ⟨_, γ, _, ?_, hγ, h1, h2, ?_⟩
  · intro h0
    obtain ⟨t, u, ht, -, hu, hl⟩ := h2
    replace hu : _ * v _ = _ := hu
    rw [h0, zero_mul] at hu
    have h3 := IsFractionRing.injective (X.presheaf.stalk γ) X.functionField
      (hu.symm.trans (map_zero _).symm)
    rw [(mul_eq_zero.1 h3).resolve_left ht, map_zero, inv_eq_zero] at hl
    exact hh ⟨0, by rw [map_zero, hl]⟩
  · rintro ⟨a, ha⟩
    exact hh ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩

end P0117
