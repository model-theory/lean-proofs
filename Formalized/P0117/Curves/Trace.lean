module

public import Formalized.P0117.Curves.Degree
public import Formalized.P0117.Curves.Expansion
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Derivation.Determinant
public import TauCeti.RingTheory.Derivation.Quotient

/-!
# P0117: the trace along an invariant curve

Let `A` be an algebra over a field `k`, with a derivation `w`. An invariant curve is a prime ideal
`P` of `A` with `w P ⊆ P`; the elements of `A` are regarded as functions on the curve. Let `x` be an
element of `A` with `w x ∉ P`. If `k` is algebraically closed, then `x` is not constant on the curve
(`P0117.Curves.eq_zero_of_aeval_mem`), and so the field of functions on the curve is an extension of
the field `k(X)` of rational functions. If this extension is finite, then we obtain a `k`-linear map
`L : A → k(X)`, the trace of the restriction to the curve.

* `P0117.Curves.exists_trace`: the properties of `L`. It is linear over `k[x]`; it turns the
  derivation `w / w x` into the derivative of rational functions; it vanishes on `P` and on no
  larger ideal; and the values at the monomials `y ^ a θ ^ j` are polynomials whose degree is
  bounded by a number that does not depend on the curve.
* `P0117.Curves.eq_of_le`: there are no inclusions between different invariant curves.
-/

@[expose] public section

namespace P0117.Curves

/-! ### The field of functions on a curve -/

section Finite

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ] [Algebra (RatFunc k) κ]
  [IsScalarTower k (RatFunc k) κ]

/-- Let `y` and `z` be algebraic over `k(X)`, and let every element of `κ` be a quotient of elements
of the ring `k[X, y, z]`. Then `κ` is a finite extension of `k(X)`, and it is spanned by
`k[X, y, z]`. -/
theorem finite_and_span_eq_top {y z : κ} (hy : IsIntegral (RatFunc k) y)
    (hz : IsIntegral (RatFunc k) z)
    (hgen : ∀ u : κ, ∃ s ∈ Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, y, z}, s ≠ 0 ∧
      s * u ∈ Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, y, z}) :
    FiniteDimensional (RatFunc k) κ ∧ Submodule.span (RatFunc k)
      (Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, y, z} : Set κ) = ⊤ := by
  let S := Algebra.adjoin (RatFunc k) {y, z}
  have hS : Module.Finite (RatFunc k) S :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _) (by
      rintro u (rfl | rfl)
      exacts [hy, hz])
  have hle : Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, y, z} ≤
      S.restrictScalars k := by
    refine Algebra.adjoin_le ?_
    rintro u (rfl | rfl | rfl)
    · exact S.algebraMap_mem _
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
  have htop : S = ⊤ := by
    refine top_le_iff.1 fun u _ => ?_
    obtain ⟨s, hs, hs0, hu⟩ := hgen u
    have h1 : IsAlgebraic (RatFunc k) s :=
      ((Algebra.IsIntegral.of_finite (RatFunc k) S).isIntegral ⟨s, hle hs⟩ |>.map S.val).isAlgebraic
    have h2 := S.inv_mem_of_algebraic (x := ⟨s, hle hs⟩) h1
    have h3 := mul_mem h2 (hle hu)
    rwa [inv_mul_cancel_left₀ hs0] at h3
  refine ⟨?_, top_le_iff.1 ?_⟩
  · rw [htop] at hS
    exact Module.Finite.equiv (Subalgebra.topEquiv (R := RatFunc k) (A := κ)).toLinearEquiv
  · rw [← Algebra.top_toSubmodule, ← htop, Algebra.adjoin_eq_span]
    refine Submodule.span_mono ?_
    change Submonoid.closure {y, z} ≤ (Algebra.adjoin k _).toSubmonoid
    refine Submonoid.closure_le.2 ?_
    rintro u (rfl | rfl)
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)

/-- If `u` is in the span over `k(X)` of a ring that contains `X`, then a multiple of `u` by a
nonzero polynomial in `X` is in the ring. -/
theorem exists_algebraMap_mul_mem {C : Subalgebra k κ}
    (hX : algebraMap (RatFunc k) κ RatFunc.X ∈ C) {u : κ}
    (hu : u ∈ Submodule.span (RatFunc k) (C : Set κ)) : ∃ r : Polynomial k, r ≠ 0 ∧
      algebraMap (RatFunc k) κ (algebraMap (Polynomial k) (RatFunc k) r) * u ∈ C := by
  have hmem : ∀ r : Polynomial k,
      algebraMap (RatFunc k) κ (algebraMap (Polynomial k) (RatFunc k) r) ∈ C := fun r => by
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow]
      refine mul_mem ?_ (pow_mem hX n)
      rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact C.algebraMap_mem a
  induction hu using Submodule.span_induction with
  | mem u hu => exact ⟨1, one_ne_zero, by rw [map_one, map_one, one_mul]; exact hu⟩
  | zero => exact ⟨1, one_ne_zero, by rw [mul_zero]; exact zero_mem _⟩
  | add u v _ _ hu hv =>
    obtain ⟨r, hr, hu⟩ := hu
    obtain ⟨q, hq, hv⟩ := hv
    refine ⟨r * q, mul_ne_zero hr hq, ?_⟩
    have h1 := add_mem (mul_mem (hmem q) hu) (mul_mem (hmem r) hv)
    convert h1 using 1
    rw [map_mul, map_mul]
    ring
  | smul c u _ hu =>
    obtain ⟨r, hr, hu⟩ := hu
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) c
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb' : algebraMap (RatFunc k) κ (algebraMap (Polynomial k) (RatFunc k) b) ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ (algebraMap (RatFunc k) κ).injective,
        map_eq_zero_iff _ (RatFunc.algebraMap_injective k)]
    refine ⟨b * r, mul_ne_zero hb0 hr, ?_⟩
    have h1 := mul_mem (hmem a) hu
    convert h1 using 1
    rw [Algebra.smul_def, map_div₀, map_mul, map_mul]
    field_simp

end Finite

/-! ### Traces along invariant curves -/

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Let `P` be a prime ideal that is invariant under the derivation `w`. If `w x` is not in `P`,
then `P` contains no nonzero polynomial in `x`. -/
theorem eq_zero_of_aeval_mem [IsAlgClosed k] {w : Derivation k A A} {P : Ideal A} [hP' : P.IsPrime]
    (hP : ∀ f ∈ P, w f ∈ P) {x : A} (hx : w x ∉ P) {r : Polynomial k}
    (hr : Polynomial.aeval x r ∈ P) : r = 0 := by
  by_contra hr0
  induction hn : r.natDegree using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    by_cases h0 : r.degree = 0
    · rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.aeval_C] at hr
      refine hP'.ne_top (Ideal.eq_top_of_isUnit_mem _ hr ?_)
      refine IsUnit.map (algebraMap k A) (IsUnit.mk0 _ fun h1 => hr0 ?_)
      rw [Polynomial.eq_C_of_degree_eq_zero h0, h1, Polynomial.C_0]
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r h0
      obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 ha
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hr0
      rw [map_mul] at hr
      rcases hP'.mem_or_mem hr with h1 | h1
      · refine hx ?_
        have h2 := hP _ h1
        rwa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, w.map_algebraMap,
          sub_zero] at h2
      · refine ih q.natDegree ?_ h1 hq0 rfl
        rw [← hn, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0,
          Polynomial.natDegree_X_sub_C]
        omega

/-- There are no inclusions between different invariant curves: let `P ≤ Q` be ideals, let `Q` be
prime and invariant, and suppose that every element outside `P` divides, modulo `P`, a nonzero
polynomial in `x`. If `w x ∉ Q`, then `P = Q`. -/
theorem eq_of_le [IsAlgClosed k] {w : Derivation k A A} {P Q : Ideal A} [Q.IsPrime]
    (hQ : ∀ f ∈ Q, w f ∈ Q) {x : A} (hx : w x ∉ Q)
    (hP : ∀ b ∉ P, ∃ f, ∃ r : Polynomial k, r ≠ 0 ∧ b * f - Polynomial.aeval x r ∈ P)
    (hPQ : P ≤ Q) : P = Q := by
  refine le_antisymm hPQ fun b hb => ?_
  by_contra hbP
  obtain ⟨f, r, hr, h1⟩ := hP b hbP
  refine hr (eq_zero_of_aeval_mem hQ hx ?_)
  have h2 := Q.sub_mem (Q.mul_mem_right f hb) (hPQ h1)
  rwa [sub_sub_cancel] at h2

/-- **The trace along an invariant curve.** Let `A` be a `k`-algebra with a derivation `w`, and let
`P` be an invariant prime ideal. Let `x`, `y` and `θ` be elements of `A` such that every element of
`A` is, modulo `P`, a quotient of elements of `k[x, y, θ]`. Suppose that `w x ∉ P`, that `P`
contains `p (x - t y, y)`, where `-t` is not a zero of the top form of `p`, and that
`h (x, y, θ) = 0`, where `h` is monic in the last variable. Then there is a `k`-linear map
`L : A → k(X)` with the properties that are listed here. In the proof, `L` is the trace of the field
of fractions of `A ⧸ P` over `k(X)`, where `X` is the class of `x`. -/
theorem exists_trace [IsAlgClosed k] [CharZero k] {w : Derivation k A A} {P : Ideal A}
    [hP' : P.IsPrime] (hP : ∀ f ∈ P, w f ∈ P) {x y θ : A} (hx : w x ∉ P)
    (hgen : ∀ f : A, ∃ s ∈ Algebra.adjoin k {x, y, θ}, s ∉ P ∧
      s * f ∈ Algebra.adjoin k {x, y, θ})
    {p : MvPolynomial (Fin 2) k} {t : k} (ht : (topForm p).eval (-t) ≠ 0)
    (hp : MvPolynomial.aeval ![x - algebraMap k A t * y, y] p ∈ P)
    {h : Polynomial (MvPolynomial (Fin 2) k)} (hh : h.Monic)
    (hθ : h.eval₂ (MvPolynomial.aeval ![x, y] :
      MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom θ = 0) :
    ∃ L : A →ₗ[k] RatFunc k, (∀ f, L (x * f) = RatFunc.X * L f) ∧
      (∀ f f₁, w f = w x * f₁ → ratDeriv (L f) = L f₁) ∧ (∀ f ∈ P, L f = 0) ∧
      (∀ b ∉ P, ∃ f ∈ Algebra.adjoin k {x, y, θ}, L (b * f) ≠ 0) ∧
      (∀ b ∉ P, ∃ f, ∃ r : Polynomial k, r ≠ 0 ∧ b * f - Polynomial.aeval x r ∈ P) ∧
      ∀ a j : ℕ, ∃ q : Polynomial k, q.natDegree ≤ a + degBound h * j ∧
        L (y ^ a * θ ^ j) = algebraMap _ (RatFunc k) q := by
  -- the field of functions on the curve, as an extension of `k(X)`
  let κ := FractionRing (A ⧸ P)
  let φ : A →ₐ[k] κ := (IsScalarTower.toAlgHom k (A ⧸ P) κ).comp (Ideal.Quotient.mkₐ k P)
  have hφ : ∀ f, φ f = 0 ↔ f ∈ P := fun f => by
    change algebraMap (A ⧸ P) κ (Ideal.Quotient.mk P f) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) κ), Ideal.Quotient.eq_zero_iff_mem]
  have hinj : Function.Injective (Polynomial.aeval (φ x) : Polynomial k →ₐ[k] κ) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [Polynomial.aeval_algHom_apply, hφ] at hr
    exact eq_zero_of_aeval_mem hP hx hr
  let ι : RatFunc k →ₐ[k] κ := IsFractionRing.liftAlgHom hinj
  let _ : Algebra (RatFunc k) κ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower k (RatFunc k) κ := .of_algebraMap_eq fun c => (ι.commutes c).symm
  have hX : algebraMap (RatFunc k) κ RatFunc.X = φ x := by
    change IsFractionRing.lift hinj RatFunc.X = φ x
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    exact Polynomial.aeval_X _
  have hadj : ∀ f ∈ Algebra.adjoin k {x, y, θ},
      φ f ∈ Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, φ y, φ θ} := fun f hf => by
    have h1 : φ f ∈ (Algebra.adjoin k {x, y, θ}).map φ := ⟨f, hf, rfl⟩
    rwa [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_pair, ← hX] at h1
  -- the equations of `y` and `θ`
  have hy : MvPolynomial.aeval ![algebraMap (RatFunc k) κ RatFunc.X - algebraMap k κ t * φ y, φ y]
      p = 0 := by
    rw [← hφ, MvPolynomial.comp_aeval_apply] at hp
    rw [← hp, hX]
    congr 2
    ext i
    fin_cases i
    · simp
    · simp
  have hz : h.eval₂ (MvPolynomial.aeval ![algebraMap (RatFunc k) κ RatFunc.X, φ y] :
      MvPolynomial (Fin 2) k →ₐ[k] κ).toRingHom (φ θ) = 0 := by
    rw [← map_zero φ, ← hθ, hX]
    change _ = (φ : A →+* κ) _
    rw [Polynomial.hom_eval₂]
    congr 1
    ext i
    · simp
    · fin_cases i <;> simp
  -- `κ` is a finite extension of `k(X)`
  have hint : IsIntegral (RatFunc k) (φ y) ∧ IsIntegral (RatFunc k) (φ θ) := by
    have h0 : ∀ r : RatFunc k, algebraMap (RatFunc k) κ r ∈
        (integralClosure (RatFunc k) κ).restrictScalars k := fun r => isIntegral_algebraMap
    have h1 := mul_mem_of_aeval_eq_zero (s := 1) (fun z => mem_integralClosure_of_isIntegral) ht
      (one_mem _) (by rw [one_mul]; exact h0 _) hy
    have h2 := pow_mul_mem_of_eval₂_eq_zero (fun z => mem_integralClosure_of_isIntegral) hh
      (one_mem _) (by rw [one_mul]; exact h0 _) h1 hz
    rw [one_mul] at h1
    rw [one_pow, one_mul] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hfin, hspan⟩ := finite_and_span_eq_top hint.1 hint.2 fun u => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ P) u
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : φ b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (A ⧸ P) κ)).2
      (nonZeroDivisors.ne_zero hb)
    obtain ⟨s, hs, hsP, hsa⟩ := hgen a
    obtain ⟨s', hs', hsP', hsb⟩ := hgen b
    refine ⟨φ (s * (s' * b)), hadj _ (mul_mem hs hsb), ?_, ?_⟩
    · rw [map_mul, map_mul]
      exact mul_ne_zero (mt (hφ _).1 hsP) (mul_ne_zero (mt (hφ _).1 hsP') hb')
    · have h1 : φ (s * (s' * b)) * (φ a / φ b) = φ (s' * (s * a)) := by
        simp only [map_mul]
        field_simp
      change φ (s * (s' * b)) * (φ a / φ b) ∈ _
      rw [h1]
      exact hadj _ (mul_mem hs' hsa)
  have _ : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  -- the derivation of `κ` that extends the derivative of rational functions
  let d₀ : Derivation k (A ⧸ P) κ := ((Algebra.linearMap A κ).compDer w).liftQuotient P
    fun f hf => (hφ _).2 (hP f hf)
  have hd₀ : ∀ f, d₀ (Ideal.Quotient.mk P f) = φ (w f) := fun f =>
    Derivation.liftQuotient_mk P ((Algebra.linearMap A κ).compDer w) _ f
  let d : Derivation k κ κ := (φ (w x))⁻¹ • d₀.extendOfIsLocalization (nonZeroDivisors (A ⧸ P))
  have hd : ∀ f, d (φ f) = (φ (w x))⁻¹ * φ (w f) := fun f => by
    change (φ (w x))⁻¹ * d₀.extendOfIsLocalization (nonZeroDivisors (A ⧸ P))
      (algebraMap (A ⧸ P) κ (Ideal.Quotient.mk P f)) = _
    rw [Derivation.extendOfIsLocalization_algebraMap, hd₀]
  have hwx : φ (w x) ≠ 0 := mt (hφ _).1 hx
  have hdX : ∀ r, d (algebraMap (RatFunc k) κ r) = algebraMap (RatFunc k) κ (ratDeriv r) :=
    apply_algebraMap_eq_ratDeriv d (by rw [hX, hd, inv_mul_cancel₀ hwx])
  -- the trace
  refine ⟨((Algebra.trace (RatFunc k) κ).restrictScalars k).comp φ.toLinearMap, fun f => ?_,
    fun f f₁ hf => ?_, fun f hf => ?_, fun b hb => ?_, fun b hb => ?_, fun a j => ?_⟩
  · change Algebra.trace (RatFunc k) κ (φ (x * f)) = _ * Algebra.trace (RatFunc k) κ (φ f)
    rw [map_mul, ← hX, ← Algebra.smul_def, map_smul, smul_eq_mul]
  · change ratDeriv (Algebra.trace (RatFunc k) κ (φ f)) = Algebra.trace (RatFunc k) κ (φ f₁)
    rw [Derivation.map_trace ratDeriv d hdX, hd, hf, map_mul φ, inv_mul_cancel_left₀ hwx]
  · change Algebra.trace (RatFunc k) κ (φ f) = 0
    rw [(hφ f).2 hf, map_zero]
  · by_contra! h0
    refine Algebra.trace_ne_zero (RatFunc k) κ (LinearMap.ext fun u => ?_)
    have hb' : φ b ≠ 0 := mt (hφ _).1 hb
    have h1 : ∀ u : κ, Algebra.trace (RatFunc k) κ (φ b * u) = 0 := fun u => by
      have h2 : u ∈ Submodule.span (RatFunc k)
          (Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, φ y, φ θ} : Set κ) := by
        rw [hspan]
        exact Submodule.mem_top
      induction h2 using Submodule.span_induction with
      | mem u hu =>
        have h3 : Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, φ y, φ θ} =
            (Algebra.adjoin k {x, y, θ}).map φ := by
          rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_pair, ← hX]
        rw [h3] at hu
        obtain ⟨f, hf, rfl⟩ := hu
        have h4 := h0 f hf
        change Algebra.trace (RatFunc k) κ (φ (b * f)) = 0 at h4
        rwa [map_mul] at h4
      | zero => rw [mul_zero, map_zero]
      | add u v _ _ hu hv => rw [mul_add, map_add, hu, hv, add_zero]
      | smul r u _ hu => rw [mul_smul_comm, map_smul, hu, smul_zero]
    rw [LinearMap.zero_apply, ← h1 ((φ b)⁻¹ * u), mul_inv_cancel_left₀ hb']
  · have hb' : φ b ≠ 0 := mt (hφ _).1 hb
    obtain ⟨r, hr, h1⟩ := exists_algebraMap_mul_mem
      (C := Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, φ y, φ θ})
      (Algebra.subset_adjoin (by simp)) (u := (φ b)⁻¹) (by rw [hspan]; exact Submodule.mem_top)
    have h2 : Algebra.adjoin k {algebraMap (RatFunc k) κ RatFunc.X, φ y, φ θ} =
        (Algebra.adjoin k {x, y, θ}).map φ := by
      rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_pair, ← hX]
    rw [h2] at h1
    obtain ⟨f, -, hf⟩ := h1
    refine ⟨f, r, hr, (hφ _).1 ?_⟩
    have h3 : φ (Polynomial.aeval x r) =
        algebraMap (RatFunc k) κ (algebraMap (Polynomial k) (RatFunc k) r) := by
      rw [← Polynomial.aeval_algHom_apply]
      exact (IsFractionRing.lift_algebraMap hinj r).symm
    change φ f = _ at hf
    rw [map_sub, map_mul, hf, h3, mul_left_comm, mul_inv_cancel₀ hb', mul_one, sub_self]
  · obtain ⟨q, hq, hq'⟩ := exists_trace_eq ht hy hh hz a j
    refine ⟨q, hq, ?_⟩
    change Algebra.trace (RatFunc k) κ (φ (y ^ a * θ ^ j)) = _
    rw [map_mul, map_pow, map_pow, hq']

end P0117.Curves
