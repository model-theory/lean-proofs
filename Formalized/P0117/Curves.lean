module

public import Formalized.P0117.Curves.Residue
public import Formalized.P0117.Curves.Trace

/-!
# P0117: finitely many invariant curves

Let `w` be a vector field on an affine surface over an uncountable algebraically closed field `k` of
characteristic zero. If `w` has no nonconstant rational first integral, then only finitely many
irreducible curves on the surface are invariant under `w`. The paper on P0117 quotes this as a case
of a theorem of J. Bell, R. Moosa and A. Topaz (*Invariant hypersurfaces*, J. Inst. Math. Jussieu 21
(2022), 713–739, Corollary 1.2). For foliations on smooth projective surfaces over `ℂ` the theorem
is due to J.-P. Jouanolou (*Hypersurfaces solutions d'une équation de Pfaff analytique*, Math. Ann.
232 (1978), 239–245, Proposition, p. 240). This file has a complete proof for affine charts of a
special form, which is the form that the answer to P0117 needs. The proof uses only traces and
Laurent series.

* `P0117.finite_stable_primes`: the theorem on invariant curves.
* `P0117.Curves.finite_setOf_invariant`: the same for a slightly more general class of charts.

## The notions in Lean

* The field `F` of rational functions on the surface is generated over `k` by three elements `x`,
  `y` and `θ`. Here `x` and `y` are algebraically independent, and `θ` is integral over `k[x, y]`.
* The affine chart is the subring `A = k[x, y, θ, 1 / g₀]` of `F`, where `g₀` is a nonzero
  polynomial in `x` and `y`. In Lean this is `Algebra.adjoin k {x, y, θ, g₀⁻¹}`.
* The vector field is a derivation `w` of `F` over `k` with `w A ⊆ A`. It is normalised by the
  condition `w x = 1`.
* A rational first integral is an element `f` of `F` with `w f = 0`. The hypothesis `const` says
  that every such element is in `k`.
* An invariant curve is a nonzero prime ideal `P` of `A` with `w P ⊆ P`. Such an ideal is not
  maximal. Otherwise it would contain `x - a` for some `a` in `k`, and also `w (x - a) = 1`.

## The proof

Suppose that there are infinitely many invariant curves `P 0, P 1, …`.

1. We replace the coordinate `x` by `x + t y` for some `t` in `k`, such that the new coordinate is
   in general position with respect to every curve (`P0117.Curves.exists_coordinate`). Only this
   step uses that `k` is uncountable.
2. The field of functions on the curve `P i` is a finite extension of `k(X)`, where `X` is the
   restriction of the new coordinate. The trace of this extension gives a linear functional `L i` on
   `A` with values in `k(X)`. The values at the monomials `y ^ a θ ^ j` are polynomials, and their
   degrees have a bound that does not depend on `i` (`P0117.Curves.exists_trace`). The functionals
   `L i` are linearly independent over `k` (`P0117.Curves.exists_linearCombination_ne_zero`).
3. All linear combinations of the `L i` are horizontal (`P0117.Curves.IsHorizontal`): they turn the
   derivation `w`, normalised for the new coordinate, into the derivative of rational functions. It
   follows that they are residues at `y = ∞`. A comparison of Laurent series in `y⁻¹` gives finitely
   many monomials `y ^ a θ ^ j` such that any two horizontal functionals that vanish at all of them
   are proportional over `k` (`P0117.Curves.exists_forall_eq_smul`). This step uses the hypothesis
   on first integrals.
4. The values of the `L i` at these monomials lie in a finite-dimensional space. So the linear
   combinations of the `L i` that vanish at all of them form a space of infinite dimension. By steps
   2 and 3 its dimension is at most one, a contradiction
   (`P0117.Curves.exists_linearCombination_eq_zero`).
-/

@[expose] public section

namespace P0117.Curves

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### The dimension count -/

section Horizontal

variable {x y θ : F} {w : Derivation k F F} {L L' : F →ₗ[k] RatFunc k}

/-- The zero functional is horizontal. -/
theorem isHorizontal_zero : IsHorizontal k w x y θ 0 where
  map_x_mul _ _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]
  ratDeriv_eq _ _ _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  exists_mul_eq_zero := ⟨1, one_mem _, one_ne_zero, fun _ _ => rfl⟩

/-- The sum of two horizontal functionals is horizontal. -/
theorem IsHorizontal.add (hL : IsHorizontal k w x y θ L) (hL' : IsHorizontal k w x y θ L') :
    IsHorizontal k w x y θ (L + L') where
  map_x_mul f hf := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hL.map_x_mul f hf, hL'.map_x_mul f hf, mul_add]
  ratDeriv_eq f hf hf' := by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hL.ratDeriv_eq f hf hf',
      hL'.ratDeriv_eq f hf hf']
  exists_mul_eq_zero := by
    obtain ⟨q, hq, hq0, h1⟩ := hL.exists_mul_eq_zero
    obtain ⟨q', hq', hq0', h1'⟩ := hL'.exists_mul_eq_zero
    have hxy : Algebra.adjoin k (Set.range ![x, y]) ≤ Algebra.adjoin k {x, y, θ} :=
      Algebra.adjoin_mono (by rw [Matrix.range_cons_cons_empty]; grind)
    refine ⟨q * q', mul_mem hq hq', mul_ne_zero hq0 hq0', fun f hf => ?_⟩
    rw [LinearMap.add_apply, mul_assoc, h1 _ (mul_mem (hxy hq') hf), mul_left_comm,
      h1' _ (mul_mem (hxy hq) hf), add_zero]

/-- A multiple of a horizontal functional is horizontal. -/
theorem IsHorizontal.smul (t : k) (hL : IsHorizontal k w x y θ L) :
    IsHorizontal k w x y θ (t • L) where
  map_x_mul f hf := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hL.map_x_mul f hf, mul_smul_comm]
  ratDeriv_eq f hf hf' := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ratDeriv.map_smul, hL.ratDeriv_eq f hf hf']
  exists_mul_eq_zero := by
    obtain ⟨q, hq, hq0, h1⟩ := hL.exists_mul_eq_zero
    exact ⟨q, hq, hq0, fun f hf => by rw [LinearMap.smul_apply, h1 f hf, smul_zero]⟩

/-- Linear combinations of horizontal functionals are horizontal. -/
theorem IsHorizontal.linearCombination {ι : Type*} {L : ι → F →ₗ[k] RatFunc k}
    (hL : ∀ i, IsHorizontal k w x y θ (L i)) (v : ι →₀ k) :
    IsHorizontal k w x y θ (Finsupp.linearCombination k L v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact isHorizontal_zero
  | add u v hu hv => rw [map_add]; exact hu.add hv
  | single i t => rw [Finsupp.linearCombination_single]; exact (hL i).smul t

/-- **The dimension count.** Let `L 0, L 1, …` be horizontal functionals whose values at the
monomials `y ^ a θ ^ j` are polynomials of degree at most `a + β j`. Then the functionals are
linearly dependent on `k[x, y, θ]`: the values at finitely many monomials lie in a
finite-dimensional space, and the combinations that vanish at these monomials are proportional to
each other. -/
theorem exists_linearCombination_eq_zero [CharZero k] (h : AlgebraicIndependent k ![x, y])
    (gen : IntermediateField.adjoin k {x, y, θ} = ⊤)
    (hθ : IsIntegral (Algebra.adjoin k (Set.range ![x, y])) θ) (hx : w x = 1)
    (const : ∀ f, w f = 0 → f ∈ (algebraMap k F).range) {L : ℕ → F →ₗ[k] RatFunc k}
    (hL : ∀ i, IsHorizontal k w x y θ (L i)) {β : ℕ}
    (hdeg : ∀ i a j : ℕ, ∃ q : Polynomial k, q.natDegree ≤ a + β * j ∧
      L i (y ^ a * θ ^ j) = algebraMap _ (RatFunc k) q) :
    ∃ v : ℕ →₀ k, v ≠ 0 ∧
      ∀ f ∈ Algebra.adjoin k {x, y, θ}, Finsupp.linearCombination k L v f = 0 := by
  by_contra! hind
  obtain ⟨c, n, hcn⟩ := exists_forall_eq_smul h gen hθ hx const
  -- the values lie in a finite-dimensional space
  let U : Submodule k (RatFunc k) := (Polynomial.degreeLT k (c + β * n + 1)).map
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap
  have _ : FiniteDimensional k (Polynomial.degreeLT k (c + β * n + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv k (c + β * n + 1)).symm
  have hU : FiniteDimensional k U := inferInstance
  have hmem : ∀ (i : ℕ) (p : Fin c × Fin n), L i (y ^ (p.1 : ℕ) * θ ^ (p.2 : ℕ)) ∈ U := by
    intro i p
    obtain ⟨q, hq, hq'⟩ := hdeg i p.1 p.2
    refine ⟨q, Polynomial.mem_degreeLT.2 ?_, hq'.symm⟩
    refine (Polynomial.degree_le_natDegree).trans_lt ?_
    have h1 : β * (p.2 : ℕ) ≤ β * n := Nat.mul_le_mul_left _ p.2.2.le
    exact_mod_cast (by omega : q.natDegree < c + β * n + 1)
  let Ψ : (ℕ →₀ k) →ₗ[k] (Fin c × Fin n → U) := Finsupp.linearCombination k fun i p => ⟨_, hmem i p⟩
  have hΨ : ∀ v p, ((Ψ v p : U) : RatFunc k) =
      Finsupp.linearCombination k L v (y ^ (p.1 : ℕ) * θ ^ (p.2 : ℕ)) := by
    intro v p
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]; rfl
    | add u v hu hv =>
      rw [map_add, map_add, LinearMap.add_apply, ← hu, ← hv]
      rfl
    | single i t =>
      simp only [Ψ, Finsupp.linearCombination_single]
      rfl
  have hker : ∀ v, Ψ v = 0 → ∀ a < c, ∀ j < n,
      Finsupp.linearCombination k L v (y ^ a * θ ^ j) = 0 := fun v hv a ha j hj => by
    have h1 := hΨ v (⟨a, ha⟩, ⟨j, hj⟩)
    rw [hv] at h1
    exact h1.symm
  -- the kernel is contained in a line
  have hle : ∃ v₀, LinearMap.ker Ψ ≤ Submodule.span k {v₀} := by
    by_cases h0 : ∃ v, Ψ v = 0 ∧ v ≠ 0
    · obtain ⟨v, hv, hv0⟩ := h0
      refine ⟨v, fun v' hv' => ?_⟩
      obtain ⟨t, ht⟩ := hcn _ _ (.linearCombination hL v) (.linearCombination hL v') (hker v hv)
        (hker v' hv') (hind v hv0)
      refine Submodule.mem_span_singleton.2 ⟨t, ?_⟩
      by_contra hne
      obtain ⟨f, hf, hf'⟩ := hind (t • v - v') (sub_ne_zero.2 hne)
      refine hf' ?_
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ht f hf, sub_self]
    · push Not at h0
      exact ⟨0, fun v hv => by rw [h0 v hv]; exact Submodule.zero_mem _⟩
  obtain ⟨v₀, hv₀⟩ := hle
  have _ : FiniteDimensional k (LinearMap.ker Ψ) := Submodule.finiteDimensional_of_le hv₀
  have _ : FiniteDimensional k ((ℕ →₀ k) ⧸ LinearMap.ker Ψ) :=
    Module.Finite.equiv Ψ.quotKerEquivRange.symm
  have h1 : Module.Finite k (ℕ →₀ k) := .of_submodule_quotient (LinearMap.ker Ψ)
  rcases Module.finite_finsupp_self_iff.1 h1 with h2 | h2
  · exact one_ne_zero (Subsingleton.elim (1 : k) 0)
  · exact not_finite ℕ

end Horizontal

/-! ### Change of coordinates -/

/-- The change of the coordinate `x` to `x + t y` does not change the ring that is generated. -/
theorem adjoin_add_mul (x y : F) (t : k) (S : Set F) :
    Algebra.adjoin k (insert (x + algebraMap k F t * y) (insert y S)) =
      Algebra.adjoin k (insert x (insert y S)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro z (rfl | hz)
    · exact add_mem (Algebra.subset_adjoin (by simp))
        (mul_mem (algebraMap_mem _ t) (Algebra.subset_adjoin (by simp)))
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hz)
  · rintro z (rfl | hz)
    · have h1 : z + algebraMap k F t * y ∈
          Algebra.adjoin k (insert (z + algebraMap k F t * y) (insert y S)) :=
        Algebra.subset_adjoin (Set.mem_insert _ _)
      have h2 : y ∈ Algebra.adjoin k (insert (z + algebraMap k F t * y) (insert y S)) :=
        Algebra.subset_adjoin (by simp)
      have h3 := sub_mem h1 (mul_mem (algebraMap_mem _ t) h2)
      rwa [add_sub_cancel_right] at h3
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hz)

/-- If `x` and `y` are algebraically independent, then `x + t y` and `y` are algebraically
independent. -/
theorem algebraicIndependent_add_mul {x y : F} (h : AlgebraicIndependent k ![x, y]) (t : k) :
    AlgebraicIndependent k ![x + algebraMap k F t * y, y] := by
  let σ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![.X 0 + .C t * .X 1, .X 1]
  let τ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![.X 0 - .C t * .X 1, .X 1]
  have h1 : τ.comp σ = AlgHom.id k _ := by
    ext i : 1
    fin_cases i <;> simp [σ, τ]
  have h2 : (MvPolynomial.aeval ![x + algebraMap k F t * y, y] : MvPolynomial (Fin 2) k →ₐ[k] F) =
      (MvPolynomial.aeval ![x, y]).comp σ := by
    ext i
    fin_cases i <;> simp [σ]
  have h3 : Function.Injective σ :=
    Function.LeftInverse.injective (g := τ) fun p => DFunLike.congr_fun h1 p
  rw [AlgebraicIndependent, h2, AlgHom.coe_comp]
  exact Function.Injective.comp h h3

/-- An integral equation over `k[x, y]` comes from a monic polynomial over the ring of polynomials
in two variables. -/
theorem exists_monic_eval₂_eq_zero {x y θ : F}
    (hθ : IsIntegral (Algebra.adjoin k (Set.range ![x, y])) θ) :
    ∃ h : Polynomial (MvPolynomial (Fin 2) k), h.Monic ∧ h.eval₂ (MvPolynomial.aeval ![x, y] :
      MvPolynomial (Fin 2) k →ₐ[k] F).toRingHom θ = 0 := by
  obtain ⟨p, hp, hp'⟩ := hθ
  have hmem : ∀ q : MvPolynomial (Fin 2) k,
      MvPolynomial.aeval ![x, y] q ∈ Algebra.adjoin k (Set.range ![x, y]) := fun q => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q, rfl⟩
  let f : MvPolynomial (Fin 2) k →ₐ[k] Algebra.adjoin k (Set.range ![x, y]) :=
    (MvPolynomial.aeval ![x, y]).codRestrict _ hmem
  have hf : Function.Surjective f := by
    rintro ⟨z, hz⟩
    have hz' := hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz'
    obtain ⟨q, hq⟩ := hz'
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨h, hh, -, hh'⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := f.toRingHom)
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ hf p)) hp
  refine ⟨h, hh', ?_⟩
  rw [← hp', ← hh, Polynomial.eval₂_map]
  rfl

/-! ### Invariant curves in an affine chart -/

/-- The restriction of a derivation to an invariant subalgebra. -/
noncomputable def restrictDerivation (w : Derivation k F F) (A : Subalgebra k F)
    (hA : ∀ f ∈ A, w f ∈ A) : Derivation k A A :=
  Derivation.mk' ((w.toLinearMap.comp A.val.toLinearMap).codRestrict (Subalgebra.toSubmodule A)
    fun f => hA f f.2) fun f g => Subtype.ext (w.leibniz f g)

/-- Membership in `k[x, y, θ]` can be tested in `F` or in a subalgebra that contains the
generators. -/
theorem coe_mem_adjoin_iff {A : Subalgebra k F} {x y θ f : A} :
    (f : F) ∈ Algebra.adjoin k {(x : F), (y : F), (θ : F)} ↔ f ∈ Algebra.adjoin k {x, y, θ} := by
  have h1 := AlgHom.map_adjoin A.val {x, y, θ}
  rw [Set.image_insert_eq, Set.image_pair] at h1
  change (f : F) ∈ Algebra.adjoin k {A.val x, A.val y, A.val θ} ↔ _
  rw [← h1]
  exact ⟨fun ⟨g, hg, hg'⟩ => by rwa [← Subtype.ext hg'], fun hf => ⟨f, hf, rfl⟩⟩

theorem coe_aeval_pair {A : Subalgebra k F} (x y : A) (p : MvPolynomial (Fin 2) k) :
    ((MvPolynomial.aeval ![x, y] p : A) : F) = MvPolynomial.aeval ![(x : F), (y : F)] p := by
  have h1 : A.val.comp (MvPolynomial.aeval ![x, y]) =
      (MvPolynomial.aeval ![(x : F), (y : F)] : MvPolynomial (Fin 2) k →ₐ[k] F) := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun h1 p

/-- An equation of `θ` over `k[x, y]` that holds in `F` holds in every subalgebra that contains
`x`, `y` and `θ`. -/
theorem eval₂_eq_zero_of_coe {A : Subalgebra k F} {x y θ : A}
    {h : Polynomial (MvPolynomial (Fin 2) k)}
    (hθ : h.eval₂ (MvPolynomial.aeval ![(x : F), (y : F)] :
      MvPolynomial (Fin 2) k →ₐ[k] F).toRingHom (θ : F) = 0) :
    h.eval₂ (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom θ = 0 := by
  refine Subtype.ext ?_
  change (A.val : A →+* F) _ = 0
  have h1 : (A.val : A →+* F).comp
      (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom =
      (MvPolynomial.aeval ![(x : F), (y : F)] : MvPolynomial (Fin 2) k →ₐ[k] F).toRingHom :=
    RingHom.ext (coe_aeval_pair x y)
  rw [Polynomial.hom_eval₂, h1]
  exact hθ

/-- Denominators in `F` whose inverses are in the subalgebra `A`, expressed as units of `A`. -/
theorem exists_isUnit_mul_mem {A : Subalgebra k F} {x y θ : A}
    (hgen : ∀ f ∈ A, ∃ s ∈ Algebra.adjoin k {(x : F), (y : F), (θ : F)}, s ≠ 0 ∧ s⁻¹ ∈ A ∧
      s * f ∈ Algebra.adjoin k {(x : F), (y : F), (θ : F)}) (f : A) :
    ∃ s ∈ Algebra.adjoin k {x, y, θ}, IsUnit s ∧ s * f ∈ Algebra.adjoin k {x, y, θ} := by
  obtain ⟨s, hs, hs0, hs', hsf⟩ := hgen f f.2
  have hle : Algebra.adjoin k {(x : F), (y : F), (θ : F)} ≤ A := Algebra.adjoin_le (by
    rintro z (rfl | rfl | rfl)
    exacts [x.2, y.2, θ.2])
  exact ⟨⟨s, hle hs⟩, coe_mem_adjoin_iff.1 hs,
    .of_mul_eq_one ⟨s⁻¹, hs'⟩ (Subtype.ext (mul_inv_cancel₀ hs0)), coe_mem_adjoin_iff.1 hsf⟩

/-- A nonzero ideal contains a nonzero polynomial in `x` and `y`, if `θ` is integral over `k[x, y]`
and every element is a quotient of elements of `k[x, y, θ]`. -/
theorem exists_aeval_mem {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] {x y θ : A}
    {h : Polynomial (MvPolynomial (Fin 2) k)} (hh : h.Monic) (hθ : h.eval₂
      (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom θ = 0)
    (hgen : ∀ f : A, ∃ s ∈ Algebra.adjoin k {x, y, θ}, s ≠ 0 ∧ s * f ∈ Algebra.adjoin k {x, y, θ})
    {P : Ideal A} (hP : P ≠ ⊥) :
    ∃ p : MvPolynomial (Fin 2) k, p ≠ 0 ∧ MvPolynomial.aeval ![x, y] p ∈ P := by
  let _ : Algebra (MvPolynomial (Fin 2) k) A :=
    (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom.toAlgebra
  have _ : IsScalarTower k (MvPolynomial (Fin 2) k) A := .of_algebraMap_eq fun c =>
    ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] A).commutes c).symm
  have hle : Algebra.adjoin k {x, y, θ} ≤
      (integralClosure (MvPolynomial (Fin 2) k) A).restrictScalars k := by
    refine Algebra.adjoin_le ?_
    have h1 : ∀ i, MvPolynomial.aeval ![x, y] (.X i : MvPolynomial (Fin 2) k) ∈
        (integralClosure (MvPolynomial (Fin 2) k) A).restrictScalars k := fun i =>
      isIntegral_algebraMap (R := MvPolynomial (Fin 2) k) (A := A) (x := .X i)
    rintro z (rfl | rfl | rfl)
    · have h2 := h1 0
      rwa [MvPolynomial.aeval_X] at h2
    · have h2 := h1 1
      rwa [MvPolynomial.aeval_X] at h2
    · exact ⟨h, hh, hθ⟩
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨s, -, hs0, hsf⟩ := hgen f
  have h1 : IsIntegral (MvPolynomial (Fin 2) k) (s * f) := hle hsf
  obtain ⟨p, hp, hp'⟩ := h1.isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hs0 hf0))
  exact ⟨p, hp, P.mem_of_dvd hp' (P.mul_mem_left s hf)⟩

/-- **The choice of the coordinates.** If `k` is uncountable, then for a sequence of proper ideals
and a sequence of nonzero polynomials there is `t` in `k` such that the coordinate `x + t y` is in
general position with respect to each of them. -/
theorem exists_coordinate [Uncountable k] {A : Type*} [CommRing A] [Algebra k A]
    {w : Derivation k A A} {x y : A} (hx : w x = 1) {P : ℕ → Ideal A} (hP : ∀ i, P i ≠ ⊤)
    {p : ℕ → MvPolynomial (Fin 2) k} (hp : ∀ i, p i ≠ 0) :
    ∃ t : k, ∀ i, (topForm (p i)).eval (-t) ≠ 0 ∧ w (x + algebraMap k A t * y) ∉ P i := by
  by_contra! hcon
  have h1 : ∀ i, {t : k | (topForm (p i)).eval (-t) = 0}.Countable := fun i =>
    ((Polynomial.finite_setOfPred_isRoot (topForm_ne_zero (hp i))).preimage
      neg_injective.injOn).countable
  have h2 : ∀ i, {t : k | w (x + algebraMap k A t * y) ∈ P i}.Countable := fun i => by
    refine Set.Subsingleton.countable fun t ht t' ht' => ?_
    by_contra hne
    have h3 : ∀ t : k, w (x + algebraMap k A t * y) = 1 + algebraMap k A t * w y := fun t => by
      rw [map_add, hx, ← Algebra.smul_def, w.map_smul, Algebra.smul_def]
    rw [Set.mem_ofPred_eq, h3] at ht ht'
    have h4 : w y ∈ P i := by
      have h5 := (P i).mul_mem_left (algebraMap k A (t - t')⁻¹) ((P i).sub_mem ht ht')
      have h6 : algebraMap k A (t - t')⁻¹ *
          (1 + algebraMap k A t * w y - (1 + algebraMap k A t' * w y)) =
          algebraMap k A ((t - t')⁻¹ * (t - t')) * w y := by
        rw [map_mul, map_sub]
        ring
      rwa [h6, inv_mul_cancel₀ (sub_ne_zero.2 hne), map_one, one_mul] at h5
    refine hP i ((P i).eq_top_iff_one.2 ?_)
    have h5 := (P i).sub_mem ht ((P i).mul_mem_left (algebraMap k A t) h4)
    rwa [add_sub_cancel_right] at h5
  refine Set.not_countable_univ (α := k)
    ((Set.countable_iUnion fun i => (h1 i).union (h2 i)).mono fun t _ => ?_)
  obtain ⟨i, hi⟩ := hcon t
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  by_cases h0 : (topForm (p i)).eval (-t) = 0
  · exact Or.inl h0
  · exact Or.inr (hi h0)

/-- **The functional of an invariant curve.** Let `A` be an invariant subalgebra of `F` that
contains `x`, `y` and `θ`, and in which every element has a unit in `k[x, y, θ]` as a denominator.
The trace along an invariant curve `P` of `A` extends to a horizontal functional on `F` for the
derivation `w / w x`, if the coordinate `x` is in general position with respect to `P`. -/
theorem exists_isHorizontal [IsAlgClosed k] [CharZero k] {w : Derivation k F F}
    {A : Subalgebra k F} (hA : ∀ f ∈ A, w f ∈ A) {x y θ : A}
    (h : AlgebraicIndependent k ![(x : F), (y : F)]) (hη : w x ≠ 0)
    (hgen : ∀ f : A, ∃ s ∈ Algebra.adjoin k {x, y, θ}, IsUnit s ∧
      s * f ∈ Algebra.adjoin k {x, y, θ}) {H : Polynomial (MvPolynomial (Fin 2) k)}
    (hH : H.Monic) (hHθ : H.eval₂ (MvPolynomial.aeval ![x, y] :
      MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom θ = 0) {P : Ideal A} [hP' : P.IsPrime]
    (hP : ∀ f ∈ P, restrictDerivation w A hA f ∈ P) (hx : restrictDerivation w A hA x ∉ P)
    {p : MvPolynomial (Fin 2) k} {t : k} (ht : (topForm p).eval (-t) ≠ 0)
    (hp : MvPolynomial.aeval ![x - algebraMap k A t * y, y] p ∈ P) :
    ∃ L : F →ₗ[k] RatFunc k, IsHorizontal k ((w x)⁻¹ • w) x y θ L ∧
      (∀ f ∈ P, L (f : F) = 0) ∧
      (∀ b ∉ P, ∃ f ∈ Algebra.adjoin k {x, y, θ}, L ((b * f : A) : F) ≠ 0) ∧
      (∀ b ∉ P, ∃ f, ∃ r : Polynomial k, r ≠ 0 ∧ b * f - Polynomial.aeval x r ∈ P) ∧
      ∀ a j : ℕ, ∃ q : Polynomial k, q.natDegree ≤ a + degBound H * j ∧
        L ((y : F) ^ a * (θ : F) ^ j) = algebraMap _ (RatFunc k) q := by
  obtain ⟨L, hLx, hLw, hLP, hLne, hLdvd, hLdeg⟩ := exists_trace hP hx (fun f => by
    obtain ⟨s, hs, hsu, hsf⟩ := hgen f
    exact ⟨s, hs, fun h0 => hP'.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 hsu), hsf⟩) ht hp hH hHθ
  -- extension to `F`
  obtain ⟨g, hg⟩ := A.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hL : ∀ f : A, L.comp g f = L f := fun f => congrArg L (DFunLike.congr_fun hg f)
  have hle : Algebra.adjoin k {(x : F), (y : F), (θ : F)} ≤ A := Algebra.adjoin_le (by
    rintro z (rfl | rfl | rfl)
    exacts [x.2, y.2, θ.2])
  refine ⟨L.comp g, ⟨fun f hf => ?_, fun f hf hf' => ?_, ?_⟩, fun f hf => ?_, fun b hb => ?_,
    hLdvd, fun a j => ?_⟩
  · have h1 := hLx ⟨f, hle hf⟩
    rwa [← hL, ← hL] at h1
  · have h1 := hLw ⟨f, hle hf⟩ ⟨((w x)⁻¹ • w) f, hle hf'⟩
      (Subtype.ext (mul_inv_cancel_left₀ hη (w f)).symm)
    rwa [← hL, ← hL] at h1
  · -- the equation of the curve
    have h1 : ((MvPolynomial.aeval ![x - algebraMap k A t * y, y] p : A) : F) =
        MvPolynomial.aeval ![(x : F) + algebraMap k F (-t) * y, (y : F)] p := by
      rw [coe_aeval_pair, map_neg, neg_mul, ← sub_eq_add_neg]
      rfl
    refine ⟨MvPolynomial.aeval ![(x : F) + algebraMap k F (-t) * y, (y : F)] p, ?_, fun h0 => ?_,
      fun f hf => ?_⟩
    · have h2 : MvPolynomial.aeval ![(x : F) + algebraMap k F (-t) * y, (y : F)] p ∈
          Algebra.adjoin k (Set.range ![(x : F) + algebraMap k F (-t) * y, (y : F)]) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, rfl⟩
      rw [Matrix.range_cons_cons_empty] at h2 ⊢
      have h3 := adjoin_add_mul (x : F) y (-t) ∅
      rw [insert_empty_eq] at h3
      rwa [h3] at h2
    · have h2 := (injective_iff_map_eq_zero _).1 (algebraicIndependent_add_mul h (-t)) p h0
      rw [h2] at ht
      exact ht (by simp [topForm])
    · have h2 := hLP _ (P.mul_mem_right ⟨f, hle hf⟩ hp)
      rwa [← hL, Subalgebra.coe_mul, h1] at h2
  · rw [hL, hLP f hf]
  · obtain ⟨f, hf, hf0⟩ := hLne b hb
    exact ⟨f, hf, by rwa [hL]⟩
  · obtain ⟨q, hq, hq'⟩ := hLdeg a j
    exact ⟨q, hq, (hL (y ^ a * θ ^ j)).trans hq'⟩

/-- **Independence.** Let `P 0, P 1, …` be prime ideals of `A` without inclusions between them, and
let `L i` be a functional that vanishes on `P i`, but not on the multiples of an element outside
`P i`. Let `B` be a subalgebra such that every element of `A` has a unit in `B` as a denominator.
Then the functionals are linearly independent on `B`. -/
theorem exists_linearCombination_ne_zero {A : Subalgebra k F} {P : ℕ → Ideal A}
    (hP : ∀ i, (P i).IsPrime) (hle : ∀ i j, P j ≤ P i → j = i) {B : Subalgebra k A}
    (hgen : ∀ f : A, ∃ s ∈ B, IsUnit s ∧ s * f ∈ B) {M : Type*} [AddCommGroup M] [Module k M]
    {L : ℕ → F →ₗ[k] M} (hLP : ∀ i, ∀ f ∈ P i, L i (f : F) = 0)
    (hLne : ∀ i, ∀ b ∉ P i, ∃ f ∈ B, L i ((b * f : A) : F) ≠ 0) {v : ℕ →₀ k} (hv : v ≠ 0) :
    ∃ f ∈ B, Finsupp.linearCombination k L v (f : F) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hv
  have h1 : ∀ j ∈ v.support.erase i, ∃ b ∈ P j, b ∉ P i := fun j hj => by
    by_contra! h0
    exact Finset.ne_of_mem_erase hj (hle i j h0)
  choose! b hb hb' using h1
  have h2 : ∏ j ∈ v.support.erase i, b j ∉ P i := fun h0 => by
    have _ := hP i
    obtain ⟨j, hj, hj'⟩ := Ideal.IsPrime.prod_mem_iff.1 h0
    exact hb' j hj hj'
  obtain ⟨s, hs, hsu, hsb⟩ := hgen (∏ j ∈ v.support.erase i, b j)
  obtain ⟨f, hf, hf0⟩ := hLne i _ fun h0 => h2 (((hP i).mem_or_mem h0).resolve_left fun h3 =>
    (hP i).ne_top (Ideal.eq_top_of_isUnit_mem _ h3 hsu))
  refine ⟨_, mul_mem hsb hf, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply]
    exact smul_ne_zero (Finsupp.mem_support_iff.1 hi) hf0
  · intro j hj hji
    have hj' : j ∈ v.support.erase i := Finset.mem_erase.2 ⟨hji, hj⟩
    rw [LinearMap.smul_apply, hLP j _ ?_, smul_zero]
    exact (P j).mul_mem_right _ ((P j).mul_mem_left _
      ((P j).mem_of_dvd (Finset.dvd_prod_of_mem b hj') (hb j hj')))
  · exact fun h0 => absurd hi h0

/-- **Finitely many invariant curves.** Let `F` be generated by `x`, `y` and `θ` over an uncountable
algebraically closed field `k` of characteristic zero, where `x` and `y` are algebraically
independent and `θ` is integral over `k[x, y]`. Let `w` be a derivation of `F` over `k` with
`w x = 1` whose only constants are the elements of `k`. Let `A` be an invariant subalgebra that
contains `x`, `y` and `θ`, such that every element of `A` has a denominator in `k[x, y, θ]` that is
a unit of `A`. Then only finitely many nonzero prime ideals of `A` are invariant. -/
theorem finite_setOf_invariant [IsAlgClosed k] [CharZero k] [Uncountable k] {w : Derivation k F F}
    {A : Subalgebra k F} (hA : ∀ f ∈ A, w f ∈ A) {x y θ : A}
    (h : AlgebraicIndependent k ![(x : F), (y : F)])
    (gen : IntermediateField.adjoin k {(x : F), (y : F), (θ : F)} = ⊤)
    (hθ : IsIntegral (Algebra.adjoin k {(x : F), (y : F)}) (θ : F)) (hx : w x = 1)
    (const : ∀ f, w f = 0 → f ∈ (algebraMap k F).range)
    (hgen : ∀ f ∈ A, ∃ s ∈ Algebra.adjoin k {(x : F), (y : F), (θ : F)}, s ≠ 0 ∧ s⁻¹ ∈ A ∧
      s * f ∈ Algebra.adjoin k {(x : F), (y : F), (θ : F)}) :
    {P : Ideal A | P.IsPrime ∧ P ≠ ⊥ ∧ ∀ f ∈ P, restrictDerivation w A hA f ∈ P}.Finite := by
  by_contra hinf
  -- a sequence of different invariant curves
  obtain ⟨P, hinj, hP⟩ : ∃ P : ℕ → Ideal A, Function.Injective P ∧ ∀ i, (P i).IsPrime ∧ P i ≠ ⊥ ∧
      ∀ f ∈ P i, restrictDerivation w A hA f ∈ P i :=
    ⟨fun i => Set.Infinite.natEmbedding _ hinf i, fun i j hij =>
      (Set.Infinite.natEmbedding _ hinf).injective (Subtype.ext hij),
      fun i => (Set.Infinite.natEmbedding _ hinf i).2⟩
  have _ : ∀ i, (P i).IsPrime := fun i => (hP i).1
  -- the equations of the curves
  have hgen₀ := exists_isUnit_mul_mem hgen
  obtain ⟨H₀, hH₀, hHθ₀⟩ := exists_monic_eval₂_eq_zero (x := (x : F)) (y := (y : F))
    (θ := (θ : F)) (by rwa [Matrix.range_cons_cons_empty])
  have h1 : ∀ i, ∃ p : MvPolynomial (Fin 2) k, p ≠ 0 ∧ MvPolynomial.aeval ![x, y] p ∈ P i :=
    fun i => exists_aeval_mem hH₀ (eval₂_eq_zero_of_coe hHθ₀) (fun f => by
      obtain ⟨s, hs, hsu, hsf⟩ := hgen₀ f
      exact ⟨s, hs, hsu.ne_zero, hsf⟩) (hP i).2.1
  choose p hp0 hp using h1
  -- the new coordinate
  obtain ⟨t, ht⟩ := exists_coordinate (w := restrictDerivation w A hA) (x := x) (y := y)
    (Subtype.ext hx) (fun i => (hP i).1.ne_top) hp0
  obtain ⟨x', hx'⟩ : ∃ x' : A, x' = x + algebraMap k A t * y := ⟨_, rfl⟩
  have hx'' : (x' : F) = x + algebraMap k F t * y := by rw [hx']; rfl
  rw [← hx'] at ht
  have h' : AlgebraicIndependent k ![(x' : F), (y : F)] := by
    rw [hx'']
    exact algebraicIndependent_add_mul h t
  have hB : Algebra.adjoin k {(x' : F), (y : F), (θ : F)} =
      Algebra.adjoin k {(x : F), (y : F), (θ : F)} := by
    rw [hx'']
    exact adjoin_add_mul (x : F) y t {(θ : F)}
  have hR : Algebra.adjoin k (Set.range ![(x' : F), (y : F)]) =
      Algebra.adjoin k {(x : F), (y : F)} := by
    have h2 := adjoin_add_mul (x : F) y t ∅
    rw [insert_empty_eq] at h2
    rw [Matrix.range_cons_cons_empty, hx'', h2]
  have gen' : IntermediateField.adjoin k {(x' : F), (y : F), (θ : F)} = ⊤ := by
    rw [← top_le_iff, ← gen, IntermediateField.adjoin_le_iff]
    intro z hz
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [hB]
    exact Algebra.subset_adjoin hz
  have hθ' : IsIntegral (Algebra.adjoin k (Set.range ![(x' : F), (y : F)])) (θ : F) := by rwa [hR]
  have hη : w x' ≠ 0 := fun h0 => (ht 0).2 (by
    rw [show restrictDerivation w A hA x' = 0 from Subtype.ext h0]
    exact zero_mem _)
  -- the functionals of the curves
  obtain ⟨H, hH, hHθ⟩ := exists_monic_eval₂_eq_zero hθ'
  have hgen' : ∀ f : A, ∃ s ∈ Algebra.adjoin k {x', y, θ}, IsUnit s ∧
      s * f ∈ Algebra.adjoin k {x', y, θ} := exists_isUnit_mul_mem (by rwa [hB])
  have h2 := fun i => exists_isHorizontal hA h' hη hgen' hH (eval₂_eq_zero_of_coe hHθ)
    (hP i).2.2 (ht i).2 (ht i).1 (by
      rw [hx', add_sub_cancel_right]
      exact hp i)
  choose L hL hLP hLne hLdvd hLdeg using h2
  -- some linear combination vanishes, but the functionals are linearly independent
  obtain ⟨v, hv, hv0⟩ := exists_linearCombination_eq_zero h' gen' hθ' (inv_mul_cancel₀ hη)
    (fun f hf => const f ((mul_eq_zero.1 hf).resolve_left (inv_ne_zero hη))) hL hLdeg
  obtain ⟨f, hf, hf0⟩ := exists_linearCombination_ne_zero (fun i => (hP i).1)
    (fun i j hij => hinj (eq_of_le (hP i).2.2 (ht i).2 (hLdvd j) hij)) hgen' hLP hLne hv
  exact hf0 (hv0 f (coe_mem_adjoin_iff.2 hf))

/-- The elements of `k[x, y, θ, g⁻¹]` have a power of `g` as a denominator. -/
theorem exists_pow_mul_mem {x y θ g : F} (hg : g ∈ Algebra.adjoin k {x, y, θ}) (hg0 : g ≠ 0)
    {f : F} (hf : f ∈ Algebra.adjoin k {x, y, θ, g⁻¹}) :
    ∃ m : ℕ, g ^ m * f ∈ Algebra.adjoin k {x, y, θ} := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    by_cases h1 : z = g⁻¹
    · exact ⟨1, by rw [pow_one, h1, mul_inv_cancel₀ hg0]; exact one_mem _⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      refine Algebra.subset_adjoin ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
  | algebraMap c => exact ⟨0, by rw [pow_zero, one_mul]; exact algebraMap_mem _ c⟩
  | add u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    refine ⟨m + n, ?_⟩
    have h1 := add_mem (mul_mem (pow_mem hg n) hm) (mul_mem (pow_mem hg m) hn)
    convert h1 using 1
    ring
  | mul u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    refine ⟨m + n, ?_⟩
    convert mul_mem hm hn using 1
    ring

end P0117.Curves

namespace P0117

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Finitely many invariant curves in an affine chart.** Let `F` be generated by `x`, `y` and `θ`
over an uncountable algebraically closed field `k` of characteristic zero, where `x` and `y` are
algebraically independent and `θ` is integral over `k[x, y]`. Let `w` be a derivation of `F` over
`k` with `w x = 1` whose only constants are the elements of `k`. Suppose that the ring
`A = k[x, y, θ, 1 / g₀]` is invariant under `w`, where `g₀` is a nonzero polynomial in `x` and `y`.
Then only finitely many nonzero prime ideals `P` of `A` satisfy `w P ⊆ P`. -/
theorem finite_stable_primes [IsAlgClosed k] [CharZero k] [Uncountable k] (w : Derivation k F F)
    (x y θ g₀ : F) (indep : AlgebraicIndependent k ![x, y])
    (gen : IntermediateField.adjoin k {x, y, θ} = ⊤)
    (θ_int : IsIntegral (Algebra.adjoin k {x, y}) θ) (hx : w x = 1)
    (const : ∀ f, w f = 0 → f ∈ (algebraMap k F).range)
    (hg₀ : g₀ ∈ Algebra.adjoin k {x, y}) (hg₀' : g₀ ≠ 0)
    (hA : ∀ f ∈ Algebra.adjoin k {x, y, θ, g₀⁻¹}, w f ∈ Algebra.adjoin k {x, y, θ, g₀⁻¹}) :
    {P : Ideal (Algebra.adjoin k {x, y, θ, g₀⁻¹}) | P.IsPrime ∧ P ≠ ⊥ ∧
      ∀ f ∈ P, (⟨w f, hA f f.2⟩ : Algebra.adjoin k {x, y, θ, g₀⁻¹}) ∈ P}.Finite := by
  have hg₀B : g₀ ∈ Algebra.adjoin k {x, y, θ} := Algebra.adjoin_mono (by grind) hg₀
  refine Curves.finite_setOf_invariant hA (x := ⟨x, Algebra.subset_adjoin (by simp)⟩)
    (y := ⟨y, Algebra.subset_adjoin (by simp)⟩) (θ := ⟨θ, Algebra.subset_adjoin (by simp)⟩)
    indep gen θ_int hx const fun f hf => ?_
  obtain ⟨m, hm⟩ := Curves.exists_pow_mul_mem hg₀B hg₀' hf
  refine ⟨g₀ ^ m, pow_mem hg₀B m, pow_ne_zero m hg₀', ?_, hm⟩
  rw [← inv_pow]
  exact pow_mem (Algebra.subset_adjoin (by simp)) m

end P0117
