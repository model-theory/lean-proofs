module

public import Formalized.Common.FieldClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Derivation.Basic
import Formalized.Common.DCF.Existence
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.RingTheory.Localization.Integral

/-!
# Automorphisms and derivations of an algebraically closed field

Let `K` be an algebraically closed field and let `k` be a subfield of `K`.

* `P0036.exists_ringEquiv`: two finite tuples of the same length that are algebraically independent
  over `k` are conjugate under an automorphism of `K` over `k`.
* `P0036.algebraicIndependent_of_substitution`: algebraic independence is preserved by invertible
  substitutions of the variables.
* `P0036.exists_derivation`: if `K` has characteristic zero and `v` is a family that is
  algebraically independent over `k`, then there is a derivation of `K` that vanishes on `k` and
  has given values on the members of `v`.
* `P0036.derivation_eq_zero_of_mem_fclSubfield`: in characteristic zero, a derivation that vanishes
  on a set `A` vanishes on all elements that are algebraic over `A`.
* `P0036.exists_algebraicIndependent_seq`: if `K` is uncountable and has more elements than `k`,
  then every element that is transcendental over `k` is the first member of an infinite sequence
  that is algebraically independent over `k`.

All this is classical. The proofs use transcendence bases.
-/

@[expose] public section

universe u

open Cardinal MvPolynomial Set

namespace P0036

variable {K : Type u} [Field K] {k : Subfield K}

/-- An element outside of an algebraically closed subfield `k` is transcendental over `k`. -/
theorem transcendental_of_notMem [IsAlgClosed k] {t : K} (ht : t ∉ k) : Transcendental k t :=
  fun h => ht (by
    have := (FieldClosure.mem_fcl_coe_iff k).2 h
    rwa [FieldClosure.fcl_eq_self] at this)

/-- Two finite tuples that are algebraically independent over `k` are conjugate under an
automorphism of the algebraically closed field `K` that fixes the elements of `k`. -/
theorem exists_ringEquiv [IsAlgClosed K] {n : ℕ} {v w : Fin n → K} (hv : AlgebraicIndependent k v)
    (hw : AlgebraicIndependent k w) :
    ∃ θ : K ≃+* K, (∀ x ∈ k, θ x = x) ∧ ∀ i, θ (v i) = w i := by
  -- transcendence bases that contain the tuples, and a bijection that maps one tuple to the other
  obtain ⟨s, hvs, hs⟩ := exists_isTranscendenceBasis_superset hv.coe_range
  obtain ⟨t, hwt, ht⟩ := exists_isTranscendenceBasis_superset hw.coe_range
  obtain ⟨e₀⟩ := Cardinal.eq.1 (hs.cardinalMk_eq ht)
  let x : Fin n ↪ t := ⟨fun i => e₀ ⟨v i, hvs (mem_range_self i)⟩, fun i j h =>
    hv.injective (congrArg Subtype.val (e₀.injective h))⟩
  let y : Fin n ↪ t := ⟨fun i => ⟨w i, hwt (mem_range_self i)⟩, fun i j h =>
    hw.injective (congrArg Subtype.val h)⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_smul_eq_embedding x y
  let e : s ≃ t := e₀.trans π
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let E := hs.1.aevalEquiv.symm.trans ((renameEquiv k e).trans ht.1.aevalEquiv)
  have hE (p : MvPolynomial s k) : IsAlgClosure.equivOfEquiv K K E.toRingEquiv (aeval (↑) p) =
      aeval (fun i => (e i : K)) p := by
    have h := IsAlgClosure.equivOfEquiv_algebraMap K K E.toRingEquiv (hs.1.aevalEquiv p)
    rw [hs.1.algebraMap_aevalEquiv] at h
    refine h.trans ?_
    have h' : E.toRingEquiv (hs.1.aevalEquiv p) = ht.1.aevalEquiv (rename e p) := by
      change ht.1.aevalEquiv (rename e (hs.1.aevalEquiv.symm (hs.1.aevalEquiv p))) = _
      rw [AlgEquiv.symm_apply_apply]
    rw [h', ht.1.algebraMap_aevalEquiv, aeval_rename]
    rfl
  refine ⟨IsAlgClosure.equivOfEquiv K K E.toRingEquiv, fun x hx => ?_, fun i => ?_⟩
  · have := hE (C ⟨x, hx⟩)
    rwa [aeval_C, aeval_C] at this
  · have := hE (X ⟨v i, hvs (mem_range_self i)⟩)
    rw [aeval_X, aeval_X] at this
    exact this.trans (congrArg Subtype.val (DFunLike.congr_fun hπ i))

/-- Let `v` be a tuple that is algebraically independent over `k`, and let `w` be the tuple of the
values of polynomials `f i` at `v`. If this substitution of the variables has an inverse `g`, then
`w` is algebraically independent over `k`, too. -/
theorem algebraicIndependent_of_substitution {ι : Type*} {v w : ι → K}
    (hv : AlgebraicIndependent k v) (f g : ι → MvPolynomial ι k) (hf : ∀ i, aeval v (f i) = w i)
    (hg : ∀ i, aeval g (f i) = X i) : AlgebraicIndependent k w := by
  have h₁ : (aeval w : MvPolynomial ι k →ₐ[k] K) = (aeval v).comp (aeval f) := by
    ext i
    simp [hf]
  have h₂ : (aeval g).comp (aeval f) = AlgHom.id k (MvPolynomial ι k) := by
    ext i
    simp [hg]
  rw [algebraicIndependent_iff_injective_aeval, h₁, AlgHom.coe_comp]
  exact Function.Injective.comp (algebraicIndependent_iff_injective_aeval.1 hv)
    (Function.LeftInverse.injective (g := aeval g) fun p => DFunLike.congr_fun h₂ p)

/-- Let `v` be a family that is algebraically independent over `k`. For all prescribed values there
is a derivation of `K` that vanishes on `k` and takes these values on the members of `v`. -/
theorem exists_derivation [CharZero K] {ι : Type*} {v : ι → K} (hv : AlgebraicIndependent k v)
    (w : ι → K) : ∃ d : Derivation ℤ K K, (∀ x ∈ k, d x = 0) ∧ ∀ i, d (v i) = w i := by
  classical
  obtain ⟨s, hvs, hs⟩ := exists_isTranscendenceBasis_superset hv.coe_range
  let _ : Algebra (MvPolynomial s k) K :=
    (aeval ((↑) : s → K) : MvPolynomial s k →ₐ[k] K).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial s k) K := .of_algebraMap_eq fun x =>
    (aeval_C ((↑) : s → K) x).symm
  have : FaithfulSMul (MvPolynomial s k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hs.1
  have : Algebra.IsAlgebraic (MvPolynomial s k) K := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp, hx⟩ := hs.isAlgebraic.isAlgebraic x
    refine ⟨p.map hs.1.aevalEquiv.symm.toRingHom, (Polynomial.map_ne_zero_iff
      hs.1.aevalEquiv.symm.injective).2 hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hx, Polynomial.aeval_def]
    congr 1
    ext q
    exact hs.1.aeval_repr q
  let F := FractionRing (MvPolynomial s k)
  let _ : Algebra F K := FractionRing.liftAlgebra (MvPolynomial s k) K
  have : IsScalarTower (MvPolynomial s k) F K := FractionRing.isScalarTower_liftAlgebra _ _
  have : Algebra.IsAlgebraic F K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial s k)).1 inferInstance
  have : CharZero k := inferInstance
  let v' (i : ι) : s := ⟨v i, hvs (mem_range_self i)⟩
  have hv' : Function.Injective v' := fun i j h => hv.injective (congrArg Subtype.val h)
  obtain ⟨d, hd, hdX⟩ := DCF.exists_derivation_eq F (0 : Derivation ℤ k k) (Function.extend v' w 0)
  refine ⟨d, fun x hx => ?_, fun i => ?_⟩
  · have := hd ⟨x, hx⟩
    rw [zero_apply, map_zero, map_zero] at this
    exact (congrArg d (aeval_C ((↑) : s → K) (⟨x, hx⟩ : k))).symm.trans this
  · refine ((congrArg d (aeval_X ((↑) : s → K) (v' i))).symm.trans (hdX _)).trans ?_
    exact hv'.extend_apply _ _ _

/-- A derivation of a field of characteristic zero that vanishes on a set `A` vanishes on all
elements that are algebraic over `A`. -/
theorem derivation_eq_zero_of_mem_fclSubfield [CharZero K] {d : Derivation ℤ K K} {A : Set K}
    (hd : ∀ x ∈ A, d x = 0) {x : K} (hx : x ∈ FieldClosure.fclSubfield K A) : d x = 0 := by
  -- the zeros of `d` form a subfield `E`
  let E : Subfield K :=
    { carrier := {x | d x = 0}
      mul_mem' := fun {x y} (hx : d x = 0) (hy : d y = 0) => by
        change d (x * y) = 0
        rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
      one_mem' := Derivation.map_one_eq_zero d
      add_mem' := fun {x y} (hx : d x = 0) (hy : d y = 0) => by
        change d (x + y) = 0
        rw [map_add, hx, hy, add_zero]
      zero_mem' := map_zero d
      neg_mem' := fun {x} (hx : d x = 0) => by
        change d (-x) = 0
        rw [map_neg, hx, neg_zero]
      inv_mem' := fun x (hx : d x = 0) => by
        change d x⁻¹ = 0
        rw [Derivation.leibniz_inv, hx, smul_zero] }
  have hxE : IsAlgebraic E x := (FieldClosure.mem_fcl_coe_iff E).1
    ((FieldClosure.fcl K).monotone (fun y hy => hd y hy) hx)
  -- the derivative of the minimal polynomial of `x` over `E` does not vanish at `x`
  have hsep : (minpoly E x).Separable := (minpoly.irreducible hxE.isIntegral).separable
  have h₁ : d (Polynomial.aeval x (minpoly E x)) =
      Polynomial.aeval x (Polynomial.derivative (minpoly E x)) * d x := by
    induction minpoly E x using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        show d (algebraMap E K a) = 0 from a.2, smul_zero, add_zero, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  rw [minpoly.aeval, map_zero, eq_comm, mul_eq_zero] at h₁
  exact h₁.resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval E x))

/-- Suppose that the algebraically closed field `K` has at least `κ` elements and that `k` has fewer
than `κ` elements, where `κ` is uncountable. Then every element that is transcendental over `k` is
the first member of an infinite sequence that is algebraically independent over `k`. -/
theorem exists_algebraicIndependent_seq {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hk : #k < κ)
    (hK : κ ≤ #K) {t : K} (ht : Transcendental k t) :
    ∃ c : ℕ → K, c 0 = t ∧ AlgebraicIndependent k c := by
  classical
  have ht' : AlgebraicIndepOn k id ({t} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set K))).2 ht
  obtain ⟨s, hts, hs⟩ := exists_isTranscendenceBasis_superset ht'
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    -- otherwise `K` is algebraic over a field with fewer than `κ` elements
    have hlt : #(FieldClosure.fclSubfield K ((k : Set K) ∪ s)) < κ :=
      FieldClosure.mk_fclSubfield_lt hκ ((mk_union_le _ _).trans_lt
        (add_lt_of_lt hκ.le hk ((mk_lt_aleph0 (α := s)).trans hκ)))
    refine (hlt.trans_le hK).not_ge ?_
    have h (x : K) : x ∈ FieldClosure.fclSubfield K ((k : Set K) ∪ s) := by
      have := hs.isAlgebraic.isAlgebraic x
      rw [Subtype.range_coe] at this
      exact (FieldClosure.mem_fcl_union_iff k).2 this
    exact mk_le_of_injective (f := fun x => (⟨x, h x⟩ : FieldClosure.fclSubfield K _))
      fun x y hxy => congrArg Subtype.val hxy
  let t' : s := ⟨t, hts rfl⟩
  let f : ℕ ↪ s := Infinite.natEmbedding s
  refine ⟨fun n => Equiv.swap (f 0) t' (f n), ?_, ?_⟩
  · simp [t']
  · exact hs.1.comp (fun n => Equiv.swap (f 0) t' (f n))
      ((Equiv.swap (f 0) t').injective.comp f.injective)

end P0036
