module

public import Formalized.P0048.Hypersurface
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.GermPolynomial
import Formalized.P0048.OrderedAmalgam
import Formalized.P0048.RealClosureLift
import Formalized.P0048.Transfer
import Formalized.P0089.PACExtension
import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0048: points on hypersurfaces in elementary extensions

Let `K` be a field that has points on hypersurfaces (`P0048.HasHypersurfacePoints`), for example a
pseudo real closed field, and let `K` have only finitely many orders. Then every elementary
extension `N` of `K` has points on hypersurfaces
(`P0048.HasHypersurfacePoints.of_elementaryEmbedding`).

Suppose that the hypersurface `f = 0` has no point in `N`. We embed `N` into an ultrapower of `K`.
Then `f` comes from polynomials `f t` over `K`, and almost all of them have no zero in `K`. So
almost all `f t` are reducible over the algebraic closure of `K`, or there is one real closure of
`K` in which almost all `f t` have no nonsingular zero. In the first case `f` is reducible over an
extension field of `N`. In the second case `f` has no nonsingular zero in some real closure of `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter MvPolynomial TensorProduct TauCeti

universe u

namespace P0048

/-- An absolutely irreducible hypersurface stays irreducible over all extension fields. -/
theorem isPrime_map_of_isPrime_map_algebraicClosure {N L : Type u} [Field N] [Field L] [Algebra N L]
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) N)}
    (h : (I.map (MvPolynomial.map (algebraMap N (AlgebraicClosure N)))).IsPrime) :
    (I.map (MvPolynomial.map (algebraMap N L))).IsPrime := by
  rw [P0089.isPrime_map_iff] at h ⊢
  exact TauCeti.isDomain_tensorProduct_of_isDomain_tensorProduct_isAlgClosed
    (AlgebraicClosure N) L

/-- The polynomial that we get from `f` if we apply a map `v` to its coefficients. The map `v` need
not be a homomorphism. -/
noncomputable def mapCoeff {N K : Type*} [CommSemiring N] [CommSemiring K] {n : ℕ} (v : N → K)
    (f : MvPolynomial (Fin n) N) : MvPolynomial (Fin n) K :=
  ∑ m ∈ f.support, monomial m (v (f.coeff m))

theorem coeff_mapCoeff {N K : Type*} [CommSemiring N] [CommSemiring K] {n : ℕ} (v : N → K)
    (f : MvPolynomial (Fin n) N) (m : Fin n →₀ ℕ) [Decidable (m ∈ f.support)] :
    (mapCoeff v f).coeff m = if m ∈ f.support then v (f.coeff m) else 0 := by
  classical
  rw [mapCoeff, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  congr

/-- The polynomial with indeterminate coefficients that has the same support as `f`. -/
noncomputable def genericPolynomial {N : Type*} (K : Type*) [CommSemiring N] [CommSemiring K]
    {n : ℕ} (f : MvPolynomial (Fin n) N) : MvPolynomial (N ⊕ Fin n) K :=
  ∑ m ∈ f.support, X (Sum.inl (f.coeff m)) * m.prod fun i e => X (Sum.inr i) ^ e

theorem eval₂_genericPolynomial {N K M : Type*} [CommSemiring N] [CommSemiring K] [CommSemiring M]
    {n : ℕ} (i : K →+* M) (v : N → M) (f : MvPolynomial (Fin n) N) (x : Fin n → M) :
    eval₂ i (Sum.elim v x) (genericPolynomial K f) = eval x (mapCoeff v f) := by
  rw [genericPolynomial, mapCoeff, eval₂_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, eval₂_mul, eval₂_X, Finsupp.prod, Finsupp.prod, eval₂_prod]
  simp

theorem mapCoeff_id {N : Type*} [CommSemiring N] {n : ℕ} (f : MvPolynomial (Fin n) N) :
    mapCoeff id f = f :=
  support_sum_monomial_coeff f

theorem totalDegree_mapCoeff_le {N K : Type*} [CommSemiring N] [CommSemiring K] {n : ℕ} (v : N → K)
    (f : MvPolynomial (Fin n) N) : (mapCoeff v f).totalDegree ≤ f.totalDegree := by
  classical
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_monomial_le _ _).trans ?_
  exact le_totalDegree hm

/-- If a polynomial `f` over `N` has no zero in `N`, where `N` is an elementary extension of `K`
inside an ultrapower of `K`, then almost all polynomials over `K` from which it comes have no zero
in `K`. -/
theorem eventually_forall_eval_mapCoeff_ne_zero {K N : Type u} [Field K] [Field N]
    [CompatibleRing K] [CompatibleRing N] (j : K ↪ₑ[Language.ring] N) (i : K →+* N)
    (hi : ∀ a, i a = j a) {ι : Type*} {D : Filter ι} {v : ι → N → K}
    (hv : ∀ θ : Language.ring.Formula (K ⊕ N), θ.Realize (Sum.elim j id) →
      ∀ᶠ t in D, θ.Realize (Sum.elim id (v t))) {n : ℕ} {f : MvPolynomial (Fin n) N}
    (hf : ¬ ∃ x : Fin n → N, eval x f = 0) :
    ∀ᶠ t in D, ¬ ∃ x : Fin n → K, eval x (mapCoeff (v t) f) = 0 := by
  obtain ⟨θ, hθ⟩ := exists_formula.{u} (T := Unit) fun _ => genericPolynomial K f
  have h₁ : θ.not.Realize (Sum.elim j id) := by
    rw [Formula.realize_not, ← show (i : K → N) = j from funext hi, hθ]
    rintro ⟨x, hx⟩
    refine hf ⟨x, ?_⟩
    have := hx ()
    rwa [eval₂_genericPolynomial, mapCoeff_id] at this
  filter_upwards [hv _ h₁] with t ht ⟨x, hx⟩
  refine (Formula.realize_not.1 ht) ((hθ K (RingHom.id K) (v t)).2 ⟨x, fun _ => ?_⟩)
  rw [eval₂_genericPolynomial, hx]

/-- **Points on hypersurfaces in elementary extensions.** -/
theorem HasHypersurfacePoints.of_elementaryEmbedding {K N : Type u} [Field K] [Field N]
    [CompatibleRing K] [CompatibleRing N] (j : K ↪ₑ[Language.ring] N) [Finite (OrderingSpace K)]
    (hK : HasHypersurfacePoints K) : HasHypersurfacePoints N := by
  classical
  intro n f hprime hreal
  by_contra hno
  let i : K →+* N :=
    { toFun := j
      map_one' := by simpa using j.map_fun (oneFunc : Language.ring.Functions 0) default
      map_mul' := fun a b => by simpa using j.map_fun (mulFunc : Language.ring.Functions 2) ![a, b]
      map_zero' := by simpa using j.map_fun (zeroFunc : Language.ring.Functions 0) default
      map_add' := fun a b => by
        simpa using j.map_fun (addFunc : Language.ring.Functions 2) ![a, b] }
  obtain ⟨ι, D, v, g, hg, -, hθ⟩ := exists_ultrapower j
  let p (t : ι) : MvPolynomial (Fin n) K := mapCoeff (v t) f
  have h₁ := eventually_forall_eval_mapCoeff_ne_zero j i (fun _ => rfl) hθ hno
  -- Over every extension `A` of `K` the polynomials `p t` define `f` over the ultrapower of `A`.
  have hdeg : ∀ (A : Type u) [Field A] [Algebra K A] (t : ι),
      (MvPolynomial.map (algebraMap K A) (p t)).totalDegree ≤ f.totalDegree := fun A _ _ t =>
    (Finset.sup_mono (support_map_subset _ _)).trans (totalDegree_mapCoeff_le _ _)
  have hcoeff : ∀ (A : Type u) [Field A] [Algebra K A],
      HasCoeffs (D : Filter ι) (fun t => MvPolynomial.map (algebraMap K A) (p t))
        (MvPolynomial.map ((germMap (D : Filter ι) (algebraMap K A)).comp g) f) := by
    intro A _ _ m
    simp only [coeff_map, p, coeff_mapCoeff]
    by_cases hm : m ∈ f.support
    · simp only [ite_eq_left hm]
      rw [RingHom.comp_apply, hg, germMap_coe]
    · simp only [ite_eq_right hm, notMem_support_iff.1 hm, map_zero]
      rfl
  -- For a given order we consider the real closures of `K` with this order.
  let Bad (P : OrderingSpace K) (t : ι) : Prop :=
    ∀ (R : Type u) [Field R] [Algebra K R], P.IsRealClosure R →
      ¬ ∃ x : Fin n → R, aeval x (p t) = 0 ∧ ∃ i, aeval x (pderiv i (p t)) ≠ 0
  have h₂ : ∀ᶠ t in (D : Filter ι), ¬ ((Ideal.span {p t}).map
      (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).IsPrime ∨ ∃ P, Bad P t := by
    filter_upwards [h₁] with t ht
    by_contra! hcon
    refine ht (hK n (p t) hcon.1 fun R _ _ hR hR' => ?_)
    by_contra hx
    refine hcon.2 (OrderingSpace.comap (algebraMap K R) default) fun R' _ _ hR'' hx' => ?_
    have := hR''.isRealClosed
    have := hR''.isAlgebraic
    obtain ⟨w, hw⟩ := exists_ringHom_of_isSquare (R := R') (algebraMap K R) fun x hxs =>
      (OrderingSpace.mem_cone_iff_isSquare _).1
        (OrderingSpace.mem_comap_cone.1 (hR''.mem_cone_iff.2 hxs))
    let w' : R' →ₐ[K] R := { w with commutes' := fun x => congrFun (congrArg DFunLike.coe hw) x }
    obtain ⟨x, hx₁, i, hx₂⟩ := hx'
    have key : ∀ q : MvPolynomial (Fin n) K, aeval (fun i => w' (x i)) q = w' (aeval x q) :=
      fun q => (MvPolynomial.comp_aeval_apply _ _ _).symm
    refine hx ⟨fun i => w' (x i), ?_, i, ?_⟩
    · rw [key, hx₁, map_zero]
    · rw [key]
      exact (map_ne_zero_iff _ w'.toRingHom.injective).2 hx₂
  rcases Ultrafilter.eventually_or.1 h₂ with h₃ | h₃
  · -- The polynomial `f` stays irreducible over the ultrapower of the algebraic closure.
    let A := AlgebraicClosure K
    let := ((germMap (D : Filter ι) (algebraMap K A)).comp g).toAlgebra
    have h₄ := isPrime_map_of_isPrime_map_algebraicClosure (L := (D : Filter ι).Germ A) hprime
    rw [Ideal.map_span, Set.image_singleton] at h₄
    obtain ⟨t, ht₁, ht₂⟩ := (((hcoeff A).eventually_isPrime (hdeg A) h₄).and h₃).exists
    rw [Ideal.map_span, Set.image_singleton] at ht₂
    exact ht₂ ht₁
  · -- There is a nonsingular zero in the ultrapower of a real closure `R` of `K`.
    obtain ⟨P, hP⟩ := Ultrafilter.eventually_exists_iff.1 h₃
    obtain ⟨R, _, _, hR⟩ := OrderingSpace.exists_isRealClosure P
    have := hR.isRealClosed
    let h : N →+* (D : Filter ι).Germ R := (germMap (D : Filter ι) (algebraMap K R)).comp g
    obtain ⟨R', _, _, hR'⟩ :=
      OrderingSpace.exists_isRealClosure (OrderingSpace.comap h default)
    have := hR'.isRealClosed
    have := hR'.isAlgebraic
    obtain ⟨w, hw⟩ := exists_ringHom_of_isSquare (R := R') h fun x hx =>
      (OrderingSpace.mem_cone_iff_isSquare _).1
        (OrderingSpace.mem_comap_cone.1 (hR'.mem_cone_iff.2 hx))
    obtain ⟨x, hx₁, i, hx₂⟩ := hreal R' inferInstance inferInstance
    have key : ∀ q : MvPolynomial (Fin n) N,
        eval (fun i => w (x i)) (MvPolynomial.map h q) = w (aeval x q) := fun q => by
      rw [eval_map, ← hw, aeval_def]
      exact (eval₂_comp_left w (algebraMap N R') x q).symm
    choose y hy using fun i => Quotient.exists_rep (w (x i))
    have hy' : (fun i => w (x i)) = fun i => ((y i : ι → R) : (D : Filter ι).Germ R) :=
      funext fun i => (hy i).symm
    have h₅ := (hcoeff R).eval (hdeg R) y
    have h₆ := ((hcoeff R).pderiv i).eval (fun t => (totalDegree_pderiv_le i _).trans
      ((Nat.sub_le _ _).trans (hdeg R t))) y
    rw [← hy', key, hx₁, map_zero] at h₅
    rw [← hy', pderiv_map, key] at h₆
    have h₇ : ∀ᶠ t in (D : Filter ι), eval (fun i => y i t)
        (MvPolynomial.map (algebraMap K R) (p t)) = 0 := Germ.coe_eq.1 h₅.symm
    have h₈ : ¬ ∀ᶠ t in (D : Filter ι), eval (fun i => y i t)
        (pderiv i (MvPolynomial.map (algebraMap K R) (p t))) = 0 := fun h₈ =>
      (map_ne_zero_iff _ w.injective).2 hx₂ (h₆.trans (Germ.coe_eq.2 h₈))
    obtain ⟨t, ⟨ht₁, ht₂⟩, ht₃⟩ :=
      ((h₇.and (Ultrafilter.eventually_not.2 h₈)).and hP).exists
    refine ht₃ R hR ⟨fun i => y i t, ?_, i, ?_⟩
    · rwa [eval_map] at ht₁
    · rwa [pderiv_map, eval_map] at ht₂

end P0048
