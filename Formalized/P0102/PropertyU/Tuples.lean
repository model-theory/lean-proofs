module

public import Formalized.P0102.PropertyU.Bigraded
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Formalized.P0102.PropertyU.Step
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tuples of functions: sections, Hilbert functions, volume and degree

Let `K` be a globally valued field and `F` an extension field of `K`, of transcendence degree `d`
(in the application the function field of a variety of dimension `d`); `N = d + 1`. A tuple
`a = (a_i)` of nonzero elements of `F` is a rational map to a projective space together with a
metric on the line bundle `O(1)`. We work with tuples only.

* `P0102.tmul a b`, `P0102.tpow a n`: the tuple of all products `a_i b_j` (the sum of two metrics)
  and the tuple of all products of `n` entries of `a` (a multiple of a metric).
* `P0102.W K a n`: the `K`-subspace of `F` spanned by the monomials of degree `n` in the `a_i`
  (the sections of degree `n`); `P0102.secRank K a n` is its dimension.
* `P0102.tupleIdeal K a b`: the ideal of the relations between the `a_i T` and the `b_j T'`, a
  bihomogeneous prime ideal of `K[T_i, T'_j]`. Its elements of bidegree `(n, k)` are the
  bihomogeneous polynomials `f` of this bidegree with `f(a, b) = 0`.
* `P0102.coneIdeal K a`: the ideal of the relations between the `a_i T` in `K[T_i]`, the
  homogeneous prime ideal of the cone of `a`; `P0102.comap_incl_tupleIdeal`: it consists of the
  polynomials in the `T_i` alone that are in the ideal of `(a, b)`.
* `P0102.secHeight H a n`: the arithmetic Hilbert function of `a`: the Plücker height of the
  space of the linear forms on `W K a n`, in the coordinates given by their values at the
  monomials. It is `P0102.GVFHeight.pl` for the ideal of `a` alone.
* `P0102.dimF K F`: the transcendence degree `d`.
* `P0102.Deg K a`: the degree, `limsup d! * secRank K a n / n ^ d`.
* `P0102.vol H a`: the volume, `limsup N! * secHeight H a n / n ^ N`. In the paper its place is
  taken by the arithmetic self-intersection number; the two agree by the arithmetic
  Hilbert-Samuel formula, which is not used here.
* `P0102.IsEmb K a`: the quotients `a_i / a_j` generate the field `F` over `K`.
* `P0102.Below K a h`: the metric of `a` is below the metric of `h`: for some `m ≥ 1` and
  `f ≠ 0`, `f ^ k W_{k m}(a) ⊆ W_{k m}(h)` for all `k`.
* `P0102.formValues K v`: the space of the tuples `(φ (v i))` for the `K`-linear forms `φ` on `F`,
  for a tuple `v` of elements of `F`.

The lemmas compare the Hilbert functions of the tuple `tmul a b` with those of the ideal of the
pair `(a, b)` in the bidegrees `(n, n)` (`P0102.rk_tupleIdeal_diag`, `P0102.pl_tupleIdeal_diag`),
and give the behaviour under powers (`P0102.secHeight_tpow`) and under products with constant
tuples (`P0102.secHeight_tmul_const`). The Hilbert functions are nondecreasing
(`P0102.secRank_mono`, `P0102.secHeight_mono`). All of this is elementary: no absolute value is
used.

Method. A linear form on the polynomials of bidegree `(n, k)` that vanishes on the ideal of
`(a, b)` comes from a `K`-linear form `φ` on `F`: its coordinates are the values of `φ` at the
elements `a ^ m * b ^ m'`, for the monomials `T ^ m T' ^ m'` of this bidegree
(`P0102.dual_tupleIdeal`). So the space of these linear forms is `formValues K v` for the tuple
`v` of all `a ^ m * b ^ m'`. Its dimension is the dimension of the span of the `v i`, and its
Plücker height depends only on the set of the `v i`, not on the way in which they are numbered or
repeated (`P0102.GVFHeight.subHeight_formValues_congr`). Hence every comparison is a comparison of
two sets of products in `F`: if `A` and `B` are the sets of the entries of `a` and `b`, then the
elements `a ^ m * b ^ m'` of bidegree `(n, k)` form the set `A ^ n * B ^ k`, the entries of
`tpow a n` form the set `A ^ n`, and those of `tmul a b` form the set `A * B`.

All tuples are finite. Some of the statements hold for infinite index sets too; there the
hypothesis is kept only for uniformity.
-/

@[expose] public noncomputable section

open MvPolynomial Filter

namespace P0102

open Bigraded

section Defs

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*}

/-- The tuple of all products `a i * b j`. -/
def tmul (a : ι → F) (b : κ → F) : ι × κ → F := fun p => a p.1 * b p.2

/-- The tuple of all products of `n` entries of `a`. -/
def tpow (a : ι → F) (n : ℕ) : (Fin n → ι) → F := fun f => ∏ j, a (f j)

/-- The space of the sections of degree `n`: the `K`-span of the monomials of degree `n` in the
entries of `a`. -/
def W (a : ι → F) (n : ℕ) : Submodule K F := Submodule.span K (Set.range (tpow a n))

/-- The Hilbert function of a tuple: the dimension of the space of the sections of degree `n`. -/
def secRank (a : ι → F) (n : ℕ) : ℕ := Module.finrank K (W K a n)

/-- The ideal of the relations between the `a_i T` and the `b_j T'`: the kernel of the map
`K[T_i, T'_j] → F[X_0, X_1]` with `T_i ↦ a_i X_0` and `T'_j ↦ b_j X_1`. -/
def tupleIdeal (a : ι → F) (b : κ → F) : Ideal (MvPolynomial (ι ⊕ κ) K) :=
  RingHom.ker ((aeval (Sum.elim (fun i => C (a i) * X 0) (fun j => C (b j) * X 1)) :
    MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial (Fin 2) F) :
      MvPolynomial (ι ⊕ κ) K →+* MvPolynomial (Fin 2) F)

/-- The ideal of the cone of `a`: the polynomials in the `T_i` alone in the ideal of the
relations. -/
def coneIdeal (a : ι → F) : Ideal (MvPolynomial ι K) :=
  (tupleIdeal K a (Empty.elim : Empty → F)).comap (incl K ι Empty)

/-- The value of a monomial at a pair of tuples. -/
def monVal (a : ι → F) (b : κ → F) (m : ι ⊕ κ →₀ ℕ) : F := m.prod fun s e => Sum.elim a b s ^ e

variable (F) in
/-- The transcendence degree of `F` over `K` as a natural number. -/
def dimF : ℕ := (Algebra.trdeg K F).toNat

/-- The degree of a tuple: the upper limit of `d! * dim W_n / n ^ d`. -/
def Deg (a : ι → F) : ℝ :=
  limsup (fun n : ℕ => (dimF K F).factorial * (secRank K a n : ℝ) / (n : ℝ) ^ dimF K F) atTop

/-- The quotients of the entries of `a` generate the field `F` over `K`, and `a` is not empty and
has no zero entry. -/
def IsEmb (a : ι → F) : Prop :=
  Nonempty ι ∧ (∀ i, a i ≠ 0) ∧ IntermediateField.adjoin K {x : F | ∃ i j, x = a i / a j} = ⊤

/-- The metric of `a` is below the metric of `h`: there are `m ≥ 1` and `f ≠ 0` such that
`f ^ k * s` is a section of degree `k m` of `h` for every section `s` of degree `k m` of `a`. -/
def Below (a : ι → F) (h : κ → F) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ f : F, f ≠ 0 ∧ ∀ k : ℕ, ∀ s ∈ W K a (k * m), f ^ k * s ∈ W K h (k * m)

end Defs

/-! ### The ideal of a pair of tuples -/

section Ideal

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*}

/-- The bidegree of a monomial is the pair of its degrees in the two families of variables. -/
private theorem weight_bw_sumElim (m : ι →₀ ℕ) (m' : κ →₀ ℕ) :
    Finsupp.weight (bw ι κ) (m.sumElim m') = (m.degree, m'.degree) := by
  rw [Finsupp.weight_apply, Finsupp.sum_sumElim]
  ext <;> simp [Finsupp.sum, bw, Finsupp.degree_apply, Prod.fst_sum, Prod.snd_sum]

/-- The value of a monomial `T ^ m` at the `v_i x` is `v ^ m x ^ n`, where `n` is the degree. -/
private theorem prod_C_mul_pow {σ : Type*} (v : σ → F) (x : MvPolynomial (Fin 2) F)
    (m : σ →₀ ℕ) :
    (m.prod fun i e => (C (v i) * x) ^ e) = C (m.prod fun i e => v i ^ e) * x ^ m.degree := by
  simp [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

/-- The coefficient of `X_0 ^ n X_1 ^ k` in the value of `f` at the `a_i X_0` and the `b_j X_1` is
the value at `(a, b)` of the component of `f` of bidegree `(n, k)`. -/
private theorem coeff_aeval_mul_X (a : ι → F) (b : κ → F) (f : MvPolynomial (ι ⊕ κ) K)
    (e : Fin 2 →₀ ℕ) :
    (aeval (Sum.elim (fun i => C (a i) * X 0) (fun j => C (b j) * X 1) :
      ι ⊕ κ → MvPolynomial (Fin 2) F) f).coeff e =
        aeval (Sum.elim a b) (weightedHomogeneousComponent (bw ι κ) (e 0, e 1) f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial d c =>
    obtain ⟨m, m', rfl⟩ : ∃ (m : ι →₀ ℕ) (m' : κ →₀ ℕ), d = m.sumElim m' :=
      ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d).symm⟩
    have h1 : e = Finsupp.single 0 m.degree + Finsupp.single 1 m'.degree ↔
        (e 0, e 1) = (m.degree, m'.degree) := by
      simp [Finsupp.ext_iff, Fin.forall_fin_two]
    rw [weightedHomogeneousComponent_of_mem
      (isWeightedHomogeneous_monomial _ _ _ (weight_bw_sumElim m m')), aeval_monomial,
      Finsupp.prod_sumElim]
    change (algebraMap K (MvPolynomial (Fin 2) F) c * ((m.prod fun i e => (C (a i) * X 0) ^ e) *
      m'.prod fun j e => (C (b j) * X 1) ^ e)).coeff e = _
    rw [prod_C_mul_pow, prod_C_mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial,
      C_mul_monomial, monomial_mul_monomial, MvPolynomial.algebraMap_apply, C_mul_monomial,
      coeff_monomial, if_congr h1 rfl rfl, apply_ite (aeval (Sum.elim a b)),
      map_zero (aeval (Sum.elim a b)), aeval_monomial, Finsupp.prod_sumElim, mul_one, mul_one]
    rfl

/-- A polynomial is in the ideal of `(a, b)` if and only if all its bihomogeneous components vanish
at `(a, b)`. -/
theorem mem_tupleIdeal_iff_forall (a : ι → F) (b : κ → F) {f : MvPolynomial (ι ⊕ κ) K} :
    f ∈ tupleIdeal K a b ↔
      ∀ p, aeval (Sum.elim a b) (weightedHomogeneousComponent (bw ι κ) p f) = 0 := by
  constructor
  · rintro hf ⟨n, k⟩
    have h := (coeff_aeval_mul_X a b f (Finsupp.single 0 n + Finsupp.single 1 k)).symm.trans
      (congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff _) hf)
    simpa using h
  · exact fun h => MvPolynomial.ext _ _ fun e => (coeff_aeval_mul_X a b f e).trans (h _)

/-- A polynomial of bidegree `(n, k)` is in the ideal of `(a, b)` if and only if it vanishes at
`(a, b)`. -/
theorem mem_tupleIdeal_iff [Finite ι] [Finite κ] (a : ι → F) (b : κ → F) {n k : ℕ}
    {f : MvPolynomial (ι ⊕ κ) K} (hf : f ∈ piece K ι κ n k) :
    f ∈ tupleIdeal K a b ↔ aeval (Sum.elim a b) f = 0 := by
  classical
  rw [mem_tupleIdeal_iff_forall]
  constructor
  · intro h
    simpa [weightedHomogeneousComponent_of_mem hf] using h (n, k)
  · intro h p
    rw [weightedHomogeneousComponent_of_mem hf]
    split_ifs
    exacts [h, map_zero _]

/-- The ideal of `(a, b)` is bihomogeneous. -/
theorem isBihom_tupleIdeal [Finite ι] [Finite κ] (a : ι → F) (b : κ → F) :
    IsBihom (tupleIdeal K a b) := fun f hf n k =>
  (mem_tupleIdeal_iff a b (weightedHomogeneousComponent_mem _ f (n, k))).2
    ((mem_tupleIdeal_iff_forall a b).1 hf (n, k))

instance tupleIdeal_isPrime (a : ι → F) (b : κ → F) : (tupleIdeal K a b).IsPrime :=
  RingHom.ker_isPrime _

instance coneIdeal_isPrime (a : ι → F) : (coneIdeal K a).IsPrime :=
  Ideal.comap_isPrime _ _

/-- A polynomial in the `T_i` alone is in the ideal of `(a, b)` if and only if it vanishes at the
`a_i X_0`. This condition does not depend on `b`. -/
private theorem incl_mem_tupleIdeal_iff (a : ι → F) (b : κ → F) (f : MvPolynomial ι K) :
    incl K ι κ f ∈ tupleIdeal K a b ↔
      aeval (fun i => C (a i) * X 0 : ι → MvPolynomial (Fin 2) F) f = 0 := by
  change aeval (Sum.elim (fun i => C (a i) * X 0) (fun j => C (b j) * X 1) :
    ι ⊕ κ → MvPolynomial (Fin 2) F) (rename Sum.inl f) = 0 ↔ _
  rw [aeval_rename, Sum.elim_comp_inl]

/-- The polynomials in the `T_i` alone that are in the ideal of `(a, b)` are the elements of the
ideal of the cone of `a`. -/
theorem comap_incl_tupleIdeal [Finite ι] [Finite κ] (a : ι → F) (b : κ → F) :
    (tupleIdeal K a b).comap (incl K ι κ) = coneIdeal K a := by
  ext f
  rw [coneIdeal, Ideal.mem_comap, Ideal.mem_comap, incl_mem_tupleIdeal_iff,
    incl_mem_tupleIdeal_iff]

/-- The homogeneous components of a polynomial in the `T_i` alone are its components of the
bidegrees `(n, 0)`. -/
private theorem incl_homogeneousComponent (n : ℕ) (f : MvPolynomial ι K) :
    incl K ι κ (homogeneousComponent n f) =
      weightedHomogeneousComponent (bw ι κ) (n, 0) (incl K ι κ f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial d c =>
    have h1 : incl K ι κ (monomial d c) = monomial (d.sumElim 0) c := by
      rw [Finsupp.sumElim_eq_add, Finsupp.mapDomain_zero, add_zero]
      exact rename_monomial _ _ _
    have h2 : monomial (d.sumElim (0 : κ →₀ ℕ)) c ∈ piece K ι κ d.degree 0 :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [weight_bw_sumElim, map_zero])
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl), h1,
      weightedHomogeneousComponent_of_mem h2, apply_ite (incl K ι κ), h1, map_zero]
    simp

/-- The ideal of the cone is homogeneous. -/
theorem homogeneousComponent_mem_coneIdeal [Finite ι] (a : ι → F) {f : MvPolynomial ι K}
    (hf : f ∈ coneIdeal K a) (n : ℕ) : homogeneousComponent n f ∈ coneIdeal K a := by
  rw [coneIdeal, Ideal.mem_comap, incl_homogeneousComponent]
  exact isBihom_tupleIdeal a _ _ hf n 0

/-- A homogeneous polynomial is in the ideal of the cone of `a` if and only if it vanishes at
`a`. -/
theorem mem_coneIdeal_iff [Finite ι] (a : ι → F) {n : ℕ} {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous n) : f ∈ coneIdeal K a ↔ aeval a f = 0 := by
  have h : incl K ι Empty f ∈ piece K ι Empty n 0 := by
    rw [← homogeneousComponent_eq_self hf, incl_homogeneousComponent]
    exact weightedHomogeneousComponent_mem _ _ _
  rw [coneIdeal, Ideal.mem_comap, mem_tupleIdeal_iff a _ h]
  change aeval (Sum.elim a (Empty.elim : Empty → F)) (rename Sum.inl f) = 0 ↔ _
  rw [aeval_rename, Sum.elim_comp_inl]

end Ideal

/-! ### The values of linear forms at a tuple -/

section Values

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F] {σ τ : Type*}

/-- The space of the tuples `(φ (v i))` for the `K`-linear forms `φ` on `F`, where `v` is a fixed
tuple of elements of `F`. -/
def formValues (v : σ → F) : Submodule K (σ → K) :=
  LinearMap.range (LinearMap.pi fun i => LinearMap.applyₗ (v i) : (F →ₗ[K] K) →ₗ[K] σ → K)

variable {K}

/-- The elements of `formValues K v` are the tuples `(φ (v i))`. -/
theorem mem_formValues {v : σ → F} {c : σ → K} :
    c ∈ formValues K v ↔ ∃ φ : F →ₗ[K] K, ∀ i, c i = φ (v i) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, fun _ => rfl⟩
  · rintro ⟨φ, h⟩
    exact ⟨φ, funext fun i => (h i).symm⟩

/-- A tuple `c` consists of the values of a linear form at the `v i` if and only if it satisfies
every linear relation between the `v i`. -/
theorem mem_formValues_iff_forall [Fintype σ] {v : σ → F} {c : σ → K} :
    c ∈ formValues K v ↔ ∀ x : σ → K, ∑ i, x i • v i = 0 → ∑ i, c i * x i = 0 := by
  classical
  rw [mem_formValues]
  constructor
  · rintro ⟨φ, h⟩ x hx
    simpa [h, mul_comm] using congrArg φ hx
  · intro h
    have h1 : Fintype.linearCombination K c ∈
        (LinearMap.ker (Fintype.linearCombination K v)).dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hx
      simpa [Fintype.linearCombination_apply, mul_comm] using h x hx
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
    obtain ⟨φ, hφ⟩ := h1
    exact ⟨φ, fun i => by simpa using (LinearMap.congr_fun hφ (Pi.single i 1)).symm⟩

/-- The dimension of the space of the tuples `(φ (v i))` is the dimension of the span of the
`v i`. -/
theorem finrank_formValues (v : σ → F) :
    Module.finrank K (formValues K v) = Module.finrank K (Submodule.span K (Set.range v)) := by
  have hv (i : σ) : v i ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
  let Ψ : Module.Dual K (Submodule.span K (Set.range v)) →ₗ[K] σ → K :=
    LinearMap.pi fun i => LinearMap.applyₗ ⟨v i, hv i⟩
  have h1 : formValues K v = LinearMap.range Ψ :=
    LinearMap.range_comp_of_range_eq_top (f := (Submodule.span K (Set.range v)).dualRestrict) Ψ
      (LinearMap.range_eq_top.2 Subspace.dualRestrict_surjective)
  have h2 : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun φ hφ =>
    LinearMap.ext_on_range ((Submodule.span_range_subtype_eq_top_iff _ hv).2 rfl) fun i =>
      congrFun hφ i
  rw [h1, LinearMap.finrank_range_of_inj h2, Subspace.dual_finrank_eq]

/-- If the entries of a tuple are numbered in another way, or repeated, or left out, then the
coordinates of the tuples `(φ (v i))` are changed in the same way. -/
theorem formValues_comp (v : σ → F) (g : τ → σ) :
    formValues K (v ∘ g) = (formValues K v).map (LinearMap.funLeft K K g) := by
  rw [formValues, formValues, ← LinearMap.range_comp]
  rfl

/-- The space of the tuples `(φ (v i))` does not change if all `v i` are multiplied by the same
`x ≠ 0`. -/
theorem formValues_const_mul {x : F} (hx : x ≠ 0) (v : σ → F) :
    formValues K (fun i => x * v i) = formValues K v := by
  ext c
  simp only [mem_formValues]
  constructor
  · rintro ⟨φ, h⟩
    exact ⟨φ ∘ₗ LinearMap.mulLeft K x, h⟩
  · rintro ⟨φ, h⟩
    exact ⟨φ ∘ₗ LinearMap.mulLeft K x⁻¹, fun i => by simp [h i, inv_mul_cancel_left₀ hx]⟩

/-- The product of a tuple `v` and a tuple `w` of constants: `φ (v i * w j) = φ (v i) * w j`. -/
theorem formValues_tmul_algebraMap (v : σ → F) (w : τ → K) :
    formValues K (tmul v (algebraMap K F ∘ w)) = (formValues K v).map (mulRight w) := by
  rw [formValues, formValues, ← LinearMap.range_comp]
  congr 1
  ext φ p
  change φ (v p.1 * algebraMap K F (w p.2)) = φ (v p.1) * w p.2
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- If every entry of `v` is an entry of `v'`, then the Plücker height of the space of the tuples
`(φ (v i))` is at most the one for `v'`: this space is a projection to a set of coordinates. -/
theorem GVFHeight.subHeight_formValues_le {e : ℝ} (H : GVFHeight e K) [Finite σ] [Finite τ]
    {v : σ → F} {v' : τ → F} (h : Set.range v ⊆ Set.range v') :
    H.subHeight (formValues K v) ≤ H.subHeight (formValues K v') := by
  choose g hg using fun i => h ⟨i, rfl⟩
  rw [← funext hg]
  exact (congrArg H.subHeight (formValues_comp v' g)).trans_le (H.subHeight_map_funLeft_le g _)

/-- The Plücker height of the space of the tuples `(φ (v i))` depends only on the set of the
`v i`. -/
theorem GVFHeight.subHeight_formValues_congr {e : ℝ} (H : GVFHeight e K) [Finite σ] [Finite τ]
    {v : σ → F} {v' : τ → F} (h : Set.range v = Set.range v') :
    H.subHeight (formValues K v) = H.subHeight (formValues K v') :=
  le_antisymm (H.subHeight_formValues_le h.subset) (H.subHeight_formValues_le h.superset)

end Values

/-! ### The linear forms that vanish on the ideal -/

section Dual

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*} [Finite ι]
  [Finite κ]

/-- The coefficients of the polynomial with the given coefficients `x m`. -/
private theorem coeff_sum_monomial {n k : ℕ} (x : Mon ι κ n k → K) (m : Mon ι κ n k) :
    (∑ m : Mon ι κ n k, monomial m.1 (x m)).coeff m.1 = x m := by
  classical
  simp [coeff_monomial, Subtype.coe_inj]

/-- The polynomial with the coefficients `x m` has the bidegree `(n, k)`. -/
private theorem sum_monomial_mem_piece {n k : ℕ} (x : Mon ι κ n k → K) :
    ∑ m : Mon ι κ n k, monomial m.1 (x m) ∈ piece K ι κ n k :=
  Submodule.sum_mem _ fun m _ => isWeightedHomogeneous_monomial _ _ _ m.2

/-- A polynomial of bidegree `(n, k)` is the sum of its terms. -/
private theorem sum_monomial_coeff {n k : ℕ} {f : MvPolynomial (ι ⊕ κ) K}
    (hf : f ∈ piece K ι κ n k) : ∑ m : Mon ι κ n k, monomial m.1 (f.coeff m.1) = f := by
  ext d
  by_cases hd : Finsupp.weight (bw ι κ) d = (n, k)
  · exact coeff_sum_monomial (fun m : Mon ι κ n k => f.coeff m.1) ⟨d, hd⟩
  · rw [IsWeightedHomogeneous.coeff_eq_zero (sum_monomial_mem_piece _) d hd,
      IsWeightedHomogeneous.coeff_eq_zero hf d hd]

/-- The value at `(a, b)` of the polynomial with the coefficients `x m`. -/
private theorem aeval_sum_monomial (a : ι → F) (b : κ → F) {n k : ℕ} (x : Mon ι κ n k → K) :
    aeval (Sum.elim a b) (∑ m : Mon ι κ n k, monomial m.1 (x m)) =
      ∑ m, x m • monVal a b m.1 := by
  simp only [map_sum, aeval_monomial, Algebra.smul_def, monVal]

/-- The linear forms on the polynomials of bidegree `(n, k)` that vanish on the ideal of `(a, b)`:
their coordinates are the values of the `K`-linear forms on `F` at the elements `a ^ m b ^ m'`. -/
theorem dual_tupleIdeal (a : ι → F) (b : κ → F) (n k : ℕ) :
    dual (tupleIdeal K a b) n k = formValues K fun m : Mon ι κ n k => monVal a b m.1 := by
  ext c
  rw [mem_formValues_iff_forall]
  constructor
  · intro hc x hx
    rw [← aeval_sum_monomial, ← mem_tupleIdeal_iff a b (sum_monomial_mem_piece x)] at hx
    simpa only [pair_eq_sum, coeff_sum_monomial] using hc _ hx (sum_monomial_mem_piece x)
  · intro hc f hf hf'
    rw [pair_eq_sum]
    refine hc _ ?_
    rwa [← aeval_sum_monomial, sum_monomial_coeff hf', ← mem_tupleIdeal_iff a b hf']

/-- The linear forms that vanish on the ideal of `(a, b)` are the forms `m ↦ φ (a ^ m b ^ m')` for
the `K`-linear forms `φ` on `F`. -/
theorem mem_dual_tupleIdeal_iff (a : ι → F) (b : κ → F) {n k : ℕ} (c : Mon ι κ n k → K) :
    c ∈ dual (tupleIdeal K a b) n k ↔ ∃ φ : F →ₗ[K] K, ∀ m, c m = φ (monVal a b m.1) := by
  rw [dual_tupleIdeal, mem_formValues]

end Dual

/-! ### Sets of products and the spaces of sections -/

section Sections

open scoped Pointwise

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*}

/-- The entries of `tpow a n` are the products of `n` entries of `a`. -/
theorem range_tpow_eq_pow (a : ι → F) (n : ℕ) : Set.range (tpow a n) = Set.range a ^ n := by
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun j => ⟨a (f j), f j, rfl⟩, List.prod_ofFn⟩
  · rintro ⟨g, rfl⟩
    choose f hf using fun j => (g j).2
    exact ⟨f, by simp [tpow, hf, List.prod_ofFn]⟩

/-- The entries of `tmul a b` are the products of an entry of `a` and an entry of `b`. -/
theorem range_tmul_eq_mul (a : ι → F) (b : κ → F) :
    Set.range (tmul a b) = Set.range a * Set.range b := by
  ext x
  simp [tmul, Set.mem_mul]

/-- The products of `n` entries of `v` are the values at `v` of the monomials of degree `n`. -/
private theorem range_pow_eq_image_prod (v : ι → F) (n : ℕ) :
    Set.range v ^ n = (fun m : ι →₀ ℕ => m.prod fun i e => v i ^ e) '' {m | m.degree = n} := by
  simpa using Finsupp.image_pow_eq_finsuppProd_image (f := v) (n := n) (s := Set.univ)

/-- The values at `(a, b)` of the monomials of bidegree `(n, k)` are the products of `n` entries of
`a` and `k` entries of `b`. -/
theorem range_monVal (a : ι → F) (b : κ → F) (n k : ℕ) :
    (Set.range fun m : Mon ι κ n k => monVal a b m.1) = Set.range a ^ n * Set.range b ^ k := by
  ext x
  rw [range_pow_eq_image_prod, range_pow_eq_image_prod, Set.mem_mul]
  constructor
  · rintro ⟨⟨d, hd⟩, rfl⟩
    obtain ⟨m, m', rfl⟩ : ∃ (m : ι →₀ ℕ) (m' : κ →₀ ℕ), d = m.sumElim m' :=
      ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d).symm⟩
    rw [weight_bw_sumElim, Prod.mk.injEq] at hd
    exact ⟨_, ⟨m, hd.1, rfl⟩, _, ⟨m', hd.2, rfl⟩,
      (Finsupp.prod_sumElim m m' fun s e => Sum.elim a b s ^ e).symm⟩
  · rintro ⟨_, ⟨m, rfl, rfl⟩, _, ⟨m', rfl, rfl⟩, rfl⟩
    exact ⟨⟨m.sumElim m', weight_bw_sumElim m m'⟩, Finsupp.prod_sumElim m m' _⟩

/-- The space of the sections of degree `n` is the `n`-th power of the span of the entries. -/
theorem W_eq_span_range_pow (a : ι → F) (n : ℕ) :
    W K a n = Submodule.span K (Set.range a) ^ n := by
  rw [W, range_tpow_eq_pow, Submodule.span_pow]

/-- The sections of degree `n` of `tmul a b` are the sums of products of a section of `a` and a
section of `b`, both of degree `n`. -/
theorem W_tmul_eq_mul (a : ι → F) (b : κ → F) (n : ℕ) :
    W K (tmul a b) n = W K a n * W K b n := by
  rw [W_eq_span_range_pow, W_eq_span_range_pow, W_eq_span_range_pow, range_tmul_eq_mul,
    ← Submodule.span_mul_span, mul_pow]

/-- The sections of degree `n` of the tuple of the products of `m` entries of `a` are the sections
of degree `m n` of `a`. -/
theorem W_tpow [Finite ι] (a : ι → F) (m n : ℕ) : W K (tpow a m) n = W K a (m * n) := by
  rw [W_eq_span_range_pow, W_eq_span_range_pow, range_tpow_eq_pow, ← Submodule.span_pow, pow_mul]

/-- The Hilbert function of `tpow a m` at `n` is the one of `a` at `m n`. -/
theorem secRank_tpow [Finite ι] (a : ι → F) (m n : ℕ) :
    secRank K (tpow a m) n = secRank K a (m * n) := by
  rw [secRank, secRank, W_tpow]

/-- A product with a tuple of constants that is not zero has the same sections. -/
theorem W_tmul_const [Finite ι] [Finite κ] (a : ι → F) {c : κ → K} (hc : c ≠ 0) (n : ℕ) :
    W K (tmul a (algebraMap K F ∘ c)) n = W K a n := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  have h : Submodule.span K (Set.range (algebraMap K F ∘ c)) = 1 := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.one_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.algebraMap_mem (c i)
    · have h1 : (1 : F) = (c j)⁻¹ • algebraMap K F (c j) := by
        rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hj, map_one]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [W_tmul_eq_mul, W_eq_span_range_pow (algebraMap K F ∘ c), h, one_pow, mul_one]

end Sections

/-! ### Embedding tuples and the order of metrics -/

section Order

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*}

/-- The product of an embedding tuple with a tuple without zero entries is an embedding tuple:
`a i / a i' = (a i * b j) / (a i' * b j)`. -/
theorem IsEmb.tmul [Finite ι] [Finite κ] {a : ι → F} (ha : IsEmb K a) [Nonempty κ] {b : κ → F}
    (hb : ∀ j, b j ≠ 0) : IsEmb K (tmul a b) := by
  obtain ⟨⟨i₀⟩, h1, h2⟩ := ha
  obtain ⟨j⟩ := ‹Nonempty κ›
  refine ⟨⟨(i₀, j)⟩, fun p => mul_ne_zero (h1 _) (hb _), top_le_iff.1 (h2.symm.trans_le ?_)⟩
  refine IntermediateField.adjoin.mono K _ _ ?_
  rintro _ ⟨i, i', rfl⟩
  exact ⟨(i, j), (i', j), (mul_div_mul_right _ _ (hb j)).symm⟩

/-- The products of `m ≥ 1` entries of an embedding tuple form an embedding tuple:
`a i / a i'` is the quotient of two products that differ in one factor. -/
theorem IsEmb.tpow [Finite ι] {a : ι → F} (ha : IsEmb K a) {m : ℕ} (hm : 0 < m) :
    IsEmb K (tpow a m) := by
  obtain ⟨⟨i₀⟩, h1, h2⟩ := ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h3 : ∀ (n : ℕ) (f : Fin n → ι), P0102.tpow a n f ≠ 0 := fun n f =>
    Finset.prod_ne_zero_iff.2 fun _ _ => h1 _
  refine ⟨⟨fun _ => i₀⟩, h3 _, top_le_iff.1 (h2.symm.trans_le ?_)⟩
  refine IntermediateField.adjoin.mono K _ _ ?_
  rintro _ ⟨i, i', rfl⟩
  refine ⟨Fin.cons i fun _ => i₀, Fin.cons i' fun _ => i₀, ?_⟩
  simp only [P0102.tpow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact (mul_div_mul_right _ _ (h3 m fun _ => i₀)).symm

/-- The order of the metrics is reflexive. -/
theorem Below.refl (a : ι → F) : Below K a a :=
  ⟨1, one_pos, 1, one_ne_zero, fun k s hs => by rwa [one_pow, one_mul]⟩

/-- The order of the metrics is transitive: `f ^ (k m')` maps the sections of degree `k m m'` of `a`
to sections of `b`, and `f' ^ (k m)` maps these to sections of `c`. -/
theorem Below.trans [Finite ι] [Finite κ] {μ : Type*} {a : ι → F} {b : κ → F} {c : μ → F}
    (hab : Below K a b) (hbc : Below K b c) : Below K a c := by
  obtain ⟨m, hm, f, hf, h⟩ := hab
  obtain ⟨m', hm', f', hf', h'⟩ := hbc
  refine ⟨m * m', mul_pos hm hm', f ^ m' * f' ^ m,
    mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hf'), fun k s hs => ?_⟩
  have h1 := h (k * m') s (by rwa [mul_assoc, mul_comm m' m])
  have h2 := h' (k * m) _ (by rwa [mul_assoc, mul_comm m m', ← mul_assoc])
  rw [mul_assoc k m m'] at h2
  convert h2 using 1
  ring

/-- If the metric of `a` is below the metric of `b`, then `m` times the first one is below `m`
times the second one. -/
theorem Below.tpow [Finite ι] [Finite κ] {a : ι → F} {b : κ → F} (hab : Below K a b) (m : ℕ) :
    Below K (tpow a m) (tpow b m) := by
  obtain ⟨m', hm', f, hf, h⟩ := hab
  refine ⟨m', hm', f ^ m, pow_ne_zero _ hf, fun k s hs => ?_⟩
  rw [W_tpow, ← mul_assoc] at hs ⊢
  rw [← pow_mul]
  exact h _ s hs

/-- If the metric of `a` is below the metric of `b`, then this remains true if the metric of a
tuple `c` is added to both. -/
theorem Below.tmul [Finite ι] [Finite κ] {μ : Type*} {a : ι → F} {b : κ → F} (hab : Below K a b)
    (c : μ → F) : Below K (tmul a c) (tmul b c) := by
  obtain ⟨m, hm, f, hf, h⟩ := hab
  refine ⟨m, hm, f, hf, fun k s hs => ?_⟩
  have h1 : W K (P0102.tmul a c) (k * m) ≤
      (W K (P0102.tmul b c) (k * m)).comap (LinearMap.mulLeft K (f ^ k)) := by
    rw [W_tmul_eq_mul, W_tmul_eq_mul, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
    exact Submodule.mul_mem_mul (h k x hx) hy
  exact h1 hs

end Order

/-! ### The arithmetic Hilbert function and the volume -/

open scoped Pointwise

variable {e : ℝ} {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] (H : GVFHeight e K)
  {ι κ : Type*} [Finite ι] [Finite κ]

/-- The arithmetic Hilbert function of a tuple for the maximum norm: the Plücker height of the
space of the linear forms on the sections of degree `n`, in the coordinates given by the values
at the monomials. -/
def secHeight (a : ι → F) (n : ℕ) : ℝ := H.pl (tupleIdeal K a (Empty.elim : Empty → F)) n 0

/-- The volume of a tuple: the upper limit of `N! * secHeight a n / n ^ N` for `N = d + 1`. -/
def vol (a : ι → F) : ℝ :=
  limsup (fun n : ℕ => (dimF K F + 1).factorial * secHeight H a n / (n : ℝ) ^ (dimF K F + 1))
    atTop

/-- The arithmetic Hilbert function is not negative. -/
theorem secHeight_nonneg (a : ι → F) (n : ℕ) : 0 ≤ secHeight H a n :=
  H.pl_nonneg (tupleIdeal K a (Empty.elim : Empty → F)) n 0

/-- The arithmetic Hilbert function in terms of the products of `n` entries of `a`: the Plücker
height of the space of the tuples of the values of the `K`-linear forms on `F` at these
products. -/
theorem secHeight_eq_subHeight (a : ι → F) (n : ℕ) :
    secHeight H a n = H.subHeight (formValues K (tpow a n)) := by
  rw [secHeight, GVFHeight.pl, dual_tupleIdeal]
  refine H.subHeight_formValues_congr ?_
  rw [range_monVal, range_tpow_eq_pow, pow_zero, mul_one]

/-- The arithmetic Hilbert function depends only on the set of the entries of the tuple: it does
not change if the entries are numbered in another way or repeated. -/
theorem secHeight_eq_of_range_eq {a : ι → F} {b : κ → F} (h : Set.range a = Set.range b) (n : ℕ) :
    secHeight H a n = secHeight H b n := by
  rw [secHeight_eq_subHeight, secHeight_eq_subHeight]
  exact H.subHeight_formValues_congr (by rw [range_tpow_eq_pow, range_tpow_eq_pow, h])

/-! ### Comparison of the Hilbert functions -/

/-- In the bidegrees `(n, 0)` the Hilbert function of the ideal of `(a, b)` is the one of `a`. -/
theorem rk_tupleIdeal_zero (a : ι → F) (b : κ → F) (n : ℕ) :
    rk (tupleIdeal K a b) n 0 = secRank K a n := by
  rw [rk, dual_tupleIdeal, finrank_formValues, range_monVal, pow_zero, mul_one,
    ← range_tpow_eq_pow, secRank, W]

/-- In the bidegrees `(n, n)` the Hilbert function of the ideal of `(a, b)` is the one of the
tuple of the products. -/
theorem rk_tupleIdeal_diag (a : ι → F) (b : κ → F) (n : ℕ) :
    rk (tupleIdeal K a b) n n = secRank K (tmul a b) n := by
  rw [rk, dual_tupleIdeal, finrank_formValues, range_monVal, ← mul_pow, ← range_tmul_eq_mul,
    ← range_tpow_eq_pow, secRank, W]

/-- In the bidegrees `(n, n)` the arithmetic Hilbert function of the ideal of `(a, b)` is the one
of the tuple of the products: the two coordinate spaces differ by repeated coordinates. -/
theorem pl_tupleIdeal_diag (a : ι → F) (b : κ → F) (n : ℕ) :
    H.pl (tupleIdeal K a b) n n = secHeight H (tmul a b) n := by
  rw [secHeight_eq_subHeight, GVFHeight.pl, dual_tupleIdeal]
  refine H.subHeight_formValues_congr ?_
  rw [range_monVal, range_tpow_eq_pow, range_tmul_eq_mul, mul_pow]

/-! ### Powers, products with constants, monotonicity -/

/-- The arithmetic Hilbert function of `tpow a m` at `n` is the one of `a` at `m n`. -/
theorem secHeight_tpow (a : ι → F) (m n : ℕ) :
    secHeight H (tpow a m) n = secHeight H a (m * n) := by
  rw [secHeight_eq_subHeight, secHeight_eq_subHeight]
  refine H.subHeight_formValues_congr ?_
  rw [range_tpow_eq_pow, range_tpow_eq_pow, range_tpow_eq_pow, pow_mul]

omit [Finite ι] in
/-- An entry of `a` times a product of `n` entries is a product of `n + 1` entries. -/
private theorem range_mul_tpow_subset (a : ι → F) (i : ι) (n : ℕ) :
    Set.range (fun f => a i * tpow a n f) ⊆ Set.range (tpow a (n + 1)) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨Fin.cons i f, by simp [tpow, Fin.prod_univ_succ]⟩

/-- The Hilbert function is nondecreasing: the multiplication by an entry of `a` embeds the
sections of degree `n` into those of degree `n + 1`. -/
theorem secRank_mono {a : ι → F} {i : ι} (hi : a i ≠ 0) : Monotone (secRank K a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have : FiniteDimensional K (W K a (n + 1)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  rw [secRank, W, ← finrank_formValues, ← formValues_const_mul hi, finrank_formValues]
  exact Submodule.finrank_mono (Submodule.span_mono (range_mul_tpow_subset a i n))

/-- The arithmetic Hilbert function is nondecreasing: the multiplication by an entry of `a`
embeds the sections of degree `n` into those of degree `n + 1`, and on the linear forms this is a
projection to a set of coordinates. -/
theorem secHeight_mono {a : ι → F} {i : ι} (hi : a i ≠ 0) : Monotone (secHeight H a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [secHeight_eq_subHeight, secHeight_eq_subHeight, ← formValues_const_mul hi]
  exact H.subHeight_formValues_le (range_mul_tpow_subset a i n)

/-- The arithmetic Hilbert function of the product with a constant tuple `c`:
`h_{a ⊗ c}(n) = h_a(n) + n * dim W_n * h(c)`. -/
theorem secHeight_tmul_const (a : ι → F) {c : κ → K} (hc : c ≠ 0) (n : ℕ) :
    secHeight H (tmul a (algebraMap K F ∘ c)) n =
      secHeight H a n + n * secRank K a n * H.height c := by
  have h1 : tpow c n ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    exact Function.ne_iff.2 ⟨fun _ => j, Finset.prod_ne_zero_iff.2 fun _ _ => hj⟩
  have h2 : tpow (algebraMap K F ∘ c) n = algebraMap K F ∘ tpow c n :=
    funext fun f => (map_prod (algebraMap K F) _ _).symm
  have h3 : Set.range (tpow (tmul a (algebraMap K F ∘ c)) n) =
      Set.range (tmul (tpow a n) (algebraMap K F ∘ tpow c n)) := by
    rw [← h2, range_tpow_eq_pow, range_tmul_eq_mul, range_tmul_eq_mul, range_tpow_eq_pow,
      range_tpow_eq_pow, mul_pow]
  have h4 : H.height (tpow c n) = n * H.height c := H.height_prod_pi hc n
  rw [secHeight_eq_subHeight, H.subHeight_formValues_congr h3, formValues_tmul_algebraMap,
    H.subHeight_map_mulRight _ h1, finrank_formValues, secHeight_eq_subHeight, h4, secRank, W]
  ring

end P0102
