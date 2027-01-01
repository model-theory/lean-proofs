module

public import Formalized.P0102.NumberField.Tower
public import Formalized.P0102.NumberField.Twist
public import Formalized.P0102.NumberField.Local

/-!
# The first absolute minimum of a Hermitian adelic bundle, and all minima from the first one

## The bound for the first minimum

Let `K` be a number field and `A` an invertible matrix of size `r ≥ 1` over the adeles of `K`. In
the language of É. Gaudron and G. Rémond (*Minima, pentes et algèbre tensorielle*, Israel J. Math.
195 (2013), 565–591, Définition 2.1) the pair `(K ^ r, A)` is a Hermitian adelic bundle, and every
such bundle has this form for a basis of its vector space. For a vector `y` with coordinates in a
finite extension `L` of `K` their height (Section 2.2) is `Matrix.adelicHeight A y`, the product of
the norms of `A y` over the places of `L`, with the weights of the absolute height: the Euclidean
norm at the infinite places, and the maximum norm at the finite places. The slope `μ` of the bundle
(Section 2.3) is given by `exp (-μ) = |det A| ^ (1 / (r [K : ℚ]))` with the idele norm.

`P0102.FirstMinimum` is the following statement: for every `ε > 0` there is a nonzero vector over a
finite extension of `K` whose height is at most `exp ε * √r * exp (-μ)`. This is the absolute Siegel
lemma in the form of Gaudron and Rémond, Théorème 1.1: the first absolute minimum, that is, the
infimum of the heights of the nonzero vectors over the finite extensions of `K`, is at most
`√r exp (-μ_max)`, and the maximal slope `μ_max` is at least `μ`. (See also Théorème 3.1 and Lemme
3.2, where the constant is `exp ((1/2 + 1/3 + ⋯ + 1/r) / 2) ≤ √r`.) They deduce it from the theorem
of successive minima of S. Zhang (*Positive line bundles on arithmetic varieties*, J. Amer. Math.
Soc. 8 (1995), Theorem 5.2), applied to the projective space of the bundle.

`P0102.FirstMinimum` is a proposition and not a theorem. It is not proved here. It is the only
hypothesis of the main theorems in `Formalized.P0102`. It rests on definitions of Mathlib and of
TauCeti: the ring of adeles, `Matrix.adelicHeight` (`TauCeti.NumberTheory.Height.Adelic.Basic`) and
the idele norm (`TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic`).

## All minima

The main result is `P0102.FirstMinimum.exists_basis`: under this hypothesis there is a basis
`y_1, …, y_r` over a finite extension of `K` whose heights have a product of at most `√r ^ r` times
the height of the bundle, up to a factor that is arbitrarily close to `1`.

The proof. Let `Ω` be an algebraic closure of `K`. Choose `y_1, …, y_r` in `Ω ^ r` one after the
other: `N_j` is the infimum of the heights of the vectors outside the span of `y_1, …, y_(j-1)`, and
`y_j` is such a vector of height at most `exp ε N_j`. The numbers `N_j` are positive and
nondecreasing. Over a number field `E` that contains the coordinates of the `y_j`, twist the bundle
along this basis with the weights `log N_j` (`P0102.exists_twist`). If the last nonzero coefficient
of a vector `x ≠ 0` in the basis is the `k`-th one, then `x` is outside the span of
`y_1, …, y_(k-1)`, so its height is at least `N_k`, and its height for the twisted bundle is at
least `1`. The bound for the first minimum of the twisted bundle, whose height is the height of the
bundle divided by the product of the `N_j`, gives the bound for this product.
-/

@[expose] public section

open IsDedekindDomain Module NumberField TauCeti
open scoped Matrix

namespace P0102

/-- The bound of Zhang for the first absolute minimum of a Hermitian adelic bundle, with the
constant `√r` (Gaudron and Rémond, *Minima, pentes et algèbre tensorielle*, Théorème 1.1): there is
a nonzero vector over a finite extension whose height is at most `exp ε * √r * H ^ (1 / r)`, where
`H` is the height of the bundle.

Here the height of a vector is `Matrix.adelicHeight`: Euclidean norms at the infinite places,
maximum norms at the finite places, and the weights of the absolute height. The height of the
bundle is `H = |det A| ^ (1 / [K : ℚ])` with the idele norm; it is the exponential of minus the
Arakelov degree. For `K = ℚ` the bundle is a lattice and `H` is its covolume, and then `L = ℚ` is
enough by the theorem of Minkowski. -/
def FirstMinimum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ), 1 ≤ r →
    ∀ (A : GL (Fin r) (AdeleRing (𝓞 K) K)) (ε : ℝ), 0 < ε →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (y : Fin r → L), y ≠ 0 ∧
        Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) y ≤
          Real.exp ε * √(r : ℝ) *
            (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ^
              (((r : ℝ) * finrank ℚ K)⁻¹)

/-- In rank `1` the bound for the first minimum holds, with equality up to the factor `exp ε`: all
nonzero vectors have the height of the bundle. This checks the normalisations at all places and
the exponent `1 / [K : ℚ]` in `P0102.FirstMinimum`. The exponent `1 / r` is the one for which both
sides are multiplied by `c` when `A` is multiplied by `c > 0` at the infinite places. -/
theorem firstMinimum_rank_one {K : Type} [Field K] [NumberField K]
    (A : GL (Fin 1) (AdeleRing (𝓞 K) K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (y : Fin 1 → L), y ≠ 0 ∧
      Matrix.adelicHeight (A : Matrix (Fin 1) (Fin 1) (AdeleRing (𝓞 K) K)) y ≤
        Real.exp ε * √((1 : ℕ) : ℝ) *
          (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ^
            ((((1 : ℕ) : ℝ) * finrank ℚ K)⁻¹) := by
  refine ⟨K, inferInstance, inferInstance, inferInstance, 1, one_ne_zero, ?_⟩
  have h := Matrix.GeneralLinearGroup.adelicHeight_of_unique (L := K) A (y := 1) one_ne_zero
  rw [Nat.cast_one, Real.sqrt_one, mul_one, one_mul]
  exact h.le.trans (le_mul_of_one_le_left (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    (Real.one_le_exp hε.le))

/-- The bound for the first minimum, for the vectors with coordinates in an algebraically closed
algebraic extension `Ω` of `K`. -/
theorem FirstMinimum.exists_algHeight_le (hFM : FirstMinimum) {K : Type} [Field K]
    [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    {r : ℕ} (hr : 1 ≤ r) (A : GL (Fin r) (AdeleRing (𝓞 K) K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin r → Ω, x ≠ 0 ∧
      algHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) x ≤
        Real.exp ε * √(r : ℝ) *
          (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ^
            (((r : ℝ) * finrank ℚ K)⁻¹) := by
  obtain ⟨L, _, _, _, y, hy, hle⟩ := hFM K r hr A ε hε
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let σ : L →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨σ ∘ y, fun h => hy <| funext fun i => ?_, by rwa [algHeight_comp_algHom]⟩
  have h1 := congrFun h i
  simpa using h1

/-- The heights of the nonzero vectors with coordinates in `Ω` have a positive lower bound. -/
theorem exists_pos_le_algHeight {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {r : ℕ} (A : GL (Fin r) (AdeleRing (𝓞 K) K)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin r → Ω, x ≠ 0 →
      c ≤ algHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) x := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_adelicHeight A
  refine ⟨c, hc, fun x hx => h _ _ fun h0 => hx <| funext fun i => ?_⟩
  exact congrArg Subtype.val (congrFun h0 i)

/-- The twist of a bundle (`P0102.exists_twist`), for the vectors with coordinates in an algebraic
extension `Ω` of `K`. -/
theorem exists_twist_alg {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {r : ℕ} (A : GL (Fin r) (AdeleRing (𝓞 K) K))
    (G : GL (Fin r) K) (l : Fin r → ℝ) (hl : Monotone l) :
    ∃ A' : GL (Fin r) (AdeleRing (𝓞 K) K),
      (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A') : ℝ) =
        Real.exp (-(finrank ℚ K * ∑ j, l j)) *
          (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ∧
      ∀ (c : Fin r → Ω) (k : Fin r), c k ≠ 0 → (∀ j, k < j → c j = 0) →
        Real.exp (-l k) * algHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K))
            ((G : Matrix (Fin r) (Fin r) K).map (algebraMap K Ω) *ᵥ c) ≤
          algHeight (A' : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K))
            ((G : Matrix (Fin r) (Fin r) K).map (algebraMap K Ω) *ᵥ c) := by
  obtain ⟨A', h1, h2⟩ := exists_twist A G l hl
  refine ⟨A', h1, fun c k hk hlast => ?_⟩
  obtain ⟨E, _, c', rfl⟩ := exists_intermediateField (K := K) c
  have h3 : (G : Matrix (Fin r) (Fin r) K).map (algebraMap K Ω) *ᵥ (fun i => (c' i : Ω)) =
      E.val ∘ ((G : Matrix (Fin r) (Fin r) K).map (algebraMap K E) *ᵥ c') := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [h3, algHeight_comp_algHom, algHeight_comp_algHom]
  exact h2 E c' k (fun h0 => hk (congrArg Subtype.val h0)) fun j hj => Subtype.ext (hlast j hj)

/-- A greedy choice of a basis for a function `h` on a vector space of dimension `r` whose values
at the nonzero vectors are at least `c > 0`: the vector `y j` has, up to the factor `δ > 1`, the
smallest value of `h` outside the span of the vectors before it. -/
theorem exists_greedy {Ω : Type*} [Field Ω] {r : ℕ} (h : (Fin r → Ω) → ℝ) {c : ℝ} (hc : 0 < c)
    (hh : ∀ x, x ≠ 0 → c ≤ h x) {δ : ℝ} (hδ : 1 < δ) :
    ∃ (y : Fin r → Fin r → Ω) (N : Fin r → ℝ), LinearIndependent Ω y ∧ (∀ j, 0 < N j) ∧
      Monotone N ∧ (∀ j, h (y j) ≤ δ * N j) ∧
      ∀ (j : Fin r) (x : Fin r → Ω), x ∉ Submodule.span Ω (y '' {i | i < j}) → N j ≤ h x := by
  -- `m W` is the infimum of `h` outside the subspace `W`
  let m : Submodule Ω (Fin r → Ω) → ℝ := fun W => sInf (h '' {x | x ∉ W})
  let W : (ℕ → Fin r → Ω) → ℕ → Submodule Ω (Fin r → Ω) := fun y j =>
    Submodule.span Ω (Set.range fun i : Fin j => y i)
  have hbdd (V : Submodule Ω (Fin r → Ω)) : BddBelow (h '' {x | x ∉ V}) :=
    ⟨c, by
      rintro _ ⟨x, hx, rfl⟩
      exact hh x fun h0 => hx (h0 ▸ V.zero_mem)⟩
  have hne (V : Submodule Ω (Fin r → Ω)) (hV : V ≠ ⊤) : (h '' {x | x ∉ V}).Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ V := by
      by_contra h0
      exact hV (eq_top_iff.2 fun x _ => not_not.1 fun hx => h0 ⟨x, hx⟩)
    exact ⟨h x, x, hx, rfl⟩
  have hcm (V : Submodule Ω (Fin r → Ω)) (hV : V ≠ ⊤) : c ≤ m V :=
    le_csInf (hne V hV) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hh x fun h0 => hx (h0 ▸ V.zero_mem))
  have hmle (V : Submodule Ω (Fin r → Ω)) (x : Fin r → Ω) (hx : x ∉ V) : m V ≤ h x :=
    csInf_le (hbdd V) ⟨x, hx, rfl⟩
  have hWtop (y : ℕ → Fin r → Ω) (j : ℕ) (hj : j < r) : W y j ≠ ⊤ := fun h0 => by
    have h1 := finrank_range_le_card (R := Ω) (fun i : Fin j => y i)
    rw [Set.finrank, show Submodule.span Ω (Set.range fun i : Fin j => y i) = ⊤ from h0,
      finrank_top, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  have hWmono (y : ℕ → Fin r → Ω) {i j : ℕ} (hij : i ≤ j) : W y i ≤ W y j :=
    Submodule.span_mono (by
      rintro _ ⟨a, rfl⟩
      exact ⟨Fin.castLE hij a, rfl⟩)
  have key : ∀ n : ℕ, n ≤ r → ∃ y : ℕ → Fin r → Ω,
      LinearIndependent Ω (fun i : Fin n => y i) ∧ ∀ j, j < n → h (y j) ≤ δ * m (W y j) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ => 0, linearIndependent_empty_type, fun j hj => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨y, hy, hyN⟩ := ih (by omega)
      have htop := hWtop y n (by omega)
      have hpos : 0 < m (W y n) := hc.trans_le (hcm _ htop)
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne _ htop)
        (lt_mul_of_one_lt_left hpos hδ)
      have hW (j : ℕ) (hj : j ≤ n) : W (Function.update y n x) j = W y j := by
        have : (fun i : Fin j => Function.update y n x i) = fun i : Fin j => y i :=
          funext fun i => Function.update_of_ne (by omega) _ _
        simp only [W, this]
      refine ⟨Function.update y n x, linearIndependent_finSucc'.2 ⟨?_, ?_⟩, fun j hj => ?_⟩
      · have : Fin.init (fun i : Fin (n + 1) => Function.update y n x i) = fun i : Fin n => y i :=
          funext fun i => Function.update_of_ne (Nat.ne_of_lt i.2) _ _
        rw [this]
        exact hy
      · have : Fin.init (fun i : Fin (n + 1) => Function.update y n x i) = fun i : Fin n => y i :=
          funext fun i => Function.update_of_ne (Nat.ne_of_lt i.2) _ _
        rw [this]
        simpa using hx
      · rw [hW j (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne hj.ne]
          exact hyN j hj
        · rw [Function.update_self]
          exact hlt.le
  obtain ⟨y, hy, hyN⟩ := key r le_rfl
  have himage (j : Fin r) : (fun i : Fin r => y i) '' {i | i < j} =
      Set.range fun i : Fin j => y i := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, i.2.trans j.2⟩, i.2, rfl⟩
  refine ⟨fun i => y i, fun j => m (W y j), hy, fun j => hc.trans_le (hcm _ (hWtop y j j.2)),
    fun i j hij => ?_, fun j => hyN j j.2, fun j x hx => ?_⟩
  · refine le_csInf (hne _ (hWtop y j j.2)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmle _ x fun h0 => hx (hWmono y hij h0)
  · rw [himage] at hx
    exact hmle _ x hx

/-- A nonzero vector is a linear combination of a basis `y` with a last nonzero coefficient, at
the place `k`, and then it is not in the span of the vectors of the basis before `y k`. -/
theorem exists_last_coeff {Ω : Type*} [Field Ω] {r : ℕ} {y : Fin r → Fin r → Ω}
    (hy : LinearIndependent Ω y) {x : Fin r → Ω} (hx : x ≠ 0) :
    ∃ (c : Fin r → Ω) (k : Fin r), x = (Matrix.of fun i j => y j i) *ᵥ c ∧ c k ≠ 0 ∧
      (∀ j, k < j → c j = 0) ∧ x ∉ Submodule.span Ω (y '' {i | i < k}) := by
  let b : Basis (Fin r) Ω (Fin r → Ω) := basisOfLinearIndependentOfCardEqFinrank' y hy (by simp)
  have hb : ⇑b = y := Basis.coe_mk _ _
  have hsum : x = ∑ j, b.repr x j • y j := by
    conv_lhs => rw [← b.sum_repr x, hb]
  have hsupp : (b.repr x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hx (b.repr.map_eq_zero_iff.1 h0)
  refine ⟨fun j => b.repr x j, (b.repr x).support.max' hsupp, ?_, ?_, fun j hj => ?_,
    fun hmem => ?_⟩
  · conv_lhs => rw [hsum]
    funext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ hsupp)
  · by_contra h0
    exact absurd (Finset.le_max' _ j (Finsupp.mem_support_iff.2 h0)) (not_le.2 hj)
  · obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination Ω).1 hmem
    have h1 : b.repr x = l := by
      rw [← hlx, ← hb, b.repr_linearCombination]
    have h2 : l ((b.repr x).support.max' hsupp) ≠ 0 := by
      rw [← h1]
      exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ hsupp)
    have h3 : (b.repr x).support.max' hsupp ∈ {i | i < (b.repr x).support.max' hsupp} :=
      (Finsupp.mem_supported Ω l).1 hl (Finsupp.mem_support_iff.2 h2)
    exact lt_irrefl _ (Set.mem_ofPred.1 h3)

/-- The computation with real numbers at the end of the proof of
`P0102.FirstMinimum.exists_basis`. -/
theorem prod_le_of_one_le {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) {N : Fin r → ℝ}
    (hN : ∀ j, 0 < N j) {M ε : ℝ} (hM : 0 < M)
    (h : 1 ≤ Real.exp ε * √(r : ℝ) *
      (Real.exp (-(d * ∑ j, Real.log (N j))) * M) ^ (((r : ℝ) * d)⁻¹)) :
    ∏ j, N j ≤ Real.exp (r * ε) * √(r : ℝ) ^ r * M ^ ((d : ℝ)⁻¹) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr0
  have hM' : 0 < M ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hM _
  have hE : 0 < Real.exp (-(d * ∑ j, Real.log (N j))) * M := mul_pos (Real.exp_pos _) hM
  have h1 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul (mul_pos (Real.exp_pos _) hs).ne'
    (Real.rpow_pos_of_pos hE _).ne', Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp,
    Real.log_rpow hE, Real.log_mul (Real.exp_pos _).ne' hM.ne', Real.log_exp] at h1
  rw [← Real.log_le_log_iff (Finset.prod_pos fun j _ => hN j)
    (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hs r)) hM'),
    Real.log_prod (fun j _ => (hN j).ne'),
    Real.log_mul (mul_pos (Real.exp_pos _) (pow_pos hs r)).ne' hM'.ne',
    Real.log_mul (Real.exp_pos _).ne' (pow_pos hs r).ne', Real.log_exp, Real.log_pow,
    Real.log_rpow hM]
  have h2 : (r : ℝ) * (((r : ℝ) * d)⁻¹ * (-(d * ∑ j, Real.log (N j)) + Real.log M)) =
      -(∑ j, Real.log (N j)) + (d : ℝ)⁻¹ * Real.log M := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hr0.le
  rw [mul_zero, mul_add, mul_add, h2] at h3
  linarith

/-- If the first absolute minimum satisfies the bound of Zhang, then every Hermitian adelic bundle
of rank `r` has a basis over a finite extension whose heights have a product of at most
`exp ε * √r ^ r` times the height of the bundle. -/
theorem FirstMinimum.exists_basis (hFM : FirstMinimum) {K : Type} [Field K] [NumberField K]
    {r : ℕ} (hr : 1 ≤ r) (A : GL (Fin r) (AdeleRing (𝓞 K) K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (y : Fin r → Fin r → L),
      LinearIndependent L y ∧
      ∏ j, Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) (y j) ≤
        Real.exp ε * √(r : ℝ) ^ r *
          (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ^
            ((finrank ℚ K : ℝ)⁻¹) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  obtain ⟨c, hc, hcA⟩ := exists_pos_le_algHeight (Ω := AlgebraicClosure K) A
  have hδ : 1 < Real.exp (ε / (2 * r)) := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨y, N, hy, hN, hNmono, hyN, hmin⟩ := exists_greedy
    (fun x : Fin r → AlgebraicClosure K =>
      algHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) x) hc hcA hδ
  obtain ⟨E, _, z, hz⟩ := exists_intermediateField (K := K)
    (fun p : Fin r × Fin r => y p.1 p.2)
  let y' : Fin r → Fin r → E := fun j i => z (j, i)
  have hyy' (j : Fin r) : y j = E.val ∘ y' j := funext fun i => congrFun hz (j, i)
  have hmap : Matrix.of y = (algebraMap E (AlgebraicClosure K)).mapMatrix (Matrix.of y') :=
    Matrix.ext fun j i => congrFun hz (j, i)
  have hdet : (Matrix.of y').transpose.det ≠ 0 := by
    have h1 : (Matrix.of y).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hy)).ne_zero
    rw [hmap, ← RingHom.map_det] at h1
    rw [Matrix.det_transpose]
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hy' : LinearIndependent E y' := Matrix.linearIndependent_row_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [Matrix.det_transpose] at hdet
      exact isUnit_iff_ne_zero.2 hdet))
  let G : GL (Fin r) E := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hG : (G : Matrix (Fin r) (Fin r) E).map (algebraMap E (AlgebraicClosure K)) =
      Matrix.of fun i j => y j i := Matrix.ext fun i j => (congrFun hz (j, i)).symm
  have hl : Monotone fun j => Real.log (N j) := fun i j hij =>
    Real.log_le_log (hN i) (hNmono hij)
  obtain ⟨A', hA'1, hA'2⟩ := exists_twist_alg (Ω := AlgebraicClosure K) (baseChange E A) G _ hl
  obtain ⟨x, hx, hxle⟩ := hFM.exists_algHeight_le (Ω := AlgebraicClosure K) hr A'
    (ε := ε / (2 * r)) (by positivity)
  obtain ⟨c', k, hxc, hk, hlast, hnot⟩ := exists_last_coeff hy hx
  have h1 : 1 ≤ algHeight (A' : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 E) E)) x := by
    have h2 := hA'2 c' k hk hlast
    rw [hG, ← hxc, algHeight_baseChange, Real.exp_neg, Real.exp_log (hN k)] at h2
    refine le_trans ?_ h2
    rw [← inv_mul_cancel₀ (hN k).ne']
    exact mul_le_mul_of_nonneg_left (hmin k x hnot) (inv_nonneg.2 (hN k).le)
  rw [hA'1] at hxle
  have h3 := prod_le_of_one_le hr (Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := E))) hN
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))) (h1.trans hxle)
  rw [ideleNorm_det_baseChange] at h3
  refine ⟨E, inferInstance, inferInstance, inferInstance, y', hy', ?_⟩
  have h4 (j : Fin r) : Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K))
      (y' j) = algHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) (y j) := by
    rw [hyy', algHeight_comp_algHom]
  have h5 : ∏ j, Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) (y' j) ≤
      ∏ j, Real.exp (ε / (2 * r)) * N j :=
    Finset.prod_le_prod₀ (fun j _ => Matrix.adelicHeight_nonneg _ _) fun j _ => by
      rw [h4]
      exact hyN j
  have h6 : Real.exp (ε / (2 * r)) ^ r = Real.exp (ε / 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  have h7 : Real.exp (r * (ε / (2 * r))) = Real.exp (ε / 2) := by
    congr 1
    field_simp
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h6] at h5
  rw [h7] at h3
  refine h5.trans ((mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_halves]

end P0102
