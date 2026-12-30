module

public import Formalized.P0102.V4.MatrixLemma
public import Formalized.P0102.V4.Plucker
public import Formalized.P0102.Polynomial
public import Formalized.P0102.HeightDensity
public import Mathlib.Algebra.BigOperators.Field

/-!
# One upper bound suffices

Let `K` be an algebraically closed globally valued field with an element of positive height. If
`K` satisfies property (U), and if every globally valued field embeds into an algebraically closed
one with finite defects, then `K` is existentially closed. This is Proposition 3.7 of the paper
on P0102. The second condition is a theorem
(`P0102.GVFHeight.exists_extension_finiteDefects` in `Formalized.P0102.Extensions.Main`). In the
paper it is Proposition 2.10, which rests on the existential closedness of the standard fields.

Let `z` be a solution, in an extension `L`, of a finite system of conditions over `K`, and let
`a_j` be the tuples whose heights occur in the system. We enlarge `L` so that its defects are
finite, choose tuples `c_j = (γ_j, 1)` over `K` with `h(c_j)` close to `h(a_j)`, and take the
matrices `M_j` of `P0102.GVFHeight.exists_matrices` for the pairs `(a_j, c_j)`. Property (U) is
applied once, to the tuple of all products of the entries of the tuples `a_j^[n]` and of the
squares of the entries of the `M_j`, at the point that consists of `z`, of the entries of the
matrices and of the scalars `λ_j`. At the point `x` over `K` that it gives, the inequality
`P0102.GVFHeight.height_sub_height_le` bounds the heights `h(a_j(x))` from below, and the upper
bound for the height of the one tuple bounds them from above.
-/

@[expose] public section

open FirstOrder GaugedLogic MvPolynomial

universe w

namespace P0102

/-- A homomorphism of rings maps the monomial vector of a tuple to the monomial vector of the
image of the tuple. -/
theorem map_monomialVec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (a : Fin (m + 1) → R) (k N : ℕ) (o : Option (Fin m × Fin k)) :
    φ (monomialVec a k N o) = monomialVec (fun i => φ (a i)) k N o := by
  rcases o with _ | ⟨i, j⟩ <;> simp [monomialVec]

/-- The estimate at the end of the proof of Proposition 3.7: the numbers `ξ'_j` are close to the
numbers `ξ_j`, if `η_j - ξ'_j ≤ u'_j`, if the numbers `u_j` are small, and if the sum of the
numbers `ξ'_j + 2 u'_j` is almost at most the sum of the numbers `ξ_j + 2 u_j`. Here `u_j` is
`(μ_j + R) / n`. -/
theorem abs_sub_lt_of_sum_lt {p : ℕ} (ξ ξ' η μ μ' : Fin p → ℝ) {n R δ : ℝ} (hn : 1 ≤ n)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hη : ∀ j, η j ∈ Set.Ioo (ξ j) (ξ j + δ))
    (hu : ∀ j, (μ j + R) / n < max (η j - ξ j) 0 + δ) (hlow : ∀ j, η j - ξ' j ≤ (μ' j + R) / n)
    (hμ' : ∀ j, 0 ≤ μ' j) (hlt : ∑ j, (n * ξ' j + 2 * μ' j) < ∑ j, (n * ξ j + 2 * μ j) + δ)
    (j₀ : Fin p) : |ξ' j₀ - ξ j₀| < (3 * p + 2) * δ := by
  have hn0 : 0 < n := one_pos.trans_le hn
  -- the numbers `t_j = ξ'_j - η_j + 2 u'_j` and `s_j = ξ_j - η_j + 2 u_j`
  have h1 (j : Fin p) : |ξ' j - η j| ≤ ξ' j - η j + 2 * ((μ' j + R) / n) := by
    have h := hlow j
    have h' : 0 ≤ (μ' j + R) / n := div_nonneg (add_nonneg (hμ' j) hR) hn0.le
    rw [abs_le]
    constructor <;> linarith
  have h2 (j : Fin p) : ξ j - η j + 2 * ((μ j + R) / n) ≤ 3 * δ := by
    have h := hu j
    rw [max_eq_left (sub_nonneg.2 (hη j).1.le)] at h
    linarith [(hη j).2]
  have h3 (ζ ν : Fin p → ℝ) : ∑ j, (ζ j - η j + 2 * ((ν j + R) / n)) =
      (∑ j, (n * ζ j + 2 * ν j)) / n + ∑ j, (2 * R / n - η j) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  have h4 : ∑ j, (ξ' j - η j + 2 * ((μ' j + R) / n)) <
      ∑ j, (ξ j - η j + 2 * ((μ j + R) / n)) + δ := by
    rw [h3, h3]
    have h := div_lt_div_of_pos_right hlt hn0
    rw [add_div] at h
    have h' : δ / n ≤ δ := div_le_self hδ.le hn
    linarith
  have h5 : ∑ j, (ξ j - η j + 2 * ((μ j + R) / n)) ≤ p * (3 * δ) := by
    refine (Finset.sum_le_sum fun j _ => h2 j).trans_eq ?_
    simp
  have h6 : |ξ' j₀ - η j₀| ≤ ∑ j, (ξ' j - η j + 2 * ((μ' j + R) / n)) :=
    (h1 j₀).trans (Finset.single_le_sum (f := fun j => ξ' j - η j + 2 * ((μ' j + R) / n))
      (fun j _ => (abs_nonneg _).trans (h1 j)) (Finset.mem_univ j₀))
  have h7 : |ξ' j₀ - ξ j₀| ≤ |ξ' j₀ - η j₀| + |η j₀ - ξ j₀| := abs_sub_le _ _ _
  have h8 : |η j₀ - ξ j₀| < δ := by
    rw [abs_lt]
    constructor <;> linarith [(hη j₀).1, (hη j₀).2]
  linarith

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K}

/-- Property (U) for tuples and families of polynomials that are indexed by arbitrary finite
types. -/
theorem PropertyU.finite (hU : H.PropertyU) {σ ι : Type*} [Finite σ] [Finite ι] {L : Type w}
    [Field L] (H' : GVFHeight e L) (f : K →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) (z : σ → L)
    (B : ι → MvPolynomial σ K) (g : MvPolynomial σ K) {ε : ℝ} (hε : 0 < ε)
    (hg : g.eval₂ f z ≠ 0) (hB : ∃ i, (B i).eval₂ f z ≠ 0) :
    ∃ x : σ → K, (∀ p : MvPolynomial σ K, p.eval₂ f z = 0 → p.eval x = 0) ∧ g.eval x ≠ 0 ∧
      H.height (fun i => (B i).eval x) < H'.height (fun i => (B i).eval₂ f z) + ε := by
  let es := Finite.equivFin σ
  let ei := (Finite.equivFin ι).symm
  have h1 (p : MvPolynomial σ K) : (rename es p).eval₂ f (z ∘ es.symm) = p.eval₂ f z := by
    rw [eval₂_rename]
    exact congrArg (fun y => p.eval₂ f y) (funext fun i => congrArg z (es.symm_apply_apply i))
  obtain ⟨i₀, hi₀⟩ := hB
  obtain ⟨x, hx, hgx, -, hlt⟩ := hU L H' f hf _ _ (z ∘ es.symm) (fun i => rename es (B (ei i)))
    (rename es g) ε hε (by rwa [h1]) ⟨ei.symm i₀, by rwa [h1, ei.apply_symm_apply]⟩
  have h2 (p : MvPolynomial σ K) : (rename es p).eval x = p.eval (x ∘ es) := eval_rename _ _ _
  refine ⟨x ∘ es, fun p hp => ?_, by rwa [← h2], ?_⟩
  · rw [← h2]
    exact hx _ ((h1 p).trans hp)
  · simp only [h1, h2] at hlt
    rw [← H.height_comp_equiv ei, ← H'.height_comp_equiv ei]
    exact hlt

/-- A matrix that maps a vector to a nonzero vector is not zero. -/
theorem matrix_ne_zero_of_mulVec {ι κ : Type*} [Fintype κ] {M : Matrix ι κ K} {b : κ → K}
    {c : ι → K} {lam : K} {n : ℕ} (hM : M.mulVec b = fun i => lam * c i ^ n) (hlam : lam ≠ 0)
    {i : ι} (hi : c i ≠ 0) : M ≠ 0 := by
  rintro rfl
  have h := congrFun hM i
  rw [Matrix.zero_mulVec] at h
  exact mul_ne_zero hlam (pow_ne_zero n hi) h.symm

omit H in
/-- The tuple of the powers of the entries of a nonzero tuple is not zero. -/
theorem pow_tuple_ne_zero {μ : Type*} {y : μ → K} (hy : y ≠ 0) (d : ℕ) :
    (fun i => y i ^ d) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨i, pow_ne_zero d hi⟩

/-- The height of the tuple of all products of the entries of tuples `a_j ^ [n]` and of the
squares of the entries of matrices `M_j`. -/
theorem height_prod_pow_mul_sq (H : GVFHeight e K) {p : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    {a : Fin p → ι → K} (ha : ∀ j, a j ≠ 0) {M : Fin p → κ → K} (hM : ∀ j, M j ≠ 0) (n : ℕ) :
    H.height (fun φ : Fin p → ι × κ => ∏ j, a j (φ j).1 ^ n * M j (φ j).2 ^ 2) =
      ∑ j, (n * H.height (a j) + 2 * H.height (M j)) := by
  have h1 (j : Fin p) : H.height (fun t : ι × κ => a j t.1 ^ n * M j t.2 ^ 2) =
      n * H.height (a j) + 2 * H.height (M j) := by
    rw [H.height_prod (pow_tuple_ne_zero (ha j) n) (pow_tuple_ne_zero (hM j) 2),
      H.height_pow (ha j), H.height_pow (hM j)]
    norm_num
  rw [← Finset.sum_congr rfl fun j _ => h1 j]
  refine H.height_pi_prod (x := fun j (t : ι × κ) => a j t.1 ^ n * M j t.2 ^ 2) fun j => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ha j)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hM j)
  exact Function.ne_iff.2 ⟨(i, l), mul_ne_zero (pow_ne_zero n hi) (pow_ne_zero 2 hl)⟩

/-- The step of the proof that uses property (U). Let `z` be a tuple in an extension `L` of `K`,
let `F_j` be tuples of polynomials without zeros at `z`, and let `M_j` be matrices over `L` with
`M_j b_j = λ_j c_j ^ [n]`, where `b_j` is the monomial vector of `F_j(z)` and `c_j` is a tuple
over `K`. Then there are a point `x` over `K` of the locus of `z` and matrices `M'_j` over `K`
that satisfy the same equations for the tuples `F_j(x)`, such that the height of the tuple that
is built from the `F_j(x)` and the `M'_j` is almost at most the one of the tuple that is built
from the `F_j(z)` and the `M_j`. -/
theorem PropertyU.exists_specialization (hU : H.PropertyU) {L : Type w} [Field L]
    (H' : GVFHeight e L) (f : K →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) {q p m k : ℕ} (N : ℕ)
    (z : Fin q → L) (g : MvPolynomial (Fin q) K) (F : Fin p → Fin (m + 1) → MvPolynomial (Fin q) K)
    (hg : g.eval₂ f z ≠ 0) (hF : ∀ j i, (F j i).eval₂ f z ≠ 0) (c : Fin p → Fin 2 → K)
    (M : Fin p → Matrix (Fin 2) (Option (Fin m × Fin k)) L) (hM0 : ∀ j, M j ≠ 0)
    (lam : Fin p → L) (hlam : ∀ j, lam j ≠ 0)
    (hM : ∀ j, (M j).mulVec (monomialVec (fun i => (F j i).eval₂ f z) k N) =
      fun i => lam j * f (c j i) ^ (k * N)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : Fin q → K, (∀ P : MvPolynomial (Fin q) K, P.eval₂ f z = 0 → P.eval x = 0) ∧
      g.eval x ≠ 0 ∧ (∀ j i, (F j i).eval x ≠ 0) ∧
      ∃ (M' : Fin p → Matrix (Fin 2) (Option (Fin m × Fin k)) K) (lam' : Fin p → K),
        (∀ j, lam' j ≠ 0) ∧
        (∀ j, (M' j).mulVec (monomialVec (fun i => (F j i).eval x) k N) =
          fun i => lam' j * c j i ^ (k * N)) ∧
        H.height (fun φ : Fin p → Fin (m + 1) × (Fin 2 × Option (Fin m × Fin k)) =>
            ∏ j, (F j (φ j).1).eval x ^ (k * N) * M' j (φ j).2.1 (φ j).2.2 ^ 2) <
          H'.height (fun φ : Fin p → Fin (m + 1) × (Fin 2 × Option (Fin m × Fin k)) =>
            ∏ j, (F j (φ j).1).eval₂ f z ^ (k * N) * M j (φ j).2.1 (φ j).2.2 ^ 2) + δ := by
  let σ := Fin q ⊕ ((Fin p × (Fin 2 × Option (Fin m × Fin k))) ⊕ Fin p)
  let w : σ → L := Sum.elim z (Sum.elim (fun t => M t.1 t.2.1 t.2.2) lam)
  let Fh (j : Fin p) (i : Fin (m + 1)) : MvPolynomial σ K := rename Sum.inl (F j i)
  let XM (j : Fin p) (t : Fin 2 × Option (Fin m × Fin k)) : MvPolynomial σ K :=
    X (Sum.inr (Sum.inl (j, t)))
  let Xl (j : Fin p) : MvPolynomial σ K := X (Sum.inr (Sum.inr j))
  let B (φ : Fin p → Fin (m + 1) × (Fin 2 × Option (Fin m × Fin k))) : MvPolynomial σ K :=
    ∏ j, Fh j (φ j).1 ^ (k * N) * XM j (φ j).2 ^ 2
  let g' : MvPolynomial σ K := rename Sum.inl g * (∏ j, Xl j) * ∏ j, ∏ i, Fh j i
  let E (j : Fin p) (i : Fin 2) : MvPolynomial σ K :=
    ∑ o, XM j (i, o) * monomialVec (Fh j) k N o - Xl j * C (c j i ^ (k * N))
  -- the values at the point `w`
  have h1 (P : MvPolynomial (Fin q) K) : (rename Sum.inl P).eval₂ f w = P.eval₂ f z :=
    eval₂_rename _ _ _ _
  have h2 (j : Fin p) (o : Option (Fin m × Fin k)) : (monomialVec (Fh j) k N o).eval₂ f w =
      monomialVec (fun i => (F j i).eval₂ f z) k N o := by
    have h := map_monomialVec (eval₂Hom f w) (Fh j) k N o
    simp only [coe_eval₂Hom] at h
    rw [h]
    exact congrArg (fun y => monomialVec y k N o) (funext fun i => h1 _)
  have h3 (j : Fin p) (i : Fin 2) : (E j i).eval₂ f w = 0 := by
    have h := congrFun (hM j) i
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [E, XM, Xl, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, eval₂_C, h2, map_pow,
      eval₂_pow]
    exact sub_eq_zero.2 h
  have h4 : g'.eval₂ f w ≠ 0 := by
    simp only [g', Xl, Fh, eval₂_mul, eval₂_prod, eval₂_X, h1]
    exact mul_ne_zero (mul_ne_zero hg (Finset.prod_ne_zero_iff.2 fun j _ => hlam j))
      (Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun i _ => hF j i)
  have h5 (φ : Fin p → Fin (m + 1) × (Fin 2 × Option (Fin m × Fin k))) : (B φ).eval₂ f w =
      ∏ j, (F j (φ j).1).eval₂ f z ^ (k * N) * M j (φ j).2.1 (φ j).2.2 ^ 2 := by
    simp only [B, XM, Fh, eval₂_mul, eval₂_prod, eval₂_pow, eval₂_X, h1]
    rfl
  have h6 : ∃ φ, (B φ).eval₂ f w ≠ 0 := by
    have h (j : Fin p) : ∃ t : Fin 2 × Option (Fin m × Fin k), M j t.1 t.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hM0 j (Matrix.ext fun i o => hc (i, o))
    choose t ht using h
    refine ⟨fun j => (0, t j), ?_⟩
    rw [h5]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      mul_ne_zero (pow_ne_zero _ (hF j 0)) (pow_ne_zero _ (ht j))
  obtain ⟨x, hx, hgx, hlt⟩ := hU.finite H' f hf w B g' hδ h4 h6
  -- the values at the point `x`
  have k1 (P : MvPolynomial (Fin q) K) : (rename Sum.inl P).eval x = P.eval (x ∘ Sum.inl) :=
    eval_rename _ _ _
  have k2 (j : Fin p) (o : Option (Fin m × Fin k)) : (monomialVec (Fh j) k N o).eval x =
      monomialVec (fun i => (F j i).eval (x ∘ Sum.inl)) k N o := by
    rw [map_monomialVec (eval x) (Fh j) k N o]
    exact congrArg (fun y => monomialVec y k N o) (funext fun i => k1 _)
  simp only [g', Xl, Fh, map_mul, map_prod, eval_X, k1, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff] at hgx
  refine ⟨x ∘ Sum.inl, fun P hP => ?_, hgx.1.1, hgx.2, fun j => Matrix.of fun i o =>
    x (Sum.inr (Sum.inl (j, (i, o)))), fun j => x (Sum.inr (Sum.inr j)), hgx.1.2, fun j => ?_, ?_⟩
  · rw [← k1]
    exact hx _ ((h1 P).trans hP)
  · funext i
    have h := hx _ (h3 j i)
    simp only [E, XM, Xl, map_sub, map_sum, map_mul, eval_X, eval_C, k2] at h
    exact sub_eq_zero.1 h
  · simp only [h5] at hlt
    refine lt_of_eq_of_lt (congrArg H.height (funext fun φ => ?_)) hlt
    simp only [B, XM, Fh, map_mul, map_prod, map_pow, eval_X, k1]
    rfl

variable [IsAlgClosed K]

/-- The main step of Proposition 3.7, in an extension with finite defects and for tuples of
polynomials of the same length: there is a point over `K` of the locus of `z` at which the
heights of all the tuples are close to their heights at `z`. -/
theorem PropertyU.exists_eval (hU : H.PropertyU) (hpos : ∃ x, 0 < H.ht x) {L : Type w} [Field L]
    (H' : GVFHeight e L) (f : K →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x)
    (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H'.DefectLE r c) {q p m : ℕ} (z : Fin q → L)
    (g : MvPolynomial (Fin q) K) (F : Fin p → Fin (m + 1) → MvPolynomial (Fin q) K)
    (hg : g.eval₂ f z ≠ 0) (hF : ∀ j i, (F j i).eval₂ f z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin q → K, (∀ P : MvPolynomial (Fin q) K, P.eval₂ f z = 0 → P.eval x = 0) ∧
      g.eval x ≠ 0 ∧ ∀ j, |H.height (fun i => (F j i).eval x) -
        H'.height (fun i => (F j i).eval₂ f z)| < ε := by
  obtain ⟨x₀, hx₀⟩ := hpos
  have hp : (0 : ℝ) < 3 * p + 2 := by positivity
  set δ : ℝ := ε / (3 * p + 2) with hδ'
  have hδ : 0 < δ := div_pos hε hp
  have hεδ : ε = (3 * p + 2) * δ := by rw [hδ']; field_simp
  have ha (j : Fin p) : (fun i => (F j i).eval₂ f z) ≠ 0 := Function.ne_iff.2 ⟨0, hF j 0⟩
  -- the tuples `c_j`
  have h1 (j : Fin p) : ∃ y : K, H.ht y ∈ Set.Ioo (H'.height fun i => (F j i).eval₂ f z)
      ((H'.height fun i => (F j i).eval₂ f z) + δ) :=
    H.exists_ht_mem_Ioo hx₀ (H'.height_nonneg (ha j)) (lt_add_of_pos_right _ hδ)
  choose γ hγ using h1
  let c (j : Fin p) : Fin 2 → K := ![γ j, 1]
  have hc (j : Fin p) : c j ≠ 0 := Function.ne_iff.2 ⟨1, one_ne_zero⟩
  have hc' (j : Fin p) : (fun i => f (c j i)) ≠ 0 :=
    Function.ne_iff.2 ⟨1, (map_ne_zero f).2 one_ne_zero⟩
  have hcK (j : Fin p) : H.height (c j) = H.ht (γ j) := H.height_fin _
  have hcL (j : Fin p) : H'.height (fun i => f (c j i)) = H.ht (γ j) :=
    (H'.height_fin _).trans (hf (c j))
  -- the matrices over `L`
  obtain ⟨k, N, hk, hN, hall⟩ := H'.exists_matrices hfin (m := fun _ => m) (s := fun _ => 2)
    (fun j i => (F j i).eval₂ f z) hF (fun j i => f (c j i)) hc' hδ
  choose M lam hlam hM hu using hall
  have hM0 (j : Fin p) : M j ≠ 0 :=
    matrix_ne_zero_of_mulVec (hM j) (hlam j) (i := 1) ((map_ne_zero f).2 one_ne_zero)
  -- the point over `K`
  obtain ⟨x, hx, hgx, hFx, M', lam', hlam', hM', hlt⟩ :=
    hU.exists_specialization H' f hf N z g F hg hF c M hM0 lam hlam hM hδ
  have hM0' (j : Fin p) : M' j ≠ 0 :=
    matrix_ne_zero_of_mulVec (hM' j) (hlam' j) (i := 1) one_ne_zero
  have ha' (j : Fin p) : (fun i => (F j i).eval x) ≠ 0 := Function.ne_iff.2 ⟨0, hFx j 0⟩
  have hunc {R : Type w} [Field R] {A : Matrix (Fin 2) (Option (Fin m × Fin k)) R} (hA : A ≠ 0) :
      (fun t : Fin 2 × Option (Fin m × Fin k) => A t.1 t.2) ≠ 0 := fun h =>
    hA (Matrix.ext fun i o => congrFun h (i, o))
  have e1 := H'.height_prod_pow_mul_sq (a := fun j i => (F j i).eval₂ f z)
    (M := fun j (t : Fin 2 × Option (Fin m × Fin k)) => M j t.1 t.2) ha (fun j => hunc (hM0 j))
    (k * N)
  have e2 := H.height_prod_pow_mul_sq (a := fun j i => (F j i).eval x)
    (M := fun j (t : Fin 2 × Option (Fin m × Fin k)) => M' j t.1 t.2) ha'
    (fun j => hunc (hM0' j)) (k * N)
  beta_reduce at e1 e2
  rw [e1, e2] at hlt
  have hlow (j : Fin p) := H.height_sub_height_le (hFx j) (hc j) hk hN (hlam' j) (hM' j)
  have hrho : H'.rho = H.rho := H.rho_eq_of_ringHom hf
  refine ⟨x, hx, hgx, fun j₀ => ?_⟩
  -- the estimates
  simp only [hcK, hcL, hrho] at hu hlow
  have hR : 0 ≤ H.rho * Real.log (1 + m * k) :=
    mul_nonneg H.rho_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hn : (1 : ℝ) ≤ k * N := by exact_mod_cast Nat.mul_pos hk hN
  have hn0 : (0 : ℝ) < k * N := lt_of_lt_of_le one_pos hn
  simp only [Nat.cast_mul] at hlt
  rw [hεδ]
  exact abs_sub_lt_of_sum_lt (fun j => H'.height fun i => (F j i).eval₂ f z)
    (fun j => H.height fun i => (F j i).eval x) (fun j => H.ht (γ j))
    (fun j => H'.height fun t : Fin 2 × Option (Fin m × Fin k) => M j t.1 t.2)
    (fun j => H.height fun t : Fin 2 × Option (Fin m × Fin k) => M' j t.1 t.2) hn hR hδ hγ hu hlow
    (fun j => H.height_nonneg (hunc (hM0' j))) hlt j₀

/-- Property (U) implies existential closedness, if every globally valued field embeds into an
algebraically closed one with finite defects. -/
theorem isExistentiallyClosed_of_propertyU (hpos : ∃ x, 0 < H.ht x) (hU : H.PropertyU)
    (hbig : ∀ (L : Type w) [Field L] (H' : GVFHeight e L),
      ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H'' : GVFHeight e U) (g : L →+* U),
        (∀ {n : ℕ} (x : Fin n → L), H''.toFun (g ∘ x) = H'.toFun x) ∧
          ∀ r : ℕ, 1 ≤ r → ∃ c, H''.DefectLE r c)
    {L : Type w} [Field L] (H' : GVFHeight e L) (f : K →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) :
    (H.toEmb H' f hf).IsExistentiallyClosed := by
  rw [isExistentiallyClosed_toEmb_iff]
  intro q z P g 𝓕 ε hε hP hg h𝓕
  obtain ⟨U, _, _, H'', g₀, hg₀, hfin⟩ := hbig L H'
  have hf' {n : ℕ} (x : Fin n → K) : H''.toFun ((g₀.comp f) ∘ x) = H.toFun x :=
    (hg₀ (f ∘ x)).trans (hf x)
  have h1 (p : MvPolynomial (Fin q) K) : p.eval₂ (g₀.comp f) (g₀ ∘ z) = g₀ (p.eval₂ f z) :=
    (eval₂_comp_left g₀ f z p).symm
  -- we repeat entries, so that all tuples have the same length
  let m := 𝓕.sup fun F => F.1
  let en := 𝓕.equivFin.symm
  let τ (n : ℕ) (i : Fin (m + 1)) : Fin (n + 1) := ⟨min i n, by omega⟩
  let F' (j : Fin 𝓕.card) (i : Fin (m + 1)) : MvPolynomial (Fin q) K := (en j).1.2 (τ _ i)
  obtain ⟨x, hx, hgx, hall⟩ := hU.exists_eval hpos H'' (g₀.comp f) hf' hfin (g₀ ∘ z) g F'
    (by rw [h1]; exact (map_ne_zero g₀).2 hg)
    (fun j i => by rw [h1]; exact (map_ne_zero g₀).2 (h𝓕 _ (en j).2 _)) hε
  refine ⟨x, fun p hp => hx p (by rw [h1, hP p hp, map_zero]), hgx, fun F hF => ?_⟩
  have h2 := hall (en.symm ⟨F, hF⟩)
  have hτ : Function.Surjective (τ F.1) := fun b =>
    ⟨⟨b, lt_of_lt_of_le b.2 (Nat.succ_le_succ (Finset.le_sup (f := fun F => F.1) hF))⟩,
      Fin.ext (min_eq_left (Nat.le_of_lt_succ b.2))⟩
  have h3 : H''.height (fun i => g₀ ((F.2 (τ F.1 i)).eval₂ f z)) =
      H'.toFun fun i => (F.2 i).eval₂ f z :=
    (H''.height_comp_of_surjective hτ (g₀ ∘ fun i => (F.2 i).eval₂ f z)).trans
      ((H''.height_fin _).trans (hg₀ _))
  have h4 : H.height (fun i => (F.2 (τ F.1 i)).eval x) = H.toFun fun i => (F.2 i).eval x :=
    (H.height_comp_of_surjective hτ fun i => (F.2 i).eval x).trans (H.height_fin _)
  simp only [F', h1] at h2
  rw [en.apply_symm_apply] at h2
  rwa [h3, h4] at h2

end GVFHeight

end P0102
