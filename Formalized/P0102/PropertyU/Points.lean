module

public import Formalized.P0102.PropertyU.Artinian
public import Formalized.P0102.PropertyU.CauchyBinet
public import Formalized.P0102.PropertyU.Bigraded

/-!
# The arithmetic Hilbert function of a finite scheme

Let `K` be an algebraically closed globally valued field, `J` an ideal of `P = K[T_i, T'_j]` and
`O` a commutative `K`-algebra of finite dimension with elements `x_i` and `y_j`, such that
`x_{i₀} = 1` and `y_{j₀} = 1` for two indices. Suppose that for `m ≥ m₀` and `k ≥ k₀` the
evaluation `T_i ↦ x_i`, `T'_j ↦ y_j` maps the polynomials of bidegree `(m, k)` onto `O`, with the
kernel `J`. A point of `O` is a `K`-algebra map `χ : O → K`; it has the coordinates `χ (y_j)`.

* `P0102.GVFHeight.exists_le_pl_of_points`: if `β ≤ h(χ ∘ y)` for all points `χ`, then
  `h_J(m, k) ≥ (k - k₁) * dim O * β - C` for `m ≥ m₁`, `k ≥ k₁`, with constants `m₁`, `k₁`, `C`.

The number `dim O * β` is a lower bound for the sum of the heights of the points, counted with
multiplicities.

Proof. Let `r` be the dimension of `O`. We fix a basis of `O`. Let `E_{m,k}` be the matrix with
`r` columns whose rows are the coordinates of the values of the monomials of bidegree `(m, k)`
(`P0102.Points.evalMatrix`). For `m ≥ m₀` and `k ≥ k₀` its columns are a basis of the space of
the linear forms that vanish on `J`, so `h_J(m, k)` is the height of the tuple of the minors of
size `r` of `E_{m,k}` (`P0102.Points.pl_eq_plucker`).

Let `ε χ` be elements of `O` that separate the points (`P0102.exists_separating`), and let `e χ` be
polynomials of bidegree `(m₀, k₀)` with the values `ε χ`. For every choice of indices `j χ` put
`f = ∑ χ, e χ * T_{i₀} ^ m' * T'_{j χ} ^ k'`. The matrix of the multiplication by `f` times
`E_{2 m₀ + m', 2 k₀ + k'}` is `E_{m₀, k₀}` times the transpose of the matrix of the multiplication
by the value of `f` on `O` (`P0102.Points.mulMatrix_mul_evalMatrix`). The determinant of the latter
is `∏ χ, χ (y_{j χ}) ^ (k' * μ χ)`, where `μ χ` is the multiplicity of `χ`
(`P0102.exists_multiplicity`). The family of these determinants, for all choices of the indices
`j χ`, has the height `k' * ∑ χ, μ χ * h(χ ∘ y)`, and this is at least `k' * r * β`.

On the other side, fix `r` rows of `E_{m₀, k₀}` whose minor is not zero. The minors of the products
with these rows are this minor times the determinants, so their family has the same height. The rows
of the matrix of the multiplication by `f` are lists of coefficients of the `e χ`, and the length of
the lists does not depend on `m'` and `k'`. So the height is at most `h_J(2 m₀ + m', 2 k₀ + k')`
plus a constant (`P0102.GVFHeight.height_minors_mul_le`).
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

open Bigraded

namespace Points

/-! ### Rows that are lists of entries of a tuple -/

/-- If every entry of a vector `v` is the sum of the terms `w (u t)` over those elements `t` of a
finite type `T` that belong to its place, then `v` is a list of at most `#T` entries of `w`. -/
theorem isListRow_of_fintype {K : Type*} [AddCommMonoid K] {ι τ T : Type*} [Fintype T]
    [DecidableEq ι] (w : τ → K) (place : T → ι) (u : T → τ) {v : ι → K}
    (h : ∀ i, v i = ∑ t with place t = i, w (u t)) : IsListRow w (Fintype.card T) v := by
  classical
  refine ⟨Finset.univ.toList.map fun t => (place t, u t), by simp, fun i => ?_⟩
  rw [h i, List.filter_map, List.map_map, Finset.sum, Finset.filter_val, ← Finset.coe_toList,
    Multiset.filter_coe, Multiset.map_coe, Multiset.sum_coe]
  congr 2
  refine List.filter_congr fun t _ => ?_
  simp

/-! ### Polynomials of one bidegree -/

section Piece

variable {K : Type*} [Field K] {ι κ : Type*} [Finite ι] [Finite κ] {n k a c : ℕ}
  {f : MvPolynomial (ι ⊕ κ) K}

/-- A polynomial of bidegree `(n, k)` is the sum of its terms. -/
theorem sum_monomial_coeff (hf : f ∈ piece K ι κ n k) :
    ∑ s : Mon ι κ n k, monomial s.1 (f.coeff s.1) = f := by
  classical
  ext d
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : Finsupp.weight (bw ι κ) d = (n, k)
  · rw [Finset.sum_eq_single (⟨d, h⟩ : Mon ι κ n k)]
    · simp
    · exact fun s _ hs => ite_eq_right fun h' => hs (Subtype.ext h'.symm)
    · simp
  · rw [IsWeightedHomogeneous.coeff_eq_zero hf d h]
    exact Finset.sum_eq_zero fun s _ => ite_eq_right fun h' : d = s.1 => h (h' ▸ s.2)

/-- The value of a linear map at a polynomial of bidegree `(n, k)`, in terms of its values at the
monomials. -/
theorem sum_coeff_smul_map {V : Type*} [AddCommGroup V] [Module K V]
    (L : MvPolynomial (ι ⊕ κ) K →ₗ[K] V) (hf : f ∈ piece K ι κ n k) :
    ∑ s : Mon ι κ n k, f.coeff s.1 • L (monomial s.1 1) = L f := by
  conv_rhs => rw [← sum_monomial_coeff hf, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- Let `f` be the sum of the products of polynomials `e x` of bidegree `(a, c)` with monomials.
The rows of the matrix of the multiplication by `f` are lists of coefficients of the `e x`. The
length of the lists does not depend on the monomials. -/
theorem isListRow_mulMatrix_sum {X : Type*} [Fintype X] {a' c' : ℕ}
    {e : X → MvPolynomial (ι ⊕ κ) K} (he : ∀ x, e x ∈ piece K ι κ a c) (q : X → Mon ι κ a' c')
    (s : Mon ι κ n k) :
    IsListRow (fun p : X × Mon ι κ a c => (e p.1).coeff p.2.1) (Fintype.card (X × Mon ι κ a c))
      (mulMatrix (∑ x, e x * monomial (q x).1 1) n k (a + a' + n) (c + c' + k) s) := by
  classical
  have hw : ∀ p : X × Mon ι κ a c, Finsupp.weight (bw ι κ) (p.2.1 + (q p.1).1 + s.1) =
      (a + a' + n, c + c' + k) := fun p => by
    rw [map_add, map_add, p.2.2, (q p.1).2, s.2]
    rfl
  refine isListRow_of_fintype _ (fun p => ⟨p.2.1 + (q p.1).1 + s.1, hw p⟩) id fun i => ?_
  have h1 : ∀ x, (e x * monomial (q x).1 1 * monomial s.1 1).coeff i.1 =
      ∑ u : Mon ι κ a c, if u.1 + (q x).1 + s.1 = i.1 then (e x).coeff u.1 else 0 := fun x => by
    conv_lhs => rw [← sum_monomial_coeff (he x), Finset.sum_mul, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [monomial_mul_monomial, monomial_mul_monomial, coeff_monomial, mul_one, mul_one]
    simp only [eq_comm]
  rw [mulMatrix, Finset.sum_mul, coeff_sum, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => (h1 x).trans (Finset.sum_congr rfl fun u _ => ?_)
  simp [Subtype.ext_iff]

/-- The monomial `T_i ^ n * T'_j ^ k`. -/
def powMon (i : ι) (n k : ℕ) (j : κ) : Mon ι κ n k :=
  ⟨Finsupp.single (Sum.inl i) n + Finsupp.single (Sum.inr j) k, by
    rw [map_add, Finsupp.weight_single, Finsupp.weight_single]
    simp [bw]⟩

/-! ### The values of the monomials -/

variable {O : Type*} [CommRing O] [Algebra K O] {r : ℕ} (b : Module.Basis (Fin r) K O)
  (z : ι ⊕ κ → O)

/-- The matrix whose rows are the coordinates, in a basis `b` of `O`, of the values of the
monomials of bidegree `(n, k)` at a tuple `z` of elements of `O`. -/
def evalMatrix (n k : ℕ) : Matrix (Mon ι κ n k) (Fin r) K :=
  fun s j => b.repr (aeval z (monomial s.1 (1 : K))) j

/-- The coordinates of the value of a polynomial of bidegree `(n, k)`. -/
theorem sum_coeff_mul_evalMatrix (hf : f ∈ piece K ι κ n k) (j : Fin r) :
    ∑ s : Mon ι κ n k, f.coeff s.1 * evalMatrix b z n k s j = b.repr (aeval z f) j :=
  sum_coeff_smul_map ((b.coord j) ∘ₗ (aeval z).toLinearMap) hf

/-- If every element of `O` is the value of a polynomial of bidegree `(n, k)`, then the columns of
the matrix of the values of the monomials are linearly independent. -/
theorem linearIndependent_evalMatrix (hsurj : ∀ o : O, ∃ f ∈ piece K ι κ n k, aeval z f = o) :
    LinearIndependent K (evalMatrix b z n k).col := by
  rw [Fintype.linearIndependent_iff]
  intro d hd i
  obtain ⟨f, hf, hfi⟩ := hsurj (b i)
  have h1 : ∀ s, ∑ j, d j * evalMatrix b z n k s j = 0 := fun s => by
    simpa [Matrix.col] using congrFun hd s
  calc d i = ∑ j, d j * b.repr (aeval z f) j := by
        rw [hfi, Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
    _ = ∑ s : Mon ι κ n k, f.coeff s.1 * ∑ j, d j * evalMatrix b z n k s j := by
        simp_rw [← sum_coeff_mul_evalMatrix b z hf, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by simp [h1]

/-- Suppose that every element of `O` is the value of a polynomial of bidegree `(n, k)`, and that
those with the value `0` are the elements of `J`. Then the columns of the matrix of the values of
the monomials span the space of the linear forms that vanish on `J`. -/
theorem span_evalMatrix {J : Ideal (MvPolynomial (ι ⊕ κ) K)}
    (hker : ∀ f ∈ piece K ι κ n k, (aeval z f = 0 ↔ f ∈ J))
    (hsurj : ∀ o : O, ∃ f ∈ piece K ι κ n k, aeval z f = o) :
    Submodule.span K (Set.range (evalMatrix b z n k).col) = dual J n k := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun d hd => ?_
  · rintro _ ⟨j, rfl⟩ f hf hf'
    rw [pair_eq_sum]
    simp_rw [mul_comm]
    exact (sum_coeff_mul_evalMatrix b z hf' j).trans (by rw [(hker f hf').2 hf]; simp)
  · choose F hF hFb using fun j => hsurj (b j)
    let L : MvPolynomial (ι ⊕ κ) K →ₗ[K] K := ∑ s : Mon ι κ n k, d s • lcoeff K s.1
    have hL : ∀ f, L f = pair d f := fun f => by simp [L, pair_eq_sum, lcoeff]
    have h : d = ∑ j, pair d (F j) • (evalMatrix b z n k).col j := by
      funext s
      have hg : monomial s.1 (1 : K) - ∑ j, evalMatrix b z n k s j • F j ∈ piece K ι κ n k :=
        sub_mem (monomial_mem_piece s) (sum_mem fun j _ => Submodule.smul_mem _ _ (hF j))
      have hgJ : monomial s.1 (1 : K) - ∑ j, evalMatrix b z n k s j • F j ∈ J := by
        refine (hker _ hg).1 ?_
        rw [map_sub, map_sum]
        simp_rw [map_smul, hFb]
        exact sub_eq_zero.2 (b.sum_repr _).symm
      have h1 := hd _ hgJ hg
      rw [← hL, map_sub, map_sum, sub_eq_zero, hL, pair_monomial] at h1
      rw [h1, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hL, smul_eq_mul, mul_comm]
      rfl
    rw [h]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- On the values of the monomials, the multiplication by a polynomial `f` is the multiplication by
the value of `f` on `O`. -/
theorem mulMatrix_mul_evalMatrix (hf : f ∈ piece K ι κ a c) :
    mulMatrix f n k (a + n) (c + k) * evalMatrix b z (a + n) (c + k) =
      evalMatrix b z n k * (Algebra.leftMulMatrix b (aeval z f)).transpose := by
  ext s j
  have h1 := sum_coeff_mul_evalMatrix b z (mul_mem_piece hf (monomial_mem_piece s)) j
  rw [map_mul, ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact h1.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

omit [Finite ι] [Finite κ] in
/-- The value of the monomial `T_i ^ n * T'_j ^ k`, if `T_i` has the value `1`. -/
theorem aeval_powMon {x : ι → O} (y : κ → O) {i : ι} (hx : x i = 1) (n k : ℕ) (j : κ) :
    aeval (Sum.elim x y) (monomial (powMon i n k j).1 (1 : K)) = y j ^ k := by
  rw [aeval_monomial, map_one, one_mul, powMon, Finsupp.prod_add_index' (by simp)
    (by simp [pow_add]), Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp [hx]

end Piece

/-! ### Norms and heights -/

/-- The norm of a sum of multiples of elements `ε χ` that separate the points: at the point `χ`
only the multiple of `ε χ` counts. -/
theorem norm_sum_separating {K O : Type*} [Field K] [CommRing O] [Algebra K O]
    [Fintype (O →ₐ[K] K)] {μ : (O →ₐ[K] K) → ℕ}
    (hμ : ∀ u : O, Algebra.norm K u = ∏ᶠ χ, χ u ^ μ χ) {ε : (O →ₐ[K] K) → O}
    (hε : ∀ χ : O →ₐ[K] K, χ (ε χ) = 1 ∧ ∀ χ', χ' ≠ χ → χ' (ε χ) = 0) (u : (O →ₐ[K] K) → O) :
    Algebra.norm K (∑ χ, ε χ * u χ) = ∏ χ, χ (u χ) ^ μ χ := by
  rw [hμ, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun χ _ => ?_
  rw [map_sum, Finset.sum_eq_single χ, map_mul, (hε χ).1, one_mul]
  · intro χ' _ h
    rw [map_mul, (hε χ').2 χ h.symm, zero_mul]
  · simp

variable {e : ℝ} {K : Type*} [Field K] (H : GVFHeight e K) {ι κ : Type*} [Finite ι] [Finite κ]

omit [Finite κ] in
/-- The height of the tuple of all products of one entry from each of finitely many tuples is the
sum of the heights. This is `P0102.GVFHeight.height_pi_prod` for any finite index type. -/
theorem height_pi_prod_fintype {X : Type*} [Fintype X] {x : X → ι → K} (hx : ∀ j, x j ≠ 0) :
    H.height (fun f : X → ι => ∏ j, x j (f j)) = ∑ j, H.height (x j) := by
  classical
  let σ := Fintype.equivFin X
  rw [← H.height_comp_equiv (σ.symm.arrowCongr (Equiv.refl ι)), ← σ.symm.sum_comp,
    ← H.height_pi_prod (x := fun j => x (σ.symm j)) fun j => hx _]
  congr 1
  funext f
  rw [← σ.prod_comp]
  simp

omit [Finite ι] in
/-- Let `v χ` be finitely many tuples of height at least `β`. The tuple of all products of one entry
of the `k * μ χ`-th power of each `v χ` has a height of at least `k * (∑ χ, μ χ) * β`. -/
theorem le_height_prod_pow {X : Type*} [Fintype X] {v : X → κ → K} (hv : ∀ χ, v χ ≠ 0)
    (μ : X → ℕ) (k : ℕ) {β : ℝ} (hβ : ∀ χ, β ≤ H.height (v χ)) :
    (k : ℝ) * (∑ χ, μ χ : ℕ) * β ≤
      H.height fun p : X → κ => ∏ χ, v χ (p χ) ^ (k * μ χ) := by
  rw [height_pi_prod_fintype H (x := fun χ j => v χ j ^ (k * μ χ)) fun χ h =>
    hv χ (funext fun j => eq_zero_of_pow_eq_zero (congrFun h j)), Nat.cast_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun χ _ => ?_
  rw [H.height_pow (hv χ), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hβ χ) (by positivity)

section Bound

variable {O : Type*} [CommRing O] [Algebra K O] {r n k : ℕ} (b : Module.Basis (Fin r) K O)
  (z : ι ⊕ κ → O)

/-- Suppose that every element of `O` is the value of a polynomial of bidegree `(n, k)`, and that
those with the value `0` are the elements of `J`. Then the arithmetic Hilbert function of `J` is
the height of the tuple of the minors of the matrix of the values of the monomials. -/
theorem pl_eq_plucker {J : Ideal (MvPolynomial (ι ⊕ κ) K)}
    (hker : ∀ f ∈ piece K ι κ n k, (aeval z f = 0 ↔ f ∈ J))
    (hsurj : ∀ o : O, ∃ f ∈ piece K ι κ n k, aeval z f = o) :
    H.pl J n k = H.plucker (evalMatrix b z n k) := by
  rw [GVFHeight.pl, ← span_evalMatrix b z hker hsurj]
  exact H.subHeight_eq_plucker _ (linearIndependent_evalMatrix b z hsurj)

/-- Let `e x` be finitely many polynomials of bidegree `(a, c)` and `q p x`, for `p` in a finite
set, monomials of one bidegree. The norms of the values of the polynomials `∑ x, e x * T ^ q p x`
have a height of at most the Plücker height of the matrix of the values of the monomials of a
larger bidegree, plus a number that depends only on `r` and on the `e x`. -/
theorem height_norm_le {a c a' c' : ℕ} {X Q : Type*} [Fintype X] [Finite Q]
    {e : X → MvPolynomial (ι ⊕ κ) K} (he : ∀ x, e x ∈ piece K ι κ a c)
    (he' : (fun p : X × Mon ι κ a c => (e p.1).coeff p.2.1) ≠ 0) (q : Q → X → Mon ι κ a' c')
    (h₀ : minors (evalMatrix b z n k) ≠ 0)
    (h₁ : LinearIndependent K (evalMatrix b z (a + a' + n) (c + c' + k)).col) :
    H.height (fun p => Algebra.norm K (aeval z (∑ x, e x * monomial (q p x).1 (1 : K)))) ≤
      r * H.height (fun p : X × Mon ι κ a c => (e p.1).coeff p.2.1) +
        H.plucker (evalMatrix b z (a + a' + n) (c + c' + k)) +
        H.rho * Real.log ((Fintype.card (X × Mon ι κ a c) ^ r : ℕ) : ℝ) := by
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 h₀
  let f : Q → MvPolynomial (ι ⊕ κ) K := fun p => ∑ x, e x * monomial (q p x).1 (1 : K)
  have hf : ∀ p, f p ∈ piece K ι κ (a + a') (c + c') := fun p =>
    sum_mem fun x _ => mul_mem_piece (he x) (monomial_mem_piece (q p x))
  have h := H.height_minors_mul_le he'
    (fun x : Q × Fin r => mulMatrix (f x.1) n k (a + a' + n) (c + c' + k) (t₀ x.2))
    (fun _ => Fintype.card (X × Mon ι κ a c))
    (fun x => isListRow_mulMatrix_sum he (q x.1) (t₀ x.2)) _ h₁ (fun (p : Q) t => (p, t))
    (Fintype.card (X × Mon ι κ a c) ^ r) (by simp)
  refine le_trans (le_of_eq ?_) h
  rw [← H.height_mul_left ht₀]
  congr 1
  funext p
  have h2 : minors (evalMatrix b z n k * (Algebra.leftMulMatrix b (aeval z (f p))).transpose) t₀ =
      minors (evalMatrix b z n k) t₀ * Algebra.norm K (aeval z (f p)) := by
    rw [Algebra.norm_eq_matrix_det b, ← Matrix.det_transpose, minors, minors, ← Matrix.det_mul]
    rfl
  rw [← h2, ← mulMatrix_mul_evalMatrix b z (hf p)]
  rfl

end Bound

end Points

namespace GVFHeight

variable {e : ℝ} {K : Type*} [Field K] [IsAlgClosed K] (H : GVFHeight e K) {ι κ : Type*}
  [Finite ι] [Finite κ]

/-- A lower bound for the arithmetic Hilbert function of a finite scheme in terms of the heights of
its points: if all points `χ` of `O` satisfy `β ≤ h(χ ∘ y)`, then
`(k - k₁) * dim O * β - C ≤ h_J(m, k)` for large `m` and `k`. -/
theorem exists_le_pl_of_points {O : Type*} [CommRing O] [Algebra K O] [Module.Finite K O]
    (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (x : ι → O) (y : κ → O) {i₀ : ι} {j₀ : κ}
    (hx : x i₀ = 1) (hy : y j₀ = 1) {m₀ k₀ : ℕ}
    (hker : ∀ m k, m₀ ≤ m → k₀ ≤ k → ∀ f ∈ piece K ι κ m k,
      (aeval (Sum.elim x y) f = 0 ↔ f ∈ J))
    (hsurj : ∀ m k, m₀ ≤ m → k₀ ≤ k → ∀ o : O, ∃ f ∈ piece K ι κ m k,
      aeval (Sum.elim x y) f = o)
    {β : ℝ} (hβ : ∀ χ : O →ₐ[K] K, β ≤ H.height fun j => χ (y j)) :
    ∃ (m₁ k₁ : ℕ) (C : ℝ), ∀ m k, m₁ ≤ m → k₁ ≤ k →
      ((k : ℝ) - k₁) * Module.finrank K O * β - C ≤ H.pl J m k := by
  have : Finite (O →ₐ[K] K) := finite_algHom_of_finite K O
  let _ : Fintype (O →ₐ[K] K) := Fintype.ofFinite _
  obtain ⟨μ, hμ, hnorm⟩ := exists_multiplicity K O
  obtain ⟨ε, hε⟩ := exists_separating K O
  rw [finsum_eq_sum_of_fintype] at hμ
  rcases isEmpty_or_nonempty (O →ₐ[K] K) with h | ⟨⟨χ₀⟩⟩
  · -- without points the dimension of `O` is zero
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hμ
    exact ⟨0, 0, 0, fun m k _ _ => by simpa [← hμ] using H.pl_nonneg J m k⟩
  let b := Module.finBasis K O
  set z := Sum.elim x y with hz
  -- polynomials `f χ` whose values separate the points
  choose f hf hfε using fun χ => hsurj m₀ k₀ le_rfl le_rfl (ε χ)
  have hw : (fun p : (O →ₐ[K] K) × Mon ι κ m₀ k₀ => (f p.1).coeff p.2.1) ≠ 0 := fun h => by
    have h1 : f χ₀ = 0 := by
      rw [← Points.sum_monomial_coeff (hf χ₀)]
      exact Finset.sum_eq_zero fun s _ => by
        rw [show (f χ₀).coeff s.1 = 0 from congrFun h (χ₀, s), map_zero]
    have h2 := (hε χ₀).1
    rw [← hfε, h1, map_zero, map_zero] at h2
    exact zero_ne_one h2
  refine ⟨m₀ + m₀, k₀ + k₀, Module.finrank K O *
      H.height (fun p : (O →ₐ[K] K) × Mon ι κ m₀ k₀ => (f p.1).coeff p.2.1) +
    H.rho * Real.log ((Fintype.card ((O →ₐ[K] K) × Mon ι κ m₀ k₀) ^ Module.finrank K O : ℕ) : ℝ),
    fun m k hm hk => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m₀ + m' + m₀ := ⟨m - (m₀ + m₀), by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k₀ + k' + k₀ := ⟨k - (k₀ + k₀), by omega⟩
  -- the upper bound for the height of the tuple of the norms
  have key := Points.height_norm_le H b z hf hw
    (fun (p : (O →ₐ[K] K) → κ) χ => Points.powMon i₀ m' k' (p χ))
    (minors_ne_zero (Points.linearIndependent_evalMatrix b z (hsurj m₀ k₀ le_rfl le_rfl)))
    (Points.linearIndependent_evalMatrix b z
      (hsurj (m₀ + m' + m₀) (k₀ + k' + k₀) (by omega) (by omega)))
  rw [← Points.pl_eq_plucker H b z (hker _ _ (by omega) (by omega))
    (hsurj _ _ (by omega) (by omega))] at key
  -- the values of the norms, and the lower bound
  have hN : ∀ p : (O →ₐ[K] K) → κ, Algebra.norm K (aeval z
      (∑ χ, f χ * monomial (Points.powMon i₀ m' k' (p χ)).1 (1 : K))) =
      ∏ χ, χ (y (p χ)) ^ (k' * μ χ) := fun p => by
    rw [map_sum]
    simp_rw [map_mul, hfε, hz, Points.aeval_powMon y hx]
    rw [Points.norm_sum_separating hnorm hε]
    exact Finset.prod_congr rfl fun χ _ => by rw [map_pow, pow_mul]
  simp_rw [hN] at key
  have hlow := Points.le_height_prod_pow H (v := fun (χ : O →ₐ[K] K) j => χ (y j))
    (fun χ h => by simpa [hy] using congrFun h j₀) μ k' hβ
  rw [hμ] at hlow
  rw [show (((k₀ + k' + k₀ : ℕ) : ℝ) - (k₀ + k₀ : ℕ)) = k' by push_cast; ring]
  linarith

end GVFHeight

end P0102
