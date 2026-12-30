module

public import Formalized.P0102.PropertyU.Regular
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The affine ring of the cut and the Hilbert function in the bidegrees `(m, 0)`

Let `J = I + (s_1, …, s_d)` be as in `P0102.Bigraded.CutData`, and `O = P / dehom J i₀ j₀` its
affine ring.

* `P0102.Bigraded.comap_incl_cutIdeal`: the elements of `J` in `A = K[T_i]` form the ideal
  `Q + (s_1, …, s_d)`, where `Q = I ∩ A` is the ideal of the cone of `a`.
* `P0102.Bigraded.CutData.exists_pow_mul_mem`: a polynomial `f` in the `T_i` alone, homogeneous,
  that vanishes in `O` satisfies `T_{i₀} ^ t' f ∈ J` for some `t'`.
* `P0102.Bigraded.CutData.exists_rk_le`: if `O` has finite dimension, then
  `r_J(m, 0) ≤ dim O` for large `m`.

The tool is the substitution `P0102.Bigraded.substInr N : P → A` with `T_i ↦ T_i` and
`T'_j ↦ N_j`, for polynomials `N_j` in `A` that are homogeneous of one degree `n` and satisfy
`N_j(a) = c b_j` for one element `c` of `F`. It is the identity on `A`, and it fixes the `s_i`. It
maps `I` into `Q`: if `u` is a relation between the `a_i T` and the `b_j T'`, then `T' = c T ^ n`
gives a relation between the `a_i T` and the `N_j(a) T ^ n`, which is the value of `u(T_i, N_j)`
at the `a_i T`. So the substitution maps `J` into `Q + (s_1, …, s_d)`.

For the first statement take `N_j = 0`. For the second one take the numerators `N_j` of
`P0102.Bigraded.CutData`, with `N_j(a) = (G(a) ^ t / b_{j₀}) b_j` and `N_{j₀} = G ^ t`. By
`P0102.Bigraded.exists_pow_mul_mem_of_mem_dehom` there is an `e` with
`(T_{i₀} T'_{j₀}) ^ e f ∈ J`, and the substitution gives `T_{i₀} ^ e G ^ (t e) f ∈ J`. Every prime
ideal that contains `J` and `G` contains `T_{i₀}`, so a power of `T_{i₀}` is in
`J + (G ^ (t e))`, and the product of this power with `T_{i₀} ^ e f` is in `J`.

The third statement follows with `P0102.Bigraded.CutData.exists_regular`: for large `m` the
polynomials of bidegree `(m, 0)` modulo `J` embed into `O`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

/-- If every prime ideal that contains `J` and `g` contains `x`, and `g ^ n * f` is in `J`, then
`x ^ t * f` is in `J` for some `t`. -/
theorem exists_pow_mul_mem_of_forall_isPrime {A : Type*} [CommRing A] {J : Ideal A} {g x f : A}
    {n : ℕ} (h : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → J ≤ 𝔭 → g ∈ 𝔭 → x ∈ 𝔭) (hf : g ^ n * f ∈ J) :
    ∃ t : ℕ, x ^ t * f ∈ J := by
  have hx : x ∈ (Ideal.span {g ^ n} ⊔ J).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro 𝔭 ⟨hle, hp⟩
    exact h 𝔭 hp (le_sup_right.trans hle) (hp.mem_of_pow_mem n
      (hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))
  obtain ⟨t, ht⟩ := Ideal.mem_radical_iff.1 hx
  obtain ⟨r, u, hu, hru⟩ := Ideal.mem_span_singleton_sup.1 ht
  refine ⟨t, ?_⟩
  rw [← hru, add_mul, mul_assoc]
  exact J.add_mem (J.mul_mem_left _ hf) (J.mul_mem_right _ hu)

/-- The value of a homogeneous polynomial of degree `n` at a tuple `(p_i x)` is its value at
`(p_i)` times `x ^ n`. -/
theorem aeval_mul_const_of_isHomogeneous {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {f : MvPolynomial σ R} {n : ℕ} (hf : f.IsHomogeneous n) (p : σ → S) (x : S) :
    aeval (fun i => p i * x) f = aeval p f * x ^ n := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hf.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← Finset.prod_mul_distrib]
  simp only [mul_pow]

namespace Bigraded

/-! ### The substitution of polynomials in the `T_i` for the `T'_j` -/

section Subst

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F] {ι κ : Type*}

/-- The substitution `T_i ↦ T_i`, `T'_j ↦ N_j`, for polynomials `N_j` in the `T_i`. -/
def substInr (N : κ → MvPolynomial ι K) : MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial ι K :=
  aeval (Sum.elim X N)

/-- The substitution is the identity on the polynomials in the `T_i`. -/
theorem substInr_incl (N : κ → MvPolynomial ι K) (f : MvPolynomial ι K) :
    substInr N (incl K ι κ f) = f := by
  change aeval (Sum.elim X N) (rename Sum.inl f) = f
  rw [aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]

/-- The substitution fixes the sections `∑ i, ζ i * T_i ^ l`. -/
theorem substInr_cutPoly [Fintype ι] (N : κ → MvPolynomial ι K) (l : ℕ) (ζ : ι → K) :
    substInr N (cutPoly κ l ζ) = ∑ i, C (ζ i) * X i ^ l := by
  simp [substInr, cutPoly, map_sum]

theorem incl_sum_C_mul_X_pow [Fintype ι] (l : ℕ) (ζ : ι → K) :
    incl K ι κ (∑ i, C (ζ i) * X i ^ l) = cutPoly κ l ζ := by
  simp [incl, cutPoly, map_sum]

/-- A polynomial of bidegree `(m, 0)` is a polynomial in the `T_i` alone. -/
theorem exists_incl_eq_of_mem_piece {m : ℕ} {f : MvPolynomial (ι ⊕ κ) K}
    (hf : f ∈ piece K ι κ m 0) : ∃ f₀ : MvPolynomial ι K, incl K ι κ f₀ = f := by
  refine exists_rename_eq_of_vars_subset_range f Sum.inl Sum.inl_injective ?_
  rintro (i | j) hv
  · exact ⟨i, rfl⟩
  · obtain ⟨d, hd, hj⟩ := (mem_vars_iff_mem_support _).1 hv
    have h1 := Finsupp.le_weight_of_ne_zero' (w := bw ι κ) (Finsupp.mem_support_iff.1 hj)
    rw [hf (mem_support_iff.1 hd)] at h1
    exact absurd h1.2 (by simp [bw])

/-- Let the `N_j` be homogeneous of one degree, with `N_j(a) = b_j c` for one element `c` of `F`.
Then the substitution `T'_j ↦ N_j` maps the ideal of the pair `(a, b)` into the ideal of the cone
of `a`. -/
theorem substInr_mem_coneIdeal [Finite ι] [Finite κ] {a : ι → F} {b : κ → F}
    {N : κ → MvPolynomial ι K} {n : ℕ} (hN : ∀ j, (N j).IsHomogeneous n) {c : F}
    (hc : ∀ j, aeval a (N j) = b j * c) {u : MvPolynomial (ι ⊕ κ) K}
    (hu : u ∈ tupleIdeal K a b) : substInr N u ∈ coneIdeal K a := by
  rw [← comap_incl_tupleIdeal a b, Ideal.mem_comap]
  let Φ : MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial (Fin 2) F :=
    aeval (Sum.elim (fun i => C (a i) * X 0) (fun j => C (b j) * X 1))
  let τ : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F := aeval ![X 0, C c * X 0 ^ n]
  have key : Φ.comp ((rename Sum.inl).comp (substInr N)) = (τ.restrictScalars K).comp Φ := by
    refine algHom_ext fun s => ?_
    rcases s with i | j
    · simp [Φ, τ, substInr]
    · have h1 : aeval (fun i => C (a i) * X 0 : ι → MvPolynomial (Fin 2) F) (N j) =
          C (b j * c) * X 0 ^ n := by
        rw [aeval_mul_const_of_isHomogeneous (hN j) (fun i => C (a i)), ← hc j]
        congr 1
        exact aeval_algebraMap_apply (MvPolynomial (Fin 2) F) a (N j)
      have h2 : Φ (rename Sum.inl (N j)) = C (b j * c) * X 0 ^ n := by
        rw [← h1]
        simp only [Φ, aeval_rename, Sum.elim_comp_inl]
      have h3 : substInr N (X (Sum.inr j)) = N j := by simp [substInr]
      change Φ (rename Sum.inl (substInr N (X (Sum.inr j)))) = τ (Φ (X (Sum.inr j)))
      rw [h3, h2]
      simp [Φ, τ, mul_assoc]
  have hu' : Φ u = 0 := hu
  change Φ (rename Sum.inl (substInr N u)) = 0
  have h := DFunLike.congr_fun key u
  simpa [hu'] using h

end Subst

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F] {ι κ : Type*} [Fintype ι]
  [Finite κ] {a : ι → F} {b : κ → F} {i₀ : ι} {j₀ : κ} {l : ℕ} {ζs : List (ι → K)}

/-- The substitution `T'_j ↦ N_j` maps the cut ideal of `(a, b)` into the sum of the ideal of the
cone of `a` and the ideal of the sections. -/
theorem substInr_mem_of_mem_cutIdeal {N : κ → MvPolynomial ι K} {n : ℕ}
    (hN : ∀ j, (N j).IsHomogeneous n) {c : F} (hc : ∀ j, aeval a (N j) = b j * c)
    {u : MvPolynomial (ι ⊕ κ) K} (hu : u ∈ cutIdeal (tupleIdeal K a b) l ζs) :
    substInr N u ∈
      coneIdeal K a ⊔ Ideal.span {s | ∃ ζ ∈ ζs, s = ∑ i, C (ζ i) * X i ^ l} := by
  have h : cutIdeal (tupleIdeal K a b) l ζs ≤
      (coneIdeal K a ⊔ Ideal.span {s | ∃ ζ ∈ ζs, s = ∑ i, C (ζ i) * X i ^ l}).comap
        (substInr N : MvPolynomial (ι ⊕ κ) K →+* MvPolynomial ι K) := by
    refine sup_le (fun u hu => Ideal.mem_sup_left (substInr_mem_coneIdeal hN hc hu))
      (Ideal.span_le.2 ?_)
    rintro _ ⟨ζ, hζ, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨ζ, hζ, substInr_cutPoly N l ζ⟩)
  exact h hu

/-- The elements of the cut ideal that are polynomials in the `T_i` alone. -/
theorem comap_incl_cutIdeal (a : ι → F) (b : κ → F) (l : ℕ) (ζs : List (ι → K)) :
    (cutIdeal (tupleIdeal K a b) l ζs).comap (incl K ι κ) =
      coneIdeal K a ⊔ Ideal.span {s | ∃ ζ ∈ ζs, s = ∑ i, C (ζ i) * X i ^ l} := by
  refine le_antisymm (fun f hf => ?_) (sup_le ?_ (Ideal.span_le.2 ?_))
  · have h := substInr_mem_of_mem_cutIdeal (N := 0) (n := 0) (c := 0)
      (fun _ => isHomogeneous_zero _ _ _) (fun _ => by simp) (Ideal.mem_comap.1 hf)
    rwa [substInr_incl] at h
  · rw [← comap_incl_tupleIdeal a b]
    exact Ideal.comap_mono le_sup_left
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨ζ, hζ, incl_sum_C_mul_X_pow l ζ⟩)

/-- A homogeneous polynomial in the `T_i` alone that vanishes in the affine ring of the cut is
in the cut ideal after multiplication by a power of `T_{i₀}`. -/
theorem CutData.exists_pow_mul_mem (D : CutData a b i₀ j₀ l ζs) {m : ℕ}
    {f : MvPolynomial (ι ⊕ κ) K} (hf : f ∈ piece K ι κ m 0)
    (h : f ∈ dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀) :
    ∃ t' : ℕ, X (Sum.inl i₀) ^ t' * f ∈ cutIdeal (tupleIdeal K a b) l ζs := by
  obtain ⟨f₀, rfl⟩ := exists_incl_eq_of_mem_piece hf
  obtain ⟨e, he⟩ :=
    exists_pow_mul_mem_of_mem_dehom ((isBihom_tupleIdeal a b).cutIdeal l ζs) i₀ j₀ hf h
  have h1 := substInr_mem_of_mem_cutIdeal D.isHomogeneous_Nm
    (c := aeval a (D.G ^ D.t) / b j₀)
    (fun j => by rw [← mul_div_assoc, D.rel j, mul_div_cancel_left₀ _ D.ne_zero]) he
  have h2 : substInr D.Nm ((X (Sum.inl i₀) * X (Sum.inr j₀)) ^ e * incl K ι κ f₀) =
      D.G ^ (D.t * e) * (X i₀ ^ e * f₀) := by
    rw [map_mul, substInr_incl, map_pow, map_mul]
    simp only [substInr, aeval_X, Sum.elim_inl, Sum.elim_inr, D.Nm_eq]
    ring
  rw [h2, ← comap_incl_cutIdeal a b, Ideal.mem_comap, map_mul, map_pow] at h1
  obtain ⟨t, ht⟩ := exists_pow_mul_mem_of_forall_isPrime (x := X (Sum.inl i₀))
    (fun 𝔭 hp hJ hG => D.star 𝔭 hp hJ hG (Ideal.subset_span ⟨i₀, rfl⟩)) h1
  refine ⟨t + e, ?_⟩
  have h3 : incl K ι κ (X i₀ ^ e * f₀) = X (Sum.inl i₀) ^ e * incl K ι κ f₀ := by
    simp [incl]
  rwa [pow_add, mul_assoc, ← h3]

/-! ### The Hilbert function -/

omit [Fintype ι] in
/-- If the elements of bidegree `(n, k)` of the kernel of a linear map to a space `V` are in `J`,
then the Hilbert function of `J` in this bidegree is at most the dimension of `V`. -/
theorem rk_le_finrank_of_forall_mem [Finite ι] {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {J : Ideal (MvPolynomial (ι ⊕ κ) K)} {n k : ℕ}
    (φ : MvPolynomial (ι ⊕ κ) K →ₗ[K] V) (h : ∀ f ∈ piece K ι κ n k, φ f = 0 → f ∈ J) :
    rk J n k ≤ Module.finrank K V := by
  let β : Module.Basis (Mon ι κ n k) K (piece K ι κ n k) :=
    (basisRestrictSupport K {d | Finsupp.weight (bw ι κ) d = (n, k)}).map
      (LinearEquiv.ofEq _ _ (weightedHomogeneousSubmodule_eq_finsupp_supported ..).symm)
  have : Module.Finite K (piece K ι κ n k) := Module.Finite.of_basis β
  have hcard : Module.finrank K (piece K ι κ n k) = Nat.card (Mon ι κ n k) :=
    Module.finrank_eq_nat_card_basis β
  let ψ : piece K ι κ n k →ₗ[K] V := φ.domRestrict (piece K ι κ n k)
  have hker : Module.finrank K (LinearMap.ker ψ) ≤
      Module.finrank K ↥(piece K ι κ n k ⊓ J.restrictScalars K) := by
    rw [← Submodule.finrank_map_subtype_eq (piece K ι κ n k) (LinearMap.ker ψ)]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f.2, h f f.2 hf⟩
  have h1 := rk_add_finrank J n k
  have h2 := ψ.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (LinearMap.range ψ)
  omega

/-- For large `m` the Hilbert function of the cut in the bidegree `(m, 0)` is at most the
dimension of its affine ring. -/
theorem CutData.exists_rk_le (D : CutData a b i₀ j₀ l ζs)
    [Module.Finite K (MvPolynomial (ι ⊕ κ) K ⧸ dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀)] :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → rk (cutIdeal (tupleIdeal K a b) l ζs) m 0 ≤
      Module.finrank K
        (MvPolynomial (ι ⊕ κ) K ⧸ dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀) := by
  obtain ⟨m₀, hm₀⟩ := D.exists_regular
  refine ⟨m₀, fun m hm => rk_le_finrank_of_forall_mem
    (Ideal.Quotient.mkₐ K (dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀)).toLinearMap
    fun f hf h => hm₀ m hm 0 f hf (D.exists_pow_mul_mem hf ?_)⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

end Bigraded

end P0102
