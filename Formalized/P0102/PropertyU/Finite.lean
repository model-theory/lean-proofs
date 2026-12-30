module

public import Formalized.P0102.PropertyU.Regular
public import Formalized.P0102.PropertyU.Cut
public import Formalized.P0102.PropertyU.Degree

/-!
# The affine ring of the cut has finite dimension

Let `I` be the ideal of a pair of tuples `(a, b)` of elements of a field `F` of transcendence
degree `d` over `K`, and `J = I + (s_1, …, s_d)` for sections `s_i = ∑ i, ζ i * T_i ^ l`.

* `P0102.Bigraded.exists_rk_cutIdeal_le`: if each `s_i` is not a zero divisor modulo
  `I + (s_1, …, s_{i-1})` in large degrees, and a variable `T_{i₀}` is not a zero divisor modulo
  `J` in large degrees, then the Hilbert function `r_J(m, 0)` is bounded. Proof: let `r_i(n)` be
  the Hilbert function of `I + (s_1, …, s_i)` in the bidegree `(n, 0)`. For large `m` the function
  `m ↦ r_d(m) = r_J(m, 0)` is nondecreasing, because `T_{i₀}` is not a zero divisor
  (`P0102.Bigraded.rk_le_rk_of_regular`). By `P0102.Bigraded.sum_rk_cut_le`, `r_i(n)` is at least
  the sum of the `r_{i+1}(n - j l)` with `j ≤ N`. So `r_{d-e}(n) ≥ r_J(m, 0) (N + 1) ^ e` for all
  `n ≥ m + e N l`, by induction on `e` (`P0102.Bigraded.mul_pow_le_of_sum_le`). For `e = d`,
  `N = m` and `n = (d + 1) m l` this gives `r_J(m, 0) (m + 1) ^ d ≤ r_0(n) ≤ C (n + 1) ^ d`
  (`P0102.exists_secRank_le`), and so `r_J(m, 0) ≤ C ((d + 1) l) ^ d`.
* `P0102.Bigraded.CutData.finite`: with the data of `P0102.Bigraded.CutData`, the affine ring
  `O = P / dehom J i₀ j₀` has finite dimension if `r_J(m, 0)` is bounded. Proof: the images
  `V_{m,0}` in `O` of the polynomials of bidegree `(m, 0)` increase with `m`, because the class of
  `T_{i₀}` is `1`, and `dim V_{m,0} ≤ r_J(m, 0)`. So one of them contains all the others. It is a
  subalgebra `A` of finite dimension that contains the classes of the `T_i`
  (`P0102.Bigraded.exists_finite_subalgebra`). The class of `G` is in `A`, and it is a unit of `O`
  (`P0102.Bigraded.CutData.isUnit_mk_G`); so it is a unit of `A`. The class of `G ^ t T'_j` is the
  class of `N_j`. So `A` contains the classes of the `T'_j`, and `A = O`.
* `P0102.Bigraded.exists_surjective_of_finite`: if `O` has finite dimension, then the polynomials
  of every large bidegree map onto `O`: the elements of a finite set that spans `O` are classes of
  bihomogeneous polynomials, and the bidegrees of these can be raised.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

namespace Bigraded

/-! ### A count -/

/-- If each of the functions `r_0, …, r_d` is at least the sum of the values of the next one at the
places `n - j l` with `j ≤ N`, and `c ≤ r_d n` for `n ≥ m`, then `c (N + 1) ^ e ≤ r_{d - e} n` for
`n ≥ m + e N l`. -/
theorem mul_pow_le_of_sum_le {r : ℕ → ℕ → ℕ} {d l m₀ : ℕ}
    (h : ∀ i < d, ∀ n N, m₀ + N * l ≤ n →
      ∑ j ∈ Finset.range (N + 1), r (i + 1) (n - j * l) ≤ r i n)
    {c m : ℕ} (hm : m₀ ≤ m) (hc : ∀ n, m ≤ n → c ≤ r d n) (N : ℕ) {e : ℕ} (he : e ≤ d) :
    ∀ n, m + e * (N * l) ≤ n → c * (N + 1) ^ e ≤ r (d - e) n := by
  induction e with
  | zero => intro n hn; simpa using hc n (by simpa using hn)
  | succ e ih =>
    intro n hn
    rw [Nat.add_mul, Nat.one_mul] at hn
    have h1 := h (d - (e + 1)) (by omega) n N (by omega)
    rw [show d - (e + 1) + 1 = d - e by omega] at h1
    refine le_trans ?_ h1
    calc c * (N + 1) ^ (e + 1) = ∑ _j ∈ Finset.range (N + 1), c * (N + 1) ^ e := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j hj => ih (Nat.le_of_succ_le he) _ ?_
    have hj' : j * l ≤ N * l := Nat.mul_le_mul_right l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    omega

/-- A number `c` with `c (N + 1) ^ d ≤ r n ≤ C (n + 1) ^ d` for all `n ≥ m + d N l` is at most
`C ((d + 1) l) ^ d`: take `N = m` and `n = (d + 1) m l`. -/
theorem le_of_forall_mul_pow_le {r : ℕ → ℕ} {d l c m : ℕ} (hl : 0 < l) {C : ℝ}
    (hC : ∀ n, (r n : ℝ) ≤ C * ((n : ℝ) + 1) ^ d)
    (h : ∀ N n, m + d * (N * l) ≤ n → c * (N + 1) ^ d ≤ r n) :
    (c : ℝ) ≤ C * (((d + 1) * l : ℕ) : ℝ) ^ d := by
  have hC0 : 0 ≤ C := by simpa using (Nat.cast_nonneg (r 0)).trans (hC 0)
  have hml : m ≤ m * l := Nat.le_mul_of_pos_right m hl
  have h1 : ((c * (m + 1) ^ d : ℕ) : ℝ) ≤ r ((d + 1) * (m * l)) :=
    Nat.cast_le.2 (h m _ (by rw [Nat.add_mul]; omega))
  have h2 : (((d + 1) * (m * l) : ℕ) : ℝ) + 1 ≤ ((m : ℝ) + 1) * (((d + 1) * l : ℕ) : ℝ) := by
    have h3 : (d + 1) * (m * l) + 1 ≤ (m + 1) * ((d + 1) * l) := by
      have : 0 < (d + 1) * l := Nat.mul_pos d.succ_pos hl
      calc (d + 1) * (m * l) + 1 ≤ m * ((d + 1) * l) + (d + 1) * l := by
            rw [Nat.mul_left_comm]; omega
        _ = _ := by ring
    exact_mod_cast h3
  have h4 : (c : ℝ) * ((m : ℝ) + 1) ^ d ≤ C * (((d + 1) * l : ℕ) : ℝ) ^ d * ((m : ℝ) + 1) ^ d := by
    calc (c : ℝ) * ((m : ℝ) + 1) ^ d = ((c * (m + 1) ^ d : ℕ) : ℝ) := by push_cast; ring
      _ ≤ C * ((((d + 1) * (m * l) : ℕ) : ℝ) + 1) ^ d := h1.trans (hC _)
      _ ≤ C * (((m : ℝ) + 1) * (((d + 1) * l : ℕ) : ℝ)) ^ d := by gcongr
      _ = _ := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right h4 (by positivity)

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F] {ι κ : Type*} [Fintype ι]
  [Finite κ] {a : ι → F} {b : κ → F} {i₀ : ι} {j₀ : κ} {l : ℕ} {ζs : List (ι → K)}

/-! ### The Hilbert function of the cut is bounded -/

/-- The cut by the first `i + 1` sections is the cut by the first `i` sections and one more. -/
theorem cutIdeal_take_succ (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (l : ℕ) {i : ℕ}
    (hi : i < ζs.length) :
    cutIdeal J l (ζs.take (i + 1)) =
      cutIdeal J l (ζs.take i) ⊔ Ideal.span {cutPoly κ l ζs[i]} := by
  rw [List.take_succ_eq_append_getElem hi, cutIdeal_append_singleton]

omit [Finite κ] in
/-- A variable `T_i` is a section of degree `1`. -/
theorem cutPoly_one_single [DecidableEq ι] (i₀ : ι) :
    cutPoly κ 1 (Pi.single i₀ (1 : K)) = X (Sum.inl i₀) := by
  simp [cutPoly, Pi.single_apply]

/-- If `T_{i₀}` is not a zero divisor modulo `J` in the bidegrees `(m, 0)` with `m ≥ m₀`, then the
Hilbert function `m ↦ r_J(m, 0)` is nondecreasing for `m ≥ m₀`. -/
theorem rk_le_rk_of_regular {J : Ideal (MvPolynomial (ι ⊕ κ) K)} (hJ : IsBihom J) {m₀ : ℕ} (i₀ : ι)
    (hreg₀ : ∀ m, m₀ ≤ m → ∀ f ∈ piece K ι κ m 0, X (Sum.inl i₀) * f ∈ J → f ∈ J)
    {m n : ℕ} (hm : m₀ ≤ m) (hmn : m ≤ n) : rk J m 0 ≤ rk J n 0 := by
  classical
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have h := rk_eq_rk_sup_span_add hJ (Pi.single i₀ 1) 1 (n := n) (k := 0)
      (by rw [cutPoly_one_single]; exact hreg₀ n (hm.trans hmn))
    rw [Nat.add_comm n 1, h]
    exact ih.trans (Nat.le_add_left _ _)

/-- The Hilbert function of the cut by `d` sections is bounded in the bidegrees `(m, 0)`. -/
theorem exists_rk_cutIdeal_le (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F)
    (b : κ → F) (hl : 0 < l) (hlen : ζs.length = dimF K F) {m₀ : ℕ}
    (hreg : ∀ (i : ℕ) (hi : i < ζs.length), ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k,
      cutPoly κ l ζs[i] * f ∈ cutIdeal (tupleIdeal K a b) l (ζs.take i) →
        f ∈ cutIdeal (tupleIdeal K a b) l (ζs.take i))
    (i₀ : ι)
    (hreg₀ : ∀ m, m₀ ≤ m → ∀ f ∈ piece K ι κ m 0,
      X (Sum.inl i₀) * f ∈ cutIdeal (tupleIdeal K a b) l ζs →
        f ∈ cutIdeal (tupleIdeal K a b) l ζs) :
    ∃ C : ℕ, ∀ m, rk (cutIdeal (tupleIdeal K a b) l ζs) m 0 ≤ C := by
  have hJ (s : List (ι → K)) : IsBihom (cutIdeal (tupleIdeal K a b) l s) :=
    (isBihom_tupleIdeal a b).cutIdeal l s
  obtain ⟨C, hC⟩ := exists_secRank_le hF a
  let r (i n : ℕ) : ℕ := rk (cutIdeal (tupleIdeal K a b) l (ζs.take i)) n 0
  have hr0 (n : ℕ) : r 0 n = secRank K a n := by
    simp only [r, List.take_zero, cutIdeal_nil, rk_tupleIdeal_zero]
  have hrd (n : ℕ) : r ζs.length n = rk (cutIdeal (tupleIdeal K a b) l ζs) n 0 := by
    simp only [r, List.take_length]
  have hstep : ∀ i < ζs.length, ∀ n N, m₀ + N * l ≤ n →
      ∑ j ∈ Finset.range (N + 1), r (i + 1) (n - j * l) ≤ r i n := by
    intro i hi n N hn
    simp only [r, cutIdeal_take_succ _ l hi]
    exact sum_rk_cut_le (hJ _) ζs[i] (hreg i hi) hn 0
  have hbound (m : ℕ) (hm : m₀ ≤ m) : (rk (cutIdeal (tupleIdeal K a b) l ζs) m 0 : ℝ) ≤
      C * (((ζs.length + 1) * l : ℕ) : ℝ) ^ ζs.length := by
    refine le_of_forall_mul_pow_le (r := r 0) (m := m) hl (fun n => ?_) fun N n hn => ?_
    · rw [hr0, hlen]
      exact hC n
    · have h := mul_pow_le_of_sum_le hstep hm (c := rk (cutIdeal (tupleIdeal K a b) l ζs) m 0)
        (fun n hn => by rw [hrd]; exact rk_le_rk_of_regular (hJ ζs) i₀ hreg₀ hm hn) N le_rfl n hn
      rwa [Nat.sub_self] at h
  refine ⟨⌈C * (((ζs.length + 1) * l : ℕ) : ℝ) ^ ζs.length⌉₊ +
    ∑ m ∈ Finset.range m₀, rk (cutIdeal (tupleIdeal K a b) l ζs) m 0, fun m => ?_⟩
  rcases lt_or_ge m m₀ with hm | hm
  · exact (Finset.single_le_sum (f := fun m => rk (cutIdeal (tupleIdeal K a b) l ζs) m 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hm)).trans (Nat.le_add_left _ _)
  · exact (Nat.cast_le.1 ((hbound m hm).trans (Nat.le_ceil _))).trans (Nat.le_add_right _ _)

/-! ### The affine ring has finite dimension -/

section Image

variable (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (i₀ : ι) (j₀ : κ)

/-- The space `V_{m, k}`: the image in the affine ring `P / dehom J i₀ j₀` of the polynomials of
bidegree `(m, k)`. -/
def pieceImage (m k : ℕ) : Submodule K (MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀) :=
  (piece K ι κ m k).map (Ideal.Quotient.mkₐ K (dehom J i₀ j₀)).toLinearMap

omit [Fintype ι] [Finite κ] in
theorem mk_mem_pieceImage {m k : ℕ} {f : MvPolynomial (ι ⊕ κ) K} (hf : f ∈ piece K ι κ m k) :
    Ideal.Quotient.mk (dehom J i₀ j₀) f ∈ pieceImage J i₀ j₀ m k :=
  ⟨f, hf, rfl⟩

omit [Fintype ι] [Finite κ] in
theorem pieceImage_mono [Finite ι] [Finite κ] {m k m' k' : ℕ} (hm : m ≤ m') (hk : k ≤ k') :
    pieceImage J i₀ j₀ m k ≤ pieceImage J i₀ j₀ m' k' := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', h⟩ := exists_piece_mk_eq_of_le J i₀ j₀ hm hk hf
  exact ⟨f', hf', h⟩

omit [Fintype ι] [Finite κ] in
theorem mul_mem_pieceImage {m k m' k' : ℕ} {x y : MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀}
    (hx : x ∈ pieceImage J i₀ j₀ m k) (hy : y ∈ pieceImage J i₀ j₀ m' k') :
    x * y ∈ pieceImage J i₀ j₀ (m + m') (k + k') := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨f * g, IsWeightedHomogeneous.mul hf hg,
    map_mul (Ideal.Quotient.mkₐ K (dehom J i₀ j₀)) f g⟩

/-- The dimension of `V_{m, k}` is at most `r_J(m, k)`, because the elements of `J` have the image
`0`. -/
theorem finrank_pieceImage_le (m k : ℕ) : Module.Finite K (pieceImage J i₀ j₀ m k) ∧
    Module.finrank K (pieceImage J i₀ j₀ m k) ≤ rk J m k := by
  let β : Module.Basis (Mon ι κ m k) K (piece K ι κ m k) :=
    (basisRestrictSupport K {d | Finsupp.weight (bw ι κ) d = (m, k)}).map
      (LinearEquiv.ofEq _ _ (weightedHomogeneousSubmodule_eq_finsupp_supported ..).symm)
  have hfin : Module.Finite K (piece K ι κ m k) := Module.Finite.of_basis β
  have hcard : Module.finrank K (piece K ι κ m k) = Nat.card (Mon ι κ m k) :=
    Module.finrank_eq_nat_card_basis β
  let ψ : piece K ι κ m k →ₗ[K] MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀ :=
    (Ideal.Quotient.mkₐ K (dehom J i₀ j₀)).toLinearMap.domRestrict (piece K ι κ m k)
  have hψ : LinearMap.range ψ = pieceImage J i₀ j₀ m k := LinearMap.range_domRestrict _ _
  have hker : Module.finrank K ↥(piece K ι κ m k ⊓ J.restrictScalars K) ≤
      Module.finrank K (LinearMap.ker ψ) := by
    rw [← Submodule.finrank_map_subtype_eq (piece K ι κ m k) (LinearMap.ker ψ)]
    refine Submodule.finrank_mono ?_
    rintro f ⟨hf, hfJ⟩
    exact ⟨⟨f, hf⟩, Ideal.Quotient.eq_zero_iff_mem.2 (le_dehom J i₀ j₀ hfJ), rfl⟩
  have h1 := rk_add_finrank J m k
  have h2 := ψ.finrank_range_add_finrank_ker
  rw [hψ] at h2
  exact ⟨hψ ▸ inferInstance, by omega⟩

/-- If the Hilbert function `m ↦ r_J(m, 0)` is bounded, then a subalgebra of finite dimension
contains the classes of all `T_i`: the spaces `V_{m, 0}` increase with `m`, their dimensions are
bounded, and so one of them contains all the others and is closed under products. -/
theorem exists_finite_subalgebra {C : ℕ} (hC : ∀ m, rk J m 0 ≤ C) :
    ∃ A : Subalgebra K (MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀), Module.Finite K A ∧
      ∀ i, Ideal.Quotient.mk (dehom J i₀ j₀) (X (Sum.inl i)) ∈ A := by
  have hbdd : BddAbove (Set.range fun m => Module.finrank K (pieceImage J i₀ j₀ m 0)) :=
    ⟨C, by rintro _ ⟨m, rfl⟩; exact (finrank_pieceImage_le J i₀ j₀ m 0).2.trans (hC m)⟩
  obtain ⟨M, hM⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  have hle (m : ℕ) : pieceImage J i₀ j₀ m 0 ≤ pieceImage J i₀ j₀ M 0 := by
    have hfin := (finrank_pieceImage_le J i₀ j₀ (max m M) 0).1
    have h := Submodule.eq_of_le_of_finrank_le
      (pieceImage_mono J i₀ j₀ (le_max_right m M) le_rfl)
      ((le_csSup hbdd ⟨max m M, rfl⟩).trans hM.ge)
    exact (pieceImage_mono J i₀ j₀ (le_max_left m M) le_rfl).trans h.ge
  refine ⟨(pieceImage J i₀ j₀ M 0).toSubalgebra ?_ fun x y hx hy => ?_,
    (finrank_pieceImage_le J i₀ j₀ M 0).1, fun i => ?_⟩
  · exact hle 0 (mk_mem_pieceImage J i₀ j₀ (isWeightedHomogeneous_one K _))
  · exact hle (M + M) (mul_mem_pieceImage J i₀ j₀ hx hy)
  · exact hle 1 (mk_mem_pieceImage J i₀ j₀ (isWeightedHomogeneous_X K _ (Sum.inl i)))

end Image

omit [Finite κ] in
/-- The class of the denominator `G` in the affine ring is a unit: a maximal ideal that contains
it would contain `T_{i₀}`, and the class of `T_{i₀}` is `1`. -/
theorem CutData.isUnit_mk_G (D : CutData a b i₀ j₀ l ζs) :
    IsUnit (Ideal.Quotient.mk (dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀)
      (incl K ι κ D.G)) := by
  by_contra h
  obtain ⟨𝔪, hm, hG⟩ := exists_max_ideal_of_mem_nonunits h
  have hprime := hm.isPrime
  have h1 := D.star (𝔪.comap (Ideal.Quotient.mk _)) (Ideal.comap_isPrime _ _)
    (fun f hf => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (le_dehom _ i₀ j₀ hf)]
      exact 𝔪.zero_mem) hG
  have h2 := h1 (Ideal.subset_span (Set.mem_range_self i₀))
  rw [Ideal.mem_comap, mk_dehom_X_inl] at h2
  exact hprime.ne_top ((Ideal.eq_top_iff_one 𝔪).2 h2)

/-- The affine ring of the cut has finite dimension if the Hilbert function of the cut is bounded
in the bidegrees `(m, 0)`. -/
theorem CutData.finite (D : CutData a b i₀ j₀ l ζs)
    (hC : ∃ C : ℕ, ∀ m, rk (cutIdeal (tupleIdeal K a b) l ζs) m 0 ≤ C) :
    Module.Finite K
      (MvPolynomial (ι ⊕ κ) K ⧸ dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀) := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨A, hfin, hX⟩ := exists_finite_subalgebra (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀ hC
  let q : MvPolynomial (ι ⊕ κ) K →ₐ[K]
      MvPolynomial (ι ⊕ κ) K ⧸ dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀ :=
    Ideal.Quotient.mkₐ K _
  have hincl (p : MvPolynomial ι K) : q (incl K ι κ p) ∈ A := by
    have h : (q.comp (rename Sum.inl)).range ≤ A := by
      rw [← Algebra.map_top, ← adjoin_range_X, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [AlgHom.comp_apply, rename_X]
      exact hX i
    exact h ⟨p, rfl⟩
  have hart : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨g, hg⟩ : ∃ g : A, A.val g * q (incl K ι κ D.G) = 1 := by
    have h : IsUnit (⟨q (incl K ι κ D.G), hincl _⟩ : A) :=
      IsArtinianRing.isUnit_of_mem_nonZeroDivisors
        (comap_nonZeroDivisors_le_of_injective (f := A.val) Subtype.val_injective
          D.isUnit_mk_G.mem_nonZeroDivisors)
    obtain ⟨g, hg⟩ := h.exists_left_inv
    exact ⟨g, congrArg Subtype.val hg⟩
  have hY (j : κ) : q (X (Sum.inr j)) ∈ A := by
    have h1 : q (incl K ι κ D.G) ^ D.t * q (X (Sum.inr j)) = q (incl K ι κ (D.Nm j)) := by
      have h : q (incl K ι κ (D.G ^ D.t) * X (Sum.inr j) -
          incl K ι κ (D.Nm j) * X (Sum.inr j₀)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (le_dehom _ i₀ j₀ (Ideal.mem_sup_left (D.rel_mem j)))
      have hj₀ : q (X (Sum.inr j₀)) = 1 := mk_dehom_X_inr _ i₀ j₀
      rwa [map_sub, map_mul, map_mul, hj₀, mul_one, sub_eq_zero, map_pow, map_pow] at h
    have h2 : q (X (Sum.inr j)) = A.val g ^ D.t * q (incl K ι κ (D.Nm j)) := by
      rw [← h1, ← mul_assoc, ← mul_pow, hg, one_pow, one_mul]
    rw [h2]
    exact A.mul_mem (A.pow_mem g.2 _) (hincl _)
  have htop : q.range ≤ A := by
    rw [← Algebra.map_top, ← adjoin_range_X, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i | j, rfl⟩, rfl⟩
    exacts [hX i, hY j]
  refine Module.Finite.of_surjective A.val.toLinearMap fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨⟨q p, htop ⟨p, rfl⟩⟩, rfl⟩

omit [Fintype ι] [Finite κ] in
/-- If the affine ring of an ideal has finite dimension, then the polynomials of every large
bidegree map onto it. -/
theorem exists_surjective_of_finite [Finite κ] [Finite ι]
    (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (i₀ : ι) (j₀ : κ)
    [Module.Finite K (MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀)] :
    ∃ m₀ k₀ : ℕ, ∀ m k, m₀ ≤ m → k₀ ≤ k → ∀ o : MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀,
      ∃ f ∈ piece K ι κ m k, Ideal.Quotient.mk (dehom J i₀ j₀) f = o := by
  obtain ⟨r, o, ho⟩ := Module.Finite.exists_fin (R := K)
    (M := MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀)
  choose n k f hf hfo using fun i => exists_piece_mk_eq J i₀ j₀ (o i)
  refine ⟨Finset.univ.sup n, Finset.univ.sup k, fun m' k' hm hk x => ?_⟩
  have h : (⊤ : Submodule K (MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀)) ≤
      (piece K ι κ m' k').map (Ideal.Quotient.mkₐ K (dehom J i₀ j₀)).toLinearMap := by
    rw [← ho, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f', hf', h⟩ := exists_piece_mk_eq_of_le J i₀ j₀
      ((Finset.le_sup (Finset.mem_univ i)).trans hm)
      ((Finset.le_sup (Finset.mem_univ i)).trans hk) (hf i)
    exact ⟨f', hf', h.trans (hfo i)⟩
  exact h (Submodule.mem_top (x := x))

end Bigraded

end P0102
