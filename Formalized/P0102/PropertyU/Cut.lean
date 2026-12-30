module

public import Formalized.P0102.PropertyU.Step
public import Formalized.P0102.PropertyU.Bigraded

import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# The arithmetic Hilbert function under a cut

Let `J` be a bihomogeneous ideal of `K[T_i, T'_j]` and `s = ∑ i, ζ i * T_i ^ l` with roots of
unity `ζ i`; `J' = J + (s)`. The multiplication by `s` sends the polynomials of bidegree `(n, k)`
to those of bidegree `(l + n, k)`. Its transpose `Θ` sends the linear forms on `P_{l+n,k}` that
vanish on `J` to linear forms on `P_{n,k}` that vanish on `J`. The kernel of `Θ` on these forms
is the space of the forms that vanish on `J'`, and if `s` is not a zero divisor modulo `J` in
bidegree `(n, k)`, then every form on `P_{n,k}` that vanishes on `J` is in the image. A row of the
matrix of `Θ` is a list of the roots of unity `ζ i`. So the inequality for the kernel and the
image of a matrix (`P0102.GVFHeight.subHeight_ker_add_subHeight_map_le`) gives the first two
statements, and the last three follow by induction.

* `P0102.GVFHeight.pl_sup_span_le`: `h_{J'}(n, k) + c r_{J'}(n, k) ≤ h_J(n, k) + c r_J(n, k)` with
  `c = ρ log #ι`, for all `n`, `k`.
* `P0102.GVFHeight.pl_sup_span_add_le`: if `s` is not a zero divisor modulo `J` in bidegree
  `(n, k)`, then `h_{J'}(l + n, k) + h_J(n, k) ≤ h_J(l + n, k) + c r_J(n, k)`, and
  `r_J(l + n, k) = r_{J'}(l + n, k) + r_J(n, k)` (`P0102.Bigraded.rk_eq_rk_sup_span_add`).
* `P0102.GVFHeight.pl_cut`: if `s` is not a zero divisor modulo `J` in the bidegrees `(m, k)` with
  `m ≥ m₀`, and `m₀ + j₁ l ≤ n`, then
  `∑ j ≤ j₁, h_{J'}(n - j l, k) ≤ h_J(n, k) + c (j₁ + 1) r_J(n, k)`.
* `P0102.Bigraded.sum_rk_cut_le`: under the same hypothesis
  `∑ j ≤ j₁, r_{J'}(n - j l, k) ≤ r_J(n, k)`.
* `P0102.Bigraded.rk_le_sum_rk_cut`:
  `r_J(n, k) ≤ ∑ j ≤ j₁, r_{J'}(n - j l, k) + r_J(n - (j₁ + 1) l, k)`. This holds for all `n` and
  without the hypothesis on `s` (`P0102.Bigraded.rk_le_sum_rk_sup_span_add`).

This is the lower bound for the arithmetic Hilbert function of a variety by those of a
hypersurface section. No absolute value is used.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

open Bigraded

/-! ### Short lists -/

/-- A sum of vectors, each with an entry of the tuple `w` at one place and zeros elsewhere, is a
short list. This is the converse of `P0102.IsListRow.exists_sum_single`. -/
theorem IsListRow.of_sum_single {K : Type*} [AddCommMonoid K] {ι τ α : Type*} [Fintype α]
    [DecidableEq ι] {w : τ → K} {v : ι → K} (f : α → ι) (u : α → τ)
    (h : v = ∑ a, Pi.single (f a) (w (u a))) : IsListRow w (Fintype.card α) v := by
  classical
  refine ⟨(Finset.univ : Finset α).toList.map fun a => (f a, u a), by simp, fun i => ?_⟩
  rw [h, Finset.sum_apply, ← Finset.sum_map_toList, List.filter_map, List.map_map]
  simp only [Pi.single_apply, eq_comm (a := i), List.sum_map_ite, List.map_const',
    List.sum_replicate, smul_zero, add_zero]
  congr!
  exact decide_eq_decide.2 Iff.rfl

variable {e : ℝ} {K : Type*} [Field K] (H : GVFHeight e K) {ι κ : Type*} [Fintype ι] [Finite κ]
  {J : Ideal (MvPolynomial (ι ⊕ κ) K)} {ζ : ι → K} {l : ℕ}

namespace Bigraded

/-! ### The multiplication by `s` and its transpose -/

omit [Finite κ] in
/-- A row of the matrix of the multiplication by `∑ i, ζ i * T_i ^ l` is a list of the `ζ i`. -/
theorem isListRow_mulMatrix_cutPoly (ζ : ι → K) (l n k : ℕ) (m : Mon ι κ n k) :
    IsListRow ζ (Fintype.card ι) (mulMatrix (cutPoly κ l ζ) n k (l + n) k m) := by
  classical
  have hw : ∀ i : ι, Finsupp.weight (bw ι κ) (Finsupp.single (Sum.inl i) l + m.1) =
      (l + n, k) := fun i => by
    rw [map_add, m.2, Finsupp.weight_single]
    simp [bw]
  refine .of_sum_single (fun i => (⟨Finsupp.single (Sum.inl i) l + m.1, hw i⟩ : Mon ι κ (l + n) k))
    id (funext fun m' => ?_)
  rw [mulMatrix, cutPoly, Finset.sum_mul, coeff_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial, Pi.single_apply]
  simp only [Subtype.ext_iff, eq_comm (a := m'.1), id]

/-- The product of `s` and a polynomial of bidegree `(n, k)` has the bidegree `(l + n, k)`. -/
theorem cutPoly_mul_mem_piece (ζ : ι → K) (l : ℕ) {n k : ℕ} {g : MvPolynomial (ι ⊕ κ) K}
    (hg : g ∈ piece K ι κ n k) : cutPoly κ l ζ * g ∈ piece K ι κ (l + n) k := by
  simpa only [zero_add] using mul_mem_piece (cutPoly_mem_piece l ζ) hg

/-- The transpose of the multiplication by `s = ∑ i, ζ i * T_i ^ l` sends the form `c` to the form
`g ↦ c (s * g)`. -/
theorem pair_mulVec_cutPoly (ζ : ι → K) (l : ℕ) {n k : ℕ} (c : Mon ι κ (l + n) k → K)
    {g : MvPolynomial (ι ⊕ κ) K} (hg : g ∈ piece K ι κ n k) :
    pair ((mulMatrix (cutPoly κ l ζ) n k (l + n) k).mulVec c) g = pair c (cutPoly κ l ζ * g) := by
  have key : ∀ k' (_ : 0 + k = k') (c : Mon ι κ (l + n) k' → K),
      pair ((mulMatrix (cutPoly κ l ζ) n k (l + n) k').mulVec c) g =
        pair c (cutPoly κ l ζ * g) := by
    rintro _ rfl c
    exact pair_mulVec (cutPoly_mem_piece l ζ) c hg
  exact key k (zero_add k) c

/-- The elements of bidegree `(l + n, k)` of `J + (s)`. -/
theorem mem_sup_span_cutPoly_iff (hJ : IsBihom J) (ζ : ι → K) (l : ℕ) {n k : ℕ}
    {f : MvPolynomial (ι ⊕ κ) K} (hf : f ∈ piece K ι κ (l + n) k) :
    f ∈ J ⊔ Ideal.span {cutPoly κ l ζ} ↔ ∃ g ∈ piece K ι κ n k, f - cutPoly κ l ζ * g ∈ J :=
  mem_sup_span_iff hJ (cutPoly_mem_piece l ζ) (by rwa [zero_add])

/-- Every linear function of the coordinates of a form on the polynomials of bidegree `(n, k)` is
the value of the form at a polynomial of this bidegree. -/
theorem exists_mem_piece_forall_pair_eq {n k : ℕ} (φ : (Mon ι κ n k → K) →ₗ[K] K) :
    ∃ g ∈ piece K ι κ n k, ∀ c, pair c g = φ c := by
  classical
  refine ⟨∑ m, φ (Pi.single m 1) • monomial m.1 1,
    Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (monomial_mem_piece m), fun c => ?_⟩
  rw [pair_eq_sum, LinearMap.pi_apply_eq_sum_univ φ c]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_eq_mul, coeff_sum, Finset.sum_eq_single m]
  · rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial, ite_eq_left rfl, smul_eq_mul,
      mul_one]
    congr! 2
    funext m'
    simp [Pi.single_apply, eq_comm]
  · intro m' _ hm'
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial,
      ite_eq_right fun h => hm' (Subtype.ext h.symm), smul_zero]
  · exact fun h => absurd (Finset.mem_univ m) h

/-- The forms that vanish on `J + (s)` are the forms that vanish on `J` and are killed by the
transpose of the multiplication by `s`. -/
theorem dual_sup_span_eq (hJ : IsBihom J) (ζ : ι → K) (l n k : ℕ) :
    dual (J ⊔ Ideal.span {cutPoly κ l ζ}) (l + n) k =
      dual J (l + n) k ⊓
        LinearMap.ker (mulMatrix (cutPoly κ l ζ) n k (l + n) k).mulVecLin := by
  refine le_antisymm (le_inf (dual_anti le_sup_left _ _) fun c hc => ?_) fun c hc f hf hfp => ?_
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext m
    rw [← pair_monomial (Matrix.mulVec _ c) m, pair_mulVec_cutPoly ζ l c (monomial_mem_piece m)]
    exact hc _ (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      (cutPoly_mul_mem_piece ζ l (monomial_mem_piece m))
  · obtain ⟨g, hg, hfg⟩ := (mem_sup_span_cutPoly_iff hJ ζ l hfp).1 hf
    have h1 : pair c (cutPoly κ l ζ * g) = 0 := by
      rw [← pair_mulVec_cutPoly ζ l c hg, ← Matrix.mulVecLin_apply, LinearMap.mem_ker.1 hc.2]
      simp [pair_eq_sum]
    have h2 : pair c (f - cutPoly κ l ζ * g) = pair c f - pair c (cutPoly κ l ζ * g) := by
      simp only [pair_eq_sum, AddMonoidAlgebra.coeff_sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hc.1 _ hfg (Submodule.sub_mem _ hfp (cutPoly_mul_mem_piece ζ l hg)), h1, sub_zero] at h2
    exact h2.symm

/-- The image of the transpose of the multiplication by `s` consists of forms that vanish on
`J`. -/
theorem map_mulVecLin_dual_le (ζ : ι → K) (l n k : ℕ) :
    (dual J (l + n) k).map (mulMatrix (cutPoly κ l ζ) n k (l + n) k).mulVecLin ≤ dual J n k := by
  rintro _ ⟨c, hc, rfl⟩ f hf hfp
  rw [Matrix.mulVecLin_apply, pair_mulVec_cutPoly ζ l c hfp]
  exact hc _ (J.mul_mem_left _ hf) (cutPoly_mul_mem_piece ζ l hfp)

/-- If `s` is not a zero divisor modulo `J` in bidegree `(n, k)`, then every form that vanishes
on `J` is in the image of the transpose of the multiplication by `s`. -/
theorem map_mulVecLin_dual_eq (ζ : ι → K) (l : ℕ) {n k : ℕ}
    (hreg : ∀ f ∈ piece K ι κ n k, cutPoly κ l ζ * f ∈ J → f ∈ J) :
    (dual J (l + n) k).map (mulMatrix (cutPoly κ l ζ) n k (l + n) k).mulVecLin = dual J n k := by
  refine le_antisymm (map_mulVecLin_dual_le ζ l n k) fun μ hμ => ?_
  by_contra h
  obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  obtain ⟨g, hg, hφg⟩ := exists_mem_piece_forall_pair_eq φ
  refine hφ ((hφg μ).symm.trans (hμ g (hreg g hg ?_) hg))
  by_contra hsg
  obtain ⟨c, hc, hc'⟩ := exists_mem_dual_pair_ne_zero (cutPoly_mul_mem_piece ζ l hg) hsg
  refine hc' ?_
  rw [← pair_mulVec_cutPoly ζ l c hg, hφg, ← Matrix.mulVecLin_apply, ← Submodule.mem_bot K, ← hφ']
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hc)

/-! ### The Hilbert functions -/

/-- A larger ideal has a smaller Hilbert function. -/
theorem rk_sup_span_le (s : MvPolynomial (ι ⊕ κ) K) (n k : ℕ) :
    rk (J ⊔ Ideal.span {s}) n k ≤ rk J n k :=
  Submodule.finrank_mono (dual_anti le_sup_left n k)

/-- For `n < l` the ideals `J + (s)` and `J` agree in the bidegree `(n, k)`. -/
theorem dual_sup_span_eq_of_lt (hJ : IsBihom J) (ζ : ι → K) {l n : ℕ} (h : n < l) (k : ℕ) :
    dual (J ⊔ Ideal.span {cutPoly κ l ζ}) n k = dual J n k :=
  dual_congr fun _ hf => mem_sup_span_iff_of_lt hJ (cutPoly_mem_piece l ζ) hf (.inl h)

/-- Rank and nullity for the transpose of the multiplication by `s` on the forms that vanish on
`J`: the kernel gives the Hilbert function of `J + (s)`. -/
theorem rk_sup_span_add_finrank_map (hJ : IsBihom J) (ζ : ι → K) (l n k : ℕ) :
    rk (J ⊔ Ideal.span {cutPoly κ l ζ}) (l + n) k + Module.finrank K
      ((dual J (l + n) k).map (mulMatrix (cutPoly κ l ζ) n k (l + n) k).mulVecLin) =
        rk J (l + n) k := by
  rw [rk, dual_sup_span_eq hJ, add_comm, LinearMap.finrank_map_add_finrank_inf_ker, rk]

/-- The Hilbert function of `J` in the degree `n` is at most the sum of that of `J + (s)` in the
degree `n` and that of `J` in the degree `n - l`. Nothing is assumed about zero divisors. -/
theorem rk_le_rk_sup_span_add (hJ : IsBihom J) (ζ : ι → K) (l n k : ℕ) :
    rk J n k ≤ rk (J ⊔ Ideal.span {cutPoly κ l ζ}) n k + rk J (n - l) k := by
  rcases lt_or_ge n l with h | h
  · rw [rk, rk, dual_sup_span_eq_of_lt hJ ζ h]
    exact Nat.le_add_right _ _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← rk_sup_span_add_finrank_map hJ ζ, Nat.add_sub_cancel_left]
    exact Nat.add_le_add_left (Submodule.finrank_mono (map_mulVecLin_dual_le ζ l n k)) _

/-- If `s` is not a zero divisor modulo `J` in bidegree `(n, k)`, then the Hilbert function of `J`
in the degree `l + n` is the sum of that of `J + (s)` in the degree `l + n` and that of `J` in the
degree `n`. -/
theorem rk_eq_rk_sup_span_add (hJ : IsBihom J) (ζ : ι → K) (l : ℕ) {n k : ℕ}
    (hreg : ∀ f ∈ piece K ι κ n k, cutPoly κ l ζ * f ∈ J → f ∈ J) :
    rk J (l + n) k = rk (J ⊔ Ideal.span {cutPoly κ l ζ}) (l + n) k + rk J n k := by
  rw [← rk_sup_span_add_finrank_map hJ ζ, map_mulVecLin_dual_eq ζ l hreg, ← rk]

/-- The Hilbert functions of the cut are at most the Hilbert function of `J`, in sum. -/
theorem sum_rk_cut_le (hJ : IsBihom J) (ζ : ι → K) {l m₀ : ℕ}
    (hreg : ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k, cutPoly κ l ζ * f ∈ J → f ∈ J)
    {n j₁ : ℕ} (hn : m₀ + j₁ * l ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.range (j₁ + 1), rk (J ⊔ Ideal.span {cutPoly κ l ζ}) (n - j * l) k ≤
      rk J n k := by
  induction j₁ generalizing n with
  | zero => simpa using rk_sup_span_le (cutPoly κ l ζ) n k
  | succ j₁ ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ n by omega)
    have hn' : m₀ + j₁ * l ≤ n := by omega
    have h : ∀ j, l + n - (j + 1) * l = n - j * l := fun j => by rw [Nat.succ_mul]; omega
    rw [Finset.sum_range_succ', rk_eq_rk_sup_span_add hJ ζ l (hreg n (by omega) k), add_comm]
    simp only [h, zero_mul, Nat.sub_zero]
    exact Nat.add_le_add_left (ih hn') _

/-- The Hilbert function of `J` is at most the sum of the Hilbert functions of the cut in the
degrees `n, n - l, …, n - (j - 1) l` and of the Hilbert function of `J` in the degree `n - j l`.
Nothing is assumed about zero divisors, and a degree that would be negative is replaced by
`0`. -/
theorem rk_le_sum_rk_sup_span_add (hJ : IsBihom J) (ζ : ι → K) (l n k j : ℕ) :
    rk J n k ≤ ∑ i ∈ Finset.range j, rk (J ⊔ Ideal.span {cutPoly κ l ζ}) (n - i * l) k +
      rk J (n - j * l) k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := rk_le_rk_sup_span_add hJ ζ l (n - j * l) k
    rw [Nat.sub_sub, ← Nat.succ_mul] at h
    rw [Finset.sum_range_succ, add_assoc]
    exact ih.trans (Nat.add_le_add_left h _)

/-- The Hilbert function of `J` is at most the sum of the Hilbert functions of the cut and a
remainder. The two hypotheses are those of `P0102.Bigraded.sum_rk_cut_le`; they are not needed, see
`P0102.Bigraded.rk_le_sum_rk_sup_span_add`. -/
theorem rk_le_sum_rk_cut (hJ : IsBihom J) (ζ : ι → K) {l m₀ : ℕ}
    (_hreg : ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k, cutPoly κ l ζ * f ∈ J → f ∈ J)
    {n j₁ : ℕ} (_hn : m₀ + j₁ * l ≤ n) (k : ℕ) :
    rk J n k ≤ ∑ j ∈ Finset.range (j₁ + 1), rk (J ⊔ Ideal.span {cutPoly κ l ζ}) (n - j * l) k +
      rk J (n - (j₁ + 1) * l) k :=
  rk_le_sum_rk_sup_span_add hJ ζ l n k (j₁ + 1)

end Bigraded

namespace GVFHeight

/-- One step, in every bidegree: `h_{J'} + c r_{J'} ≤ h_J + c r_J` with `c = ρ log #ι`. -/
theorem pl_sup_span_le (hJ : IsBihom J) (hζ : ∀ i, ∃ N : ℕ, 0 < N ∧ ζ i ^ N = 1) (l n k : ℕ) :
    H.pl (J ⊔ Ideal.span {cutPoly κ l ζ}) n k +
        H.rho * Real.log (Fintype.card ι) * rk (J ⊔ Ideal.span {cutPoly κ l ζ}) n k ≤
      H.pl J n k + H.rho * Real.log (Fintype.card ι) * rk J n k := by
  rcases lt_or_ge n l with h | h
  · rw [pl, pl, rk, rk, dual_sup_span_eq_of_lt hJ ζ h]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := H.subHeight_ker_add_subHeight_map_le hζ (dual J (l + n) k)
      (mulMatrix (cutPoly κ l ζ) n k (l + n) k) (Fintype.card ι)
      (isListRow_mulMatrix_cutPoly ζ l n k)
    have h2 := H.subHeight_nonneg
      ((dual J (l + n) k).map (mulMatrix (cutPoly κ l ζ) n k (l + n) k).mulVecLin)
    rw [← dual_sup_span_eq hJ] at h1
    rw [← rk_sup_span_add_finrank_map hJ ζ, Nat.cast_add, mul_add, pl, pl]
    linarith

/-- One step in a bidegree where `s` is not a zero divisor modulo `J`. -/
theorem pl_sup_span_add_le (hJ : IsBihom J) (hζ : ∀ i, ∃ N : ℕ, 0 < N ∧ ζ i ^ N = 1) (l : ℕ)
    {n k : ℕ} (hreg : ∀ f ∈ piece K ι κ n k, cutPoly κ l ζ * f ∈ J → f ∈ J) :
    H.pl (J ⊔ Ideal.span {cutPoly κ l ζ}) (l + n) k + H.pl J n k ≤
      H.pl J (l + n) k + H.rho * Real.log (Fintype.card ι) * rk J n k := by
  have h := H.subHeight_ker_add_subHeight_map_le hζ (dual J (l + n) k)
    (mulMatrix (cutPoly κ l ζ) n k (l + n) k) (Fintype.card ι)
    (isListRow_mulMatrix_cutPoly ζ l n k)
  rw [← dual_sup_span_eq hJ, map_mulVecLin_dual_eq ζ l hreg] at h
  exact h

/-- The arithmetic Hilbert function of `J` is at least the sum of those of the cut, up to an
error term. -/
theorem pl_cut (hJ : IsBihom J) (hζ : ∀ i, ∃ N : ℕ, 0 < N ∧ ζ i ^ N = 1) {m₀ : ℕ}
    (hreg : ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k, cutPoly κ l ζ * f ∈ J → f ∈ J)
    {n j₁ : ℕ} (hn : m₀ + j₁ * l ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.range (j₁ + 1), H.pl (J ⊔ Ideal.span {cutPoly κ l ζ}) (n - j * l) k ≤
      H.pl J n k + H.rho * Real.log (Fintype.card ι) * (j₁ + 1) * rk J n k := by
  have hc : 0 ≤ H.rho * Real.log (Fintype.card ι) :=
    mul_nonneg H.rho_nonneg (Real.log_natCast_nonneg _)
  induction j₁ generalizing n with
  | zero =>
    have h1 := H.pl_sup_span_le hJ hζ l n k
    have h2 := mul_nonneg hc (Nat.cast_nonneg (rk (J ⊔ Ideal.span {cutPoly κ l ζ}) n k))
    simp only [zero_add, Finset.sum_range_one, zero_mul, Nat.sub_zero, Nat.cast_zero, mul_one]
    linarith
  | succ j₁ ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ n by omega)
    have hn' : m₀ + j₁ * l ≤ n := by omega
    have h : ∀ j, l + n - (j + 1) * l = n - j * l := fun j => by rw [Nat.succ_mul]; omega
    have hr := hreg n (by omega) k
    have h1 := H.pl_sup_span_add_le hJ hζ l hr
    have h2 := ih hn'
    have h3 : (rk J n k : ℝ) ≤ rk J (l + n) k := by
      rw [rk_eq_rk_sup_span_add hJ ζ l hr]
      exact_mod_cast Nat.le_add_left _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc (by positivity : (0 : ℝ) ≤ j₁ + 2))
    rw [Finset.sum_range_succ']
    simp only [h, zero_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    linarith

end GVFHeight

end P0102
