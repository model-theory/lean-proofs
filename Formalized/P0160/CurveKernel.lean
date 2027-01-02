module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# A kernel on a plane curve with a pole along the diagonal

Let `G` be a polynomial in two variables over a field `k`, let `L` be an extension of `k`, and let
`X` be the plane curve `G = 0`. We write points as functions `P : Fin 2 → L`. For points `P` and `Q`
of `X` with `P 0 ≠ Q 0` we consider

`κ(P, Q) = (G(Q 0, P 1) - G(Q)) / ((P 1 - Q 1) (P 0 - Q 0))`,

where the quotient by `P 1 - Q 1` is a polynomial `g₁(P, Q)`. On the curve `(P 0 - Q 0) κ(P, Q)` and
`(P 1 - Q 1) κ(P, Q)` are polynomials, so `κ(P, Q) (f(Q) - f(P))` is for every polynomial `f` a
polynomial in `P` and `Q`.

This gives the following property. Let `f`, `f'` be polynomials, and let `N` be a natural number. As
a function of `Q`, the product `κ(P, Q) (f(P) ^ N f'(Q) ^ N - f'(P) ^ N f(Q) ^ N)` is a combination
of the functions `f ^ m f' ^ (N - 1 - m) M`, where `m < N` and `M` is one of finitely many
monomials, which do not depend on `N`.

## Main definitions and results

* `P0160.box B`: the functions on the plane that are given by polynomials of degree at most `B` in
  each of the two variables.
* `P0160.exists_quotients`: the difference quotients of a polynomial in two variables.
* `P0160.Kernel`, `P0160.Kernel.kappa`, `P0160.exists_kernel`: the function `κ`.
* `P0160.Kernel.exists_mul_sub_eq`, `P0160.Kernel.exists_mul_pow_sub_eq`: the two properties.
-/

@[expose] public section

open MvPolynomial Finset

namespace P0160

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-! ### Functions on the plane that are given by polynomials of bounded degree -/

/-- The monomial with the exponents `ν`, as a function on the plane. -/
def boxMonomial (ν : ℕ × ℕ) (Q : Fin 2 → L) : L := Q 0 ^ ν.1 * Q 1 ^ ν.2

variable (L) in
/-- The functions on the plane that are given by polynomials of degree at most `B` in each of the
two variables. -/
def box (B : ℕ) : Submodule L ((Fin 2 → L) → L) :=
  Submodule.span L (Set.range fun ν : Fin (B + 1) × Fin (B + 1) =>
    boxMonomial ((ν.1 : ℕ), (ν.2 : ℕ)))

theorem boxMonomial_mem_box {B a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    (boxMonomial (a, b) : (Fin 2 → L) → L) ∈ box L B :=
  Submodule.subset_span ⟨(⟨a, by lia⟩, ⟨b, by lia⟩), rfl⟩

theorem box_mono {B B' : ℕ} (h : B ≤ B') : box L B ≤ box L B' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ν, rfl⟩
  exact boxMonomial_mem_box (by lia) (by lia)

theorem mem_box_iff {B : ℕ} {φ : (Fin 2 → L) → L} : φ ∈ box L B ↔
    ∃ c : Fin (B + 1) × Fin (B + 1) → L, ∀ Q,
      φ Q = ∑ ν, c ν * boxMonomial ((ν.1 : ℕ), (ν.2 : ℕ)) Q := by
  rw [box, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ⟨fun h Q => ?_, fun h => funext fun Q => ?_⟩
  · rw [← h, Finset.sum_apply]
    rfl
  · rw [h Q, Finset.sum_apply]
    rfl

theorem const_mem_box (B : ℕ) (c : L) : (fun _ => c) ∈ box L B := by
  have h := (box L B).smul_mem c (boxMonomial_mem_box (L := L) (Nat.zero_le B) (Nat.zero_le B))
  convert h using 1
  funext Q
  simp [boxMonomial]

theorem apply_mul_mem_box {B : ℕ} {φ : (Fin 2 → L) → L} (hφ : φ ∈ box L B) (i : Fin 2) :
    (fun Q => φ Q * Q i) ∈ box L (B + 1) := by
  obtain ⟨c, hc⟩ := mem_box_iff.1 hφ
  have : (fun Q => φ Q * Q i) = ∑ ν : Fin (B + 1) × Fin (B + 1),
      c ν • boxMonomial
        ((ν.1 + if i = 0 then 1 else 0 : ℕ), (ν.2 + if i = 0 then 0 else 1 : ℕ)) := by
    funext Q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc, sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    fin_cases i <;> simp [boxMonomial, pow_succ] <;> ring
  rw [this]
  exact Submodule.sum_mem _ fun ν _ => (box L _).smul_mem _
    (boxMonomial_mem_box (by split <;> lia) (by split <;> lia))

/-- A polynomial in the coordinates of two points is a polynomial of bounded degree in the second
point; the bound does not depend on the first point. -/
theorem exists_forall_eval_mem_box (Ψ : MvPolynomial (Fin 2 ⊕ Fin 2) k) :
    ∃ B, ∀ P : Fin 2 → L, (fun Q => aeval (Sum.elim P Q) Ψ) ∈ box L B := by
  induction Ψ using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun P => by simpa using const_mem_box 0 (algebraMap k L a)⟩
  | add Ψ Ψ' h h' =>
    obtain ⟨B, hB⟩ := h
    obtain ⟨B', hB'⟩ := h'
    refine ⟨max B B', fun P => ?_⟩
    have := (box L (max B B')).add_mem (box_mono (le_max_left B B') (hB P))
      (box_mono (le_max_right B B') (hB' P))
    convert this using 1
    funext Q
    simp
  | mul_X Ψ i h =>
    obtain ⟨B, hB⟩ := h
    refine ⟨B + 1, fun P => ?_⟩
    rcases i with i | i
    · have := (box L (B + 1)).smul_mem (P i) (box_mono (Nat.le_succ B) (hB P))
      convert this using 1
      funext Q
      simp [mul_comm]
    · simpa using apply_mul_mem_box (hB P) i

/-! ### Difference quotients -/

/-- The difference quotients of a polynomial `Φ` in two variables: if first the first coordinate of
the point `P` is replaced by that of `Q` and then the second one, then the two differences of the
values are multiples of the differences of the coordinates. -/
theorem exists_quotients (Φ : MvPolynomial (Fin 2) k) :
    ∃ D₀ D₁ : MvPolynomial (Fin 2 ⊕ Fin 2) k,
      (∀ P Q : Fin 2 → L, aeval P Φ - aeval ![Q 0, P 1] Φ =
        (P 0 - Q 0) * aeval (Sum.elim P Q) D₀) ∧
      (∀ P Q : Fin 2 → L, aeval ![Q 0, P 1] Φ - aeval Q Φ =
        (P 1 - Q 1) * aeval (Sum.elim P Q) D₁) ∧
      ∀ P : Fin 2 → L, aeval (Sum.elim P P) D₁ = aeval P (pderiv 1 Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp, by simp, by simp⟩
  | add Φ Φ' h h' =>
    obtain ⟨D₀, D₁, h₀, h₁, h₂⟩ := h
    obtain ⟨D₀', D₁', h₀', h₁', h₂'⟩ := h'
    refine ⟨D₀ + D₀', D₁ + D₁', fun P Q => ?_, fun P Q => ?_, fun P => ?_⟩
    · simp only [map_add]
      linear_combination h₀ P Q + h₀' P Q
    · simp only [map_add]
      linear_combination h₁ P Q + h₁' P Q
    · simp only [map_add, h₂, h₂']
  | mul_X Φ i h =>
    obtain ⟨D₀, D₁, h₀, h₁, h₂⟩ := h
    fin_cases i
    · refine ⟨D₀ * X (Sum.inl 0) + rename ![Sum.inr 0, Sum.inl 1] Φ, D₁ * X (Sum.inr 0),
        fun P Q => ?_, fun P Q => ?_, fun P => ?_⟩
      · have : (Sum.elim P Q ∘ ![Sum.inr 0, Sum.inl 1] : Fin 2 → L) = ![Q 0, P 1] := by
          ext i
          fin_cases i <;> rfl
        simp only [Fin.zero_eta, map_mul, map_add, aeval_X, aeval_rename, this, Sum.elim_inl,
          Matrix.cons_val_zero]
        linear_combination P 0 * h₀ P Q
      · simp only [Fin.zero_eta, map_mul, aeval_X, Sum.elim_inr, Matrix.cons_val_zero]
        linear_combination Q 0 * h₁ P Q
      · simp [pderiv_X, h₂, mul_comm]
    · refine ⟨D₀ * X (Sum.inl 1), D₁ * X (Sum.inl 1) + rename Sum.inr Φ,
        fun P Q => ?_, fun P Q => ?_, fun P => ?_⟩
      · simp only [Fin.mk_one, map_mul, aeval_X, Sum.elim_inl, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination P 1 * h₀ P Q
      · simp only [Fin.mk_one, map_mul, map_add, aeval_X, aeval_rename, Sum.elim_comp_inr,
          Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination P 1 * h₁ P Q
      · simp [pderiv_X, h₂, aeval_rename]
        ring

/-- The difference of the values of a polynomial at two points. -/
theorem exists_eval_sub_eq (Φ : MvPolynomial (Fin 2) k) :
    ∃ D₀ D₁ : MvPolynomial (Fin 2 ⊕ Fin 2) k, ∀ P Q : Fin 2 → L, aeval P Φ - aeval Q Φ =
      (P 0 - Q 0) * aeval (Sum.elim P Q) D₀ + (P 1 - Q 1) * aeval (Sum.elim P Q) D₁ := by
  obtain ⟨D₀, D₁, h₀, h₁, -⟩ := exists_quotients (L := L) Φ
  exact ⟨D₀, D₁, fun P Q => by linear_combination h₀ P Q + h₁ P Q⟩

/-! ### The kernel -/

/-- Two polynomials `g₀`, `g₁` in two points such that on the curve `G = 0`
`(P 1 - Q 1) g₁(P, Q) = (P 0 - Q 0) g₀(P, Q)`, and `g₁` is on the diagonal the derivative of `G` in
the second variable. -/
structure Kernel (L : Type*) [Field L] [Algebra k L] (G : MvPolynomial (Fin 2) k) where
  /-- The numerator for the difference of the second coordinates. -/
  g₀ : MvPolynomial (Fin 2 ⊕ Fin 2) k
  /-- The numerator for the difference of the first coordinates. -/
  g₁ : MvPolynomial (Fin 2 ⊕ Fin 2) k
  mul_eq : ∀ P Q : Fin 2 → L, aeval P G = 0 → aeval Q G = 0 →
    (P 1 - Q 1) * aeval (Sum.elim P Q) g₁ = (P 0 - Q 0) * aeval (Sum.elim P Q) g₀
  diagonal : ∀ P : Fin 2 → L, aeval (Sum.elim P P) g₁ = aeval P (pderiv 1 G)

theorem exists_kernel (G : MvPolynomial (Fin 2) k) : Nonempty (Kernel L G) := by
  obtain ⟨D₀, D₁, h₀, h₁, h₂⟩ := exists_quotients (L := L) G
  refine ⟨-D₀, D₁, fun P Q hP hQ => ?_, h₂⟩
  rw [map_neg]
  linear_combination -h₀ P Q - h₁ P Q + hP - hQ

namespace Kernel

variable {G : MvPolynomial (Fin 2) k} (𝔎 : Kernel L G)

/-- The kernel `κ(P, Q) = g₁(P, Q) / (P 0 - Q 0)`. -/
def kappa (P Q : Fin 2 → L) : L := aeval (Sum.elim P Q) 𝔎.g₁ / (P 0 - Q 0)

variable {𝔎} in
theorem sub_mul_kappa {P Q : Fin 2 → L} (h : P 0 ≠ Q 0) :
    (P 0 - Q 0) * 𝔎.kappa P Q = aeval (Sum.elim P Q) 𝔎.g₁ := by
  rw [kappa, mul_div_cancel₀ _ (sub_ne_zero.2 h)]

variable {𝔎} in
theorem sub_mul_kappa' {P Q : Fin 2 → L} (hP : aeval P G = 0) (hQ : aeval Q G = 0)
    (h : P 0 ≠ Q 0) : (P 1 - Q 1) * 𝔎.kappa P Q = aeval (Sum.elim P Q) 𝔎.g₀ := by
  have h1 := sub_ne_zero.2 h
  rw [kappa, ← mul_div_assoc, 𝔎.mul_eq P Q hP hQ, mul_div_cancel_left₀ _ h1]

/-- The product `κ(P, Q) (f(P) - f(Q))` is a polynomial in `P` and `Q`. -/
theorem exists_mul_sub_eq (f : MvPolynomial (Fin 2) k) :
    ∃ Ψ : MvPolynomial (Fin 2 ⊕ Fin 2) k, ∀ P Q : Fin 2 → L, aeval P G = 0 → aeval Q G = 0 →
      P 0 ≠ Q 0 → 𝔎.kappa P Q * (aeval P f - aeval Q f) = aeval (Sum.elim P Q) Ψ := by
  obtain ⟨D₀, D₁, h⟩ := exists_eval_sub_eq (L := L) f
  refine ⟨𝔎.g₁ * D₀ + 𝔎.g₀ * D₁, fun P Q hP hQ hPQ => ?_⟩
  rw [h, map_add, map_mul, map_mul, ← sub_mul_kappa hPQ, ← sub_mul_kappa' hP hQ hPQ]
  ring

variable {ι : Type*} (f : ι → MvPolynomial (Fin 2) k)

/-- The functions `f i ^ m * f i' ^ (N - 1 - m) * M` with `m < N`, where `M` is a monomial of
degree at most `B` in each variable. -/
def regular (N B : ℕ) (ξ : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)) (Q : Fin 2 → L) : L :=
  aeval Q (f ξ.1.1) ^ (ξ.2.1 : ℕ) * aeval Q (f ξ.1.2) ^ (N - 1 - ξ.2.1) *
    boxMonomial ((ξ.2.2.1 : ℕ), (ξ.2.2.2 : ℕ)) Q

/-- The product `κ(P, Q) (f i(P) ^ N f i'(Q) ^ N - f i'(P) ^ N f i(Q) ^ N)` is, as a function of
`Q`, a combination of the functions `regular f N B`, where `B` does not depend on `N` and `P`. -/
theorem exists_mul_pow_sub_eq [Fintype ι] : ∃ B, ∀ (N : ℕ) (P : Fin 2 → L), aeval P G = 0 →
    ∀ i i', ∃ c : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1) → L, ∀ Q : Fin 2 → L,
      aeval Q G = 0 → P 0 ≠ Q 0 → 𝔎.kappa P Q *
          (aeval P (f i) ^ N * aeval Q (f i') ^ N - aeval P (f i') ^ N * aeval Q (f i) ^ N) =
        ∑ ξ, c ξ * regular f N B ξ Q := by
  classical
  choose Ψ hΨ using fun i => 𝔎.exists_mul_sub_eq (f i)
  choose B hB using fun i => exists_forall_eval_mem_box (L := L) (Ψ i)
  refine ⟨univ.sup B, fun N P hP i i' => ?_⟩
  have h1 : (fun Q => aeval P (f i') * aeval (Sum.elim P Q) (Ψ i) -
      aeval P (f i) * aeval (Sum.elim P Q) (Ψ i')) ∈ box L (univ.sup B) :=
    (box L _).sub_mem
      ((box L _).smul_mem _ (box_mono (le_sup (mem_univ i)) (hB i P)))
      ((box L _).smul_mem _ (box_mono (le_sup (mem_univ i')) (hB i' P)))
  obtain ⟨c, hc⟩ := mem_box_iff.1 h1
  refine ⟨fun ξ => if ξ.1 = (i', i) then
    aeval P (f i) ^ (ξ.2.1 : ℕ) * aeval P (f i') ^ (N - 1 - ξ.2.1) * c ξ.2.2 else 0,
    fun Q hQ hPQ => ?_⟩
  have h2 : 𝔎.kappa P Q * (aeval P (f i) * aeval Q (f i') - aeval P (f i') * aeval Q (f i)) =
      ∑ ν, c ν * boxMonomial ((ν.1 : ℕ), (ν.2 : ℕ)) Q := by
    rw [← hc Q]
    linear_combination aeval P (f i') * hΨ i P Q hP hQ hPQ - aeval P (f i) * hΨ i' P Q hP hQ hPQ
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (i', i) (fun x _ hx => by simp [hx]) (by simp),
    Fintype.sum_prod_type, ← mul_pow, ← mul_pow, ← (Commute.all _ _).geom_sum₂_mul, mul_left_comm,
    h2, ← Fin.sum_univ_eq_sum_range (fun m => (aeval P (f i) * aeval Q (f i')) ^ m *
      (aeval P (f i') * aeval Q (f i)) ^ (N - 1 - m)) N, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ν _ => ?_
  simp only [ite_true, regular, mul_pow]
  ring

end Kernel

end P0160
