module

public import Formalized.P0021.Field.Zeros
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# Definable subsets of plane curves

Let the field `K` be a strongly minimal sort of a structure `M`, such that its operations are
definable in `M`. So `M` may induce more relations on `K` than those of a field. We prove that an
irreducible plane curve over `K` remains strongly minimal: every subset of the curve that is
definable in `M` is finite or contains all but finitely many points of the curve
(`P0021.finite_or_finite_of_irreducible`).

*Proof.* Let `P` be an irreducible polynomial in two variables, and let `space P n` be the space of
the polynomials with degrees at most `n` in each variable, modulo `P`. Let `h n` be its dimension.

* `h n` is bounded by a linear function of `n` (`P0021.exists_finrank_space_le`).
* If `Q` represents a nonzero element of `space P n` and has `N` zeros on the curve, then
  `h k + N ≤ h (n + k)` for all large `k` (`P0021.finrank_space_growth`). For the multiples of `Q`
  form a subspace of `space P (n + k)` of dimension `h k`, and all their values at the `N` points
  are zero, while the elements of `space P (n + k)` have arbitrary values there.
* If `G` is an infinite definable subset of the curve, then almost all elements of `space P n` have
  at least `h n - 1` zeros in `G` (`FirstOrder.Language.almostAll_le_encard_zeros`).

If a definable set and its complement both contain infinitely many points of the curve, then some
element of `space P n` has at least `2 * (h n - 1)` zeros on the curve. So
`h k + 2 * (h n - 1) ≤ h (n + k)` for all large `k`. This is not possible for a function that is
bounded by a linear one and is not constant (`P0021.false_of_growth`).
-/

@[expose] public section

open Set Filter MvPolynomial FirstOrder FirstOrder.Language

namespace P0021

/-! ### Growth -/

/-- A function on the natural numbers that is bounded by a linear function cannot grow too fast: if
`h k + N ≤ h (n + k)` for all large `k`, then `N ≤ c * n`. -/
theorem le_mul_of_growth {h : ℕ → ℕ} {c n N : ℕ} (hc : ∀ k, h k ≤ c * (k + 1))
    (hN : ∃ k₀, ∀ k ≥ k₀, h k + N ≤ h (n + k)) : N ≤ c * n := by
  obtain ⟨k₀, hk₀⟩ := hN
  have h₁ (j : ℕ) : h k₀ + j * N ≤ h (k₀ + j * n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₂ := hk₀ (k₀ + j * n) (Nat.le_add_right _ _)
      have h₃ : n + (k₀ + j * n) = k₀ + (j + 1) * n := by ring
      rw [h₃] at h₂
      calc h k₀ + (j + 1) * N = h k₀ + j * N + N := by ring
        _ ≤ h (k₀ + j * n) + N := by gcongr
        _ ≤ _ := h₂
  by_contra! h₂
  obtain ⟨J, hJ⟩ : ∃ J, J = c * (k₀ + 1) + 1 := ⟨_, rfl⟩
  have h₃ := (h₁ J).trans (hc _)
  have h₄ : J * (c * n + 1) ≤ J * N := Nat.mul_le_mul_left _ h₂
  have h₅ : c * (k₀ + J * n + 1) = c * (k₀ + 1) + J * (c * n) := by ring
  have h₆ : J * (c * n + 1) = J * (c * n) + J := by ring
  omega

/-- If a function on the natural numbers is bounded by a linear function and `h n ≥ 2` for some `n`,
then it is not possible that `h k + 2 * (h n - 1) ≤ h (n + k)` for all `n` and all large `k`. -/
theorem false_of_growth {h : ℕ → ℕ} {c : ℕ} (hc : ∀ k, h k ≤ c * (k + 1))
    (hN : ∀ n, ∃ k₀, ∀ k ≥ k₀, h k + 2 * (h n - 1) ≤ h (n + k)) {n : ℕ} (hn : 2 ≤ h n) : False := by
  obtain ⟨k₁, hk₁⟩ := hN n
  have key (i : ℕ) : ∀ k, 2 ^ i * (h k - 1) ≤ c * (k + 1) := by
    induction i with
    | zero => exact fun k => by simpa using (Nat.sub_le _ _).trans (hc k)
    | succ i ih =>
      intro k
      obtain ⟨k₀, hk₀⟩ := hN k
      refine (le_mul_of_growth (h := fun l => 2 ^ i * (h l - 1)) (n := k) ih
        ⟨max k₀ (n + k₁), fun l hl => ?_⟩).trans (Nat.mul_le_mul_left c (Nat.le_succ k))
      have h₁ := hk₀ l ((le_max_left _ _).trans hl)
      have h₂ := hk₁ (l - n) (by omega)
      have h₃ : n + (l - n) = l := by omega
      rw [h₃] at h₂
      calc 2 ^ i * (h l - 1) + 2 ^ (i + 1) * (h k - 1)
          = 2 ^ i * (h l - 1 + 2 * (h k - 1)) := by ring
        _ ≤ 2 ^ i * (h (k + l) - 1) := Nat.mul_le_mul_left _ (by omega)
  have h₁ := key (c * (n + 1)) n
  have h₂ : c * (n + 1) < 2 ^ (c * (n + 1)) := Nat.lt_two_pow_self
  have h₃ : 2 ^ (c * (n + 1)) * 1 ≤ 2 ^ (c * (n + 1)) * (h n - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### Polynomials of bounded degree modulo an irreducible polynomial -/

section Space

variable {K : Type*} [Field K]

theorem mem_restrictDegree_iff_degreeOf {p : MvPolynomial (Fin 2) K} {n : ℕ} :
    p ∈ restrictDegree (Fin 2) K n ↔ ∀ i, degreeOf i p ≤ n := by
  simp only [mem_restrictDegree, degreeOf_le_iff]
  exact ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

theorem mul_mem_restrictDegree {p q : MvPolynomial (Fin 2) K} {m n : ℕ}
    (hp : p ∈ restrictDegree (Fin 2) K m) (hq : q ∈ restrictDegree (Fin 2) K n) :
    p * q ∈ restrictDegree (Fin 2) K (m + n) := by
  rw [mem_restrictDegree_iff_degreeOf] at *
  exact fun i => (degreeOf_mul_le i p q).trans (add_le_add (hp i) (hq i))

theorem restrictDegree_mono {m n : ℕ} (h : m ≤ n) :
    restrictDegree (Fin 2) K m ≤ restrictDegree (Fin 2) K n := fun p hp => by
  rw [mem_restrictDegree_iff_degreeOf] at *
  exact fun i => (hp i).trans h

/-- There are `(n + 1) ^ 2` monomials with degrees at most `n` in two variables. -/
theorem finrank_restrictDegree (n : ℕ) :
    Module.finrank K (restrictDegree (Fin 2) K n) = (n + 1) ^ 2 := by
  rw [restrictDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  let e : {f : Fin 2 →₀ ℕ | ∀ i, f i ≤ n} ≃ (Fin 2 → Fin (n + 1)) :=
    { toFun := fun f i => ⟨f.1 i, Nat.lt_succ_of_le (f.2 i)⟩
      invFun := fun g => ⟨Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ), fun i => by
        simpa using Nat.le_of_lt_succ (g i).2⟩
      left_inv := fun f => by ext i; simp
      right_inv := fun g => by ext i; simp }
  rw [Nat.card_congr e]
  simp

variable (P : MvPolynomial (Fin 2) K)

/-- The polynomials with degree at most `n` in each of two variables, modulo `P`. -/
noncomputable def space (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K ⧸ Ideal.span {P}) :=
  (restrictDegree (Fin 2) K n).map (Ideal.Quotient.mkₐ K (Ideal.span {P})).toLinearMap

instance (n : ℕ) : FiniteDimensional K (space P n) :=
  Module.Finite.map _ _

theorem mk_mem_space {p : MvPolynomial (Fin 2) K} {n : ℕ}
    (hp : p ∈ restrictDegree (Fin 2) K n) : Ideal.Quotient.mk (Ideal.span {P}) p ∈ space P n :=
  Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ K (Ideal.span {P})).toLinearMap) hp

theorem space_mono {m n : ℕ} (h : m ≤ n) : space P m ≤ space P n :=
  Submodule.map_mono (restrictDegree_mono h)

variable {P}

/-- The dimension of the space of polynomials with degrees at most `n`, modulo `P`, is bounded by a
linear function of `n`. -/
theorem exists_finrank_space_le (hP : P ≠ 0) :
    ∃ c, ∀ n, Module.finrank K (space P n) ≤ c * (n + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, P ∈ restrictDegree (Fin 2) K d :=
    ⟨P.totalDegree, mem_restrictDegree_iff_degreeOf.2 fun i => degreeOf_le_totalDegree P i⟩
  refine ⟨2 * d, fun n => ?_⟩
  let q := (Ideal.Quotient.mkₐ K (Ideal.span {P})).toLinearMap.domRestrict
    (restrictDegree (Fin 2) K n)
  have h₁ : Module.finrank K (space P n) + Module.finrank K (LinearMap.ker q) = (n + 1) ^ 2 := by
    have h : LinearMap.range q = space P n := LinearMap.range_domRestrict _ _
    rw [← finrank_restrictDegree (K := K) n, ← LinearMap.finrank_range_add_finrank_ker q, h]
  rcases lt_or_ge n d with hn | hn
  · nlinarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    -- the multiples of `P` are in the kernel
    let f : restrictDegree (Fin 2) K m →ₗ[K] LinearMap.ker q :=
      { toFun := fun g => ⟨⟨P * g.1, mul_mem_restrictDegree hd g.2⟩, by
          rw [LinearMap.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _
            (Ideal.mem_span_singleton_self P))⟩
        map_add' := fun g g' => Subtype.ext (Subtype.ext (mul_add _ _ _))
        map_smul' := fun a g => Subtype.ext (Subtype.ext (mul_smul_comm _ _ _)) }
    have hf : Function.Injective f := fun g g' h =>
      Subtype.ext (mul_left_cancel₀ hP (congrArg (fun x => x.1.1) h))
    have h₂ := LinearMap.finrank_le_finrank_of_injective hf
    rw [finrank_restrictDegree] at h₂
    nlinarith

/-- Interpolation: there are polynomials of a fixed degree with arbitrary values at finitely many
given points. -/
theorem exists_eval_eq (Z : Finset (Fin 2 → K)) :
    ∃ k, ∀ a : (Fin 2 → K) → K, ∃ p ∈ restrictDegree (Fin 2) K k, ∀ z ∈ Z, eval z p = a z := by
  classical
  have h₁ (z : Fin 2 → K) : ∃ p : MvPolynomial (Fin 2) K, eval z p = 1 ∧
      ∀ w ∈ Z, w ≠ z → eval w p = 0 := by
    have h₂ (w : Fin 2 → K) : ∃ i, w ≠ z → w i ≠ z i := by
      by_cases h : w = z
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        exact ⟨i, fun _ => hi⟩
    choose i hi using h₂
    refine ⟨∏ w ∈ Z.erase z, (C (z (i w) - w (i w))⁻¹ * (X (i w) - C (w (i w)))), ?_, ?_⟩
    · rw [map_prod]
      refine Finset.prod_eq_one fun w hw => ?_
      have h := sub_ne_zero.2 (hi w (Finset.ne_of_mem_erase hw)).symm
      simp [inv_mul_cancel₀ h]
    · intro w hw hwz
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hwz, hw⟩) (by simp)
  choose p hp hp' using h₁
  refine ⟨Z.sup fun z => (p z).totalDegree, fun a => ⟨∑ z ∈ Z, a z • p z, ?_, fun z hz => ?_⟩⟩
  · refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_
    exact mem_restrictDegree_iff_degreeOf.2 fun i => (degreeOf_le_totalDegree _ i).trans
      (Finset.le_sup (f := fun z => (p z).totalDegree) hz)
  · rw [map_sum, Finset.sum_eq_single z]
    · simp [smul_eval, hp]
    · intro w _ hw
      rw [smul_eval, hp' w z hz hw.symm, mul_zero]
    · exact fun h => absurd hz h

/-- Let `P` be irreducible, and let `Q` be a polynomial with degrees at most `n` that is not
divisible by `P`. If `Q` has `N` zeros on the curve `P = 0`, then the dimension of the space of
polynomials with degrees at most `k`, modulo `P`, grows by at least `N` from `k` to `n + k`, for
large `k`. -/
theorem finrank_space_growth (hP : Irreducible P) {Q : MvPolynomial (Fin 2) K} {n : ℕ}
    (hQ : Q ∈ restrictDegree (Fin 2) K n) (hPQ : ¬ P ∣ Q) (Z : Finset (Fin 2 → K))
    (hZ : ∀ z ∈ Z, eval z P = 0 ∧ eval z Q = 0) : ∃ k₀, ∀ k ≥ k₀,
      Module.finrank K (space P k) + Z.card ≤ Module.finrank K (space P (n + k)) := by
  have hP' : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime
  obtain ⟨k₀, hk₀⟩ := exists_eval_eq Z
  refine ⟨k₀, fun k hk => ?_⟩
  have hae (z : Fin 2 → K) (q : MvPolynomial (Fin 2) K) : aeval z q = eval z q := by
    rw [← coe_aeval_eq_eval]
    rfl
  -- the values at the points of `Z`
  let ev (z : Z) : (MvPolynomial (Fin 2) K ⧸ Ideal.span {P}) →ₐ[K] K :=
    Ideal.Quotient.liftₐ _ (aeval z.1) fun q hq => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hq
      rw [map_mul, hae _ P, (hZ z.1 z.2).1, mul_zero]
  have hev (z : Z) (q : MvPolynomial (Fin 2) K) :
      ev z (Ideal.Quotient.mk _ q) = eval z.1 q := hae z.1 q
  let e : space P (n + k) →ₗ[K] (Z → K) :=
    (LinearMap.pi fun z => (ev z).toLinearMap).domRestrict (space P (n + k))
  have h₁ : LinearMap.range e = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a => ?_
    classical
    obtain ⟨q, hq, hq'⟩ := hk₀ fun z => if hz : z ∈ Z then a ⟨z, hz⟩ else 0
    refine ⟨⟨Ideal.Quotient.mk _ q, mk_mem_space P
      (restrictDegree_mono (hk.trans (Nat.le_add_left _ _)) hq)⟩, funext fun z => ?_⟩
    refine (hev z q).trans ((hq' z.1 z.2).trans ?_)
    simp
  have h₂ := LinearMap.finrank_range_add_finrank_ker e
  rw [h₁, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₂
  -- the multiples of `Q` are in the kernel
  let f : space P k →ₗ[K] LinearMap.ker e :=
    { toFun := fun g => ⟨⟨Ideal.Quotient.mk _ Q * g.1, by
        obtain ⟨g', hg', hg⟩ := g.2
        rw [← hg]
        exact (map_mul (Ideal.Quotient.mk (Ideal.span {P})) Q g') ▸
          mk_mem_space P (mul_mem_restrictDegree hQ hg')⟩, by
        rw [LinearMap.mem_ker]
        refine funext fun z => ?_
        change ev z (_ * g.1) = 0
        rw [map_mul, hev, (hZ z.1 z.2).2, zero_mul]⟩
      map_add' := fun g g' => Subtype.ext (Subtype.ext (mul_add _ _ _))
      map_smul' := fun a g => Subtype.ext (Subtype.ext (mul_smul_comm _ _ _)) }
  have hQ' : Ideal.Quotient.mk (Ideal.span {P}) Q ≠ 0 := fun h =>
    hPQ (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
  have hf : Function.Injective f := fun g g' h =>
    Subtype.ext (mul_left_cancel₀ hQ' (congrArg (fun x => x.1.1) h))
  have h₃ := LinearMap.finrank_le_finrank_of_injective hf
  omega

/-- A polynomial that is not divisible by the irreducible polynomial `P` has only finitely many
zeros on the curve `P = 0`. -/
theorem finite_zeros (hP : Irreducible P) {Q : MvPolynomial (Fin 2) K} (hPQ : ¬ P ∣ Q) :
    {z | eval z P = 0 ∧ eval z Q = 0}.Finite := by
  obtain ⟨c, hc⟩ := exists_finrank_space_le hP.ne_zero
  by_contra h
  obtain ⟨Z, hZ, hcard⟩ := Set.Infinite.exists_subset_card_eq h (c * Q.totalDegree + 1)
  have h₁ := le_mul_of_growth hc (finrank_space_growth hP (n := Q.totalDegree)
    (mem_restrictDegree_iff_degreeOf.2 fun i => degreeOf_le_totalDegree Q i) hPQ Z hZ)
  omega

/-- There are as many polynomials with degrees at most `n` that are linearly independent modulo `P`
as the dimension of the space of these polynomials modulo `P`. -/
theorem exists_independent {m n : ℕ} (hm : Module.finrank K (space P n) = m) :
    ∃ p : Fin m → MvPolynomial (Fin 2) K, (∀ i, p i ∈ restrictDegree (Fin 2) K n) ∧
      ∀ μ : Fin m → K, P ∣ ∑ i, μ i • p i → μ = 0 := by
  subst hm
  have hb (i : Fin (Module.finrank K (space P n))) : ∃ p ∈ restrictDegree (Fin 2) K n,
      Ideal.Quotient.mk (Ideal.span {P}) p = (Module.finBasis K (space P n) i).1 :=
    (Module.finBasis K (space P n) i).2
  choose p hp hp' using hb
  refine ⟨p, hp, fun μ hμ => funext fun i => ?_⟩
  refine Fintype.linearIndependent_iff.1 (Module.finBasis K (space P n)).linearIndependent μ
    (Subtype.ext ?_) i
  have h : Ideal.Quotient.mkₐ K (Ideal.span {P}) (∑ i, μ i • p i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hμ)
  rw [map_sum] at h
  simp only [map_smul] at h
  simpa [← hp'] using h

/-- If the curve `P = 0` has two points, then `1` and one of the coordinates are linearly
independent modulo `P`. -/
theorem two_le_finrank_space {z z' : Fin 2 → K} (hz : eval z P = 0) (hz' : eval z' P = 0)
    (h : z ≠ z') : 2 ≤ Module.finrank K (space P 1) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h₁ : (1 : MvPolynomial (Fin 2) K) ∈ restrictDegree (Fin 2) K 1 :=
    mem_restrictDegree_iff_degreeOf.2 fun j => by simp
  have h₂ : (X i : MvPolynomial (Fin 2) K) ∈ restrictDegree (Fin 2) K 1 :=
    mem_restrictDegree_iff_degreeOf.2 fun j => by
      rw [degreeOf_X]
      split_ifs <;> simp
  have h₃ : LinearIndependent K ![(⟨_, mk_mem_space P h₁⟩ : space P 1),
      ⟨_, mk_mem_space P h₂⟩] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h₄ : Ideal.Quotient.mkₐ K (Ideal.span {P}) (s • 1 + t • X i) = 0 := by
      rw [map_add, map_smul, map_smul]
      exact congrArg Subtype.val hst
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h₄)
    have h₅ := congrArg (eval z) hq
    have h₆ := congrArg (eval z') hq
    simp only [map_add, map_mul, smul_eval, eval_X, map_one, mul_one, hz, hz', zero_mul] at h₅ h₆
    have h₇ : t * (z i - z' i) = 0 := by linear_combination h₅ - h₆
    have h₈ : t = 0 := (mul_eq_zero.1 h₇).resolve_right (sub_ne_zero.2 hi)
    exact ⟨by simpa [h₈] using h₅, h₈⟩
  simpa using h₃.fintype_card_le_finrank

end Space

/-! ### Definable subsets of curves -/

section Curve

variable {L : Language} {M : Type*} [L.Structure M] {K : Type*} [Field K] [PlotSpace L M K]
  [DefinableFieldSort L M K]

/-- The values of a polynomial are definable. -/
@[fun_prop]
theorem definableOver_eval {ι : Type*} [Fintype ι] {X : Type*} [PlotSpace L M X]
    (p : MvPolynomial ι K) {f : X → ι → K} (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => eval (f x) p := by
  simp only [eval_eq']
  fun_prop

variable [IsMinimalSort L M K] {P : MvPolynomial (Fin 2) K}

/-- **Definable subsets of curves.** Let the field `K` be a strongly minimal sort of a structure `M`
with definable operations, and let `P` be an irreducible polynomial in two variables over `K`. Then
every subset of `K ^ 2` that is definable in `M` contains only finitely many points of the curve
`P = 0`, or all but finitely many. -/
theorem finite_or_finite_of_irreducible (hP : Irreducible P) {W : Set (Fin 2 → K)}
    (hW : L.IsDefinableSetOver (univ : Set M) W) :
    {z | eval z P = 0 ∧ z ∈ W}.Finite ∨ {z | eval z P = 0 ∧ z ∉ W}.Finite := by
  have _ : Infinite K := IsMinimalSort.infinite L M
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨c, hc⟩ := exists_finrank_space_le hP.ne_zero
  -- one of the coordinates has finite fibres on the curve
  obtain ⟨j, hj⟩ : ∃ j, ∀ a, ¬ P ∣ X j - C a := by
    by_contra! H
    choose a ha using H
    refine h₁ ((finite_singleton a).subset fun z hz => funext fun j => ?_)
    obtain ⟨q, hq⟩ := ha j
    have h₃ := congrArg (eval z) hq
    rw [map_mul, hz.1, zero_mul] at h₃
    simpa [sub_eq_zero] using h₃
  refine false_of_growth hc (fun n => ?_) (n := 1) ?_
  · obtain ⟨m, hm⟩ : ∃ m, Module.finrank K (space P n) = m := ⟨_, rfl⟩
    rw [hm]
    obtain _ | m := m
    · exact ⟨0, fun k _ => Submodule.finrank_mono (space_mono P (Nat.le_add_left k n))⟩
    obtain ⟨p, hp, hind⟩ := exists_independent hm
    have hsum (z : Fin 2 → K) (μ : Fin (m + 1) → K) :
        eval z (∑ i, μ i • p i) = ∑ i, μ i * eval z (p i) := by
      rw [map_sum]
      simp only [smul_eval]
    -- almost all linear combinations have many zeros in an infinite definable set
    have key {W : Set (Fin 2 → K)} (hW : L.IsDefinableSetOver (univ : Set M) W)
        (h : {z | eval z P = 0 ∧ z ∈ W}.Infinite) : ∀ᶠ μ in almostAll K (m + 1),
          ((m + 1 : ℕ) : ℕ∞) ≤ {z | z ∈ {z | eval z P = 0 ∧ z ∈ W} ∧
            ∑ i, μ i * eval z (p i) = 0}.encard + 1 := by
      refine almostAll_le_encard_zeros (L := L) (M := M) (t := fun z => z j)
        (f := fun z i => eval z (p i)) (by fun_prop) (by fun_prop) (.and (by fun_prop) hW) h
          (fun a => ?_) fun μ hμ => ?_
      · refine (finite_zeros hP (hj a)).subset fun z hz => ⟨hz.1.1, ?_⟩
        simpa [sub_eq_zero] using hz.2
      · refine (finite_zeros hP fun h => hμ (hind μ h)).subset fun z hz => ⟨hz.1.1, ?_⟩
        exact (hsum z μ).trans hz.2
    obtain ⟨μ, ⟨h₃, h₄⟩, h₅⟩ := (((key hW h₁).and (key (W := Wᶜ) (DefinableOver.not hW) h₂)).and
      (eventually_almostAll_ne 0)).exists
    have hQ : ¬ P ∣ ∑ i, μ i • p i := fun h => h₅ (hind μ h)
    have hfin := finite_zeros hP hQ
    obtain ⟨k₀, hk₀⟩ := finrank_space_growth hP (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (μ i) (hp i)) hQ hfin.toFinset fun z hz => by simpa using hz
    refine ⟨k₀, fun k hk => (Nat.add_le_add_left ?_ _).trans (hk₀ k hk)⟩
    -- the zeros in the two sets are different
    have h₆ {a : ℕ∞} (h : ((m + 1 : ℕ) : ℕ∞) ≤ a + 1) : (m : ℕ∞) ≤ a := by
      rw [Nat.cast_add, Nat.cast_one] at h
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h
    have h₇ := add_le_add (h₆ h₃) (h₆ h₄)
    rw [← encard_union_eq (by
      refine disjoint_left.2 ?_
      rintro z ⟨⟨-, hz⟩, -⟩ ⟨⟨-, hz'⟩, -⟩
      exact hz' hz)] at h₇
    have h₈ := h₇.trans (encard_le_encard (t := {z | eval z P = 0 ∧
      eval z (∑ i, μ i • p i) = 0}) (union_subset (fun z hz => ⟨hz.1.1, (hsum z μ).trans hz.2⟩)
        fun z hz => ⟨hz.1.1, (hsum z μ).trans hz.2⟩))
    rw [hfin.encard_eq_coe_toFinset_card] at h₈
    have h₉ : m + m ≤ hfin.toFinset.card := by exact_mod_cast h₈
    omega
  · obtain ⟨z, hz, z', hz', h⟩ := h₁.nontrivial
    exact two_le_finrank_space hz.1 hz'.1 h

end Curve

end P0021
