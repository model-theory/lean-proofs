module

public import Formalized.P0160.Remainder

/-!
# Monomials modulo two polynomials in different variables

Let `M` be a subfield of a field `L`, let `z` be a tuple of `d` elements of `L`, and let `y₁`, `y₂`
be two further elements. Let `p(Z, Y)` and `r(Z, Y)` be two polynomials over `M` of positive degree
in `Y`, with the leading coefficients `l` and `l'`. For every `D` we write the monomials in `z`,
`y₁`, `y₂` with exponents of at most `D`, multiplied with `l(z) ^ D * l'(z) ^ D`, as combinations of
the monomials `z ^ η * y₁ ^ i * y₂ ^ j` with `i < deg p` and `j < deg r`, modulo multiples of
`p(z, y₁)` and `r(z, y₂)`. The number of the monomials that are needed is only of order `D ^ d`, and
the coefficients belong to `M` and have a size of at most a multiple of `D`
(`P0160.exists_functionals`).
-/

@[expose] public section

open MvPolynomial Function

namespace P0160

variable {L : Type*} [Field L] {M : Subfield L} {d : ℕ}

/-- The monomial `z ^ ν.1 * y₁ ^ ν.2.1 * y₂ ^ ν.2.2`. -/
def boxMon {n n₁ n₂ : ℕ} (z : Fin d → L) (y₁ y₂ : L)
    (ν : (Fin d → Fin n) × Fin n₁ × Fin n₂) : L :=
  (∏ k, z k ^ (ν.1 k : ℕ)) * (y₁ ^ (ν.2.1 : ℕ) * y₂ ^ (ν.2.2 : ℕ))

theorem map_boxMon {L' : Type*} [Field L'] (φ : L →+* L') {n n₁ n₂ : ℕ} (z : Fin d → L) (y₁ y₂ : L)
    (ν : (Fin d → Fin n) × Fin n₁ × Fin n₂) :
    φ (boxMon z y₁ y₂ ν) = boxMon (fun k => φ (z k)) (φ y₁) (φ y₂) ν := by
  simp only [boxMon, map_mul, map_prod, map_pow]

theorem aeval_eq_sum_prod (z : Fin d → L) (q : MvPolynomial (Fin d) M) :
    aeval z q = ∑ γ ∈ q.support, (q.coeff γ : L) * ∏ k, z k ^ γ k := by
  rw [aeval_def, eval₂_eq']
  rfl

theorem le_of_mem_support {q : MvPolynomial (Fin d) M} {n : ℕ} (hq : q.totalDegree ≤ n)
    {γ : Fin d →₀ ℕ} (hγ : γ ∈ q.support) (k : Fin d) : γ k ≤ n := by
  refine le_trans ?_ ((le_totalDegree hγ).trans hq)
  by_cases hk : k ∈ γ.support
  · exact Finset.single_le_sum (f := fun k => γ k) (fun _ _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.1 hk]
    exact Nat.zero_le _

open Classical in
/-- The product of a monomial and a value of a polynomial, as a combination of monomials in a
box. -/
theorem prod_pow_mul_aeval (z : Fin d → L) {D B n : ℕ} (hB : D + n ≤ B) (γ : Fin d → Fin (D + 1))
    {q : MvPolynomial (Fin d) M} (hq : q.totalDegree ≤ n) :
    (∏ k, z k ^ (γ k : ℕ)) * aeval z q = ∑ η : Fin d → Fin (B + 1),
      ((if ∀ k, (γ k : ℕ) ≤ η k then
        q.coeff (Finsupp.equivFunOnFinite.symm fun k => (η k : ℕ) - γ k) else 0 : M) : L) *
          ∏ k, z k ^ (η k : ℕ) := by
  rw [aeval_eq_sum_prod, Finset.mul_sum]
  let E (ζ : Fin d →₀ ℕ) : Fin d → Fin (B + 1) := fun k => Fin.ofNat (B + 1) (γ k + ζ k)
  have hE {ζ : Fin d →₀ ℕ} (hζ : ζ ∈ q.support) (k : Fin d) : (E ζ k : ℕ) = γ k + ζ k := by
    have h1 := le_of_mem_support hq hζ k
    have h2 := (γ k).2
    exact Nat.mod_eq_of_lt (by omega)
  refine Finset.sum_of_injOn E (fun ζ hζ ζ' hζ' h => ?_) (fun _ _ => Finset.mem_univ _)
    (fun η _ hη => ?_) fun ζ hζ => ?_
  · ext k
    have h1 := hE hζ k
    have h2 := hE hζ' k
    have h3 : (E ζ k : ℕ) = E ζ' k := by rw [h]
    omega
  · split
    · next h =>
      have h1 : q.coeff (Finsupp.equivFunOnFinite.symm fun k => (η k : ℕ) - γ k) = 0 := by
        by_contra h2
        refine hη ⟨_, mem_support_iff.2 h2, funext fun k => Fin.ext ?_⟩
        rw [hE (mem_support_iff.2 h2) k]
        simpa using Nat.add_sub_of_le (h k)
      rw [h1, ZeroMemClass.coe_zero, zero_mul]
    · rw [ZeroMemClass.coe_zero, zero_mul]
  · have h1 : ∀ k, (γ k : ℕ) ≤ E ζ k := fun k => by rw [hE hζ k]; exact Nat.le_add_right _ _
    have h2 : (Finsupp.equivFunOnFinite.symm fun k => (E ζ k : ℕ) - γ k) = ζ := by
      ext k
      simp [hE hζ k]
    rw [ite_eq_left h1, h2]
    simp only [hE hζ, pow_add, Finset.prod_mul_distrib]
    ring

variable {z : Fin d → L} {y₁ y₂ : L} {p r : Polynomial (MvPolynomial (Fin d) M)}

/-- The value of a polynomial in `Y` at `(z, y)`. -/
noncomputable def val (z : Fin d → L) (y : L) (p : Polynomial (MvPolynomial (Fin d) M)) : L :=
  p.eval₂ (aeval z : MvPolynomial (Fin d) M →ₐ[M] L).toRingHom y

theorem aeval_mem_adjoin (z : Fin d → L) {s : Set L} (hs : Set.range z ⊆ s)
    (q : MvPolynomial (Fin d) M) : aeval z q ∈ Algebra.adjoin M s :=
  Algebra.adjoin_mono hs (by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q, rfl⟩)

theorem val_mem_adjoin (z : Fin d → L) {y : L} {s : Set L} (hs : Set.range z ⊆ s) (hy : y ∈ s)
    (p : Polynomial (MvPolynomial (Fin d) M)) : val z y p ∈ Algebra.adjoin M s := by
  rw [val, Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (aeval_mem_adjoin z hs _)
    (pow_mem (Algebra.subset_adjoin hy) _)

/-- The product of powers of `y₁` and `y₂` modulo `p(z, y₁)` and `r(z, y₂)`. -/
theorem exists_double_remainder {T : Finset L} {s Δ δ₁ δ₂ : ℕ} (hδ₁ : p.natDegree = δ₁ + 1)
    (hδ₂ : r.natDegree = δ₂ + 1) (hs : 1 ≤ s) (hp : ∀ i, Basic T s Δ (p.coeff i))
    (hr : ∀ i, Basic T s Δ (r.coeff i)) {D α β : ℕ} (hα : α ≤ D) (hβ : β ≤ D) :
    ∃ c : Fin (δ₁ + 1) → Fin (δ₂ + 1) → MvPolynomial (Fin d) M,
      (∀ i j, PolyBound T s Δ (2 * D) (c i j)) ∧
      ∃ Q ∈ Algebra.adjoin M (Set.range z ∪ {y₁, y₂}),
        ∃ Q' ∈ Algebra.adjoin M (Set.range z ∪ {y₁, y₂}),
        aeval z p.leadingCoeff ^ D * aeval z r.leadingCoeff ^ D * (y₁ ^ α * y₂ ^ β) =
          ∑ i, ∑ j, aeval z (c i j) * (y₁ ^ (i : ℕ) * y₂ ^ (j : ℕ)) + val z y₁ p * Q +
            val z y₂ r * Q' := by
  have hq₀ : PolyBound T s Δ (0 + (D - β) + (D - α))
      (p.leadingCoeff ^ (D - α) * (r.leadingCoeff ^ (D - β) * 1)) :=
    (polyBound_one.pow_mul hs (hr _) _).pow_mul hs (hp _) _
  obtain ⟨c, hc, Q₁, hQ₁⟩ := exists_remainder hδ₁ hs hp hq₀ α
  choose c' hc' Q₂ hQ₂ using fun i => exists_remainder hδ₂ hs hr (hc i) β
  have hz : Set.range z ⊆ Set.range z ∪ {y₁, y₂} := Set.subset_union_left
  have hy₁ : y₁ ∈ Set.range z ∪ {y₁, y₂} := by simp
  have hy₂ : y₂ ∈ Set.range z ∪ {y₁, y₂} := by simp
  refine ⟨c', fun i j => ?_, val z y₁ Q₁ * (aeval z r.leadingCoeff ^ β * y₂ ^ β), ?_,
    ∑ i : Fin (δ₁ + 1), val z y₂ (Q₂ i) * y₁ ^ (i : ℕ), ?_, ?_⟩
  · have h1 := hc' i j
    rwa [show 0 + (D - β) + (D - α) + α + β = 2 * D by omega] at h1
  · exact mul_mem (val_mem_adjoin z hz hy₁ _) (mul_mem (pow_mem (aeval_mem_adjoin z hz _) _)
      (pow_mem (Algebra.subset_adjoin hy₂) _))
  · exact sum_mem fun i _ => mul_mem (val_mem_adjoin z hz hy₂ _)
      (pow_mem (Algebra.subset_adjoin hy₁) _)
  · have h1 := congrArg (val z y₁) hQ₁
    have h2 (i) := congrArg (val z y₂) (hQ₂ i)
    have hC (y : L) (q : MvPolynomial (Fin d) M) : val z y (Polynomial.C q) = aeval z q :=
      Polynomial.eval₂_C _ _
    have hX (y : L) : val z y (Polynomial.X : Polynomial (MvPolynomial (Fin d) M)) = y :=
      Polynomial.eval₂_X _ _
    have hpow (y : L) (P : Polynomial (MvPolynomial (Fin d) M)) (n : ℕ) :
        val z y (P ^ n) = val z y P ^ n := Polynomial.eval₂_pow _ _ _
    have hmul (y : L) (P Q : Polynomial (MvPolynomial (Fin d) M)) :
        val z y (P * Q) = val z y P * val z y Q := Polynomial.eval₂_mul _ _
    have hadd (y : L) (P Q : Polynomial (MvPolynomial (Fin d) M)) :
        val z y (P + Q) = val z y P + val z y Q := Polynomial.eval₂_add _ _
    have hsum (y : L) {n : ℕ} (F : Fin n → Polynomial (MvPolynomial (Fin d) M)) :
        val z y (∑ i, F i) = ∑ i, val z y (F i) := Polynomial.eval₂_finsetSum _ _ _ _
    simp only [hmul, hpow, hC, hX, hadd, hsum, map_mul, map_pow, mul_one] at h1 h2
    have h3 : aeval z p.leadingCoeff ^ D * aeval z r.leadingCoeff ^ D =
        aeval z p.leadingCoeff ^ α * (aeval z p.leadingCoeff ^ (D - α) *
          aeval z r.leadingCoeff ^ (D - β)) * aeval z r.leadingCoeff ^ β := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hα, mul_assoc, ← pow_add,
        Nat.sub_add_cancel hβ]
    calc aeval z p.leadingCoeff ^ D * aeval z r.leadingCoeff ^ D * (y₁ ^ α * y₂ ^ β)
        = (aeval z p.leadingCoeff ^ α * (aeval z p.leadingCoeff ^ (D - α) *
            aeval z r.leadingCoeff ^ (D - β)) * y₁ ^ α) *
              (aeval z r.leadingCoeff ^ β * y₂ ^ β) := by
          rw [h3]
          ring
      _ = ∑ i : Fin (δ₁ + 1), (aeval z r.leadingCoeff ^ β * aeval z (c i) * y₂ ^ β) *
            y₁ ^ (i : ℕ) + val z y₁ p * (val z y₁ Q₁ * (aeval z r.leadingCoeff ^ β * y₂ ^ β)) := by
          rw [h1, add_mul, Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · ring
      _ = _ := by
          simp only [h2, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          rw [add_right_comm]
          congr 1
          congr 1
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring

/-- **The functionals.** -/
theorem exists_functionals {T : Finset L} {s Δ δ₁ δ₂ : ℕ} (hδ₁ : p.natDegree = δ₁ + 1)
    (hδ₂ : r.natDegree = δ₂ + 1) (hs : 1 ≤ s) (hp : ∀ i, Basic T s Δ (p.coeff i))
    (hr : ∀ i, Basic T s Δ (r.coeff i)) (D : ℕ) :
    ∃ ℓ : (Fin d → Fin (D + 2 * D * Δ + 1)) × Fin (δ₁ + 1) × Fin (δ₂ + 1) →
        (Fin d → Fin (D + 1)) × Fin (D + 1) × Fin (D + 1) → M,
      (∀ i ν, ∀ (v : AbsoluteValue L ℝ) (t : ℝ), Tame v t →
        v (ℓ i ν) ≤ Real.exp ((2 * D : ℕ) * (setSize T v + Real.logb 2 (2 * s) * t))) ∧
      ∀ ν, ∃ Q ∈ Algebra.adjoin M (Set.range z ∪ {y₁, y₂}),
        ∃ Q' ∈ Algebra.adjoin M (Set.range z ∪ {y₁, y₂}),
          aeval z p.leadingCoeff ^ D * aeval z r.leadingCoeff ^ D * boxMon z y₁ y₂ ν =
            ∑ i, (ℓ i ν : L) * boxMon z y₁ y₂ i + val z y₁ p * Q + val z y₂ r * Q' := by
  classical
  choose c hc Q hQ Q' hQ' h using fun (α β : Fin (D + 1)) => exists_double_remainder (z := z)
    (y₁ := y₁) (y₂ := y₂) hδ₁ hδ₂ hs hp hr (Nat.lt_succ_iff.1 α.2) (Nat.lt_succ_iff.1 β.2)
  refine ⟨fun i ν => if ∀ k, (ν.1 k : ℕ) ≤ i.1 k then (c ν.2.1 ν.2.2 i.2.1 i.2.2).coeff
    (Finsupp.equivFunOnFinite.symm fun k => (i.1 k : ℕ) - ν.1 k) else 0, fun i ν v t ht => ?_,
      fun ν => ?_⟩
  · beta_reduce
    split
    · exact (hc _ _ _ _).2 v t ht _
    · rw [ZeroMemClass.coe_zero, map_zero]
      exact (Real.exp_pos _).le
  · have hmon : ∏ k, z k ^ (ν.1 k : ℕ) ∈ Algebra.adjoin M (Set.range z ∪ {y₁, y₂}) :=
      prod_mem fun k _ => pow_mem
        (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self k))) _
    refine ⟨_, mul_mem hmon (hQ ν.2.1 ν.2.2), _, mul_mem hmon (hQ' ν.2.1 ν.2.2), ?_⟩
    have h1 : aeval z p.leadingCoeff ^ D * aeval z r.leadingCoeff ^ D * boxMon z y₁ y₂ ν =
        (∏ k, z k ^ (ν.1 k : ℕ)) * (aeval z p.leadingCoeff ^ D * aeval z r.leadingCoeff ^ D *
          (y₁ ^ (ν.2.1 : ℕ) * y₂ ^ (ν.2.2 : ℕ))) := by
      rw [boxMon]
      ring
    have h2 (i : Fin (δ₁ + 1)) (j : Fin (δ₂ + 1)) := prod_pow_mul_aeval z (D := D)
      (B := D + 2 * D * Δ) le_rfl ν.1 (hc ν.2.1 ν.2.2 i j).1
    have h3 : (∏ k, z k ^ (ν.1 k : ℕ)) * ∑ i, ∑ j, aeval z (c ν.2.1 ν.2.2 i j) *
        (y₁ ^ (i : ℕ) * y₂ ^ (j : ℕ)) = ∑ y : Fin (δ₁ + 1) × Fin (δ₂ + 1),
          ∑ η : Fin d → Fin (D + 2 * D * Δ + 1), ((if ∀ k, (ν.1 k : ℕ) ≤ η k then
            (c ν.2.1 ν.2.2 y.1 y.2).coeff (Finsupp.equivFunOnFinite.symm
              fun k => (η k : ℕ) - ν.1 k) else 0 : M) : L) * boxMon z y₁ y₂ (η, y) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [boxMon]
      ring
    rw [h1, h, mul_add, mul_add, h3, Finset.sum_comm, ← Fintype.sum_prod_type']
    ring

end P0160
