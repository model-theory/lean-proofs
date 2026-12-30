module

public import Formalized.P0102.PropertyU.Sections
public import Formalized.P0102.PropertyU.Points
public import Formalized.P0102.PropertyU.Count

/-!
# A point whose height is bounded by the arithmetic Hilbert function

Let `K` be an algebraically closed globally valued field, `R` a finitely generated `K`-algebra
without zero divisors, `F` its field of fractions, of transcendence degree `d`, and `N = d + 1`.
Let `a` be a tuple of elements of `F` whose quotients generate `F`, `B` a tuple of nonzero
elements of `R`, `g ≠ 0` an element of `R` and `ε > 0`.

* `P0102.exists_point_le_secHeight`: there is a point `φ` of `R` over `K` with `φ g ≠ 0`,
  `φ ∘ B ≠ 0` and, for all large `n`,
  `N * (d! r_a(n) / n ^ d) * h(φ ∘ B) ≤ N! h_{a ⊗ B}(n) / n ^ N + ε`,
  where `r_a` is the Hilbert function of `a` and `h_{a ⊗ B}` the arithmetic Hilbert function of
  the tuple of the products `a_i B_j`.

In the limit this is the inequality `N * Deg a * h(φ ∘ B) ≤ vol (a ⊗ B) + ε`: a lower bound for a
volume by the height of a point. It takes the place of the inequality
`(A + B) ^ N - A ^ N ≥ N A ^ d B ≥ N D_A (h(B(x)) - ε)` of the paper, without the term `A ^ N`.
The statement has no upper limits and no absolute values.

Proof. Let `c = ρ log #ι` and let `C₂` be a bound for `r_{a ⊗ B}(n) / (n + 1) ^ d`
(`P0102.exists_secRank_le`). Choose `l` with `N! 2 ^ d c d C₂ / l < ε / 2`. Take the sections of
`P0102.exists_sections` and let `J_i = I + (s_1, …, s_i)`, with the affine ring `O` of `J_d` and
the tuple `y` of the classes of the `T'_j` in `O`. Let `φ` be the point that belongs to a point `χ`
of `O` for which `h(χ ∘ y)` is minimal; if `O` has no point, let `φ` be any point outside
`g B_{j₀} = 0`. Put `β = h(φ ∘ B)`. Then `β ≤ h(χ ∘ y)` for all points `χ` of `O`
(`P0102.exists_point_height_le`), and so
`P0102.GVFHeight.exists_le_pl_of_points` gives `h_{J_d}(m, k) ≥ (k - k₁) β dim O - C`. Moreover
`P0102.exists_sections` gives `r_{J_d}(m, 0) ≤ dim O`. For every `k`, `P0102.GVFHeight.pl_cut`,
`P0102.Bigraded.sum_rk_cut_le` and `P0102.Bigraded.rk_le_sum_rk_cut` are the hypotheses of
`P0102.exists_count_bound` for `h i n = h_{J_i}(n, k)`, `ρ i n = r_{J_i}(n, k)` and
`r i n = r_{J_i}(n, 0)`. With `v = (k - k₁) β` this is `P0102.exists_count_cut`; for `d = 0` there
is no section, and the two bounds for `J_0 = I` are enough. For `k = n` it says
`h_I(n, n) ≥ (n - k₁) β (r_a(n) - C' d (n + 1) ^ (d - 1)) - C (n + 1) ^ d - E` with the error term
`E = c d (n / l + 1) r_I(n, n)`,
and `h_I(n, n) = h_{a ⊗ B}(n)`, `r_I(n, n) = r_{a ⊗ B}(n)`, `r_I(n, 0) = r_a(n)`
(`P0102.pl_tupleIdeal_diag`, `P0102.rk_tupleIdeal_diag`, `P0102.rk_tupleIdeal_zero`): this is
`P0102.exists_point_count`. Multiply by `N! / n ^ N`; `P0102.le_div_add_of_count` collects the error
terms.
-/

@[expose] public noncomputable section

open MvPolynomial Filter

namespace P0102

open Bigraded

/-- The estimate of the error terms. Let `h` be at least
`(n - k₁) β (r - C' d (n + 1) ^ (d - 1)) - C (n + 1) ^ d - c d (n / l + 1) r₂`, and let `r` and `r₂`
be at most `C₀ (n + 1) ^ d` and `C₂ (n + 1) ^ d`. Then `N (d! r / n ^ d) β` exceeds `N! h / n ^ N`
by at most `N! 2 ^ d (A / n + c d C₂ / l)`, where `N = d + 1` and `A` does not depend on `n`. -/
theorem le_div_add_of_count {d n k₁ : ℕ} {l β c r r₂ h C C' C₀ C₂ : ℝ} (hn : 1 ≤ n)
    (hk : k₁ ≤ n) (hl : 0 < l) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hr : r ≤ C₀ * ((n : ℝ) + 1) ^ d)
    (hr₂ : r₂ ≤ C₂ * ((n : ℝ) + 1) ^ d)
    (hh : ((n : ℝ) - k₁) * β * (r - C' * (d * ((n : ℝ) + 1) ^ (d - 1))) - C * ((n : ℝ) + 1) ^ d -
      c * d * ((n : ℝ) / l + 1) * r₂ ≤ h) :
    (d + 1 : ℕ) * (d.factorial * r / (n : ℝ) ^ d) * β ≤
      (d + 1).factorial * h / (n : ℝ) ^ (d + 1) +
        (d + 1).factorial * 2 ^ d *
          ((k₁ * β * C₀ + β * C' * d + C + c * d * C₂) / n + c * d * C₂ / l) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := one_pos.trans_le hx
  have hkn : (k₁ : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set P : ℝ := ((n : ℝ) + 1) ^ d with hP
  have hP0 : 0 ≤ P := by positivity
  have hP2 : P ≤ 2 ^ d * (n : ℝ) ^ d := by
    rw [hP, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  -- the term with `C'`
  have hQ : (n : ℝ) * (d * ((n : ℝ) + 1) ^ (d - 1)) ≤ d * P := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : P = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (d - 1) := by
        rw [hP, ← pow_succ', Nat.sub_add_cancel hd]
      rw [this]
      have : 0 ≤ (d : ℝ) * ((n : ℝ) + 1) ^ (d - 1) := by positivity
      nlinarith
  have h1 : ((n : ℝ) - k₁) * β * (C' * (d * ((n : ℝ) + 1) ^ (d - 1))) ≤ β * C' * d * P := by
    calc ((n : ℝ) - k₁) * β * (C' * (d * ((n : ℝ) + 1) ^ (d - 1)))
        = (n - k₁) * (β * C' * (d * ((n : ℝ) + 1) ^ (d - 1))) := by ring
      _ ≤ n * (β * C' * (d * ((n : ℝ) + 1) ^ (d - 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = β * C' * (n * (d * ((n : ℝ) + 1) ^ (d - 1))) := by ring
      _ ≤ β * C' * (d * P) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = β * C' * d * P := by ring
  have h2 : k₁ * β * r ≤ k₁ * β * C₀ * P := by
    calc k₁ * β * r ≤ k₁ * β * (C₀ * P) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = k₁ * β * C₀ * P := by ring
  have h3 : c * d * ((n : ℝ) / l + 1) * r₂ ≤ c * d * C₂ * ((n : ℝ) / l + 1) * P := by
    calc c * d * ((n : ℝ) / l + 1) * r₂ ≤ c * d * ((n : ℝ) / l + 1) * (C₂ * P) :=
          mul_le_mul_of_nonneg_left hr₂ (by positivity)
      _ = c * d * C₂ * ((n : ℝ) / l + 1) * P := by ring
  have key : (n : ℝ) * β * r ≤ h + 2 ^ d * (n : ℝ) ^ d *
      (k₁ * β * C₀ + β * C' * d + C + c * d * C₂ + c * d * C₂ * (n / l)) := by
    have h4 : P * (k₁ * β * C₀ + β * C' * d + C + c * d * C₂ + c * d * C₂ * (n / l)) ≤
        2 ^ d * (n : ℝ) ^ d *
          (k₁ * β * C₀ + β * C' * d + C + c * d * C₂ + c * d * C₂ * (n / l)) :=
      mul_le_mul_of_nonneg_right hP2 (by positivity)
    nlinarith
  have hfac : ((d + 1).factorial : ℝ) = (d + 1 : ℕ) * d.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  calc ((d + 1 : ℕ) : ℝ) * (d.factorial * r / (n : ℝ) ^ d) * β
      = (d + 1).factorial * ((n : ℝ) * β * r) / (n : ℝ) ^ (d + 1) := by
        rw [hfac, pow_succ]
        field_simp
    _ ≤ (d + 1).factorial * (h + 2 ^ d * (n : ℝ) ^ d *
          (k₁ * β * C₀ + β * C' * d + C + c * d * C₂ + c * d * C₂ * (n / l))) /
            (n : ℝ) ^ (d + 1) := by gcongr
    _ = _ := by
        rw [pow_succ]
        field_simp

/-- A lower bound for the arithmetic Hilbert function of a bihomogeneous ideal `I` by the one of
`J = I + (s_1, …, s_d)`, for `d` sections `s_i` of degree `l`, each of them regular modulo the sum
of `I` and the sections before in large degrees in the `T_i`. If `r_J(m, 0) ≤ r` and
`h_J(m, k) ≥ (k - k₁) r β - C` for large `m` and `k ≥ k₁`, then for large `n` and `k ≥ k₁`
`h_I(n, k) ≥ (k - k₁) β (r_I(n, 0) - C' d (n + 1) ^ (d - 1)) - C (n + 1) ^ d - E`,
with the error term `E = c d (n / l + 1) r_I(n, k)` and `c = ρ log #ι`. -/
theorem exists_count_cut {e : ℝ} {K : Type*} [Field K] (H : GVFHeight e K) {ι κ : Type*}
    [Fintype ι] [Finite κ] {I : Ideal (MvPolynomial (ι ⊕ κ) K)} (hI : IsBihom I) {l : ℕ}
    (hl : 0 < l) {ζs : List (ι → K)} (hroot : ∀ ζ ∈ ζs, ∀ i, ∃ N : ℕ, 0 < N ∧ ζ i ^ N = 1)
    {m₀ : ℕ} (hreg : ∀ (i : ℕ) (hi : i < ζs.length), ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k,
      cutPoly κ l ζs[i] * f ∈ cutIdeal I l (ζs.take i) → f ∈ cutIdeal I l (ζs.take i))
    {m₁ k₁ : ℕ} {r β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hrk : ∀ m, m₁ ≤ m → (rk (cutIdeal I l ζs) m 0 : ℝ) ≤ r)
    (hpl : ∀ m k : ℕ, m₁ ≤ m → k₁ ≤ k →
      ((k : ℝ) - k₁) * r * β - C ≤ H.pl (cutIdeal I l ζs) m k) :
    ∃ (m₂ : ℕ) (C' : ℝ), 0 ≤ C' ∧ ∀ n k : ℕ, m₂ ≤ n → k₁ ≤ k →
      ((k : ℝ) - k₁) * β *
            (rk I n 0 - C' * (ζs.length * ((n : ℝ) + 1) ^ (ζs.length - 1))) -
          C * ((n : ℝ) + 1) ^ ζs.length -
          H.rho * Real.log (Fintype.card ι) * ζs.length * ((n : ℝ) / l + 1) * rk I n k ≤
        H.pl I n k := by
  have hbi : ∀ i, IsBihom (cutIdeal I l (ζs.take i)) := fun i => hI.cutIdeal l _
  have hstep : ∀ i (hi : i < ζs.length), cutIdeal I l (ζs.take (i + 1)) =
      cutIdeal I l (ζs.take i) ⊔ Ideal.span {cutPoly κ l ζs[i]} := fun i hi => by
    rw [List.take_succ_eq_append_getElem hi, cutIdeal_append_singleton]
  have h0 : cutIdeal I l (ζs.take 0) = I := by rw [List.take_zero, cutIdeal_nil]
  rcases Nat.eq_zero_or_pos ζs.length with hd | hd
  · -- no section: the hypotheses are the assertion
    obtain rfl : ζs = [] := List.length_eq_zero_iff.1 hd
    rw [cutIdeal_nil] at hrk hpl
    refine ⟨m₁, 0, le_rfl, fun n k hn hk => ?_⟩
    have hk' : (0 : ℝ) ≤ k - k₁ := sub_nonneg.2 (by exact_mod_cast hk)
    have h1 := hpl n k hn hk
    have h2 := mul_le_mul_of_nonneg_left (hrk n hn) (mul_nonneg hk' hβ)
    simp only [List.length_nil, Nat.cast_zero, zero_mul, mul_zero, pow_zero, sub_zero, mul_one]
    linarith
  · obtain ⟨C', hC', hcount⟩ := exists_count_bound (d := ζs.length) hl (le_max_left m₀ m₁)
      (fun i n => (rk (cutIdeal I l (ζs.take i)) n 0 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (fun i hi n j₁ hn => by
        have := rk_le_sum_rk_cut (hbi i) _ (hreg i hi) hn 0
        rw [← hstep i hi] at this
        exact_mod_cast this)
      (rInf := r) (fun m hm => by
        rw [List.take_length]
        exact hrk m ((le_max_right _ _).trans hm))
    refine ⟨max m₀ m₁, C', hC', fun n k hn hk => ?_⟩
    have hk' : (0 : ℝ) ≤ k - k₁ := sub_nonneg.2 (by exact_mod_cast hk)
    have key := hcount (fun i n => H.pl (cutIdeal I l (ζs.take i)) n k)
      (fun i n => (rk (cutIdeal I l (ζs.take i)) n k : ℝ))
      (H.rho * Real.log (Fintype.card ι)) ((k - k₁) * β) C
      (mul_nonneg H.rho_nonneg (Real.log_natCast_nonneg _)) (mul_nonneg hk' hβ) hC
      (fun i n => H.pl_nonneg _ _ _) (fun _ _ => Nat.cast_nonneg _)
      (fun i hi n j₁ hn => by
        have := H.pl_cut (hbi i) (hroot _ (List.getElem_mem hi)) (hreg i hi) hn k
        rw [← hstep i hi] at this
        exact this)
      (fun i hi n j₁ hn => by
        have := sum_rk_cut_le (hbi i) _ (hreg i hi) hn k
        rw [← hstep i hi] at this
        exact_mod_cast this)
      n hn (fun m hm _ => by
        rw [List.take_length]
        have := hpl m k ((le_max_right _ _).trans hm) hk
        linarith)
    simp only [h0] at key
    -- the factor `d` of `C'` is at least `1`
    have hd' : (1 : ℝ) ≤ ζs.length := by exact_mod_cast hd
    have h1 : C' * ((n : ℝ) + 1) ^ (ζs.length - 1) ≤
        C' * (ζs.length * ((n : ℝ) + 1) ^ (ζs.length - 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hd') hC'
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left h1 (rk I n 0 : ℝ))
      (mul_nonneg hk' hβ)
    linarith

section Sections

variable {e : ℝ} {K : Type*} [Field K] [IsAlgClosed K] (H : GVFHeight e K) {R : Type*}
  [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] {ι κ : Type*} [Finite κ]

/-- Let `O` be a finite `K`-algebra with a tuple `y`, such that every point `χ` of `O` gives a
point `φ` of `R` with `φ g ≠ 0` and `φ (B j) = φ (B j₀) χ (y j)`, `φ (B j₀) ≠ 0`. Then there is a
point `φ` of `R` with `φ g ≠ 0`, `φ (B j₀) ≠ 0` and `h(φ ∘ B) ≤ h(χ ∘ y)` for all points `χ`
of `O`. -/
theorem exists_point_height_le (B : κ → R) (hB : ∀ j, B j ≠ 0) (j₀ : κ) {g : R} (hg : g ≠ 0)
    {O : Type*} [CommRing O] [Algebra K O] [Module.Finite K O] (y : κ → O)
    (hpt : ∀ χ : O →ₐ[K] K, ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ φ (B j₀) ≠ 0 ∧
      ∀ j, φ (B j) = φ (B j₀) * χ (y j)) :
    ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ φ (B j₀) ≠ 0 ∧
      ∀ χ : O →ₐ[K] K, H.height (fun j => φ (B j)) ≤ H.height fun j => χ (y j) := by
  have := finite_algHom_of_finite K O
  rcases isEmpty_or_nonempty (O →ₐ[K] K) with h | h
  · obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero (K := K) (mul_ne_zero hg (hB j₀))
    rw [map_mul] at hφ
    exact ⟨φ, left_ne_zero_of_mul hφ, right_ne_zero_of_mul hφ, fun χ => h.elim χ⟩
  · obtain ⟨χ₀, hχ₀⟩ := Finite.exists_min fun χ : O →ₐ[K] K => H.height fun j => χ (y j)
    obtain ⟨φ, h1, h2, h3⟩ := hpt χ₀
    refine ⟨φ, h1, h2, fun χ => ?_⟩
    rw [funext h3, H.height_mul_left h2]
    exact hχ₀ χ

variable [Fintype ι]

/-- The lower bound for the arithmetic Hilbert function of `a ⊗ B` by the height of a point, with
all error terms: there are a point `φ` of `R` with `φ g ≠ 0` and `φ (B j₀) ≠ 0` and constants `k₁`,
`C`, `C'` such that for all large `n`
`h_{a ⊗ B}(n) ≥ (n - k₁) h(φ ∘ B) (r_a(n) - C' d (n + 1) ^ (d - 1)) - C (n + 1) ^ d - E`,
where `d` is the transcendence degree, `E = c d (n / l + 1) r_{a ⊗ B}(n)` and `c = ρ log #ι`. -/
theorem exists_point_count {a : ι → FractionRing R} (ha : IsEmb K a) (B : κ → R)
    (hB : ∀ j, B j ≠ 0) (j₀ : κ) {g : R} (hg : g ≠ 0) {l : ℕ} (hl : 0 < l) :
    ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ φ (B j₀) ≠ 0 ∧ ∃ (m k₁ : ℕ) (C C' : ℝ), 0 ≤ C ∧ 0 ≤ C' ∧
      ∀ n : ℕ, m ≤ n → k₁ ≤ n →
        ((n : ℝ) - k₁) * H.height (fun j => φ (B j)) *
              (secRank K a n - C' * (dimF K (FractionRing R) *
                ((n : ℝ) + 1) ^ (dimF K (FractionRing R) - 1))) -
            C * ((n : ℝ) + 1) ^ dimF K (FractionRing R) -
            H.rho * Real.log (Fintype.card ι) * dimF K (FractionRing R) * ((n : ℝ) / l + 1) *
              secRank K (tmul a fun j => algebraMap R (FractionRing R) (B j)) n ≤
          secHeight H (tmul a fun j => algebraMap R (FractionRing R) (B j)) n := by
  obtain ⟨i₀, ζs, hlen, hroot, ⟨m₀, hreg⟩, hfin, ⟨m₂, k₂, hO⟩, ⟨m₃, hrk⟩, hpt⟩ :=
    exists_sections ha B hB j₀ hg hl
  -- the point
  obtain ⟨φ, hφg, hφB, hmin⟩ := exists_point_height_le H B hB j₀ hg
    (fun j => Ideal.Quotient.mk (dehom (secIdeal a B l ζs) i₀ j₀) (X (Sum.inr j))) hpt
  have hβ : 0 ≤ H.height fun j => φ (B j) := H.height_nonneg fun h => hφB (congrFun h j₀)
  -- the lower bound on the last level
  obtain ⟨m₁, k₁, C, hpl⟩ := H.exists_le_pl_of_points (secIdeal a B l ζs)
    (fun i => Ideal.Quotient.mk (dehom (secIdeal a B l ζs) i₀ j₀) (X (Sum.inl i)))
    (fun j => Ideal.Quotient.mk (dehom (secIdeal a B l ζs) i₀ j₀) (X (Sum.inr j)))
    (mk_dehom_X_inl _ i₀ j₀) (mk_dehom_X_inr _ i₀ j₀) (m₀ := m₂) (k₀ := k₂)
    (fun m k hm hk f hf => by
      rw [aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨(hO m k hm hk).1 f hf, fun h => le_dehom _ _ _ h⟩)
    (fun m k hm hk o => by
      obtain ⟨f, hf, rfl⟩ := (hO m k hm hk).2 o
      exact ⟨f, hf, aeval_mk_X _ f⟩) hmin
  -- the count
  obtain ⟨m, C', hC', h⟩ := exists_count_cut H
    (isBihom_tupleIdeal a fun j => algebraMap R (FractionRing R) (B j)) hl hroot hreg
    (m₁ := max m₁ m₃) (k₁ := k₁) hβ (le_max_right C 0)
    (fun m hm => by exact_mod_cast hrk m ((le_max_right _ _).trans hm))
    (fun m k hm hk => (sub_le_sub_left (le_max_left C 0) _).trans
      (hpl m k ((le_max_left _ _).trans hm) hk))
  refine ⟨φ, hφg, hφB, m, k₁, max C 0, C', le_max_right C 0, hC', fun n hn hk => ?_⟩
  have := h n n hn hk
  rwa [hlen, rk_tupleIdeal_zero, rk_tupleIdeal_diag, pl_tupleIdeal_diag] at this

end Sections

/-- For an embedding tuple `a`, a tuple `B` of nonzero elements of `R` and `g ≠ 0` there is a
point `φ` over `K` outside `g = 0` such that `N * (d! r_a(n) / n ^ d) * h(φ ∘ B)` is at most
`N! h_{a ⊗ B}(n) / n ^ N + ε` for all large `n`. -/
theorem exists_point_le_secHeight {e : ℝ} {K : Type*} [Field K] [IsAlgClosed K]
    (H : GVFHeight e K) {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    {a : ι → FractionRing R} (ha : IsEmb K a) (B : κ → R) (hB : ∀ j, B j ≠ 0) {g : R}
    (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ (∃ j, φ (B j) ≠ 0) ∧ ∀ᶠ n : ℕ in atTop,
      (dimF K (FractionRing R) + 1 : ℕ) *
          ((dimF K (FractionRing R)).factorial * (secRank K a n : ℝ) /
            (n : ℝ) ^ dimF K (FractionRing R)) * H.height (fun j => φ (B j)) ≤
        (dimF K (FractionRing R) + 1).factorial *
            secHeight H (tmul a fun j => algebraMap R (FractionRing R) (B j)) n /
          (n : ℝ) ^ (dimF K (FractionRing R) + 1) + ε := by
  have := Fintype.ofFinite ι
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hF := trdeg_fractionRing_lt_aleph0 K R
  obtain ⟨C₀, hr⟩ := exists_secRank_le hF a
  obtain ⟨C₂, hr₂⟩ := exists_secRank_le hF
    (tmul a fun j => algebraMap R (FractionRing R) (B j))
  have hC₀ : 0 ≤ C₀ := by simpa using (Nat.cast_nonneg _).trans (hr 0)
  have hC₂ : 0 ≤ C₂ := by simpa using (Nat.cast_nonneg _).trans (hr₂ 0)
  have hc : 0 ≤ H.rho * Real.log (Fintype.card ι) :=
    mul_nonneg H.rho_nonneg (Real.log_natCast_nonneg _)
  set c : ℝ := H.rho * Real.log (Fintype.card ι) with hc'
  set d : ℕ := dimF K (FractionRing R)
  -- the degree of the sections
  obtain ⟨l, hl⟩ := exists_nat_gt ((d + 1).factorial * 2 ^ d * (c * d * C₂) / (ε / 2))
  have hl0 : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have hl1 : (d + 1).factorial * 2 ^ d * (c * d * C₂ / l) ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at hl
    rw [← mul_div_assoc, div_le_iff₀ hl0, mul_comm (ε / 2)]
    exact hl.le
  obtain ⟨φ, hφg, hφB, m, k₁, C, C', hC, hC', h⟩ :=
    exists_point_count H ha B hB j₀ hg (Nat.cast_pos.1 hl0)
  have hβ : 0 ≤ H.height fun j => φ (B j) := H.height_nonneg fun h => hφB (congrFun h j₀)
  refine ⟨φ, hφg, ⟨j₀, hφB⟩, ?_⟩
  set β : ℝ := H.height fun j => φ (B j)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat ((d + 1).factorial * 2 ^ d *
    (k₁ * β * C₀ + β * C' * d + C + c * d * C₂))).eventually_le_const (half_pos hε),
    eventually_ge_atTop (max m (max k₁ 1))] with n hn1 hn
  have hm : m ≤ n := (le_max_left _ _).trans hn
  have hk : k₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine (le_div_add_of_count h1 hk hl0 hβ hc hC hC' hC₀ hC₂ (hr n) (hr₂ n) (h n hm hk)).trans
    (add_le_add le_rfl ?_)
  rw [mul_add, ← mul_div_assoc]
  linarith

end P0102
