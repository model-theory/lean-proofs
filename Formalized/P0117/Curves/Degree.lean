module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Valuation.Integral

/-!
# P0117: the degrees of traces along plane curves

Let `κ` be a finite extension of the field `k(X)` of rational functions, and let `y` and `z` be
elements of `κ`. Suppose that `y` satisfies the equation of a plane curve in coordinates in general
position with respect to `X`, and that `z` satisfies an equation `h (X, y, z) = 0` that is monic in
`z`. We show that the trace of `y ^ a z ^ j` is a polynomial whose degree is bounded in terms of
`a`, `j` and `h` only (`P0117.Curves.exists_trace_eq`). The bound does not depend on the curve.

For the proof we use two rings of rational functions, the ring of polynomials and the ring of
functions without a pole at infinity. A trace of an element that is integral over one of these rings
is in the ring.

* `P0117.Curves.topForm p`: the top form of a polynomial `p (X, Y)`, evaluated at `(Z, 1)`.
* `P0117.Curves.degBound h`: the maximum of the total degrees of the coefficients of `h`.
-/

@[expose] public section

namespace P0117.Curves

variable {k : Type*} [Field k]

/-! ### The top form -/

/-- The top form of a polynomial `p (X, Y)`, evaluated at `(Z, 1)`: a polynomial in `Z`. -/
noncomputable def topForm (p : MvPolynomial (Fin 2) k) : Polynomial k :=
  ∑ m ∈ p.support with m 0 + m 1 = p.totalDegree, Polynomial.monomial (m 0) (p.coeff m)

/-- The degree of a monomial is at most the total degree of the polynomial. -/
theorem add_le_totalDegree {p : MvPolynomial (Fin 2) k} {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
    m 0 + m 1 ≤ p.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at h

/-- The top form of a nonzero polynomial is not zero. -/
theorem topForm_ne_zero {p : MvPolynomial (Fin 2) k} (hp : p ≠ 0) : topForm p ≠ 0 := by
  classical
  obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.2 hp) fun m => m.sum fun _ e => e
  have h1 : m 0 + m 1 = p.totalDegree := by
    rw [MvPolynomial.totalDegree, hm', Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
  intro h0
  have h2 := congrArg (fun q => q.coeff (m 0)) h0
  simp only [topForm, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at h2
  rw [Finset.sum_eq_single m] at h2
  · exact MvPolynomial.mem_support_iff.1 hm (by simpa using h2)
  · intro n hn hnm
    rw [Finset.mem_filter] at hn
    have h3 : n 0 ≠ m 0 := fun h3 => hnm (by
      ext i
      fin_cases i
      · exact h3
      · change n 1 = m 1
        omega)
    simp [h3]
  · exact fun h3 => absurd (Finset.mem_filter.2 ⟨hm, h1⟩) h3

/-! ### Integral equations of curves -/

section Integral

variable {κ : Type*} [Field κ] [Algebra k κ] {O : Subalgebra k κ}

theorem aeval_eq_sum (p : MvPolynomial (Fin 2) k) (x y : κ) : MvPolynomial.aeval ![x, y] p =
    ∑ m ∈ p.support, algebraMap k κ (p.coeff m) * (x ^ m 0 * y ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Let `O` be an integrally closed subring of `κ`, and let `s` and `s x` be in `O`. Suppose that
`p (x - t y, y) = 0`, and that `-t` is not a zero of the top form of `p`. Then `s y` is in `O`. -/
theorem mul_mem_of_aeval_eq_zero (hO : ∀ z : κ, IsIntegral O z → z ∈ O)
    {p : MvPolynomial (Fin 2) k} {t : k} (ht : (topForm p).eval (-t) ≠ 0) {s x y : κ} (hs : s ∈ O)
    (hsx : s * x ∈ O) (h : MvPolynomial.aeval ![x - algebraMap k κ t * y, y] p = 0) :
    s * y ∈ O := by
  classical
  refine hO _ ?_
  set N := p.totalDegree with hN
  -- the equation for `s y`
  let l : Polynomial O := Polynomial.C ⟨s * x, hsx⟩ - Polynomial.C (algebraMap k O t) * Polynomial.X
  have hl : l.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    rw [Polynomial.natDegree_C]
    exact zero_le_one
  have hl1 : l.coeff 1 = algebraMap k O (-t) := by
    simp [l, Polynomial.coeff_C]
  let Q : Polynomial O := ∑ m ∈ p.support,
    Polynomial.C (algebraMap k O (p.coeff m) * ⟨s, hs⟩ ^ (N - (m 0 + m 1))) *
      (l ^ m 0 * Polynomial.X ^ m 1)
  have hdeg : ∀ m : Fin 2 →₀ ℕ, (l ^ m 0 * Polynomial.X ^ m 1).natDegree ≤ m 0 + m 1 := fun m =>
    Polynomial.natDegree_mul_le_of_le ((Polynomial.natDegree_pow_le_of_le _ hl).trans_eq
      (mul_one _)) (Polynomial.natDegree_X_pow_le _)
  have hQ : Q.natDegree ≤ N := Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((hdeg m).trans (add_le_totalDegree hm))
  have hQN : Q.coeff N = algebraMap k O ((topForm p).eval (-t)) := by
    rw [Polynomial.finsetSum_coeff, topForm, Polynomial.eval_finsetSum, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Polynomial.coeff_C_mul]
    split_ifs with h1
    · have h2 : (l ^ m 0 * Polynomial.X ^ m 1).coeff (m 0 + m 1) = algebraMap k O (-t) ^ m 0 := by
        rw [Polynomial.coeff_mul_add_eq_of_natDegree_le
          ((Polynomial.natDegree_pow_le_of_le _ hl).trans_eq (mul_one _))
          (Polynomial.natDegree_X_pow_le _), Polynomial.coeff_X_pow_self, mul_one]
        have h3 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) hl
        rwa [mul_one, hl1] at h3
      rw [← hN] at h1
      rw [← h1, h2, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_monomial, map_mul, map_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg m).trans_lt
        (lt_of_le_of_ne (add_le_totalDegree hm) h1)), mul_zero]
  have hroot : Polynomial.aeval (s * y) Q = 0 := by
    have h1 : Polynomial.aeval (s * y) l = s * (x - algebraMap k κ t * y) := by
      simp only [l, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * x - algebraMap k κ t * (s * y) = _
      ring
    rw [map_sum, ← mul_zero (s ^ N), ← h, aeval_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, Polynomial.aeval_C, map_mul (Polynomial.aeval (s * y)), map_pow, map_pow, h1,
      Polynomial.aeval_X]
    change algebraMap k κ (p.coeff m) * s ^ (N - (m 0 + m 1)) * _ = _
    have h2 : s ^ N = s ^ (N - (m 0 + m 1)) * s ^ m 0 * s ^ m 1 := by
      rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel (add_le_totalDegree hm)]
    rw [h2, mul_pow, mul_pow]
    ring
  refine ⟨Polynomial.C (algebraMap k O ((topForm p).eval (-t))⁻¹) * Q, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one N
      ((Polynomial.natDegree_C_mul_le _ _).trans hQ) ?_
    rw [Polynomial.coeff_C_mul, hQN, ← map_mul, inv_mul_cancel₀ ht, map_one]
  · rw [← Polynomial.aeval_def, map_mul, hroot, mul_zero]

/-- If `s`, `s x` and `s y` are in `O`, then `s ^ d q (x, y)` is in `O` for every polynomial `q` of
total degree at most `d`. -/
theorem pow_mul_aeval_mem {q : MvPolynomial (Fin 2) k} {d : ℕ} (hq : q.totalDegree ≤ d)
    {s x y : κ} (hs : s ∈ O) (hsx : s * x ∈ O) (hsy : s * y ∈ O) :
    s ^ d * MvPolynomial.aeval ![x, y] q ∈ O := by
  rw [aeval_eq_sum, Finset.mul_sum]
  refine sum_mem fun m hm => ?_
  have h1 : s ^ d = s ^ (d - (m 0 + m 1)) * s ^ m 0 * s ^ m 1 := by
    rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel ((add_le_totalDegree hm).trans hq)]
  have h2 : s ^ d * (algebraMap k κ (q.coeff m) * (x ^ m 0 * y ^ m 1)) =
      algebraMap k κ (q.coeff m) * s ^ (d - (m 0 + m 1)) * ((s * x) ^ m 0 * (s * y) ^ m 1) := by
    rw [h1, mul_pow, mul_pow]
    ring
  rw [h2]
  exact mul_mem (mul_mem (algebraMap_mem _ _) (pow_mem hs _))
    (mul_mem (pow_mem hsx _) (pow_mem hsy _))

/-- The maximum of the total degrees of the coefficients. -/
noncomputable def degBound (h : Polynomial (MvPolynomial (Fin 2) k)) : ℕ :=
  h.support.sup fun l => (h.coeff l).totalDegree

/-- Let `O` be an integrally closed subring of `κ`, and let `s`, `s x` and `s y` be in `O`. Let `z`
be a zero of a monic polynomial over `k[x, y]` whose coefficients have total degree at most `β`.
Then `s ^ β z` is in `O`. -/
theorem pow_mul_mem_of_eval₂_eq_zero (hO : ∀ z : κ, IsIntegral O z → z ∈ O)
    {h : Polynomial (MvPolynomial (Fin 2) k)} (hh : h.Monic) {s x y z : κ} (hs : s ∈ O)
    (hsx : s * x ∈ O) (hsy : s * y ∈ O)
    (hz : h.eval₂ (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] κ).toRingHom z = 0) :
    s ^ degBound h * z ∈ O := by
  refine hO _ ?_
  set f := (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] κ).toRingHom with hf
  let g := (h.map f).scaleRoots (s ^ degBound h)
  have hg : g.Monic := (Polynomial.monic_scaleRoots_iff _).2 (hh.map f)
  have hroot : g.eval (s ^ degBound h * z) = 0 := by
    rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, hz, mul_zero]
  have hcoeff : ∀ l, g.coeff l ∈ O := fun l => by
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hh.natDegree_map]
    rcases lt_trichotomy l h.natDegree with hl | rfl | hl
    · by_cases h0 : h.coeff l = 0
      · rw [h0, map_zero, zero_mul]
        exact zero_mem _
      · have h1 : (h.coeff l).totalDegree ≤ degBound h * (h.natDegree - l) :=
          (Finset.le_sup (f := fun l => (h.coeff l).totalDegree)
            (Polynomial.mem_support_iff.2 h0)).trans (Nat.le_mul_of_pos_right _ (by omega))
        rw [mul_comm, ← pow_mul]
        exact pow_mul_aeval_mem h1 hs hsx hsy
    · rw [hh.coeff_natDegree, map_one, Nat.sub_self, pow_zero, mul_one]
      exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul]
      exact zero_mem _
  obtain ⟨g', hg', -, hg''⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap O κ)
    ((Polynomial.lifts_iff_coeff_lifts g).2 fun l => ⟨⟨_, hcoeff l⟩, rfl⟩) hg
  exact ⟨g', hg'', by rw [← Polynomial.eval_map, hg', hroot]⟩

end Integral

/-! ### Degrees of traces -/

section Trace

/-- The integral closure of a ring is integrally closed. -/
theorem mem_integralClosure_of_isIntegral {R L : Type*} [CommRing R] [Algebra k R] [Field L]
    [Algebra R L] [Algebra k L] [IsScalarTower k R L] {z : L}
    (hz : IsIntegral ((integralClosure R L).restrictScalars k) z) :
    z ∈ (integralClosure R L).restrictScalars k :=
  isIntegral_trans (A := integralClosure R L) z hz

variable {κ : Type*} [Field κ] [Algebra k κ] [Algebra (RatFunc k) κ] [IsScalarTower k (RatFunc k) κ]

/-- Let `O` be an integrally closed ring of rational functions, and let `s` and `s X` be in `O`.
Under the hypotheses of `P0117.Curves.exists_trace_eq`, the product of `s ^ (a + β j)` and the trace
of `y ^ a z ^ j` is in `O`. -/
theorem pow_mul_trace_mem [FiniteDimensional (RatFunc k) κ] {O : Subalgebra k (RatFunc k)}
    (hO : ∀ r, IsIntegral O r → r ∈ O) {s : RatFunc k} (hs : s ∈ O) (hsx : s * RatFunc.X ∈ O)
    {p : MvPolynomial (Fin 2) k} {t : k} (ht : (topForm p).eval (-t) ≠ 0) {y z : κ}
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) κ RatFunc.X - algebraMap k κ t * y, y] p = 0)
    {h : Polynomial (MvPolynomial (Fin 2) k)} (hh : h.Monic)
    (hz : h.eval₂ (MvPolynomial.aeval ![algebraMap (RatFunc k) κ RatFunc.X, y] :
      MvPolynomial (Fin 2) k →ₐ[k] κ).toRingHom z = 0) (a j : ℕ) :
    s ^ (a + degBound h * j) * Algebra.trace (RatFunc k) κ (y ^ a * z ^ j) ∈ O := by
  have hmem : ∀ r ∈ O, algebraMap (RatFunc k) κ r ∈ (integralClosure O κ).restrictScalars k :=
    fun r hr => (isIntegral_algebraMap (R := O) (A := κ) (x := ⟨r, hr⟩) :)
  have h1 := mul_mem_of_aeval_eq_zero (fun z => mem_integralClosure_of_isIntegral) ht (hmem s hs)
    (by rw [← map_mul]; exact hmem _ hsx) hy
  have h2 := pow_mul_mem_of_eval₂_eq_zero (fun z => mem_integralClosure_of_isIntegral) hh
    (hmem s hs) (by rw [← map_mul]; exact hmem _ hsx) h1 hz
  have h3 : s ^ (a + degBound h * j) • (y ^ a * z ^ j) =
      (algebraMap (RatFunc k) κ s * y) ^ a * (algebraMap (RatFunc k) κ s ^ degBound h * z) ^ j := by
    rw [Algebra.smul_def, map_pow]
    ring
  have h4 : IsIntegral O (s ^ (a + degBound h * j) • (y ^ a * z ^ j)) := by
    rw [h3]
    exact mul_mem (pow_mem h1 a) (pow_mem h2 j)
  have h5 := hO _ (Algebra.isIntegral_trace (L := RatFunc k) h4)
  rwa [map_smul, smul_eq_mul] at h5

variable (k) in
/-- The ring of rational functions without a pole at infinity. -/
noncomputable def inftyRing : Subalgebra k (RatFunc k) :=
  letI := Classical.decEq (RatFunc k)
  { (RatFunc.inftyValuation k).integer with
    algebraMap_mem' := fun c => by
      change RatFunc.inftyValuation k (RatFunc.C c) ≤ 1
      by_cases hc : c = 0
      · rw [hc, map_zero, map_zero]
        exact zero_le_one
      · rw [RatFunc.inftyValuation.C k hc] }

/-- A nonzero rational function has no pole at infinity if and only if its degree is at most
zero. -/
theorem mem_inftyRing {r : RatFunc k} (hr : r ≠ 0) : r ∈ inftyRing k ↔ r.intDegree ≤ 0 := by
  let _ := Classical.decEq (RatFunc k)
  have h1 : r ∈ inftyRing k ↔ RatFunc.inftyValuation k r ≤ 1 := Iff.rfl
  rw [h1, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero k hr, ← WithZero.exp_zero,
    WithZero.exp_le_exp]

/-- The ring of rational functions without a pole at infinity is integrally closed. -/
theorem mem_inftyRing_of_isIntegral {r : RatFunc k} (hr : IsIntegral (inftyRing k) r) :
    r ∈ inftyRing k := by
  let _ := Classical.decEq (RatFunc k)
  have h1 : (RatFunc.inftyValuation k).Integers (inftyRing k) :=
    Valuation.integer.integers (RatFunc.inftyValuation k)
  exact h1.mem_of_integral hr

/-- **Bounded degree.** Let `κ` be a finite extension of `k(X)`, and let `y` and `z` be elements of
`κ` with `p (X - t y, y) = 0` and `h (X, y, z) = 0`. Here `-t` is not a zero of the top form of `p`,
and `h` is monic in `z`. Then the trace of `y ^ a z ^ j` is a polynomial of degree at most
`a + β j`, where `β` depends only on `h`. -/
theorem exists_trace_eq [FiniteDimensional (RatFunc k) κ]
    {p : MvPolynomial (Fin 2) k} {t : k} (ht : (topForm p).eval (-t) ≠ 0) {y z : κ}
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) κ RatFunc.X - algebraMap k κ t * y, y] p = 0)
    {h : Polynomial (MvPolynomial (Fin 2) k)} (hh : h.Monic)
    (hz : h.eval₂ (MvPolynomial.aeval ![algebraMap (RatFunc k) κ RatFunc.X, y] :
      MvPolynomial (Fin 2) k →ₐ[k] κ).toRingHom z = 0) (a j : ℕ) :
    ∃ q : Polynomial k, q.natDegree ≤ a + degBound h * j ∧
      Algebra.trace (RatFunc k) κ (y ^ a * z ^ j) = algebraMap _ (RatFunc k) q := by
  -- the trace is a polynomial
  have hX : (RatFunc.X : RatFunc k) ∈
      (integralClosure (Polynomial k) (RatFunc k)).restrictScalars k := by
    rw [← RatFunc.algebraMap_X]
    exact isIntegral_algebraMap (R := Polynomial k) (A := RatFunc k) (x := Polynomial.X)
  have h1 := pow_mul_trace_mem (fun z => mem_integralClosure_of_isIntegral) (one_mem _)
    (by rwa [one_mul]) ht hy hh hz a j
  rw [one_pow, one_mul] at h1
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h1 : IsIntegral (Polynomial k) _)
  refine ⟨q, ?_, hq.symm⟩
  -- its degree is bounded
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have h2 := pow_mul_trace_mem (fun z => mem_inftyRing_of_isIntegral) (s := RatFunc.X⁻¹)
    ((mem_inftyRing (inv_ne_zero hX0)).2 (by rw [RatFunc.intDegree_inv, RatFunc.intDegree_X]; simp))
    (by rw [inv_mul_cancel₀ hX0]; exact one_mem _) ht hy hh hz a j
  have hq1 : algebraMap _ (RatFunc k) q ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective k)]
  have hq2 : algebraMap _ (RatFunc k)
      (Polynomial.X ^ (a + degBound h * j) : Polynomial k) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective k)]
    exact pow_ne_zero _ Polynomial.X_ne_zero
  rw [← hq, inv_pow, ← RatFunc.algebraMap_X, ← map_pow,
    mem_inftyRing (mul_ne_zero (inv_ne_zero hq2) hq1), RatFunc.intDegree_mul (inv_ne_zero hq2) hq1,
    RatFunc.intDegree_inv, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_X_pow] at h2
  omega

end Trace

end P0117.Curves
