module

public import Formalized.P0021.Subsets.NearCalc
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Differences of values of an algebraic function

Let `y` be an algebraic function of `u` and `l`, near a generic point. In characteristic zero the
quotient of `y (u, l) - y (u', l)` and `u - u'` has a limit that is not zero if `u` and `u'` tend to
`u₀` and `l` tends to `l₀`. So if we compare the differences for two values `l` and `l₁` that tend
to `l₀`, then their quotient tends to `1`. In characteristic `p` the function may be inseparable,
and the quotient with `u - u'` need not have a limit different from zero. But the second statement
remains true (`P0021.exists_sub_eq_mul_sub`).

For the proof we take the smallest polynomial relation between `u ^ p ^ e`, `y ^ p ^ e'` and `l`,
for all exponents `e` and `e'`. Then the partial derivatives with respect to the first two variables
do not vanish at the generic point (`P0021.exists_relation`). Otherwise such a derivative would be a
smaller relation, or it would be the zero polynomial, and then the relation would be a polynomial in
the `p`-th power of this variable and would give a smaller relation for the next exponent. So the
statement is true for the powers, and it carries over to `y` because the Frobenius map is additive.
-/

@[expose] public section

open Set FirstOrder FieldClosure TauCeti

universe u

namespace P0021

/-! ### Polynomial relations with nonzero partial derivatives -/

section Relation

open MvPolynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {σ : Type*}

/-- The sum of the degrees of the monomials of a polynomial. -/
def weight (H : MvPolynomial σ F) : ℕ := ∑ m ∈ H.support, m.degree

/-- The weight of a partial derivative that is not zero is smaller than the weight of the
polynomial. -/
theorem weight_pderiv_lt {H : MvPolynomial σ F} {i : σ} (h : pderiv i H ≠ 0) :
    weight (pderiv i H) < weight H := by
  classical
  let φ (m : σ →₀ ℕ) : σ →₀ ℕ := m + Finsupp.single i 1
  have hφ : Function.Injective φ := add_left_injective _
  have h₁ : (pderiv i H).support.image φ ⊆ H.support := by
    intro m hm'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.2 (left_ne_zero_of_mul hm)
  calc weight (pderiv i H) < ∑ m ∈ (pderiv i H).support, (φ m).degree := by
        refine Finset.sum_lt_sum_of_nonempty (support_nonempty.2 h) fun m _ => ?_
        simp [φ]
    _ = ∑ m ∈ (pderiv i H).support.image φ, m.degree := (Finset.sum_image hφ.injOn).symm
    _ ≤ weight H := Finset.sum_le_sum_of_subset h₁

/-- If a partial derivative of a polynomial is zero, then the exponents of this variable are zero in
the field. -/
theorem cast_eq_zero_of_pderiv_eq_zero {H : MvPolynomial σ F} {i : σ} (h : pderiv i H = 0)
    {m : σ →₀ ℕ} (hm : m ∈ H.support) : (m i : F) = 0 := by
  classical
  by_contra h₀
  have h₁ : m i ≠ 0 := fun h => h₀ (by rw [h, Nat.cast_zero])
  have h₂ : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h₁))
  have h₃ := coeff_pderiv H (i := i) (m - Finsupp.single i 1)
  rw [h, h₂, AddMonoidAlgebra.coeff_zero, zero_apply] at h₃
  have h₄ : (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) + 1 = m i := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h₁)]
  rw [h₄] at h₃
  exact mul_ne_zero (mem_support_iff.1 hm) h₀ h₃.symm

/-- Let the exponents of the variable `i` in a polynomial `H` be divisible by `p > 1`, and let one
of them be positive. Then `H` arises from a nonzero polynomial of smaller weight by the substitution
of `X i ^ p` for `X i`. -/
theorem exists_contract {H : MvPolynomial σ F} {i : σ} {p : ℕ} (hp : 1 < p)
    (h : ∀ m ∈ H.support, p ∣ m i) (h₁ : ∃ m ∈ H.support, m i ≠ 0) :
    ∃ H₁ : MvPolynomial σ F, H₁ ≠ 0 ∧ weight H₁ < weight H ∧
      ∀ b b' : σ → K, b' i = b i ^ p → (∀ j ≠ i, b' j = b j) → aeval b' H₁ = aeval b H := by
  classical
  let φ (m : σ →₀ ℕ) : σ →₀ ℕ := m.erase i + Finsupp.single i (m i / p)
  have hφi (m) : φ m i = m i / p := by simp [φ]
  have hφj (m) (j) (hj : j ≠ i) : φ m j = m j := by simp [φ, hj]
  have hφ : InjOn φ (H.support : Set (σ →₀ ℕ)) := by
    intro m hm m' hm' hmm
    ext j
    by_cases hj : j = i
    · subst hj
      have h₂ := DFunLike.congr_fun hmm j
      rw [hφi, hφi] at h₂
      obtain ⟨c, hc⟩ := h m hm
      obtain ⟨c', hc'⟩ := h m' hm'
      rw [hc, hc', Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at h₂
      rw [hc, hc', h₂]
    · have h₂ := DFunLike.congr_fun hmm j
      rwa [hφj m j hj, hφj m' j hj] at h₂
  let H₁ : MvPolynomial σ F := ∑ m ∈ H.support, monomial (φ m) (H.coeff m)
  have hcoeff (m) (hm : m ∈ H.support) : H₁.coeff (φ m) = H.coeff m := by
    simp only [H₁, coeff_sum]
    rw [Finset.sum_eq_single_of_mem m hm fun m' hm' hne => ?_, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial]
    exact ite_eq_right fun h₂ => hne (hφ hm' hm h₂.symm)
  have hsupp : H₁.support ⊆ H.support.image φ := by
    intro m hm
    by_contra h₂
    refine mem_support_iff.1 hm ?_
    simp only [H₁, coeff_sum]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [coeff_monomial]
    exact ite_eq_right fun h₃ => h₂ (Finset.mem_image.2 ⟨m', hm', h₃.symm⟩)
  have hdeg (m : σ →₀ ℕ) : (φ m).degree + m i = m.degree + m i / p := by
    have h₂ : (m.erase i + Finsupp.single i (m i)).degree = m.degree := by
      rw [Finsupp.erase_add_single]
    simp only [φ, map_add, Finsupp.degree_single] at h₂ ⊢
    omega
  obtain ⟨m₀, hm₀, hm₀i⟩ := h₁
  refine ⟨H₁, fun h₀ => ?_, ?_, fun b b' hb hb' => ?_⟩
  · have h₂ := hcoeff m₀ hm₀
    rw [h₀, AddMonoidAlgebra.coeff_zero, zero_apply] at h₂
    exact mem_support_iff.1 hm₀ h₂.symm
  · calc weight H₁ ≤ ∑ m ∈ H.support.image φ, m.degree := Finset.sum_le_sum_of_subset hsupp
      _ = ∑ m ∈ H.support, (φ m).degree := Finset.sum_image hφ
      _ < weight H := by
        refine Finset.sum_lt_sum (fun m _ => ?_) ⟨m₀, hm₀, ?_⟩
        · have h₂ := hdeg m
          have h₃ := Nat.div_le_self (m i) p
          omega
        · have h₂ := hdeg m₀
          have h₃ := Nat.div_lt_self (Nat.pos_of_ne_zero hm₀i) hp
          omega
  · have h₂ (m) (hm : m ∈ H.support) :
        ((φ m).prod fun j n => b' j ^ n) = m.prod fun j n => b j ^ n := by
      have h₃ : ((m.erase i).prod fun j n => b' j ^ n) = (m.erase i).prod fun j n => b j ^ n :=
        Finsupp.prod_congr fun j hj => by
          rw [hb' j]
          rintro rfl
          simp at hj
      obtain ⟨c, hc⟩ := h m hm
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), h₃,
        Finsupp.prod_single_index (by simp), hb, ← pow_mul, hc,
        Nat.mul_div_cancel_left _ (by omega), ← hc]
      by_cases hi : i ∈ m.support
      · rw [mul_comm]
        exact Finsupp.mul_prod_erase m i (fun j n => b j ^ n) hi
      · rw [Finsupp.notMem_support_iff.1 hi, pow_zero, mul_one,
          Finsupp.erase_of_notMem_support hi]
    conv_rhs => rw [H.as_sum]
    simp only [H₁, map_sum, aeval_monomial]
    exact Finset.sum_congr rfl fun m hm => by rw [h₂ m hm]

/-- **Relations with nonzero partial derivatives.** Let `p` be the characteristic exponent of the
field `F`. Let `a` be a point with coordinates in an extension of `F` that is not algebraically
independent over `F`, and let `T` be a set of variables. Suppose that every nonzero polynomial that
vanishes at a point `a j ^ p ^ e j` contains all variables of `T`. Then there are exponents `e` that
are zero outside of `T` and a polynomial `H` over `F` that vanishes at the point `a j ^ p ^ e j`
such that the partial derivatives of `H` with respect to the variables of `T` do not vanish at this
point. -/
theorem exists_relation (p : ℕ) [ExpChar F p] (a : σ → K) (T : Set σ)
    (hdep : ∃ H : MvPolynomial σ F, H ≠ 0 ∧ aeval a H = 0)
    (hT : ∀ i ∈ T, ∀ (e : σ → ℕ) (H : MvPolynomial σ F), H ≠ 0 →
      aeval (fun j => a j ^ p ^ e j) H = 0 → ∃ m ∈ H.support, m i ≠ 0) :
    ∃ (e : σ → ℕ) (H : MvPolynomial σ F), (∀ i ∉ T, e i = 0) ∧
      aeval (fun j => a j ^ p ^ e j) H = 0 ∧
      ∀ i ∈ T, aeval (fun j => a j ^ p ^ e j) (pderiv i H) ≠ 0 := by
  classical
  -- a relation of minimal weight, for all choices of the exponents
  let P (n : ℕ) : Prop := ∃ (e : σ → ℕ) (H : MvPolynomial σ F), (∀ i ∉ T, e i = 0) ∧ H ≠ 0 ∧
    aeval (fun j => a j ^ p ^ e j) H = 0 ∧ weight H = n
  have hP : ∃ n, P n := by
    obtain ⟨H, hH, hHa⟩ := hdep
    exact ⟨weight H, 0, H, fun _ _ => rfl, hH, by simpa using hHa, rfl⟩
  obtain ⟨e, H, he, hH, hHa, hw⟩ := Nat.find_spec hP
  have hmin (e' : σ → ℕ) (H' : MvPolynomial σ F) (he' : ∀ i ∉ T, e' i = 0) (hH' : H' ≠ 0)
      (hHa' : aeval (fun j => a j ^ p ^ e' j) H' = 0) : weight H ≤ weight H' := by
    rw [hw]
    exact Nat.find_min' hP ⟨e', H', he', hH', hHa', rfl⟩
  refine ⟨e, H, he, hHa, fun i hi h₀ => ?_⟩
  -- the partial derivative is the zero polynomial
  have h₁ : pderiv i H = 0 := by
    by_contra h₂
    exact (weight_pderiv_lt h₂).not_ge (hmin e _ he h₂ h₀)
  have h₂ (m) (hm : m ∈ H.support) : (m i : F) = 0 := cast_eq_zero_of_pderiv_eq_zero h₁ hm
  obtain ⟨m, hm, hmi⟩ := hT i hi e H hH hHa
  rcases ‹ExpChar F p› with _ | hp
  · exact hmi (Nat.cast_eq_zero.1 (h₂ m hm))
  · -- the exponents of `X i` are divisible by `p`
    obtain ⟨H₁, hH₁, hw₁, h₃⟩ := exists_contract (K := K) hp.one_lt
      (fun m hm => (CharP.cast_eq_zero_iff F p _).1 (h₂ m hm)) ⟨m, hm, hmi⟩
    refine hw₁.not_ge (hmin (Function.update e i (e i + 1)) H₁ (fun j hj => ?_) hH₁ ?_)
    · rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
      exact he j hj
    · rw [h₃ (fun j => a j ^ p ^ e j) _ _ _, hHa]
      · simp only [Function.update_self]
        rw [pow_succ, pow_mul]
      · intro j hj
        simp only [Function.update_of_ne hj]

end Relation

variable {K : Type u} [Field K] [ValuedField K] {E E' : Subfield K}

/-- **Differences of values of a polynomial.** Let `b` and `b'` be infinitely near to the point `c`
with coordinates in `coarse E'`. The difference of the values of a polynomial `H` over the subfield
`E` of `E'` at `b` and `b'` is a linear combination of the differences of the coordinates, with
coefficients that are infinitely near to the partial derivatives of `H` at `c`. -/
theorem exists_aeval_sub_eq (hE : E ≤ E') {σ : Type*} [Fintype σ] {b b' c : σ → K}
    (hc : ∀ i, c i ∈ coarse E') (hb : ∀ i, Near E' (b i) (c i)) (hb' : ∀ i, Near E' (b' i) (c i))
    (H : MvPolynomial σ E) :
    ∃ D : σ → K, (∀ i, Near E' (D i) (MvPolynomial.aeval c (MvPolynomial.pderiv i H))) ∧
      MvPolynomial.aeval b H - MvPolynomial.aeval b' H = ∑ i, (b i - b' i) * D i := by
  classical
  have hmem (H : MvPolynomial σ E) : MvPolynomial.aeval c H ∈ coarse E' := by
    induction H using MvPolynomial.induction_on with
    | C x =>
      rw [MvPolynomial.aeval_C]
      exact mem_coarse_of_mem (hE x.2)
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (hc i)
  have hnear (H : MvPolynomial σ E) :
      Near E' (MvPolynomial.aeval b' H) (MvPolynomial.aeval c H) := by
    induction H using MvPolynomial.induction_on with
    | C x =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      exact Near.refl _
    | add p q hp hq =>
      rw [map_add, map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact hp.mul (hb' i) (hmem p) (hc i)
  induction H using MvPolynomial.induction_on with
  | C x =>
    refine ⟨0, fun i => ?_, by simp⟩
    rw [MvPolynomial.pderiv_C, map_zero]
    exact Near.refl 0
  | add p q hp hq =>
    obtain ⟨D, hD, h₁⟩ := hp
    obtain ⟨D', hD', h₂⟩ := hq
    refine ⟨D + D', fun i => ?_, ?_⟩
    · rw [map_add, map_add]
      exact (hD i).add (hD' i)
    · rw [map_add, map_add, add_sub_add_comm, h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm
  | mul_X p j hp =>
    obtain ⟨D, hD, h₁⟩ := hp
    refine ⟨fun i => D i * b j + MvPolynomial.aeval b' p * (Pi.single i 1 : σ → K) j,
      fun i => ?_, ?_⟩
    · have h₂ : MvPolynomial.aeval c (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
          MvPolynomial.aeval c (MvPolynomial.pderiv i p) * c j +
            MvPolynomial.aeval c p * (Pi.single i 1 : σ → K) j := by
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
          MvPolynomial.pderiv_X]
        congr 2
        by_cases hij : j = i
        · subst hij
          simp
        · simp [hij]
      rw [h₂]
      refine ((hD i).mul (hb j) (hmem _) (hc j)).add ((hnear p).mul (Near.refl _) (hmem p) ?_)
      by_cases hij : j = i
      · subst hij
        simp only [Pi.single_eq_same]
        exact one_mem _
      · simp only [Pi.single_eq_of_ne hij]
        exact zero_mem _
    · have h₂ : ∑ i, (b i - b' i) * (D i * b j + MvPolynomial.aeval b' p *
          (Pi.single i 1 : σ → K) j) = (∑ i, (b i - b' i) * D i) * b j +
            (b j - b' j) * MvPolynomial.aeval b' p := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => ?_]
          · simp
          · simp [Pi.single_eq_of_ne hij.symm]
      rw [h₂, ← h₁, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      ring

omit [ValuedField K] in
/-- If the rank of the point `a` is the number of its coordinates, then only the zero polynomial
vanishes at `a`. -/
theorem eq_zero_of_rk {σ : Type*} [Finite σ] {a : σ → K}
    (ha : (fcl K).rk E (range a) = Nat.card σ) {H : MvPolynomial σ E}
    (hH : MvPolynomial.aeval a H = 0) : H = 0 := by
  have h₁ := height_ideal_add_rk E a
  have h₂ : (ideal E a).height = 0 := by
    rw [ha] at h₁
    lift (ideal E a).height to ℕ using
      Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with n
    norm_cast at h₁ ⊢
    omega
  have h₃ : ⊥ = ideal E a := Ideal.eq_of_le_of_height_le (I := ⊥) bot_le (h₂ ▸ zero_le)
  have h₄ : H ∈ ideal E a := hH
  rwa [← h₃, Ideal.mem_bot] at h₄

omit [ValuedField K] in
/-- The rank does not become smaller if the elements are replaced by powers. -/
theorem rk_le_rk_pow {σ : Type*} [Finite σ] (a : σ → K) {n : σ → ℕ} (hn : ∀ j, n j ≠ 0) :
    (fcl K).rk E (range a) ≤ (fcl K).rk E (range fun j => a j ^ n j) := by
  refine (isPregeometry_fcl K).rk_mono (finite_range _) ?_
  rintro _ ⟨j, rfl⟩
  have h : a j ^ n j ∈ fcl K (E ∪ range fun j => a j ^ n j) :=
    (fcl K).le_closure _ (.inr ⟨j, rfl⟩)
  rw [mem_fcl_union_iff] at h ⊢
  exact h.of_pow (Nat.pos_of_ne_zero (hn j))

/-- **Differences of values of an algebraic function.** Let `y₀` be algebraic over `E`, `u₀` and
`l₀`, and suppose that `u₀` and `l₀` are independent over `E`, and also `y₀` and `l₀`. We regard `y`
near `y₀` as a function of `u` near `u₀` and `l` near `l₀`, given by the polynomial relations over
`E` that hold for `u₀`, `y₀` and `l₀`. Then the difference of the values of this function at
`(u, l)` and `(u', l)` is infinitely near to the difference of the values at `(u, l₁)` and
`(u', l₁)`, in the sense that the quotient is infinitely near to `1`. -/
theorem exists_sub_eq_mul_sub [IsAlgClosed K] (hE : E ≤ E') {u₀ y₀ l₀ : K} (hu₀ : u₀ ∈ E')
    (hy₀ : y₀ ∈ E') (hl₀ : l₀ ∈ E') (h₁ : (fcl K).rk E (range ![u₀, l₀]) = 2)
    (h₂ : (fcl K).rk E (range ![y₀, l₀]) = 2) (h₃ : (fcl K).rk E (range ![u₀, y₀, l₀]) ≤ 2)
    {u u' l l₁ y y' y₁ y₁' : K} (hu : Near E' u u₀) (hu' : Near E' u' u₀) (hl : Near E' l l₀)
    (hl₁ : Near E' l₁ l₀) (hy : Near E' y y₀) (hy' : Near E' y' y₀) (hy₁ : Near E' y₁ y₀)
    (hy₁' : Near E' y₁' y₀) (h₄ : ideal E ![u₀, y₀, l₀] ≤ ideal E ![u, y, l])
    (h₅ : ideal E ![u₀, y₀, l₀] ≤ ideal E ![u', y', l])
    (h₆ : ideal E ![u₀, y₀, l₀] ≤ ideal E ![u, y₁, l₁])
    (h₇ : ideal E ![u₀, y₀, l₀] ≤ ideal E ![u', y₁', l₁]) :
    ∃ θ, Near E' θ 1 ∧ y - y' = θ * (y₁ - y₁') := by
  let p := ringExpChar E
  have hpE : ExpChar E p := ringExpChar.expChar E
  have hpK : ExpChar K p := expChar_of_injective_algebraMap (algebraMap E K).injective p
  have hp₀ (n : ℕ) : p ^ n ≠ 0 := pow_ne_zero n (expChar_ne_zero E p)
  let a : Fin 3 → K := ![u₀, y₀, l₀]
  have ha (i) : a i ∈ E' := by
    fin_cases i <;> assumption
  -- a relation with two partial derivatives that are not zero
  have hdep : ∃ H : MvPolynomial (Fin 3) E, H ≠ 0 ∧ MvPolynomial.aeval a H = 0 := by
    by_contra! h
    have h₈ : ideal E a = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro H hH
      by_contra hne
      exact h H hne hH
    have h₉ := height_ideal_add_rk E a
    rw [h₈, Ideal.height_bot, zero_add, Nat.card_fin, Nat.cast_inj] at h₉
    exact absurd (h₉ ▸ h₃) (by norm_num)
  have hT : ∀ i ∈ ({0, 1} : Set (Fin 3)), ∀ (e : Fin 3 → ℕ) (H : MvPolynomial (Fin 3) E), H ≠ 0 →
      MvPolynomial.aeval (fun j => a j ^ p ^ e j) H = 0 → ∃ m ∈ H.support, m i ≠ 0 := by
    intro i hi e H hH hHa
    by_contra! h
    -- the polynomial `H` contains only two variables
    have hvars (f : Fin 2 → Fin 3) (hf : Function.Injective f) (hfi : ∀ j, j ≠ i → j ∈ range f)
        (hr : (fcl K).rk E (range (a ∘ f)) = 2) : False := by
      obtain ⟨H₀, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range H f hf (by
        intro j hj
        obtain ⟨m, hm, hmj⟩ := (MvPolynomial.mem_vars_iff_mem_support j).1 hj
        refine hfi j ?_
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hmj) (h m hm))
      rw [MvPolynomial.aeval_rename] at hHa
      refine hH ?_
      rw [eq_zero_of_rk ?_ hHa, map_zero]
      refine le_antisymm ?_ ?_
      · refine (ClosureOperator.rk_le_ncard (finite_range _)).trans ?_
        rw [← image_univ, ← ncard_univ]
        exact ncard_image_le finite_univ
      · rw [Nat.card_fin]
        exact hr.ge.trans (rk_le_rk_pow (a ∘ f) fun j => hp₀ (e (f j)))
    rcases hi with rfl | rfl
    · refine hvars ![1, 2] (by decide) (by decide) ?_
      rw [show a ∘ ![1, 2] = ![y₀, l₀] by funext j; fin_cases j <;> rfl]
      exact h₂
    · refine hvars ![0, 2] (by decide) (by decide) ?_
      rw [show a ∘ ![0, 2] = ![u₀, l₀] by funext j; fin_cases j <;> rfl]
      exact h₁
  obtain ⟨e, H, he, hH, hd⟩ := exists_relation p a {0, 1} hdep hT
  have he₂ : e 2 = 0 := he 2 (by simp)
  let c : Fin 3 → K := fun j => a j ^ p ^ e j
  have hc (i) : c i ∈ E' := E'.pow_mem (ha i) _
  -- the relation holds for the points near `a`
  have hrel (b : Fin 3 → K) (hb : ideal E a ≤ ideal E b) :
      MvPolynomial.aeval (fun j => b j ^ p ^ e j) H = 0 := by
    have h₈ (b : Fin 3 → K) : MvPolynomial.aeval b (MvPolynomial.aeval
        (fun j => MvPolynomial.X j ^ p ^ e j : Fin 3 → MvPolynomial (Fin 3) E) H) =
          MvPolynomial.aeval (fun j => b j ^ p ^ e j) H := by
      rw [MvPolynomial.comp_aeval_apply]
      simp only [map_pow, MvPolynomial.aeval_X]
    rw [← h₈]
    exact hb ((h₈ a).trans hH)
  have hpow (b : Fin 3 → K) (hb : ∀ i, Near E' (b i) (a i)) (i) :
      Near E' (b i ^ p ^ e i) (c i) := (hb i).pow (mem_coarse_of_mem (ha i)) _
  -- the difference of two equations
  have key (v w w' : K) (hv : Near E' v l₀) (hw : Near E' w y₀) (hw' : Near E' w' y₀)
      (h : ideal E a ≤ ideal E ![u, w, v]) (h' : ideal E a ≤ ideal E ![u', w', v]) :
      ∃ D₀ D₁, Near E' D₀ (MvPolynomial.aeval c (MvPolynomial.pderiv 0 H)) ∧
        Near E' D₁ (MvPolynomial.aeval c (MvPolynomial.pderiv 1 H)) ∧
        (u - u') ^ p ^ e 0 * D₀ + (w - w') ^ p ^ e 1 * D₁ = 0 := by
    have hb (i) : Near E' ((![u, w, v] : Fin 3 → K) i) (a i) := by
      fin_cases i <;> assumption
    have hb' (i) : Near E' ((![u', w', v] : Fin 3 → K) i) (a i) := by
      fin_cases i <;> assumption
    obtain ⟨D, hD, h₈⟩ := exists_aeval_sub_eq hE (fun i => mem_coarse_of_mem (hc i))
      (hpow _ hb) (hpow _ hb') H
    refine ⟨D 0, D 1, hD 0, hD 1, ?_⟩
    rw [hrel _ h, hrel _ h', sub_zero, Fin.sum_univ_three] at h₈
    rw [sub_pow_expChar_pow, sub_pow_expChar_pow]
    simpa using h₈.symm
  obtain ⟨D₀, D₁, hD₀, hD₁, h₈⟩ := key l y y' hl hy hy' h₄ h₅
  obtain ⟨D₀', D₁', hD₀', hD₁', h₉⟩ := key l₁ y₁ y₁' hl₁ hy₁ hy₁' h₆ h₇
  set d₀ := MvPolynomial.aeval c (MvPolynomial.pderiv 0 H) with hd₀def
  set d₁ := MvPolynomial.aeval c (MvPolynomial.pderiv 1 H) with hd₁def
  have hdE (i) : MvPolynomial.aeval c (MvPolynomial.pderiv i H) ∈ E' := by
    have h := aeval_mem (E := E') hc (MvPolynomial.map (Subfield.inclusion hE)
      (MvPolynomial.pderiv i H))
    rwa [aeval_map_inclusion] at h
  have hd₀ : ¬ Near E' d₀ 0 := not_near_zero (hdE 0) (hd 0 (by simp))
  have hd₁ : ¬ Near E' d₁ 0 := not_near_zero (hdE 1) (hd 1 (by simp))
  have hD₁₀ : D₁ ≠ 0 := ne_zero_of_not_near (hD₁.not_near_zero hd₁)
  have hD₀₀' : D₀' ≠ 0 := ne_zero_of_not_near (hD₀'.not_near_zero hd₀)
  have hd₀c : d₀ ∈ coarse E' := mem_coarse_of_mem (hdE 0)
  have hd₁c : d₁ ∈ coarse E' := mem_coarse_of_mem (hdE 1)
  -- the quotient of the differences of the powers
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (D₁' / D₁ * (D₀ / D₀'))
    (Nat.pos_of_ne_zero (hp₀ (e 1)))
  have hθ₁ : Near E' (θ ^ p ^ e 1) 1 := by
    have h₁₀ := (hD₁'.div hD₁ hd₁c hd₁).mul (hD₀.div hD₀' hd₀c hd₀)
    rw [div_self (ne_zero_of_not_near hd₀), div_self (ne_zero_of_not_near hd₁), mul_one, ← hθ]
      at h₁₀
    exact h₁₀ (one_mem _) (one_mem _)
  refine ⟨θ, near_iff_sub.2 (near_zero_of_pow (n := p ^ e 1) ?_), ?_⟩
  · rw [sub_pow_expChar_pow, one_pow]
    exact near_iff_sub.1 hθ₁
  · have h₁₀ : (y - y') ^ p ^ e 1 = (θ * (y₁ - y₁')) ^ p ^ e 1 := by
      rw [mul_pow, hθ]
      field_simp
      linear_combination D₀' * h₈ - D₀ * h₉
    have h₁₁ : (y - y' - θ * (y₁ - y₁')) ^ p ^ e 1 = 0 := by
      rw [sub_pow_expChar_pow, h₁₀, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (hp₀ _) |>.1 h₁₁)

end P0021
