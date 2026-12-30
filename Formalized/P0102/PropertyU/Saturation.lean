module

public import Formalized.P0102.PropertyU.Bigraded
public import Formalized.P0102.PropertyU.Torsion
public import Mathlib.RingTheory.Filtration

/-!
# Regularity of an element in large bidegrees

Let `J` be an ideal of `P = K[T_i, T'_j]` and `s` a polynomial.

* `P0102.Bigraded.exists_regular_of_associatedPrimes`: if every associated prime of `P / J` that
  contains `s` contains all `T_i`, then there is `m₀` such that `s` is not a zero divisor modulo
  `J` in the bidegrees `(m, k)` with `m ≥ m₀`, **for all `k`**: if `s ^ t f ∈ J` for a polynomial
  `f` of such a bidegree, then `f ∈ J`.
* `P0102.Bigraded.exists_regular_of_associatedPrimes'`: if every associated prime of `P / J` that
  contains `s` contains all `T_i` or all `T'_j`, then the same holds in the bidegrees `(m, k)`
  with `m ≥ m₀` and `k ≥ k₀`.

Proof. By `P0102.exists_pow_mul_mem_of_associatedPrimes` a power `𝔞 ^ e` of the ideal
`𝔞 = (T_i)`, or `𝔞 = (T_i) (T'_j)`, sends all `f` with `s ^ t f ∈ J` for some `t` into `J`. Let
`J₁` be the ideal of all `f` with `𝔞 ^ e f ⊆ J`. By the lemma of Artin and Rees there is `c` with
`𝔞 ^ n ∩ J₁ = 𝔞 ^ (n - c) (𝔞 ^ c ∩ J₁)` for `n ≥ c`, and this is in `𝔞 ^ e J₁ ⊆ J` if
`n ≥ c + e` (`P0102.exists_pow_inf_le_of_pow_mul_le`). A polynomial of bidegree `(m, k)` is in
`(T_i) ^ m (T'_j) ^ k`, so for large `m`, or for large `m` and `k`, it is in `𝔞 ^ n`. The proof
does not use that `J` and `s` are bihomogeneous.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

section Noetherian

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- A form of the lemma of Artin and Rees: if `𝔞 ^ e J₁ ⊆ J`, then the elements of `J₁` that lie
in a high power of `𝔞` are in `J`. -/
theorem exists_pow_inf_le_of_pow_mul_le {𝔞 J J₁ : Ideal A} {e : ℕ} (h : 𝔞 ^ e * J₁ ≤ J) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → 𝔞 ^ n ⊓ J₁ ≤ J := by
  obtain ⟨c, hc⟩ := 𝔞.exists_pow_inf_eq_pow_smul J₁
  refine ⟨c + e, fun n hn => ?_⟩
  have hn' := hc n (by omega)
  simp only [smul_eq_mul, Ideal.mul_top] at hn'
  rw [hn']
  exact (Ideal.mul_mono (Ideal.pow_le_pow_right (by omega)) inf_le_right).trans h

/-- If every associated prime of `A / J` that contains `s` contains `𝔞`, then the `f` with
`s ^ t f ∈ J` for some `t` lie in an ideal `J₁` with `𝔞 ^ e J₁ ⊆ J` for some `e`. -/
theorem exists_pow_mul_le_of_associatedPrimes (J : Ideal A) (s : A) (𝔞 : Ideal A)
    (h : ∀ 𝔮 ∈ associatedPrimes A (A ⧸ J), s ∈ 𝔮 → 𝔞 ≤ 𝔮) :
    ∃ (J₁ : Ideal A) (e : ℕ), 𝔞 ^ e * J₁ ≤ J ∧ ∀ f, (∃ t : ℕ, s ^ t * f ∈ J) → f ∈ J₁ := by
  obtain ⟨e, he⟩ := exists_pow_mul_mem_of_associatedPrimes J s 𝔞 h
  refine ⟨J.colon (𝔞 ^ e : Ideal A), e, Ideal.mul_le.2 fun x hx f hf => ?_, fun f hf => ?_⟩
  · rw [mul_comm]
    exact Submodule.mem_colon.1 hf x hx
  · refine Submodule.mem_colon.2 fun x hx => ?_
    rw [smul_eq_mul, mul_comm]
    exact he f hf x hx

end Noetherian

namespace Bigraded

variable {K : Type*} [Field K] {ι κ : Type*} [Finite ι] [Finite κ]
  {J J₁ : Ideal (MvPolynomial (ι ⊕ κ) K)}

/-- A polynomial of bidegree `(m, k)` is in `(T_i) ^ m (T'_j) ^ k`. -/
theorem mem_irr_pow_mul_irr'_pow {m k : ℕ} {f : MvPolynomial (ι ⊕ κ) K}
    (hf : f ∈ piece K ι κ m k) : f ∈ irr K ι κ ^ m * irr' K ι κ ^ k := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hw : Finsupp.weight (bw ι κ) d = (m, k) := hf (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at hw
  have hm : ∑ i, d (Sum.inl i) = m := by simpa [bw, Prod.fst_sum] using congrArg Prod.fst hw
  have hk : ∑ j, d (Sum.inr j) = k := by simpa [bw, Prod.snd_sum] using congrArg Prod.snd hw
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, ← hm, ← hk,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
    (Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _)
    (Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) _))

/-- If a power of `(T_i)` sends the ideal `J₁` into `J`, then the elements of `J₁` of bidegree
`(m, k)` are in `J` for all large `m` and for all `k`. -/
theorem exists_forall_mem_of_irr_pow_mul_le {e : ℕ} (h : irr K ι κ ^ e * J₁ ≤ J) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k, f ∈ J₁ → f ∈ J := by
  obtain ⟨m₀, hm₀⟩ := exists_pow_inf_le_of_pow_mul_le h
  refine ⟨m₀, fun m hm k f hf hfJ₁ => hm₀ m hm ⟨?_, hfJ₁⟩⟩
  have hle : irr K ι κ ^ m * irr' K ι κ ^ k ≤ irr K ι κ ^ m := Ideal.mul_le_left
  exact hle (mem_irr_pow_mul_irr'_pow hf)

/-- If a power of `(T_i) (T'_j)` sends the ideal `J₁` into `J`, then the elements of `J₁` of
bidegree `(m, k)` are in `J` for all large `m` and `k`. -/
theorem exists_forall_mem_of_irr_mul_irr'_pow_mul_le {e : ℕ}
    (h : (irr K ι κ * irr' K ι κ) ^ e * J₁ ≤ J) :
    ∃ m₀ k₀ : ℕ, ∀ m k, m₀ ≤ m → k₀ ≤ k → ∀ f ∈ piece K ι κ m k, f ∈ J₁ → f ∈ J := by
  obtain ⟨n₀, hn₀⟩ := exists_pow_inf_le_of_pow_mul_le h
  refine ⟨n₀, n₀, fun m k hm hk f hf hfJ₁ => hn₀ n₀ le_rfl ⟨?_, hfJ₁⟩⟩
  rw [mul_pow]
  exact Ideal.mul_mono (Ideal.pow_le_pow_right hm) (Ideal.pow_le_pow_right hk)
    (mem_irr_pow_mul_irr'_pow hf)

/-- If every associated prime of `P / J` that contains `s` contains all `T_i`, then `s` is not a
zero divisor modulo `J` in the bidegrees `(m, k)` with `m` large, for all `k`. -/
theorem exists_regular_of_associatedPrimes (_hJ : IsBihom J) {s : MvPolynomial (ι ⊕ κ) K}
    {a b : ℕ} (_hs : s ∈ piece K ι κ a b)
    (h : ∀ 𝔮 ∈ associatedPrimes (MvPolynomial (ι ⊕ κ) K) (MvPolynomial (ι ⊕ κ) K ⧸ J),
      s ∈ 𝔮 → irr K ι κ ≤ 𝔮) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k, (∃ t : ℕ, s ^ t * f ∈ J) → f ∈ J := by
  obtain ⟨J₁, e, he, hJ₁⟩ := exists_pow_mul_le_of_associatedPrimes J s _ h
  obtain ⟨m₀, hm₀⟩ := exists_forall_mem_of_irr_pow_mul_le he
  exact ⟨m₀, fun m hm k f hf ht => hm₀ m hm k f hf (hJ₁ f ht)⟩

/-- If every associated prime of `P / J` that contains `s` contains all `T_i` or all `T'_j`, then
`s` is not a zero divisor modulo `J` in the bidegrees `(m, k)` with `m` and `k` large. -/
theorem exists_regular_of_associatedPrimes' (_hJ : IsBihom J) {s : MvPolynomial (ι ⊕ κ) K}
    {a b : ℕ} (_hs : s ∈ piece K ι κ a b)
    (h : ∀ 𝔮 ∈ associatedPrimes (MvPolynomial (ι ⊕ κ) K) (MvPolynomial (ι ⊕ κ) K ⧸ J),
      s ∈ 𝔮 → irr K ι κ ≤ 𝔮 ∨ irr' K ι κ ≤ 𝔮) :
    ∃ m₀ k₀ : ℕ, ∀ m k, m₀ ≤ m → k₀ ≤ k → ∀ f ∈ piece K ι κ m k,
      (∃ t : ℕ, s ^ t * f ∈ J) → f ∈ J := by
  obtain ⟨J₁, e, he, hJ₁⟩ := exists_pow_mul_le_of_associatedPrimes J s (irr K ι κ * irr' K ι κ)
    fun 𝔮 h𝔮 hs => (h 𝔮 h𝔮 hs).elim (fun h1 => Ideal.mul_le_left.trans h1)
      (fun h2 => Ideal.mul_le_right.trans h2)
  obtain ⟨m₀, k₀, hmk⟩ := exists_forall_mem_of_irr_mul_irr'_pow_mul_le he
  exact ⟨m₀, k₀, fun m k hm hk f hf ht => hmk m k hm hk f hf (hJ₁ f ht)⟩

end Bigraded

end P0102
