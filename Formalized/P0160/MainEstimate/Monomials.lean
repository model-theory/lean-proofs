module

public import Formalized.P0160.MainEstimate.ArchFactor
public import Formalized.P0160.MainEstimate.Tensor
public import Formalized.P0160.MainEstimate.TensorIndependence

/-!
# The expansion of tensor products into monomials

Let `Φ j`, for `j < n`, be matrices with entries `∑ k, x k * φ j k s i`, for finitely many elements
`x k` that do not depend on `j`. Then the entries of the tensor product of the `Φ j` are sums over
the monomials `x ^ ν` of degree `n`, with coefficients `P0160.monoCoeff`, which do not involve the
`x k` (`P0160.tpow_eq_sum_monomials`). The number of the monomials is at most a power of `n + 1`
with a fixed exponent.
-/

@[expose] public section

open Matrix

namespace P0160

/-- The exponents of the monomials of degree `n` in `K` variables. -/
abbrev Exponents (K n : ℕ) : Type := {ν : Fin K → Fin (n + 1) // ∑ k, (ν k : ℕ) = n}

theorem card_exponents_le (K n : ℕ) : Fintype.card (Exponents K n) ≤ (n + 1) ^ K := by
  refine (Fintype.card_subtype_le _).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The exponents of the monomial that belongs to a word. -/
def wordExponents {K n : ℕ} (κ : Fin n → Fin K) : Exponents K n :=
  ⟨fun k => ⟨(Finset.univ.filter fun j => κ j = k).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩, by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := κ) (s := Finset.univ) (t := Finset.univ)
        fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm⟩

variable {L : Type*} [Field L] {K n : ℕ} {ι κ : Type*}

/-- The monomial with the exponents `ν`. -/
def monomialVal (x : Fin K → L) (ν : Exponents K n) : L := ∏ k, x k ^ (ν.1 k : ℕ)

theorem monomialVal_wordExponents (x : Fin K → L) (l : Fin n → Fin K) :
    monomialVal x (wordExponents l) = ∏ j, x (l j) := by
  classical
  rw [monomialVal, ← Finset.prod_fiberwise (s := Finset.univ) (g := l)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.prod_const]
  rfl

/-- The coefficients of the monomials in the tensor product. -/
def monoCoeff (φ : Fin n → Fin K → Matrix ι κ L) (ν : Exponents K n) :
    Matrix (Fin n → ι) (Fin n → κ) L :=
  Matrix.of fun s i => ∑ l : Fin n → Fin K, if wordExponents l = ν then
    ∏ j, φ j (l j) (s j) (i j) else 0

/-- **The expansion into monomials.** -/
theorem tpow_eq_sum_monomials (x : Fin K → L) (φ : Fin n → Fin K → Matrix ι κ L)
    (s : Fin n → ι) (i : Fin n → κ) :
    tpow (fun j => Matrix.of fun s i => ∑ k, x k * φ j k s i) s i =
      ∑ ν, monomialVal x ν * monoCoeff φ ν s i := by
  classical
  have h1 : tpow (fun j => Matrix.of fun s i => ∑ k, x k * φ j k s i) s i =
      ∑ l : Fin n → Fin K, ∏ j, (x (l j) * φ j (l j) (s j) (i j)) :=
    Fintype.prod_sum fun j k => x k * φ j k (s j) (i j)
  rw [h1]
  simp only [monoCoeff, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), monomialVal_wordExponents,
    Finset.prod_mul_distrib]

theorem map_monomialVal {L' : Type*} [Field L'] (τ : L →+* L') (x : Fin K → L)
    (ν : Exponents K n) : τ (monomialVal x ν) = monomialVal (fun k => τ (x k)) ν := by
  simp [monomialVal]

/-- The absolute value of a monomial. -/
theorem abv_monomialVal_le (v : AbsoluteValue L ℝ) {x : Fin K → L} {X : ℝ}
    (hx : ∀ k, v (x k) ≤ Real.exp X) (ν : Exponents K n) :
    v (monomialVal x ν) ≤ Real.exp (n * X) := by
  rw [monomialVal, map_prod]
  calc ∏ k, v (x k ^ (ν.1 k : ℕ)) ≤ ∏ k, Real.exp X ^ (ν.1 k : ℕ) :=
        Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun k _ => by
          rw [map_pow]
          exact pow_le_pow_left₀ (v.nonneg _) (hx k) _
    _ = Real.exp (n * X) := by
        rw [Finset.prod_pow_eq_pow_sum, ν.2, ← Real.exp_natCast_mul]

/-- The absolute value of the coefficients. -/
theorem abv_monoCoeff_le (v : AbsoluteValue L ℝ) {φ : Fin n → Fin K → Matrix ι κ L} {Ψ : Fin n → ℝ}
    (hφ : ∀ j k s i, v (φ j k s i) ≤ Real.exp (Ψ j)) (ν : Exponents K n) (s : Fin n → ι)
    (i : Fin n → κ) :
    v (monoCoeff φ ν s i) ≤ archFactor v (K ^ n) * Real.exp (∑ j, Ψ j) := by
  classical
  have h1 := abv_sum_le_archFactor (v := v) (Finset.univ : Finset (Fin n → Fin K))
    (x := fun l => if wordExponents l = ν then ∏ j, φ j (l j) (s j) (i j) else 0)
    (M := Real.exp (∑ j, Ψ j)) (Real.exp_pos _).le fun l _ => by
      split_ifs
      · rw [map_prod, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => hφ _ _ _ _
      · rw [map_zero]
        exact (Real.exp_pos _).le
  rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1

theorem monoCoeff_mem {F : Subfield L} {φ : Fin n → Fin K → Matrix ι κ L}
    (hφ : ∀ j k s i, φ j k s i ∈ F) (ν : Exponents K n) (s : Fin n → ι) (i : Fin n → κ) :
    monoCoeff φ ν s i ∈ F := by
  refine sum_mem fun l _ => ?_
  split_ifs
  exacts [prod_mem fun j _ => hφ _ _ _ _, zero_mem F]

/-- **Finite expansions.** Finitely many elements of the ring that is generated by two subfields
`A` and `V` are sums of products with finitely many common factors in `A`. -/
theorem exists_expansion_of_closure {α : Type*} [Finite α] {A V : Subfield L} {c : α → L}
    (hc : ∀ i, c i ∈ Subring.closure ((A : Set L) ∪ V)) :
    ∃ (K : ℕ) (x : Fin K → L) (φ : Fin K → α → L), (∀ k, x k ∈ A) ∧ (∀ k i, φ k i ∈ V) ∧
      ∀ i, c i = ∑ k, x k * φ k i := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨B, hBA, -, hB⟩ := exists_span_closure V A (⊥ : Subfield L)
  have hV : V ⊔ ⊥ = V := sup_bot_eq V
  choose τ hτ using fun i => (Finsupp.mem_span_iff_linearCombination (V ⊔ ⊥ : Subfield L) B _).1
    (hB (c i) (Set.union_comm (V : Set L) A ▸ hc i))
  let s : Finset B := Finset.univ.biUnion fun i => (τ i).support
  let E := s.equivFin
  refine ⟨s.card, fun k => ((E.symm k : B) : L), fun k i => (τ i (E.symm k) : L),
    fun k => hBA (E.symm k : B).2, fun k i => hV.le (τ i _).2, fun i => ?_⟩
  rw [← hτ i, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (τ i).support)
    (Finset.mem_univ i)) fun l _ hl => by rw [Finsupp.notMem_support_iff.1 hl, zero_smul]]
  rw [← Finset.sum_coe_sort s fun l => τ i l • (l : L), ← E.symm.sum_comp]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end P0160
