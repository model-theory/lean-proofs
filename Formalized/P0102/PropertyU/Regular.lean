module

public import Formalized.P0102.PropertyU.Dehomogenize
public import Formalized.P0102.PropertyU.Saturation

/-!
# The cut ideal in large bidegrees

Let `J = I + (s_1, …, s_d)` be as in `P0102.Bigraded.CutData`: `I` is the ideal of a pair of
tuples `(a, b)`, and every prime ideal that contains `J` and the denominator `G` contains all
`T_i`.

* `P0102.Bigraded.CutData.irr_le_or_irr'_le`: a prime ideal that contains `J` and
  `T_{i₀} T'_{j₀}` contains all `T_i` or all `T'_j`. Proof: if it contains `G`, it contains all
  `T_i`. If not, it does not contain `T_{i₀}`, which divides `G`; so it contains `T'_{j₀}`, and
  then all `T'_j`, because `G ^ t T'_j - N_j T'_{j₀}` is in `I`.
* `P0102.Bigraded.CutData.exists_regular`: `T_{i₀}` is not a zero divisor modulo `J` in the
  bidegrees `(m, k)` with `m` large, for all `k`. (An associated prime that contains `T_{i₀}`
  contains `G`.)
* `P0102.Bigraded.CutData.exists_mem_of_mem_dehom`: for large `m` and `k` a polynomial `f` of
  bidegree `(m, k)` that vanishes in the affine ring `P / dehom J i₀ j₀` is in `J`. (We know that
  `(T_{i₀} T'_{j₀}) ^ t f` is in `J` for some `t`, and by the first statement an associated prime
  that contains `T_{i₀} T'_{j₀}` contains all `T_i` or all `T'_j`.)
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

/-- An associated prime of `A / J` contains `J`. -/
theorem le_of_mem_associatedPrimes_quotient {A : Type*} [CommRing A] {J 𝔮 : Ideal A}
    (h : 𝔮 ∈ associatedPrimes A (A ⧸ J)) : J ≤ 𝔮 := by
  have h1 := IsAssociatedPrime.annihilator_le h
  rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at h1

namespace Bigraded

/-- A homogeneous polynomial of degree `n` in the `T_i` has the bidegree `(n, 0)`. -/
theorem incl_mem_piece_of_isHomogeneous {K : Type*} [Field K] {ι κ : Type*} {n : ℕ}
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous n) : incl K ι κ p ∈ piece K ι κ n 0 := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero Sum.inl p d hd
  have h := hp hu
  rw [Finsupp.weight_apply] at h ⊢
  rw [Finsupp.sum_mapDomain_index_inj Sum.inl_injective, ← h]
  simp [Finsupp.sum, bw, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F] {ι κ : Type*} [Fintype ι]
  [Finite κ] {a : ι → F} {b : κ → F} {i₀ : ι} {j₀ : κ} {l : ℕ} {ζs : List (ι → K)}

/-- The relation `G ^ t T'_j - N_j T'_{j₀}` is in the ideal of `(a, b)`. -/
theorem CutData.rel_mem (D : CutData a b i₀ j₀ l ζs) (j : κ) :
    incl K ι κ (D.G ^ D.t) * X (Sum.inr j) - incl K ι κ (D.Nm j) * X (Sum.inr j₀) ∈
      tupleIdeal K a b := by
  have hX (j : κ) : (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) K) ∈ piece K ι κ 0 1 :=
    isWeightedHomogeneous_X K (bw ι κ) (Sum.inr j)
  have hG : (D.G ^ D.t).IsHomogeneous (D.t * D.eG) := by
    rw [mul_comm]
    exact D.isHomogeneous_G.pow D.t
  have h := Submodule.sub_mem _
    (mul_mem_piece (incl_mem_piece_of_isHomogeneous hG) (hX j))
    (mul_mem_piece (incl_mem_piece_of_isHomogeneous (D.isHomogeneous_Nm j)) (hX j₀))
  have hincl (p : MvPolynomial ι K) : aeval (Sum.elim a b) (incl K ι κ p) = aeval a p := by
    change aeval (Sum.elim a b) (rename Sum.inl p) = aeval a p
    rw [aeval_rename, Sum.elim_comp_inl]
  rw [mem_tupleIdeal_iff a b h, map_sub, map_mul, map_mul, hincl, hincl, aeval_X, aeval_X,
    Sum.elim_inr, Sum.elim_inr, mul_comm, D.rel j, mul_comm, sub_self]

omit [Finite κ] in
/-- An ideal that contains `T_{i₀}` contains the denominator `G`. -/
theorem CutData.incl_G_mem (D : CutData a b i₀ j₀ l ζs) {𝔞 : Ideal (MvPolynomial (ι ⊕ κ) K)}
    (h : X (Sum.inl i₀) ∈ 𝔞) : incl K ι κ D.G ∈ 𝔞 := by
  obtain ⟨q, hq⟩ := D.dvd
  rw [hq, map_mul]
  refine 𝔞.mul_mem_right _ ?_
  rwa [show incl K ι κ (X i₀) = X (Sum.inl i₀) from rename_X _ _]

/-- A prime ideal that contains `J` and `T_{i₀} T'_{j₀}` contains all `T_i` or all `T'_j`. -/
theorem CutData.irr_le_or_irr'_le (D : CutData a b i₀ j₀ l ζs)
    (𝔭 : Ideal (MvPolynomial (ι ⊕ κ) K)) [𝔭.IsPrime]
    (h𝔭 : cutIdeal (tupleIdeal K a b) l ζs ≤ 𝔭) (h : X (Sum.inl i₀) * X (Sum.inr j₀) ∈ 𝔭) :
    irr K ι κ ≤ 𝔭 ∨ irr' K ι κ ≤ 𝔭 := by
  have hp : 𝔭.IsPrime := inferInstance
  by_cases hG : incl K ι κ D.G ∈ 𝔭
  · exact Or.inl (D.star 𝔭 hp h𝔭 hG)
  · refine Or.inr (Ideal.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    have hT' : X (Sum.inr j₀) ∈ 𝔭 :=
      (hp.mem_or_mem h).resolve_left fun hT => hG (D.incl_G_mem hT)
    have h1 := 𝔭.add_mem (h𝔭 (Ideal.mem_sup_left (D.rel_mem j)))
      (𝔭.mul_mem_left (incl K ι κ (D.Nm j)) hT')
    rw [sub_add_cancel, map_pow] at h1
    exact (hp.mem_or_mem h1).resolve_left fun h2 => hG (hp.mem_of_pow_mem _ h2)

/-- The variable `T_{i₀}` is not a zero divisor modulo `J` in the bidegrees `(m, k)` with `m`
large, for all `k`. -/
theorem CutData.exists_regular (D : CutData a b i₀ j₀ l ζs) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ k, ∀ f ∈ piece K ι κ m k,
      (∃ t : ℕ, X (Sum.inl i₀) ^ t * f ∈ cutIdeal (tupleIdeal K a b) l ζs) →
        f ∈ cutIdeal (tupleIdeal K a b) l ζs :=
  exists_regular_of_associatedPrimes ((isBihom_tupleIdeal a b).cutIdeal l ζs)
    (isWeightedHomogeneous_X K (bw ι κ) (Sum.inl i₀) : _ ∈ piece K ι κ 1 0) fun 𝔮 h𝔮 hX =>
      D.star 𝔮 (IsAssociatedPrime.isPrime h𝔮) (le_of_mem_associatedPrimes_quotient h𝔮)
        (D.incl_G_mem hX)

/-- In large bidegrees the kernel of the map to the affine ring is `J`. -/
theorem CutData.exists_mem_of_mem_dehom (D : CutData a b i₀ j₀ l ζs) :
    ∃ m₀ k₀ : ℕ, ∀ m k, m₀ ≤ m → k₀ ≤ k → ∀ f ∈ piece K ι κ m k,
      f ∈ dehom (cutIdeal (tupleIdeal K a b) l ζs) i₀ j₀ →
        f ∈ cutIdeal (tupleIdeal K a b) l ζs := by
  have hJ : IsBihom (cutIdeal (tupleIdeal K a b) l ζs) := (isBihom_tupleIdeal a b).cutIdeal l ζs
  have hs : (X (Sum.inl i₀) * X (Sum.inr j₀) : MvPolynomial (ι ⊕ κ) K) ∈ piece K ι κ 1 1 :=
    (isWeightedHomogeneous_X K (bw ι κ) (Sum.inl i₀)).mul
      (isWeightedHomogeneous_X K (bw ι κ) (Sum.inr j₀))
  obtain ⟨m₀, k₀, h⟩ := exists_regular_of_associatedPrimes' hJ hs fun 𝔮 h𝔮 hX =>
    have := IsAssociatedPrime.isPrime h𝔮
    D.irr_le_or_irr'_le 𝔮 (le_of_mem_associatedPrimes_quotient h𝔮) hX
  exact ⟨m₀, k₀, fun m k hm hk f hf hfd =>
    h m k hm hk f hf (exists_pow_mul_mem_of_mem_dehom hJ i₀ j₀ hf hfd)⟩

end Bigraded

end P0102
