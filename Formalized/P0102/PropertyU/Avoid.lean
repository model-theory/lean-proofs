module

public import Formalized.P0102.PropertyU.Bigraded
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Sections that avoid finitely many prime ideals

Let `K` be an algebraically closed field and `P = K[T_i, T'_j]`. For `ζ : ι → K` let
`s_ζ = ∑ i, ζ i * T_i ^ l`.

* `P0102.infinite_setOf_pow_eq_one`: `K` has infinitely many roots of unity. Proof: it has a
  primitive `n`-th root of unity for every `n` that is not zero in `K`.
* `P0102.Bigraded.exists_cutPoly_notMem`: for finitely many prime ideals of `P`, none of which
  contains all `T_i`, there is `ζ` with roots of unity as entries such that `s_ζ` is in none of
  them. Proof: let `𝔮` be one of these primes. Some `T_i ^ l` is not in `𝔮`, so there is a linear
  form `φ` on the vector space `P / 𝔮` with `φ (T_i ^ l) ≠ 0`. If `s_ζ ∈ 𝔮`, then `ζ` is a zero of
  the linear polynomial `∑ i, φ (T_i ^ l) X_i`, which is not zero. The product of these polynomials
  for all `𝔮` is not zero, so it does not vanish on `μ ^ ι` for the infinite set `μ` of the roots
  of unity.
* `P0102.Bigraded.exists_cuts`: the same for a list of `d` sections, where the primes that the
  section number `i` has to avoid depend on the sections before it.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

/-- An algebraically closed field contains infinitely many roots of unity. -/
theorem infinite_setOf_pow_eq_one (K : Type*) [Field K] [IsAlgClosed K] :
    {z : K | ∃ N : ℕ, 0 < N ∧ z ^ N = 1}.Infinite := by
  have h : {n : ℕ | (n : K) ≠ 0}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    by_cases hn : ((n + 1 : ℕ) : K) = 0
    · refine ⟨n + 1 + 1, ?_, by omega⟩
      rw [Set.mem_ofPred_eq, Nat.cast_succ, hn, zero_add]
      exact one_ne_zero
    · exact ⟨n + 1, hn, by omega⟩
  refine (h.mono fun n hn => ?_).of_image orderOf
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  exact ⟨z, ⟨n, Nat.pos_of_ne_zero fun h0 => hn (by rw [h0, Nat.cast_zero]), hz.pow_eq_one⟩,
    hz.eq_orderOf.symm⟩

namespace Bigraded

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι]

/-- For a prime ideal `𝔮` that does not contain all `T_i` there is a nonzero polynomial that
vanishes at all `ζ` with `∑ i, ζ i * T_i ^ l ∈ 𝔮`. -/
theorem exists_eval_eq_zero_of_cutPoly_mem (l : ℕ) (𝔮 : Ideal (MvPolynomial (ι ⊕ κ) K))
    [𝔮.IsPrime] (h : ¬ irr K ι κ ≤ 𝔮) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ ∀ ζ : ι → K, cutPoly κ l ζ ∈ 𝔮 → eval ζ p = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, X (Sum.inl i) ∉ 𝔮 := by
    by_contra! hcon
    exact h (Ideal.span_le.2 (Set.range_subset_iff.2 hcon))
  have hil : Ideal.Quotient.mkₐ K 𝔮 (X (Sum.inl i) ^ l) ≠ 0 := fun h0 =>
    hi (Ideal.IsPrime.mem_of_pow_mem ‹_› l (Ideal.Quotient.eq_zero_iff_mem.1 h0))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hil
  have key : ∀ ζ : ι → K,
      eval ζ (∑ i, C (φ (Ideal.Quotient.mkₐ K 𝔮 (X (Sum.inl i) ^ l))) * X i) =
        φ (Ideal.Quotient.mkₐ K 𝔮 (cutPoly κ l ζ)) := fun ζ => by
    simp only [cutPoly, ← smul_eq_C_mul, map_sum, map_smul, smul_eval, eval_X, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨_, fun h0 => hφ ?_, fun ζ hζ => (key ζ).trans ?_⟩
  · have hs : cutPoly κ l (Pi.single i (1 : K)) = X (Sum.inl i) ^ l := by
      rw [cutPoly, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, C_0, zero_mul], Pi.single_eq_same, C_1, one_mul]
    rw [← hs, ← key, h0, map_zero]
  · have h1 : Ideal.Quotient.mkₐ K 𝔮 (cutPoly κ l ζ) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hζ
    rw [h1, map_zero]

variable [IsAlgClosed K]

/-- A section `∑ i, ζ i * T_i ^ l` with roots of unity `ζ i` outside finitely many primes that
do not contain all `T_i`. (The proof does not need `l ≠ 0`: a prime does not contain `T_i ^ 0`.) -/
theorem exists_cutPoly_notMem {l : ℕ} (_hl : 0 < l) (S : Set (Ideal (MvPolynomial (ι ⊕ κ) K)))
    (hS : S.Finite) (h : ∀ 𝔮 ∈ S, 𝔮.IsPrime ∧ ¬ irr K ι κ ≤ 𝔮) :
    ∃ ζ : ι → K, (∀ i, ∃ N : ℕ, 0 < N ∧ ζ i ^ N = 1) ∧ ∀ 𝔮 ∈ S, cutPoly κ l ζ ∉ 𝔮 := by
  have key : ∀ 𝔮 ∈ S, ∃ p : MvPolynomial ι K, p ≠ 0 ∧
      ∀ ζ : ι → K, cutPoly κ l ζ ∈ 𝔮 → eval ζ p = 0 := fun 𝔮 h𝔮 =>
    have := (h 𝔮 h𝔮).1
    exists_eval_eq_zero_of_cutPoly_mem l 𝔮 (h 𝔮 h𝔮).2
  choose! p hp0 hp using key
  have hprod : ∏ 𝔮 ∈ hS.toFinset, p 𝔮 ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun 𝔮 h𝔮 => hp0 𝔮 (hS.mem_toFinset.1 h𝔮)
  obtain ⟨ζ, hζ, hne⟩ : ∃ ζ ∈ Set.pi Set.univ fun _ : ι => {z : K | ∃ N : ℕ, 0 < N ∧ z ^ N = 1},
      eval ζ (∏ 𝔮 ∈ hS.toFinset, p 𝔮) ≠ 0 := by
    by_contra! hcon
    exact hprod (funext_set _ (fun _ => infinite_setOf_pow_eq_one K) fun ζ hζ => by
      rw [hcon ζ hζ, map_zero])
  refine ⟨ζ, fun i => hζ i (Set.mem_univ i), fun 𝔮 h𝔮 hmem => hne ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (hS.mem_toFinset.2 h𝔮) (hp 𝔮 h𝔮 ζ hmem)

/-- A list of `d` sections such that each of them avoids a finite set of primes that depends on
the sections before it. -/
theorem exists_cuts {l : ℕ} (hl : 0 < l) (d : ℕ)
    (Bad : List (ι → K) → Set (Ideal (MvPolynomial (ι ⊕ κ) K)))
    (hBad : ∀ ζs, (Bad ζs).Finite ∧ ∀ 𝔮 ∈ Bad ζs, 𝔮.IsPrime ∧ ¬ irr K ι κ ≤ 𝔮) :
    ∃ ζs : List (ι → K), ζs.length = d ∧ (∀ ζ ∈ ζs, ∀ i, ∃ N : ℕ, 0 < N ∧ ζ i ^ N = 1) ∧
      ∀ (i : ℕ) (hi : i < ζs.length), ∀ 𝔮 ∈ Bad (ζs.take i), cutPoly κ l ζs[i] ∉ 𝔮 := by
  induction d with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨ζs, hlen, hroot, hav⟩ := ih
    obtain ⟨ζ, hζ, hζS⟩ := exists_cutPoly_notMem hl (Bad ζs) (hBad ζs).1 (hBad ζs).2
    refine ⟨ζs ++ [ζ], by simp [hlen], fun ζ' hζ' => ?_, fun i hi 𝔮 h𝔮 => ?_⟩
    · rcases List.mem_append.1 hζ' with h | h
      · exact hroot ζ' h
      · rwa [List.mem_singleton.1 h]
    · rcases Nat.lt_or_ge i ζs.length with h | h
      · rw [List.take_append_of_le_length h.le] at h𝔮
        rw [List.getElem_append_left h]
        exact hav i h 𝔮 h𝔮
      · obtain rfl : i = ζs.length := by
          rw [List.length_append, List.length_singleton] at hi
          omega
        rw [List.take_left] at h𝔮
        rw [List.getElem_concat_length rfl]
        exact hζS 𝔮 h𝔮

end Bigraded

end P0102
