module

public import Formalized.P0102.FunctionFieldUpperBound
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Heights of tuples of polynomials

Let `K` be a field with a global height without Archimedean error, let `k` be a subfield whose
elements have the height `0`, and let `t ∈ K`. Let `x` be a tuple of polynomials over `k` of degree
at most `D`.

* The height of the tuple `x(t)` is at most `D · ht t` (`height_aeval_le`).
* If one of the polynomials has the degree `D` and if the polynomials generate the unit ideal,
  then the height of `x(t)` is `D · ht t` (`le_height_aeval`). The proof: every polynomial of
  degree less than `2 D` is a combination `∑ bᵢ xᵢ` with polynomials `bᵢ` of degree less than `D`.
  So the tuple `(1, t, …, t ^ (2 D - 1))`, of height `(2 D - 1) · ht t`, consists of combinations
  with coefficients in `k` of the products `t ^ j · xᵢ(t)` with `j < D`, and the height of the
  tuple of these products is `(D - 1) · ht t + h(x(t))`.
-/

@[expose] public section

open Polynomial

universe u w

namespace P0102

/-- Polynomials over a field that have no common irreducible factor generate the unit ideal. -/
theorem exists_sum_mul_eq_one {k : Type u} [Field k] {ι : Type*} [Fintype ι] {x : ι → k[X]}
    (h : ∀ π : k[X], Irreducible π → ∃ i, ¬π ∣ x i) : ∃ a : ι → k[X], ∑ i, a i * x i = 1 := by
  rw [← Ideal.mem_span_range_iff_exists_fun, ← Ideal.eq_top_iff_one]
  set I := Ideal.span (Set.range x) with hI
  have h1 (i : ι) : Submodule.IsPrincipal.generator I ∣ x i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 (Ideal.subset_span ⟨i, rfl⟩)
  by_cases hu : IsUnit (Submodule.IsPrincipal.generator I)
  · rw [← Ideal.span_singleton_generator I]
    exact Ideal.span_singleton_eq_top.2 hu
  · by_cases h0 : Submodule.IsPrincipal.generator I = 0
    · obtain ⟨i, hi⟩ := h X irreducible_X
      rw [h0] at h1
      exact (hi (by rw [zero_dvd_iff.1 (h1 i)]; exact dvd_zero X)).elim
    · obtain ⟨π, hπ, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
      obtain ⟨i, hi⟩ := h π hπ
      exact (hi (hd.trans (h1 i))).elim

/-- If polynomials `xᵢ` of degree at most `D` generate the unit ideal and one of them has the
degree `D`, then every polynomial of degree less than `2 D` is a combination of the `xᵢ` with
coefficients of degree less than `D`. -/
theorem exists_sum_mul_eq_of_natDegree_lt {k : Type u} [Field k] {ι : Type*} [Fintype ι]
    {x : ι → k[X]} {D : ℕ} (hD : ∀ i, (x i).natDegree ≤ D) {i₀ : ι} (h0 : (x i₀).natDegree = D)
    (hD0 : 0 < D) (hx : ∃ a : ι → k[X], ∑ i, a i * x i = 1) {f : k[X]}
    (hf : f.natDegree < 2 * D) :
    ∃ b : ι → k[X], (∀ i, (b i).natDegree < D) ∧ ∑ i, b i * x i = f := by
  classical
  obtain ⟨a, ha⟩ := hx
  have hq : (x i₀).natDegree ≠ 0 := h0 ▸ hD0.ne'
  have hq0 : x i₀ ≠ 0 := fun h => hq (by rw [h, natDegree_zero])
  let s := Finset.univ.erase i₀
  let b : ι → k[X] := fun i =>
    if i = i₀ then f * a i₀ + ∑ i' ∈ s, (f * a i' / x i₀) * x i' else f * a i % x i₀
  have hb (i : ι) (hi : i ∈ s) : b i = f * a i % x i₀ :=
    ite_eq_right (Finset.ne_of_mem_erase hi)
  have hsum : ∑ i, b i * x i = f := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_congr rfl fun i hi => by
      rw [hb i hi]]
    have h1 : b i₀ = f * a i₀ + ∑ i' ∈ s, (f * a i' / x i₀) * x i' := ite_eq_left rfl
    rw [h1, add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
    have h2 : ∀ i ∈ s, f * a i / x i₀ * x i * x i₀ + f * a i % x i₀ * x i = f * (a i * x i) := by
      intro i _
      have h3 := EuclideanDomain.div_add_mod (f * a i) (x i₀)
      linear_combination x i * h3
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, mul_assoc, ← mul_add,
      Finset.add_sum_erase Finset.univ (fun i => a i * x i) (Finset.mem_univ i₀), ha, mul_one]
  have hlt (i : ι) (hi : i ∈ s) : (b i).natDegree < D := by
    rw [hb i hi, ← h0]
    exact natDegree_mod_lt _ hq
  refine ⟨b, fun i => ?_, hsum⟩
  by_cases hi : i = i₀
  · subst hi
    by_cases hb0 : b i = 0
    · rw [hb0, natDegree_zero]
      exact hD0
    · have h4 : b i * x i = f - ∑ i' ∈ s, b i' * x i' := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]
      have h5 : (∑ i' ∈ s, b i' * x i').natDegree ≤ 2 * D - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun i' hi' =>
          natDegree_mul_le.trans (by have := hlt i' hi'; have := hD i'; omega)
      have h6 := congrArg natDegree h4
      rw [natDegree_mul hb0 hq0, h0] at h6
      have h7 := natDegree_sub_le f (∑ i' ∈ s, b i' * x i')
      rcases max_cases f.natDegree (∑ i' ∈ s, b i' * x i').natDegree with h8 | h8 <;> omega
  · exact hlt i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

namespace GVFHeight

variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K] (H : GVFHeight 0 K)
  (hk : ∀ c : k, H.ht (algebraMap k K c) = 0) (t : K) {ι : Type*} [Fintype ι]

include hk

/-- The height of a tuple of values of polynomials of degree at most `D` at `t` is at most
`D · ht t`. -/
theorem height_aeval_le {x : ι → k[X]} {D : ℕ} (hD : ∀ i, (x i).natDegree ≤ D) :
    H.height (fun i => aeval t (x i)) ≤ D * H.ht t := by
  have h1 := H.height_le_of_mem_span hk (x := fun j : Fin (D + 1) => t ^ (j : ℕ))
    (y := fun i => aeval t (x i)) (r := D + 1)
    ((finrank_range_le_card _).trans_eq (Fintype.card_fin _)) fun i => by
      rw [aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨n, (Finset.mem_range.1 hn).trans_le (Nat.succ_le_succ (hD i))⟩, rfl⟩
  rwa [mul_zero, add_zero, H.height_powers] at h1

/-- If polynomials of degree at most `D` generate the unit ideal and one of them has the degree
`D`, then the height of the tuple of their values at `t` is at least `D · ht t`. -/
theorem le_height_aeval {x : ι → k[X]} {D : ℕ} (hD : ∀ i, (x i).natDegree ≤ D) {i₀ : ι}
    (h0 : (x i₀).natDegree = D) (hx : ∃ a : ι → k[X], ∑ i, a i * x i = 1) :
    D * H.ht t ≤ H.height (fun i => aeval t (x i)) := by
  obtain ⟨a, ha⟩ := id hx
  have hy : (fun i => aeval t (x i)) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval t) ha
    rw [map_sum] at h1
    simp only [map_mul, map_one] at h1
    rw [Finset.sum_eq_zero fun i _ => by
      rw [show aeval t (x i) = 0 from congrFun h0 i, mul_zero]] at h1
    exact zero_ne_one h1
  rcases Nat.eq_zero_or_pos D with rfl | hD0
  · rw [Nat.cast_zero, zero_mul]
    exact H.height_nonneg hy
  obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD0.ne'
  have hu : (fun j : Fin (D' + 1) => t ^ (j : ℕ)) ≠ 0 :=
    Function.ne_iff.2 ⟨0, by simp⟩
  have h1 := H.height_le_of_mem_span hk
    (x := fun p : Fin (D' + 1) × ι => t ^ (p.1 : ℕ) * aeval t (x p.2))
    (y := fun l : Fin (2 * D' + 1 + 1) => t ^ (l : ℕ)) (r := Fintype.card (Fin (D' + 1) × ι))
    (finrank_range_le_card _) fun l => by
      obtain ⟨b, hb, hbs⟩ := exists_sum_mul_eq_of_natDegree_lt hD h0 hD0 hx
        (f := X ^ (l : ℕ)) (by rw [natDegree_X_pow]; omega)
      have h2 := congrArg (aeval t) hbs
      rw [map_sum] at h2
      simp only [map_mul, map_pow, aeval_X] at h2
      rw [← h2]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [aeval_eq_sum_range, Finset.sum_mul]
      refine Submodule.sum_mem _ fun n hn => ?_
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨(⟨n, (Finset.mem_range.1 hn).trans_le (hb i)⟩, i), rfl⟩
  rw [mul_zero, add_zero, H.height_powers, H.height_prod hu hy, H.height_powers] at h1
  push_cast at h1 ⊢
  linarith

end GVFHeight

end P0102
