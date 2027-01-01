module

public import Formalized.Common.ValueTranscendental.Basic
public import Formalized.Common.ValuedExtension

/-!
# Cuts in the value group of an algebraically closed field

Let `M` be an algebraically closed subfield of a field `A` with a valuation ring `V`, and let
`z : A` be an element whose value does not belong to `M`. This file compares `z` with elements `z'`
of other valued extensions of `M` that realize the same cut in the values of `M`, and shows that the
cut is realized by an ultrafilter on `M`.

## Main results

* `ValuationSubring.valuation_aeval_le_iff_of_lt_iff`: if `z` and `z'` realize the same cut in the
  values of `M`, then the values of polynomials at `z` and at `z'` are compared in the same way. So
  `M(z)` and `M(z')` are isomorphic valued fields.
* `ValuationSubring.exists_ultrafilter_lt`: if `M` is nontrivially valued, then every cut in the
  values of `M` is realized by an ultrafilter on `M`.
-/

@[expose] public section

open Polynomial

namespace ValuationSubring

section Compare

variable {M A B : Type*} [Field M] [IsAlgClosed M] [Field A] [Field B] [Algebra M A] [Algebra M B]
  {V : ValuationSubring A} {W : ValuationSubring B} {z : A} {z' : B}

/-- Monomials in two elements that realize the same cut in the values of `M` are compared in the
same way. -/
theorem valuation_mul_pow_le_iff_of_lt_iff
    (hVW : ∀ a : M, algebraMap M A a ∈ V ↔ algebraMap M B a ∈ W)
    (hz : ∀ a : M, V.valuation z ≠ V.valuation (algebraMap M A a))
    (hz' : ∀ a : M, W.valuation z' ≠ W.valuation (algebraMap M B a))
    (h : ∀ a : M, V.valuation z < V.valuation (algebraMap M A a) ↔
      W.valuation z' < W.valuation (algebraMap M B a)) (a b : M) (i j : ℕ) :
    V.valuation (algebraMap M A a) * V.valuation z ^ i ≤
        V.valuation (algebraMap M A b) * V.valuation z ^ j ↔
      W.valuation (algebraMap M B a) * W.valuation z' ^ i ≤
        W.valuation (algebraMap M B b) * W.valuation z' ^ j := by
  have hVW' : V.comap (algebraMap M A) = W.comap (algebraMap M B) := by
    ext a; exact hVW a
  have hle (a b : M) : V.valuation (algebraMap M A a) ≤ V.valuation (algebraMap M A b) ↔
      W.valuation (algebraMap M B a) ≤ W.valuation (algebraMap M B b) := by
    rw [← valuation_comap_le_iff, ← valuation_comap_le_iff, hVW']
  have h1 (a : M) : V.valuation (algebraMap M A a) ≤ V.valuation z ↔
      W.valuation (algebraMap M B a) ≤ W.valuation z' := by
    rw [← not_lt, ← not_lt, h]
  have h2 (a : M) : V.valuation z ≤ V.valuation (algebraMap M A a) ↔
      W.valuation z' ≤ W.valuation (algebraMap M B a) := by
    rw [(hz a).le_iff_lt, (hz' a).le_iff_lt, h]
  have hz₀ : 0 < V.valuation z := pos_iff_ne_zero.2 (V.valuation_ne_zero_of_forall_valuation_ne hz)
  have hz₀' : 0 < W.valuation z' :=
    pos_iff_ne_zero.2 (W.valuation_ne_zero_of_forall_valuation_ne hz')
  rcases le_total i j with hij | hij
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, pow_add, mul_left_comm, mul_left_comm (W.valuation _), mul_comm (V.valuation _),
      mul_comm (W.valuation _) (W.valuation _ ^ i), mul_le_mul_iff_right₀ (pow_pos hz₀ i),
      mul_le_mul_iff_right₀ (pow_pos hz₀' i)]
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hle a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.pos_of_ne_zero hk)
    obtain rfl : a = b * c ^ k := by rw [hc, mul_div_cancel₀ _ hb]
    rw [map_mul, map_mul, map_mul, map_mul,
      mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 (by simpa using hb)),
      mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 (by simpa using hb)), map_pow, map_pow, map_pow,
      map_pow, pow_le_pow_iff_left₀ zero_le zero_le hk, pow_le_pow_iff_left₀ zero_le zero_le hk, h1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, pow_add, mul_left_comm, mul_left_comm (W.valuation _),
      mul_comm (V.valuation (algebraMap M A b)), mul_comm (W.valuation (algebraMap M B b)),
      mul_le_mul_iff_right₀ (pow_pos hz₀ j), mul_le_mul_iff_right₀ (pow_pos hz₀' j)]
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hle a b
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (Nat.pos_of_ne_zero hk)
    obtain rfl : b = a * c ^ k := by rw [hc, mul_div_cancel₀ _ ha]
    rw [map_mul, map_mul, map_mul, map_mul,
      mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 (by simpa using ha)),
      mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 (by simpa using ha)), map_pow, map_pow, map_pow,
      map_pow, pow_le_pow_iff_left₀ zero_le zero_le hk, pow_le_pow_iff_left₀ zero_le zero_le hk, h2]

/-- Polynomials in an element with a new value are compared by means of their monomials. -/
theorem valuation_aeval_le_iff_forall_exists
    (hz : ∀ a : M, V.valuation z ≠ V.valuation (algebraMap M A a)) (P Q : M[X]) :
    V.valuation (aeval z P) ≤ V.valuation (aeval z Q) ↔
      ∀ i, ∃ j, V.valuation (algebraMap M A (P.coeff i)) * V.valuation z ^ i ≤
        V.valuation (algebraMap M A (Q.coeff j)) * V.valuation z ^ j := by
  constructor
  · intro hPQ i
    have hi := (V.valuation_coeff_mul_pow_le hz P i).trans hPQ
    by_cases hQ : aeval z Q = 0
    · rw [hQ, map_zero] at hi
      exact ⟨0, hi.trans zero_le⟩
    · obtain ⟨j, -, hj⟩ := V.exists_valuation_aeval_eq hz hQ
      exact ⟨j, hj ▸ hi⟩
  · intro hPQ
    by_cases hP : aeval z P = 0
    · rw [hP, map_zero]
      exact zero_le
    · obtain ⟨i, -, hi⟩ := V.exists_valuation_aeval_eq hz hP
      obtain ⟨j, hj⟩ := hPQ i
      exact hi.trans_le (hj.trans (V.valuation_coeff_mul_pow_le hz Q j))

/-- Polynomials in two elements that realize the same cut in the values of `M` are compared in the
same way. -/
theorem valuation_aeval_le_iff_of_lt_iff
    (hVW : ∀ a : M, algebraMap M A a ∈ V ↔ algebraMap M B a ∈ W)
    (hz : ∀ a : M, V.valuation z ≠ V.valuation (algebraMap M A a))
    (hz' : ∀ a : M, W.valuation z' ≠ W.valuation (algebraMap M B a))
    (h : ∀ a : M, V.valuation z < V.valuation (algebraMap M A a) ↔
      W.valuation z' < W.valuation (algebraMap M B a)) (P Q : M[X]) :
    V.valuation (aeval z P) ≤ V.valuation (aeval z Q) ↔
      W.valuation (aeval z' P) ≤ W.valuation (aeval z' Q) := by
  rw [valuation_aeval_le_iff_forall_exists hz, valuation_aeval_le_iff_forall_exists hz']
  simp only [valuation_mul_pow_le_iff_of_lt_iff hVW hz hz' h]

end Compare

section Cut

variable {M A : Type*} [Field M] [IsAlgClosed M] [Field A] [Algebra M A] {V : ValuationSubring A}

/-- The values of a nontrivially valued algebraically closed field are dense, without a greatest
element. -/
theorem exists_valuation_lt_and_lt (hMV : ∃ a : M, algebraMap M A a ∉ V) (a : M) :
    (∃ c : M, V.valuation (algebraMap M A a) < V.valuation (algebraMap M A c)) ∧
      ∀ b : M, V.valuation (algebraMap M A a) < V.valuation (algebraMap M A b) →
        ∃ c : M, V.valuation (algebraMap M A a) < V.valuation (algebraMap M A c) ∧
          V.valuation (algebraMap M A c) < V.valuation (algebraMap M A b) := by
  obtain ⟨u, hu⟩ := hMV
  rw [← V.valuation_le_one_iff, not_le] at hu
  have hu₀ : 0 < V.valuation (algebraMap M A u) := zero_lt_one.trans hu
  constructor
  · rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨u, by simpa using hu₀⟩
    · refine ⟨a * u, ?_⟩
      rw [map_mul, map_mul]
      exact lt_mul_of_one_lt_right (pos_iff_ne_zero.2 (by simpa using ha)) hu
  · intro b hab
    have hb₀ : 0 < V.valuation (algebraMap M A b) := zero_le.trans_lt hab
    rcases eq_or_ne a 0 with rfl | ha
    · refine ⟨b / u, ?_, ?_⟩
      · rw [map_zero, map_zero, map_div₀, map_div₀]
        exact div_pos hb₀ hu₀
      · rw [map_div₀, map_div₀, div_lt_iff₀ hu₀]
        exact lt_mul_of_one_lt_right hb₀ hu
    · have ha₀ : 0 < V.valuation (algebraMap M A a) := pos_iff_ne_zero.2 (by simpa using ha)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a * b) two_pos
      have hc' : V.valuation (algebraMap M A c) ^ 2 =
          V.valuation (algebraMap M A a) * V.valuation (algebraMap M A b) := by
        rw [← map_pow, ← map_pow, hc, map_mul, map_mul]
      refine ⟨c, ?_, ?_⟩
      · rw [← pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero, hc', pow_two]
        exact mul_lt_mul_of_pos_left hab ha₀
      · rw [← pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero, hc', pow_two]
        exact mul_lt_mul_of_pos_right hab hb₀

/-- Every cut in the values of a nontrivially valued algebraically closed field `M` is realized by
an ultrafilter on `M`. The ultrafilter can be chosen on every set `G` that contains elements of all
values. -/
theorem exists_ultrafilter_lt (hMV : ∃ a : M, algebraMap M A a ∉ V) {z : A} (hz₀ : z ≠ 0)
    {G : Set M} (hG : ∀ a : M, ∃ b ∈ G, V.valuation (algebraMap M A b) =
      V.valuation (algebraMap M A a)) :
    ∃ D : Ultrafilter M, (∀ᶠ n in D, n ∈ G) ∧ ∀ a : M,
      (V.valuation z < V.valuation (algebraMap M A a) →
        ∀ᶠ n in D, V.valuation (algebraMap M A n) < V.valuation (algebraMap M A a)) ∧
      (V.valuation (algebraMap M A a) < V.valuation z →
        ∀ᶠ n in D, V.valuation (algebraMap M A a) < V.valuation (algebraMap M A n)) := by
  classical
  let S (a : M) : Set M := {n | n ∈ G ∧
    (V.valuation z < V.valuation (algebraMap M A a) →
      V.valuation (algebraMap M A n) < V.valuation (algebraMap M A a)) ∧
    (V.valuation (algebraMap M A a) < V.valuation z →
      V.valuation (algebraMap M A a) < V.valuation (algebraMap M A n))}
  obtain ⟨D, hD⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range S) (by
    intro T hT
    obtain ⟨t, rfl⟩ := Finset.subset_range_iff.1 hT
    -- the greatest element below `z`
    obtain ⟨a₁, ha₁, hmax⟩ := (insert 0 (t.filter fun a => V.valuation (algebraMap M A a) <
      V.valuation z)).exists_max_image (fun a => V.valuation (algebraMap M A a)) ⟨0, by simp⟩
    have ha₁z : V.valuation (algebraMap M A a₁) < V.valuation z := by
      rcases Finset.mem_insert.1 ha₁ with rfl | h
      · simpa [pos_iff_ne_zero] using hz₀
      · exact (Finset.mem_filter.1 h).2
    -- an element between the lower and the upper half
    obtain ⟨c, hc₁, hc₂⟩ : ∃ c : M,
        V.valuation (algebraMap M A a₁) < V.valuation (algebraMap M A c) ∧
          ∀ a ∈ t, V.valuation z < V.valuation (algebraMap M A a) →
            V.valuation (algebraMap M A c) < V.valuation (algebraMap M A a) := by
      rcases (t.filter fun a => V.valuation z < V.valuation (algebraMap M A a)).eq_empty_or_nonempty
        with h | h
      · obtain ⟨c, hc⟩ := (exists_valuation_lt_and_lt hMV a₁).1
        exact ⟨c, hc, fun a ha haz => absurd haz (Finset.filter_eq_empty_iff.1 h ha)⟩
      · obtain ⟨a₂, ha₂, hmin⟩ := Finset.exists_min_image _
          (fun a => V.valuation (algebraMap M A a)) h
        obtain ⟨c, hc, hc'⟩ := (exists_valuation_lt_and_lt hMV a₁).2 a₂
          (ha₁z.trans (Finset.mem_filter.1 ha₂).2)
        exact ⟨c, hc, fun a ha haz => hc'.trans_le (hmin a (Finset.mem_filter.2 ⟨ha, haz⟩))⟩
    obtain ⟨b, hb, hbc⟩ := hG c
    refine ⟨b, ?_⟩
    rw [Finset.coe_image, Set.sInter_image, Set.mem_iInter₂]
    refine fun a ha => ⟨hb, fun haz => hbc.trans_lt (hc₂ a ha haz), fun haz => ?_⟩
    rw [hbc]
    exact (hmax a (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨ha, haz⟩))).trans_lt hc₁)
  have hS (a : M) : ∀ᶠ n in D, n ∈ S a := hD ⟨a, rfl⟩
  exact ⟨D, (hS 0).mono fun n hn => hn.1, fun a =>
    ⟨fun ha => (hS a).mono fun n hn => hn.2.1 ha, fun ha => (hS a).mono fun n hn => hn.2.2 ha⟩⟩

end Cut

end ValuationSubring
