module

public import Formalized.P0102.Field
public import Formalized.P0102.NumberFieldDual
public import Formalized.P0102.NumberFieldUpperBound
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Uniqueness of global heights on algebraic extensions of `ℚ`

We show that a global height on an algebraic extension of `ℚ` is determined by the height of `2`
[BDHS, Lemma 10.2]; see `Formalized.P0102.Language` for the source. The proof is different from the
one in [BDHS]. On a number field `K` of degree `N` we compare a global height with the absolute
logarithmic height, multiplied by `c = ht 2 / log 2`. For tuples `x ≠ 0` let `d x` be the difference
`c * logHeight x / N - height x`. We show that `d x = 0`. Entries `0` do not change the heights, so
it suffices to consider tuples with entries `≠ 0`.

* The function `d` is additive for tensor products, and `d x ≥ 0` by
  `P0102.GVFHeight.height_le_logHeight`.
* Let `x` be a tuple of `m` elements `≠ 0`. By `P0102.exists_dual_tuple` there are a natural number
  `A ≥ 1` and a tuple `z` such that the tensor product of `x` and `z` has at most the height
  `N * log (2 * A)`, and `1` and `A` are sums of `m` of its entries. The height of `A` is
  `c * log A`. Hence `d x ≤ d x + d z ≤ ht 2 + e * log₂ m`.
* In this bound only the number of the different entries of `x` matters. The `k`-th tensor power of
  `x` has at most `(k + 1) ^ m` different entries, so `k * d x ≤ ht 2 + e * m * log₂ (k + 1)` for
  all `k`, that is, `d x ≤ 0`.

## Main results

* `P0102.GVFHeight.ht_natCast`: the height of a natural number `n ≥ 1` is `log₂ n * ht 2`.
* `P0102.GVFHeight.height_eq_logHeight`: a global height on a number field is a multiple of the
  absolute logarithmic height.
* `P0102.GVFHeight.toFun_eq_of_ht_two`: a global height on an algebraic extension of `ℚ` is
  determined by the height of `2`.
-/

@[expose] public section

open Height NumberField Module

universe u w

namespace P0102.GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The height of a natural number `n ≥ 1` is `log₂ n` times the height of `2`. -/
theorem ht_natCast {n : ℕ} (hn : n ≠ 0) : H.ht (n : K) = Real.logb 2 n * H.ht 2 := by
  have he := H.error_nonneg
  refine le_antisymm (H.ht_natCast_le hn) ?_
  obtain rfl | hn1 := eq_or_ne n 1
  · rw [Nat.cast_one, Real.logb_one, zero_mul, Nat.cast_one, ht_one]
  have hn2 : 1 < n := by omega
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 hn2.le)
  -- the expansion of the powers of `2` in base `n`
  let d (i : Fin n) : K := (i : ℕ)
  have hd : d ≠ 0 := Function.ne_iff.2 ⟨⟨1, hn2⟩, by simp [d]⟩
  have key (s : ℕ) : s * H.ht 2 ≤ Nat.log n (2 ^ s) * H.ht (n : K) + H.height d +
      Real.logb 2 (Nat.log n (2 ^ s) + 1 : ℕ) * e := by
    generalize hl : Nat.log n (2 ^ s) = l
    rw [← ht_pow, ← height_pair, ← height_powers,
      ← H.height_prod (Function.ne_iff.2 ⟨0, by simp⟩) hd]
    refine H.height_le_of_forall_sum_logb fun j => ?_
    fin_cases j
    · have h1 : 2 ^ s < n ^ (l + 1) := hl ▸ Nat.lt_pow_succ_log_self hn2 (2 ^ s)
      let f : Fin (l + 1) → Fin n := finFunctionFinEquiv.symm ⟨2 ^ s, h1⟩
      have h2 : ∑ i, (f i : ℕ) * n ^ (i : ℕ) = 2 ^ s := by
        rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
      refine ⟨List.ofFn fun i => (n : K) ^ (i : ℕ) * d (f i), (List.length_ofFn).le,
        fun a ha => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        exact .inr ⟨(i, f i), .inl rfl⟩
      · rw [List.sum_ofFn]
        have h3 := congrArg (Nat.cast : ℕ → K) h2
        push_cast at h3
        exact h3.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    · exact ⟨[1], by simp, fun a ha => .inr ⟨(0, ⟨1, hn2⟩), .inl (by simpa [d] using ha)⟩, by simp⟩
  -- compare the numbers of digits
  refine le_of_forall_natCast_mul_le_logb (C := Real.logb 2 n * (H.height d + e))
    (D := Real.logb 2 n * e) (mul_nonneg hL he) fun s hs => ?_
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have h1 : Nat.log n (2 ^ s) * Real.logb 2 n ≤ s := by
    have h2 : ((n ^ Nat.log n (2 ^ s) : ℕ) : ℝ) ≤ (2 ^ s : ℕ) :=
      Nat.cast_le.2 (Nat.pow_log_le_self n (by positivity))
    have h3 := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (by positivity)) h2
    rwa [Nat.cast_pow, Real.logb_pow, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat,
      Real.logb_self_eq_one one_lt_two, mul_one] at h3
  have h2 : Real.logb 2 (Nat.log n (2 ^ s) + 1 : ℕ) ≤ Real.logb 2 s + 1 := by
    have h3 : Nat.log n (2 ^ s) ≤ s := (Nat.log_anti_left one_lt_two hn2).trans_eq
      (Nat.log_pow one_lt_two s)
    have h4 : ((Nat.log n (2 ^ s) + 1 : ℕ) : ℝ) ≤ s * 2 := by
      have := Nat.cast_le (α := ℝ).2 h3
      push_cast
      linarith
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity) h4).trans_eq ?_
    rw [Real.logb_mul (by positivity) two_ne_zero, Real.logb_self_eq_one one_lt_two]
  have h3 := mul_le_mul_of_nonneg_left (key s) hL
  have h4 := mul_le_mul_of_nonneg_right h1 (H.ht_nonneg (n : K))
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 he) hL
  linarith

section NumberField

variable [NumberField K]

/-- A lower bound for the height of a tuple with entries `≠ 0`, up to an error that depends only on
the number of the entries. -/
theorem logHeight_le_height_add {ι : Type u} [Fintype ι] [Nonempty ι] {x : ι → K}
    (hx : ∀ i, x i ≠ 0) :
    H.ht 2 / Real.log 2 * (logHeight x / finrank ℚ K) ≤
      H.height x + (H.ht 2 + Real.logb 2 (Fintype.card ι) * e) := by
  obtain ⟨A, a, b, hA, ha, hb, h1⟩ := exists_dual_tuple hx
  have hN : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA' : (0 : ℝ) < A := Nat.cast_pos.2 (Nat.pos_of_ne_zero hA)
  have hx0 : x ≠ 0 := Function.ne_iff.2 ⟨Classical.arbitrary ι, hx _⟩
  have hz0 : Sum.elim a b ≠ 0 := by
    intro h
    have h2 : a = 0 := congrArg (· ∘ Sum.inl) h
    simp [h2] at ha
  -- `1` and `A` are sums of entries of the tensor product
  have h2 : H.ht (A : K) ≤ H.height x + H.height (Sum.elim a b) +
      Real.logb 2 (Fintype.card ι) * e := by
    rw [← H.height_prod hx0 hz0, ← height_pair]
    refine H.height_le_of_forall_sum_logb fun j => ?_
    have h3 (c : ι → ι ⊕ ι) : ∃ l : List K, l.length ≤ Fintype.card ι ∧
        (∀ y ∈ l, y = 0 ∨ ∃ p : ι × (ι ⊕ ι), y = x p.1 * Sum.elim a b p.2 ∨
          y = -(x p.1 * Sum.elim a b p.2)) ∧ ∑ i, x i * Sum.elim a b (c i) = l.sum := by
      refine ⟨Finset.univ.toList.map fun i => x i * Sum.elim a b (c i), ?_, fun y hy => ?_, ?_⟩
      · rw [List.length_map, Finset.length_toList, Finset.card_univ]
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact .inr ⟨(i, c i), .inl rfl⟩
      · rw [Finset.sum_map_toList]
    fin_cases j
    · simpa [hb] using h3 .inr
    · simpa [ha] using h3 .inl
  rw [logHeight_fun_mul_eq hx0 hz0] at h1
  have h3 := H.height_le_logHeight hz0
  rw [H.ht_natCast hA] at h2
  have h4 : (logHeight x + logHeight (Sum.elim a b)) / finrank ℚ K ≤ Real.log (2 * A) := by
    rwa [div_le_iff₀' hN]
  have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg (H.ht_nonneg 2) hlog.le)
  have h6 : H.ht 2 / Real.log 2 * Real.log (2 * A) = H.ht 2 + Real.logb 2 A * H.ht 2 := by
    rw [Real.log_mul two_ne_zero hA'.ne', Real.logb]
    field_simp
  rw [h6, add_div, mul_add] at h5
  linarith

/-- A lower bound for the height of a tuple with entries `≠ 0`, up to an error that depends only on
the number of the different entries. -/
theorem logHeight_le_height_add_of_mem_range {ι : Type u} [Finite ι] [Nonempty ι] {κ : Type*}
    [Fintype κ] {x : ι → K} (hx : ∀ i, x i ≠ 0) (z : κ → K) (h : ∀ i, x i ∈ Set.range z) :
    H.ht 2 / Real.log 2 * (logHeight x / finrank ℚ K) ≤
      H.height x + (H.ht 2 + Real.logb 2 (Fintype.card κ) * e) := by
  classical
  let _ : Fintype (Set.range x) := Fintype.ofFinite _
  let y : Set.range x → K := Subtype.val
  have hg : Function.Surjective (Set.rangeFactorization x) := Set.rangeFactorization_surjective
  have h1 : H.height x = H.height y := H.height_comp_of_surjective hg y
  have h2 : logHeight x = logHeight y := by
    refine le_antisymm (logHeight_comp_le (Set.rangeFactorization x) y) ?_
    have h3 : x ∘ Function.surjInv hg = y :=
      funext fun i => congrArg Subtype.val (Function.surjInv_eq hg i)
    rw [← h3]
    exact logHeight_comp_le _ x
  have h3 : Fintype.card (Set.range x) ≤ Fintype.card κ := by
    choose f hf using fun i : Set.range x => show (i : K) ∈ Set.range z by
      obtain ⟨_, i, rfl⟩ := i
      exact h i
    refine Fintype.card_le_of_injective f fun i j hij => Subtype.ext ?_
    rw [← hf, ← hf, hij]
  have h4 := H.logHeight_le_height_add (x := y) (by
    rintro ⟨_, i, rfl⟩
    exact hx i)
  rw [h1, h2]
  refine h4.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    H.error_nonneg)))
  exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_le.2 h3)

/-- A global height on a number field is a multiple of the absolute logarithmic height. -/
theorem height_eq_logHeight {ι : Type u} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    H.height x = H.ht 2 / Real.log 2 * (logHeight x / finrank ℚ K) := by
  classical
  refine le_antisymm (H.height_le_logHeight hx) ?_
  have he := H.error_nonneg
  -- omit the entries `0`
  let y (i : Function.support x) : K := x i
  have hy (i : Function.support x) : y i ≠ 0 := i.2
  have h1 : H.height y = H.height x :=
    H.height_comp_of_forall_eq_zero_or_mem_range Subtype.val x fun i =>
      or_iff_not_imp_left.2 fun h => ⟨⟨i, h⟩, rfl⟩
  have hι : Nonempty (Function.support x) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨⟨i, hi⟩⟩
  have hy0 : y ≠ 0 := Function.ne_iff.2 ⟨Classical.arbitrary _, hy _⟩
  rw [← h1, logHeight_eq_logHeight_restrict_support x]
  change _ * (logHeight y / _) ≤ _
  let _ : Fintype (Function.support x) := Fintype.ofFinite _
  -- apply the lower bound to the tensor powers, whose entries are monomials in the entries of `y`
  refine le_of_forall_natCast_mul_le_logb (C := H.ht 2 + Fintype.card (Function.support x) * e)
    (D := Fintype.card (Function.support x) * e) (by positivity) fun k hk => ?_
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 := H.logHeight_le_height_add_of_mem_range
    (x := fun f : Fin k → Function.support x => ∏ j, y (f j))
    (fun f => Finset.prod_ne_zero_iff.2 fun j _ => hy (f j))
    (fun α : Function.support x → Fin (k + 1) => ∏ i, y i ^ (α i : ℕ)) fun f => by
      refine ⟨fun i => ⟨(Finset.univ.filter fun j => f j = i).card, Nat.lt_succ_of_le
        ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩, ?_⟩
      simp_rw [← Finset.prod_const]
      exact Finset.prod_fiberwise' Finset.univ f y
  rw [H.height_prod_pi hy0, logHeight_fun_prod_eq fun _ => hy0, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
    at h2
  have h3 : Real.logb 2 (k + 1 : ℕ) ≤ Real.logb 2 k + 1 := by
    have h4 : ((k + 1 : ℕ) : ℝ) ≤ k * 2 := by
      push_cast
      linarith
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity) h4).trans_eq ?_
    rw [Real.logb_mul (by positivity) two_ne_zero, Real.logb_self_eq_one one_lt_two]
  have h4 : (0 : ℝ) ≤ Fintype.card (Function.support x) * e := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3 h4
  have h6 : k * (H.ht 2 / Real.log 2 * (logHeight y / finrank ℚ K)) =
      H.ht 2 / Real.log 2 * (k * logHeight y / finrank ℚ K) := by ring
  rw [h6]
  linarith

end NumberField

/-- A global height on an algebraic extension of `ℚ` is determined by the height of `2`
[BDHS, Lemma 10.2]. -/
theorem toFun_eq_of_ht_two [CharZero K] [Algebra.IsAlgebraic ℚ K] {e₁ e₂ : ℝ}
    (H₁ : GVFHeight e₁ K) (H₂ : GVFHeight e₂ K) (h : H₁.ht 2 = H₂.ht 2) {n : ℕ} (x : Fin n → K) :
    H₁.toFun x = H₂.toFun x := by
  -- the entries of the tuple are contained in a number field
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range x)
  have hF : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  let y : Fin n → F := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let f : F →+* K := algebraMap F K
  have h1 {e : ℝ} (H : GVFHeight e K) : H.toFun x = (H.comap f).height y := by
    rw [height_fin, comap_toFun]
    rfl
  have h2 {e : ℝ} (H : GVFHeight e K) : (H.comap f).ht 2 = H.ht 2 := by
    rw [comap_ht, map_ofNat]
  rw [h1, h1]
  obtain hy | hy := eq_or_ne y 0
  · rw [hy, height_zero, height_zero]
  · rw [height_eq_logHeight _ hy, height_eq_logHeight _ hy, h2, h2, h]

end P0102.GVFHeight
