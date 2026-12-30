module

public import Formalized.P0102.ConstantField
public import Formalized.P0102.V4.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Heights of sums, of products of matrices, and Plücker heights

Let `K` be a globally valued field and `ρ = ht 2 / log 2`. The axioms bound the height of a sum by
the Archimedean error `e`. The first part of this file replaces `e` by `ht 2`: a tuple whose
entries are sums of at most `r` entries of a tuple `x`, with signs, has a height of at most
`h(x) + ρ log r`. The paper derives this from the representation of heights by integrals over
absolute values. Here it follows from the axioms: the `k`-th tensor power of such a tuple consists
of sums of monomials of degree `k` with integer coefficients of absolute value at most `r ^ k`, the
number of the monomials is polynomial in `k`, and the height of an integer `N ≥ 1` is at most
`log₂ N · ht 2` (compare `P0102.GVFHeight.ht_natCast_le`).

The second part contains the elementary facts on Plücker heights (Lemma 2.5(a) of the paper on
P0102, and the remark that the Plücker height depends only on the subspace).
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102.GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι κ : Type*} [Finite ι] [Finite κ]

/-! ### Sums -/

omit [Finite ι] in
/-- A sum of entries of `x`, with signs, is a combination of the entries of `x` with integers whose
absolute values have a sum of at most the number of the summands. -/
theorem exists_coeff_of_list [Fintype ι] (x : ι → K) (l : List K)
    (hl : ∀ a ∈ l, a = 0 ∨ ∃ i, a = x i ∨ a = -x i) :
    ∃ c : ι → ℤ, ∑ i, |c i| ≤ (l.length : ℤ) ∧ l.sum = ∑ i, (c i : K) * x i := by
  classical
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨c, hc, hs⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have key (i : ι) (s : ℤ) (hs1 : abs s = 1) (ha : a = (s : K) * x i) :
        ∃ c' : ι → ℤ, ∑ j, abs (c' j) ≤ ((a :: l).length : ℤ) ∧
          (a :: l).sum = ∑ j, (c' j : K) * x j := by
      refine ⟨fun j => c j + if j = i then s else 0, ?_, ?_⟩
      · have h1 : ∑ j, abs (c j + if j = i then s else 0) ≤
            ∑ j, (abs (c j) + if j = i then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact (abs_add_le _ _).trans_eq (by rw [hs1])
          · simp
        rw [Finset.sum_add_distrib] at h1
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
        rw [List.length_cons]
        push_cast
        linarith
      · simp only [List.sum_cons, hs, ha, Int.cast_add, add_mul, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        simp [apply_ite, ite_mul]
    obtain h | ⟨i, h | h⟩ := hl a List.mem_cons_self
    · exact ⟨c, hc.trans (by simp), by simp [h, hs]⟩
    · exact key i 1 (by simp) (by simp [h])
    · exact key i (-1) (by simp) (by simp [h])

omit H in
/-- The binary expansion of `n`, multiplied by `z`. -/
theorem sum_map_bitIndices_mul (n : ℕ) (z : K) :
    (n.bitIndices.map fun b => (2 : K) ^ b * z).sum = n * z := by
  have h2 := congrArg (Nat.cast : ℕ → K) (Nat.sum_map_two_pow_bitIndices n)
  rw [Nat.cast_list_sum, List.map_map] at h2
  rw [← h2, List.sum_map_mul_right]
  simp [Function.comp_def]

/-- If every entry of `y` is a combination of the entries of `x` with integers of absolute value at
most `R`, then `h(y) ≤ h(x) + log₂ R · ht 2`, up to an error that is logarithmic in `log R` and in
the length of `x`. -/
theorem height_le_of_forall_coeff [Fintype ι] {R : ℕ} {x : ι → K} {y : κ → K} (hx : x ≠ 0)
    (h : ∀ j, ∃ c : ι → ℤ, (∀ i, |c i| ≤ (R : ℤ)) ∧ y j = ∑ i, (c i : K) * x i) :
    H.height y ≤ H.height x + Nat.log 2 R * H.ht 2 +
      Real.logb 2 (Fintype.card ι * (Nat.log 2 R + 1) : ℕ) * e := by
  classical
  have hu : H.height (fun p : Fin (Nat.log 2 R + 1) × ι => (2 : K) ^ (p.1 : ℕ) * x p.2) =
      H.height x + Nat.log 2 R * H.ht 2 := by
    rw [H.height_prod (x := fun i : Fin (Nat.log 2 R + 1) => (2 : K) ^ (i : ℕ))
      (Function.ne_iff.2 ⟨0, by simp⟩) hx, height_powers, add_comm]
  rw [← hu]
  refine H.height_le_of_forall_sum_logb fun j => ?_
  obtain ⟨c, hc, hy⟩ := h j
  have hb (i : ι) (b : ℕ) (hb : b ∈ (c i).natAbs.bitIndices) : b < Nat.log 2 R + 1 := by
    refine Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two
      ((Nat.two_pow_le_of_mem_bitIndices hb).trans ?_))
    have := hc i
    have := Int.natCast_natAbs (c i)
    omega
  refine ⟨Finset.univ.toList.flatMap fun i => (c i).natAbs.bitIndices.map fun b =>
    (2 : K) ^ b * if 0 ≤ c i then x i else -x i, ?_, fun a ha => ?_, ?_⟩
  · rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (Nat.log 2 R + 1) fun n hn => ?_).trans_eq (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hn
    rw [List.length_map, ← List.length_range (n := Nat.log 2 R + 1)]
    exact ((Nat.bitIndices_nodup (n := (c i).natAbs)).subperm fun b hb' =>
      List.mem_range.2 (hb i b hb')).length_le
  · obtain ⟨i, -, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ha
    refine .inr ⟨(⟨b, hb i b hb'⟩, i), ?_⟩
    split_ifs
    · exact .inl rfl
    · exact .inr (by simp)
  · rw [hy, List.flatMap_def, List.sum_flatten, List.map_map, ← Finset.sum_map_toList]
    congr 2
    funext i
    rw [Function.comp_apply, sum_map_bitIndices_mul]
    split_ifs with h0
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0]
    · rw [mul_neg, ← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, Int.ofNat_natAbs_of_nonpos
        (not_le.1 h0).le, neg_neg]

omit H [Finite ι] in
/-- A product of `k` combinations of the entries of `x` with integers is a combination of the
values of `w` with integers, if every product of `k` entries of `x` is a value of `w`. -/
theorem exists_coeff_prod [Fintype ι] {μ : Type*} [Fintype μ] {k : ℕ} (x : ι → K)
    (c : Fin k → ι → ℤ) (g : (Fin k → ι) → μ) (w : μ → K) (hw : ∀ f, w (g f) = ∏ j, x (f j))
    {r : ℕ} (hc : ∀ j, ∑ i, |c j i| ≤ (r : ℤ)) :
    ∃ C : μ → ℤ, (∀ m, |C m| ≤ ((r ^ k : ℕ) : ℤ)) ∧
      ∏ j, ∑ i, (c j i : K) * x i = ∑ m, (C m : K) * w m := by
  classical
  refine ⟨fun m => ∑ f with g f = m, ∏ j, c j (f j), fun m => ?_, ?_⟩
  · calc |∑ f with g f = m, ∏ j, c j (f j)| ≤ ∑ f with g f = m, |∏ j, c j (f j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : Fin k → ι, |∏ j, c j (f j)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ = ∏ j : Fin k, ∑ i, |c j i| := by
          simp only [Finset.abs_prod]
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ ∏ _j : Fin k, (r : ℤ) :=
          Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            fun j _ => hc j
      _ = _ := by simp
  · rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Finset.sum_fiberwise _ g]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [← (Finset.mem_filter.1 hf).2, hw, Finset.prod_mul_distrib, Int.cast_prod]

/-- If every entry of `y` is a sum of at most `r` entries of `x`, with signs, then
`h(y) ≤ h(x) + ρ log r`. -/
theorem height_le_of_forall_sum_rho {r : ℕ} {x : ι → K} {y : κ → K}
    (h : ∀ j, ∃ l : List K, l.length ≤ r ∧ (∀ a ∈ l, a = 0 ∨ ∃ i, a = x i ∨ a = -x i) ∧
      y j = l.sum) : H.height y ≤ H.height x + H.rho * Real.log r := by
  classical
  have hr0 : 0 ≤ H.rho * Real.log r := mul_nonneg H.rho_nonneg (Real.log_natCast_nonneg r)
  by_cases hy : y = 0
  · rw [hy, height_zero]
    linarith [H.neg_one_le_height x]
  have hx : x ≠ 0 := by
    rintro rfl
    refine hy (funext fun j => ?_)
    obtain ⟨l, -, hl, hj⟩ := h j
    rw [hj]
    exact List.sum_eq_zero fun a ha => by rcases hl a ha with h | ⟨i, h | h⟩ <;> simp [h]
  have hr : 1 ≤ r := by
    by_contra hr
    refine hy (funext fun j => ?_)
    obtain ⟨l, hl, -, hj⟩ := h j
    have hl0 : l = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hj, hl0]
    rfl
  have := Fintype.ofFinite ι
  have hc : ∀ j, ∃ c : ι → ℤ, ∑ i, |c i| ≤ (r : ℤ) ∧ y j = ∑ i, (c i : K) * x i := fun j => by
    obtain ⟨l, hl, hl', hj⟩ := h j
    obtain ⟨c, hc, hs⟩ := exists_coeff_of_list x l hl'
    exact ⟨c, hc.trans (by exact_mod_cast hl), hj.trans hs⟩
  choose c hc hyc using hc
  have he := H.error_nonneg
  have hlr : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 hr)
  refine le_of_forall_natCast_mul_le_logb
    (C := (Fintype.card ι + Real.logb 2 (Real.logb 2 r + 1)) * e)
    (D := (Fintype.card ι + 1) * e) (by positivity) fun k hk => ?_
  -- the monomials of degree `k` in the entries of `x`
  let g : (Fin k → ι) → ι → Fin (k + 1) := fun f a => ⟨(Finset.univ.filter fun j => f j = a).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩
  let w : (ι → Fin (k + 1)) → K := fun m => if m ∈ Set.range g then ∏ a, x a ^ (m a : ℕ) else 0
  have hw (f : Fin k → ι) : w (g f) = ∏ j, x (f j) := by
    simp only [w, Set.mem_range_self, ite_true, g]
    rw [← Finset.prod_fiberwise Finset.univ f fun j => x (f j)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.prod_const]
  have hw1 : H.height w ≤ k * H.height x := by
    rw [← H.height_prod_pi hx]
    refine H.height_le_of_forall fun m => ?_
    by_cases hm : m ∈ Set.range g
    · obtain ⟨f, rfl⟩ := hm
      exact .inr ⟨f, .inl (hw f)⟩
    · exact .inl (by simp only [w]; split_ifs; rfl)
  have hw0 : w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    refine Function.ne_iff.2 ⟨g fun _ => i, ?_⟩
    rw [hw]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hi
  have h1 := H.height_le_of_forall_coeff (R := r ^ k) (x := w)
    (y := fun f' : Fin k → κ => ∏ j, y (f' j)) hw0 fun f' => by
      obtain ⟨C, hC, hs⟩ := exists_coeff_prod x (fun j => c (f' j)) g w hw fun j => hc (f' j)
      exact ⟨C, hC, by simp only [hyc]; exact hs⟩
  rw [H.height_prod_pi hy] at h1
  -- the estimates
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hL : (Nat.log 2 (r ^ k) : ℝ) ≤ k * Real.logb 2 r := by
    rw [← Real.logb_pow, ← Nat.cast_pow]
    exact Real.natLog_le_logb _ _
  have hρ : H.rho * Real.log r = Real.logb 2 r * H.ht 2 := by
    rw [rho, Real.logb]
    ring
  have h2 : Real.logb 2 (Fintype.card (ι → Fin (k + 1)) * (Nat.log 2 (r ^ k) + 1) : ℕ) ≤
      Fintype.card ι + Real.logb 2 (Real.logb 2 r + 1) +
        Real.logb 2 k * (Fintype.card ι + 1) := by
    have h3 : Real.logb 2 ((k : ℝ) + 1) ≤ 1 + Real.logb 2 k := by
      have h : Real.logb 2 (2 * k) = 1 + Real.logb 2 k := by
        rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two]
      rw [← h]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    have h4 : Real.logb 2 ((Nat.log 2 (r ^ k) : ℝ) + 1) ≤
        Real.logb 2 k + Real.logb 2 (Real.logb 2 r + 1) := by
      rw [← Real.logb_mul (by positivity) (by positivity)]
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      nlinarith
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have h5 := mul_le_mul_of_nonneg_right hL (H.ht_nonneg 2)
  have h6 := mul_le_mul_of_nonneg_right h2 he
  rw [hρ]
  linarith

/-- The triangle inequality with the error `ht 2`. -/
theorem height_add_le_ht_two (x y : ι → K) :
    H.height (x + y) ≤ H.height (Sum.elim x y) + H.ht 2 := by
  have h := H.height_le_of_forall_sum_rho (r := 2) (x := Sum.elim x y) (y := x + y) fun j =>
    ⟨[x j, y j], by simp, fun a ha => by
      obtain rfl | rfl : a = x j ∨ a = y j := by simpa using ha
      · exact .inr ⟨.inl j, .inl rfl⟩
      · exact .inr ⟨.inr j, .inl rfl⟩, by simp⟩
  rwa [rho, Nat.cast_ofNat, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] at h

/-- The height of the tuple of the `n`-th powers of the entries is `n` times the height. -/
theorem height_pow {x : ι → K} (hx : x ≠ 0) (n : ℕ) :
    H.height (fun i => x i ^ n) = n * H.height x := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx
  have hz : (fun i => x i ^ n) ≠ 0 := Function.ne_iff.2 ⟨i₀, pow_ne_zero n hi₀⟩
  have : Nonempty ι := ⟨i₀⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simpa [Pi.one_def] using H.height_one (ι := ι)
  refine le_antisymm ?_ ?_
  · rw [← H.height_prod_pi hx n]
    refine H.height_le_of_forall fun i => .inr ⟨fun _ => i, .inl ?_⟩
    simp
  -- every product of more than `(n - 1) * card ι` entries contains an `n`-th power
  have h1 : H.height (fun f : Fin (Fintype.card ι * n + n) → ι => ∏ j, x (f j)) ≤
      H.height (fun p : ι × (Fin (Fintype.card ι * n) → ι) => x p.1 ^ n * ∏ j, x (p.2 j)) := by
    refine H.height_le_of_forall fun f => ?_
    obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) (n := n - 1) (by
      rw [Fintype.card_fin]
      have : Fintype.card ι * (n - 1) ≤ Fintype.card ι * n := Nat.mul_le_mul_left _ (by omega)
      omega)
    obtain ⟨S, hS, hSn⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun j => f j = i) (n := n) (by omega)
    have hc : Sᶜ.card = Fintype.card ι * n := by
      rw [Finset.card_compl, hSn, Fintype.card_fin, Nat.add_sub_cancel]
    let σ := Finset.equivFinOfCardEq hc
    refine .inr ⟨(i, fun j => f (σ.symm j)), .inl ?_⟩
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl fun j hj =>
      show x (f j) = x i by rw [(Finset.mem_filter.1 (hS hj)).2], Finset.prod_const, hSn,
      ← Finset.prod_coe_sort Sᶜ, ← Equiv.prod_comp σ.symm]
  have h2 : (fun f : Fin (Fintype.card ι * n) → ι => ∏ j, x (f j)) ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => i₀, Finset.prod_ne_zero_iff.2 fun _ _ => hi₀⟩
  rw [H.height_prod_pi hx, H.height_prod hz h2, H.height_prod_pi hx] at h1
  push_cast at h1
  linarith

/-- The height of a product of a matrix and a vector: `h(M b) ≤ h(M) + h(b) + ρ log r`, where `r`
is the number of the columns. -/
theorem height_mulVec_le [Fintype ι] {M : Matrix κ ι K} {b : ι → K} (hM : M ≠ 0) (hb : b ≠ 0) :
    H.height (M.mulVec b) ≤
      H.height (fun p : κ × ι => M p.1 p.2) + H.height b + H.rho * Real.log (Fintype.card ι) := by
  have hM' : (fun p : κ × ι => M p.1 p.2) ≠ 0 := fun h =>
    hM (Matrix.ext fun i j => congrFun h (i, j))
  rw [← H.height_prod hM' hb]
  refine H.height_le_of_forall_sum_rho fun k =>
    ⟨Finset.univ.toList.map fun i => M k i * b i, by simp, fun a ha => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact .inr ⟨((k, i), i), .inl rfl⟩
  · rw [Finset.sum_map_toList]
    rfl

/-! ### Plücker heights -/

variable {r : ℕ}

/-- The Plücker height does not change when the basis of the column space changes. -/
theorem plucker_mul (Y : Matrix ι (Fin r) K) {C : Matrix (Fin r) (Fin r) K} (hC : C.det ≠ 0) :
    H.plucker (Y * C) = H.plucker Y := by
  have h : minors (Y * C) = fun f => C.det * minors Y f := by
    funext f
    have h1 : (Y * C).submatrix f id = Y.submatrix f id * C := by
      ext i j
      simp [Matrix.mul_apply]
    rw [minors, h1, Matrix.det_mul, mul_comm]
    rfl
  rw [plucker, h, H.height_mul_left hC]
  rfl

/-- The Plücker height does not change when the rows are renamed. -/
theorem plucker_submatrix_equiv (Y : Matrix ι (Fin r) K) (σ : κ ≃ ι) :
    H.plucker (Y.submatrix σ id) = H.plucker Y := by
  rw [plucker, plucker, ← H.height_comp_equiv ((Equiv.refl (Fin r)).arrowCongr σ) (minors Y)]
  rfl

/-- The sum of the heights of the columns does not change when the rows are renamed. -/
theorem colSum_submatrix_equiv (Y : Matrix ι (Fin r) K) (σ : κ ≃ ι) :
    H.colSum (Y.submatrix σ id) = H.colSum Y :=
  Finset.sum_congr rfl fun j _ => H.height_comp_equiv σ fun i => Y i j

/-- If the columns of `Y` are linearly independent, then some minor of size `r` is not zero. -/
theorem minors_ne_zero {Y : Matrix ι (Fin r) K} (hY : LinearIndependent K Y.col) :
    minors Y ≠ 0 := by
  have := Fintype.ofFinite ι
  have h1 : (Matrix.transpose Y).rank = r := by
    rw [LinearIndependent.rank_matrix (M := Matrix.transpose Y) (by simpa using hY),
      Fintype.card_fin]
  have key (n : ℕ) (hn : Module.finrank K (Submodule.span K (Set.range Y.row)) = n) :
      ∃ g : Fin n → ι, LinearIndependent K (Y.row ∘ g) := by
    subst hn
    obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range Y.row)
    choose g hg using hf
    exact ⟨g, by rwa [show Y.row ∘ g = f from funext hg]⟩
  obtain ⟨g, hg⟩ := key r (by rw [Matrix.finrank_span_range_row, ← Matrix.rank_transpose, h1])
  have h2 : IsUnit (Y.submatrix g id) := Matrix.linearIndependent_row_iff_isUnit.1 hg
  exact Function.ne_iff.2 ⟨g, ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero⟩

/-- The height of the tuple of all products of one entry of each of the tuples `x 0, …, x (k - 1)`
is the sum of the heights of these tuples. -/
theorem height_pi_prod {k : ℕ} {x : Fin k → ι → K} (hx : ∀ j, x j ≠ 0) :
    H.height (fun f : Fin k → ι => ∏ j, x j (f j)) = ∑ j, H.height (x j) := by
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact H.height_of_unique (by simp)
  | succ k ih =>
    have h1 : (fun f : Fin k → ι => ∏ j, x j.succ (f j)) ≠ 0 := by
      choose i hi using fun j => Function.ne_iff.1 (hx j)
      exact Function.ne_iff.2 ⟨fun j => i j.succ, Finset.prod_ne_zero_iff.2 fun j _ => hi j.succ⟩
    rw [← H.height_comp_equiv (Fin.consEquiv fun _ : Fin (k + 1) => ι), Fin.sum_univ_succ,
      ← ih (x := fun j => x j.succ) fun j => hx j.succ, ← H.height_prod (hx 0) h1]
    congr 1
    funext p
    simp [Fin.prod_univ_succ]

/-- The Plücker height of a subspace is at most the sum of the heights of the vectors of a basis,
up to the error `ρ log (r!)`. This is Lemma 2.5(a) of the paper. -/
theorem plucker_le_colSum {Y : Matrix ι (Fin r) K} (hY : LinearIndependent K Y.col) :
    H.plucker Y ≤ H.colSum Y + H.rho * Real.log r.factorial := by
  rw [colSum, ← H.height_pi_prod (x := fun j i => Y i j) fun j => hY.ne_zero j, plucker]
  refine H.height_le_of_forall_sum_rho fun f =>
    ⟨Finset.univ.toList.map fun σ : Equiv.Perm (Fin r) =>
      ((Equiv.Perm.sign σ : ℤ) : K) * ∏ j, Y (f (σ j)) j, ?_, fun a ha => ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  · obtain ⟨σ, -, rfl⟩ := List.mem_map.1 ha
    refine .inr ⟨fun j => f (σ j), ?_⟩
    obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ)
    · exact .inl (by simp [h])
    · exact .inr (by simp [h])
  · rw [Finset.sum_map_toList, minors, Matrix.det_apply']
    rfl

end P0102.GVFHeight
