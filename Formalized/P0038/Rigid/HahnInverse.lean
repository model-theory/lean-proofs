module

public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Inverses of Hahn series over noncommutative rings

Let `Γ` be a linearly ordered abelian group and `R` a ring, not necessarily commutative. A Hahn
series over `R` with exponents in `Γ` is invertible if its leading coefficient is invertible
(`P0038.exists_inverse`). The inverse is a geometric series, and so its coefficients are in every
graded subring that contains the coefficients of the series and the inverse of the leading
coefficient: let `𝓒 r`, for `r` in `Γ`, be additive subgroups of `R` with `1 ∈ 𝓒 0` and
`𝓒 i * 𝓒 j ⊆ 𝓒 (i + j)`. The Hahn series `x` with `x.coeff r ∈ 𝓒 r` for all `r` form a subring
(`P0038.gradedSubring`).
-/

@[expose] public section

open HahnSeries

namespace P0038

variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Ring R]

/-- The subring of the Hahn series whose coefficients belong to a graded subring. -/
def gradedSubring (𝓒 : Γ → AddSubgroup R) (h₁ : 1 ∈ 𝓒 0)
    (hm : ∀ {i j a b}, a ∈ 𝓒 i → b ∈ 𝓒 j → a * b ∈ 𝓒 (i + j)) : Subring R⟦Γ⟧ where
  carrier := {x | ∀ r, x.coeff r ∈ 𝓒 r}
  zero_mem' r := (𝓒 r).zero_mem
  add_mem' hx hy r := (𝓒 r).add_mem (hx r) (hy r)
  neg_mem' hx r := (𝓒 r).neg_mem (hx r)
  one_mem' r := by
    rw [coeff_one]
    split
    · next h => rw [h]; exact h₁
    · exact (𝓒 r).zero_mem
  mul_mem' hx hy r := by
    rw [coeff_mul]
    refine sum_mem fun ij hij => ?_
    rw [← (Finset.mem_antidiagonal.1 hij).2.2]
    exact hm (hx _) (hy _)

theorem pos_orderTop_of_coeff {x : R⟦Γ⟧} (h : ∀ r ≤ 0, x.coeff r = 0) : 0 < x.orderTop := by
  by_contra h'
  rw [not_lt] at h'
  have hx : x ≠ 0 := fun hx => by rw [hx, orderTop_zero] at h'; exact absurd h' (by simp)
  rw [← order_eq_orderTop_of_ne_zero hx] at h'
  exact coeff_order_eq_zero.not.2 hx (h _ (WithTop.coe_le_coe.1 h'))

section Powers

variable {y : R⟦Γ⟧} (hy : 0 < y.orderTop)

include hy in
theorem finite_coeff_pow (g : Γ) : {n : ℕ | (y ^ n).coeff g ≠ 0}.Finite := by
  have hpwo : Set.IsPWO (⋃ n, support (y ^ n)) :=
    SummableFamily.isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt hy)
  by_cases h0 : y = 0
  · exact h0 ▸ Set.Finite.subset (Set.finite_singleton 0) (SummableFamily.co_support_zero g)
  by_cases hg : g ∈ ⋃ n : ℕ, support (y ^ n)
  swap
  · exact Set.finite_empty.subset fun n hn => hg (Set.mem_iUnion.2 ⟨n, hn⟩)
  refine hpwo.isWF.induction hg (P := fun g => {n : ℕ | (y ^ n).coeff g ≠ 0}.Finite) ?_
  intro z _ ih
  refine ((((Finset.antidiagonal y.isPWO_support hpwo z).finite_toSet.biUnion
    fun ij hij => ih ij.snd (Finset.mem_antidiagonal.1 (Finset.mem_coe.1 hij)).2.1
      ?_).image Nat.succ).union (Set.finite_singleton 0)).subset ?_
  · obtain ⟨hi, _, rfl⟩ := Finset.mem_antidiagonal.1 (Finset.mem_coe.1 hij)
    exact lt_add_of_pos_left ij.2 <| lt_of_lt_of_le ((zero_lt_orderTop_iff h0).mp hy) <|
      order_le_of_coeff_ne_zero <| Function.mem_support.mp hi
  · rintro (_ | n) hn
    · exact Set.mem_union_right _ (Set.mem_singleton 0)
    · rw [Set.mem_ofPred_eq, pow_succ'] at hn
      obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset hn
      refine Set.mem_union_left _ ⟨n, Set.mem_iUnion.2 ⟨⟨i, j⟩, Set.mem_iUnion.2 ⟨?_, hj⟩⟩, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_antidiagonal.2 ⟨hi, Set.mem_iUnion.2 ⟨n, hj⟩, rfl⟩)

/-- The summable family of the powers of a Hahn series with positive order. -/
noncomputable def powFamily : SummableFamily Γ R ℕ where
  toFun n := y ^ n
  isPWO_iUnion_support' :=
    SummableFamily.isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt hy)
  finite_co_support' := finite_coeff_pow hy

theorem one_sub_mul_hsum : (1 - y) * (powFamily hy).hsum = 1 := by
  have h : (y • powFamily hy).embDomain ⟨Nat.succ, Nat.succ_injective⟩ =
      powFamily hy - SummableFamily.ofFinsupp (Finsupp.single 0 1) := by
    apply SummableFamily.ext
    rintro (_ | n)
    · rw [SummableFamily.embDomain_of_notMem_range _ _ (by simp), SummableFamily.sub_apply]
      simp [powFamily]
    · refine (SummableFamily.embDomain_image _ ⟨Nat.succ, Nat.succ_injective⟩).trans ?_
      rw [SummableFamily.sub_apply]
      simp [powFamily, of_symm_smul_of_eq_mul, pow_succ', -smul_eq_mul]
  rw [← SummableFamily.hsum_smul, sub_smul (1 : R⟦Γ⟧) y (powFamily hy), one_smul,
    SummableFamily.hsum_sub,
    ← SummableFamily.hsum_embDomain (y • powFamily hy) ⟨Nat.succ, Nat.succ_injective⟩, h]
  simp

include hy in
theorem pos_of_coeff_pow_ne_zero (n : ℕ) {r : Γ} (hr : (y ^ (n + 1)).coeff r ≠ 0) : 0 < r := by
  have hy' : ∀ {i}, y.coeff i ≠ 0 → 0 < i := fun hi =>
    WithTop.coe_lt_coe.1 (hy.trans_le (orderTop_le_of_coeff_ne_zero hi))
  induction n generalizing r with
  | zero => rw [zero_add, pow_one] at hr; exact hy' hr
  | succ n ih =>
    rw [pow_succ] at hr
    obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset hr
    exact add_pos (ih hi) (hy' hj)

theorem orderTop_one_sub_hsum : 0 < (1 - (powFamily hy).hsum).orderTop := by
  refine pos_orderTop_of_coeff fun r hr => ?_
  have h : (powFamily hy).hsum.coeff r = (1 : R⟦Γ⟧).coeff r := by
    rw [SummableFamily.coeff_hsum, finsum_eq_single _ 0]
    · exact congrArg (fun x : R⟦Γ⟧ => x.coeff r) (pow_zero y)
    · rintro (_ | n) hn
      · exact absurd rfl hn
      · by_contra h
        exact (pos_of_coeff_pow_ne_zero hy n h).not_ge hr
  rw [coeff_sub, h, sub_self]

/-- A Hahn series `1 - y` with `y` of positive order is invertible, and its inverse is the sum of
the powers of `y`. -/
theorem hsum_mul_one_sub : (powFamily hy).hsum * (1 - y) = 1 := by
  have h := one_sub_mul_hsum (orderTop_one_sub_hsum hy)
  rw [sub_sub_cancel] at h
  have h' : 1 - y = (powFamily (orderTop_one_sub_hsum hy)).hsum :=
    left_inv_eq_right_inv (one_sub_mul_hsum hy) h
  rw [h', h]

end Powers

/-- Let `x` be a Hahn series with coefficients in a graded subring. If the leading coefficient of
`x` is invertible and its inverse is in the graded subring, then `x` is invertible and the
coefficients of its inverse are in the graded subring. -/
theorem exists_inverse {𝓒 : Γ → AddSubgroup R} {h₁ : 1 ∈ 𝓒 0}
    {hm : ∀ {i j a b}, a ∈ 𝓒 i → b ∈ 𝓒 j → a * b ∈ 𝓒 (i + j)} {x : R⟦Γ⟧}
    (hx : x ∈ gradedSubring 𝓒 h₁ hm) {r₀ : Γ} (hr₀ : ∀ r < r₀, x.coeff r = 0) {a : R}
    (ha : a ∈ 𝓒 (-r₀)) (hax : a * x.coeff r₀ = 1) (hxa : x.coeff r₀ * a = 1) :
    ∃ z ∈ gradedSubring 𝓒 h₁ hm, x * z = 1 ∧ z * x = 1 := by
  have hs : ∀ {r a}, a ∈ 𝓒 r → single r a ∈ gradedSubring 𝓒 h₁ hm := fun {r a} ha s => by
    rw [coeff_single]
    split
    · next h => rw [h]; exact ha
    · exact (𝓒 s).zero_mem
  set u : R⟦Γ⟧ := single (-r₀) a with hu
  have hu' : single r₀ (x.coeff r₀) * u = 1 := by
    rw [hu, single_mul_single, add_neg_cancel, hxa, single_zero_one]
  have hy : 0 < (1 - u * x).orderTop := pos_orderTop_of_coeff fun r hr => by
    rw [coeff_sub, hu, coeff_single_mul, sub_neg_eq_add]
    obtain hr | rfl := hr.lt_or_eq
    · rw [hr₀ _ (add_lt_of_neg_left r₀ hr), mul_zero, coeff_one, ite_eq_right hr.ne, sub_zero]
    · rw [zero_add, hax, coeff_one, ite_eq_left rfl, sub_self]
  set w : R⟦Γ⟧ := (powFamily hy).hsum with hw
  have hwm : w ∈ gradedSubring 𝓒 h₁ hm := fun r => by
    rw [hw, SummableFamily.coeff_hsum_eq_sum]
    exact sum_mem fun n _ => pow_mem (sub_mem (one_mem _) (mul_mem (hs ha) hx)) n r
  have h₂ : u * x * w = 1 := by
    have h := one_sub_mul_hsum hy
    rwa [sub_sub_cancel] at h
  have h₃ : w * (u * x) = 1 := by
    have h := hsum_mul_one_sub hy
    rwa [sub_sub_cancel] at h
  refine ⟨w * u, mul_mem hwm (hs ha), ?_, by rw [mul_assoc, h₃]⟩
  calc x * (w * u) = single r₀ (x.coeff r₀) * u * (x * (w * u)) := by rw [hu', one_mul]
    _ = single r₀ (x.coeff r₀) * (u * x * w) * u := by simp only [mul_assoc]
    _ = 1 := by rw [h₂, mul_one, hu']

end P0038
