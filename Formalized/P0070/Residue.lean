module

public import Formalized.P0070.Definable
import Mathlib.FieldTheory.Finite.Basic

/-!
# The value group and the residue field of a C-minimal field

Let `K` be a field with a nontrivial valuation and with more structure such that every definable set
in one variable is a Boolean combination of balls and points (`P0070.CMin`). We show that the value
group is dense and that the residue field is infinite (`P0070.CMin.ample`).

D. Haskell and D. Macpherson prove much more: every C-minimal field is algebraically closed (*Cell
decompositions of C-minimal structures*, Ann. Pure Appl. Logic 66 (1994), 113–162, Theorem C). We
do not use this theorem. Our proof looks at a few definable sets.

* If the value group is not dense, then there is a largest value `v π < 1`. The set of all `x` such
  that `v x` is a square in the value group contains `π ^ k` if and only if `k` is even.
* Suppose that the residue field has `q > 2` elements. Consider the set of all `x` such that `x` has
  the same leading term as some power `y ^ (q - 1)`. For such an `x`, this set contains only one of
  the `q - 1` leading terms with the value `v x`.
* Suppose that the residue field has two elements and that `2 ≠ 0` in `K`. The set of all squares
  contains with a square `y ^ 2` also `5 * y ^ 2`, if `y` is far away from finitely many points. So
  `5 = (1 + 2 * z) ^ 2` for some `z`, that is, `z ^ 2 + z = 1`. But this equation has no solution in
  the residue field.
* Suppose that the residue field has two elements and that `2 = 0` in `K`. The set of all elements
  `y ^ 2 + y` contains with `x` also `x + 1`, if `v x` is large. So again `z ^ 2 + z = 1` for some
  `z`.
-/

public section

open Set Filter FirstOrder FirstOrder.Language

universe u

namespace P0070

variable {L : Language} {K : Type u} [Field K] [ValField K] [L.Structure K]

variable (L K) in
private theorem dense [CMin L K] : DenselyOrdered (Γ K) := by
  refine ⟨fun α β hαβ => ?_⟩
  by_contra! hno
  have hβ : 0 < β := zero_le.trans_lt hαβ
  have hα : 0 < α := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    obtain ⟨τ, hτ⟩ := exists_gt (1 : Γ K)
    have hτ₀ := zero_lt_one.trans hτ
    exact (hno (β / τ) (div_pos hβ hτ₀)).not_gt
      ((div_lt_iff₀ hτ₀).2 (lt_mul_of_one_lt_right hβ hτ))
  -- the largest value that is smaller than `1`
  obtain ⟨π, hπ⟩ := exists_v_eq (α / β)
  have h₀ : 0 < v π := hπ ▸ div_pos hα hβ
  have h₁ : v π < 1 := hπ ▸ (div_lt_one₀ hβ).2 hαβ
  have hmax (γ : Γ K) (hγ : γ < 1) : γ ≤ v π := by
    by_contra! h
    rw [hπ, div_lt_iff₀ hβ] at h
    exact (hno _ h).not_gt (mul_lt_of_lt_one_left hβ hγ)
  obtain ⟨F, hF, h⟩ := exists_finite_radii (L := L) (P := fun x : K => ∃ y, v x = v (y * y))
    (by fun_prop) 0
  have h₂ : ∀ f ∈ F, ∀ᶠ k : ℕ in atTop,
      v π ^ k ≠ f ∧ v π ^ (k + 1) ≠ f ∧ (v π ^ k < f ↔ v π ^ (k + 1) < f) := by
    intro f _
    by_cases hf : ∃ k, v π ^ k ≤ f
    · obtain ⟨k₀, hk₀⟩ := hf
      have h₃ {k : ℕ} (hk : k₀ < k) : v π ^ k < f :=
        (pow_lt_pow_right_of_lt_one₀ h₀ h₁ hk).trans_le hk₀
      filter_upwards [eventually_gt_atTop k₀] with k hk
      exact ⟨(h₃ hk).ne, (h₃ (hk.trans k.lt_succ_self)).ne,
        iff_of_true (h₃ hk) (h₃ (hk.trans k.lt_succ_self))⟩
    · push Not at hf
      exact .of_forall fun k =>
        ⟨(hf k).ne', (hf _).ne', iff_of_false (hf k).not_gt (hf _).not_gt⟩
  obtain ⟨k, hk⟩ := ((eventually_all_finite hF).2 h₂).exists
  have h₃ := h (π ^ k) (π ^ (k + 1)) (by simpa using hk)
  have heven (m : ℕ) : ∃ y, v (π ^ (2 * m)) = v (y * y) := ⟨π ^ m, by rw [two_mul, pow_add]⟩
  have hodd (m : ℕ) : ¬ ∃ y, v (π ^ (2 * m + 1)) = v (y * y) := by
    rintro ⟨y, hy⟩
    have hm : v π ^ m ≠ 0 := (pow_pos h₀ m).ne'
    have hε : v y / v π ^ m * (v y / v π ^ m) = v π := by
      rw [div_mul_div_comm, ← map_mul, ← hy, map_pow, ← pow_add, ← two_mul, pow_succ,
        mul_div_cancel_left₀ _ (pow_pos h₀ _).ne']
    have hε₁ : v y / v π ^ m < 1 := by
      by_contra! h₄
      exact ((h₄.trans (le_mul_of_one_le_right' h₄)).trans_eq hε).not_gt h₁
    have hε₀ : 0 < v y / v π ^ m := by
      refine pos_iff_ne_zero.2 fun h₄ => ?_
      rw [h₄, mul_zero] at hε
      exact h₀.ne hε
    refine (mul_lt_of_lt_one_left hε₀ hε₁).not_ge ?_
    rw [hε]
    exact hmax _ hε₁
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact hodd m (h₃.1 (heven m))
  · exact hodd m (h₃.2 (heven (m + 1)))

/-! ### The residue field -/

private theorem v_mul_lt_one {a b : K} (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' hb).trans_lt ha

/-- If the residue field has two elements, then the value of `2` is smaller than `1`. -/
private theorem v_two_lt_one (h : ∀ a : K, v a = 1 → v (a - 1) < 1) : v (2 : K) < 1 := by
  have h₁ := h (-1) (by rw [Valuation.map_neg, map_one])
  rwa [show (-1 - 1 : K) = -2 by norm_num, Valuation.map_neg] at h₁

/-- If the residue field has two elements, then `z ^ 2 + z` is different from `1`. -/
private theorem mul_self_add_ne (h : ∀ a : K, v a = 1 → v (a - 1) < 1) (z : K) : z * z + z ≠ 1 := by
  intro hz
  have h₂ := v_two_lt_one h
  have h₄ := congrArg v hz
  rw [map_one] at h₄
  rcases lt_trichotomy (v z) 1 with h₅ | h₅ | h₅
  · exact (Valuation.map_add_lt v (v_mul_lt_one h₅ h₅.le) h₅).ne h₄
  · have h₆ := h z h₅
    refine lt_irrefl (1 : Γ K) ?_
    calc (1 : Γ K) = v ((z - 1) * (z - 1) + (2 + 2 * (z - 1)) + (z - 1)) := by
          rw [← h₄]; congr 1; ring
      _ < 1 := Valuation.map_add_lt v (Valuation.map_add_lt v (v_mul_lt_one h₆ h₆.le)
          (Valuation.map_add_lt v h₂ (v_mul_lt_one h₂ h₆.le))) h₆
  · have h₆ : v z < v (z * z) := by
      rw [map_mul]
      exact lt_mul_of_one_lt_left (zero_lt_one.trans h₅) h₅
    rw [Valuation.map_add_eq_of_lt_left v h₆] at h₄
    exact (h₅.trans h₆).ne' h₄

variable (L K) in
private theorem infinite_residueField [CMin L K] :
    Infinite (IsLocalRing.ResidueField (ValField.V : ValuationSubring K)) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let V : ValuationSubring K := ValField.V
  let k := IsLocalRing.ResidueField V
  let := Fintype.ofFinite k
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  have hV (x : V) : v (x : K) < 1 ↔ IsLocalRing.residue V x = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff V x).symm
  have hV₁ {a : K} (ha : v a = 1) : ∃ x : V, x = a ∧ IsLocalRing.residue V x ≠ 0 := by
    refine ⟨⟨a, (ValuationSubring.valuation_le_one_iff V a).1 ha.le⟩, rfl, fun h => ?_⟩
    exact ha.not_lt ((hV _).2 h)
  -- the powers with exponent `q - 1`
  have hpow (a : K) (ha : v a = 1) : v (a ^ (q - 1) - 1) < 1 := by
    obtain ⟨x, rfl, hx⟩ := hV₁ ha
    have h₁ : ((x ^ (q - 1) - 1 : V) : K) = (x : K) ^ (q - 1) - 1 := by push_cast; rfl
    rw [← h₁, hV, map_sub, map_pow, map_one, sub_eq_zero]
    exact FiniteField.pow_card_sub_one_eq_one _ hx
  -- an element of large value
  have hlarge {F : Set (Γ K)} (hF : F.Finite) : ∃ y : K, 1 < v y ∧ ∀ f ∈ F, f < v y := by
    obtain ⟨M, hM⟩ := hF.bddAbove
    obtain ⟨τ, hτ⟩ := exists_gt (max M 1)
    obtain ⟨y, rfl⟩ := exists_v_eq τ
    rw [max_lt_iff] at hτ
    exact ⟨y, hτ.2, fun f hf => (hM hf).trans_lt hτ.1⟩
  have hsq {y : K} (hy : 1 < v y) : v y < v (y * y) := by
    rw [map_mul]
    exact lt_mul_of_one_lt_left (zero_lt_one.trans hy) hy
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with hq₂ | hq₂
  · have h₁ (a : K) (ha : v a = 1) : v (a - 1) < 1 := by
      have h₂ := hpow a ha
      rwa [← hq₂, Nat.succ_sub_one, pow_one] at h₂
    by_cases h2 : (2 : K) = 0
    · obtain ⟨F, hF, h⟩ := exists_finite_radii (L := L) (P := fun x : K => ∃ y, x = y * y + y)
        (by fun_prop) 0
      obtain ⟨y, hy, hyF⟩ := hlarge hF
      have h₂ : v (y * y + y) = v (y * y) := Valuation.map_add_eq_of_lt_left v (hsq hy)
      have h₃ : v (y * y + y + 1) = v (y * y) := by
        rw [Valuation.map_add_eq_of_lt_left v, h₂]
        rw [h₂, map_one]
        exact hy.trans (hsq hy)
      obtain ⟨z, hz⟩ := (h (y * y + y) (y * y + y + 1) fun f hf => by
        have h₄ : f < v (y * y) := (hyF f hf).trans (hsq hy)
        rw [sub_zero, sub_zero, h₂, h₃]
        exact ⟨h₄.ne', h₄.ne', Iff.rfl⟩).1 ⟨y, rfl⟩
      exact mul_self_add_ne h₁ (z + y) (by linear_combination -hz + (z * y + y * y + y) * h2)
    · obtain ⟨A, hA, h⟩ := exists_finite_centres (L := L) (P := fun x : K => ∃ y, x = y * y)
        (by fun_prop)
      obtain ⟨y, hy, hyA⟩ := hlarge (hA.image v)
      have hy₀ : y ≠ 0 := (Valuation.pos_iff v).1 (zero_lt_one.trans hy)
      obtain ⟨z, hz⟩ := (h (y * y) (5 * (y * y)) fun a ha => by
        rw [Valuation.map_sub_eq_of_lt_left v ((hyA _ ⟨a, ha, rfl⟩).trans (hsq hy)),
          show 5 * (y * y) - y * y = 2 * 2 * (y * y) by ring, map_mul]
        exact mul_lt_of_lt_one_left (zero_lt_one.trans (hy.trans (hsq hy)))
          (v_mul_lt_one (v_two_lt_one h₁) (v_two_lt_one h₁).le)).1 ⟨y, rfl⟩
      refine mul_self_add_ne h₁ ((z / y - 1) / 2) ?_
      field_simp
      linear_combination -hz
  · obtain ⟨r, hr₀, hr₁⟩ : ∃ r : k, r ≠ 0 ∧ r ≠ 1 := by
      classical
      by_contra! h₁
      refine hq₂.not_ge ((Finset.card_le_card (s := Finset.univ) (t := {0, 1}) fun r _ => ?_).trans
        Finset.card_le_two)
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.2 (h₁ r)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    have ha : v (a : K) = 1 := ((ValuationSubring.valuation_le_one_iff V _).2 a.2).antisymm
      (not_lt.1 fun h₁ => hr₀ ((hV a).1 h₁))
    have ha₁ : ¬ v ((a : K) - 1) < 1 := fun h₁ => hr₁ (by
      have h₂ := (hV (a - 1)).1 (by push_cast; exact h₁)
      rwa [map_sub, map_one, sub_eq_zero] at h₂)
    have hq₀ : q - 1 ≠ 0 := by omega
    have hd (n : ℕ) : Def[L, K] fun y : K => y ^ n := by
      induction n with
      | zero => simpa using DefinableOver.one
      | succ n ih => simpa only [pow_succ] using ih.mul .id
    have hd' : Def[L, K] fun x : K => ∃ y, v (x - y ^ (q - 1)) < v x := by
      have := hd (q - 1)
      fun_prop
    obtain ⟨F, hF, h⟩ := exists_finite_radii hd' 0
    obtain ⟨y, hy, hyF⟩ := hlarge hF
    have hy₀ : y ≠ 0 := (Valuation.pos_iff v).1 (zero_lt_one.trans hy)
    have h₀ : 0 < v (y ^ (q - 1)) := (Valuation.pos_iff v).2 (pow_ne_zero _ hy₀)
    have h₁ : v (a * y ^ (q - 1)) = v (y ^ (q - 1)) := by rw [map_mul, ha, one_mul]
    obtain ⟨z, hz⟩ := (h (y ^ (q - 1)) (a * y ^ (q - 1)) fun f hf => by
      have h₄ : f < v (y ^ (q - 1)) := (hyF f hf).trans_le (by
        rw [map_pow]
        exact le_self_pow₀ hy.le hq₀)
      rw [sub_zero, sub_zero, h₁]
      exact ⟨h₄.ne', h₄.ne', Iff.rfl⟩).1 ⟨y, by simpa using h₀⟩
    have h₂ : v z = v y := by
      have h₃ := Valuation.map_sub_eq_of_lt_left v hz
      rw [sub_sub_cancel, h₁, map_pow, map_pow] at h₃
      exact (pow_left_inj₀ zero_le zero_le hq₀).1 h₃
    have h₃ := hpow (z / y) (by rw [map_div₀, h₂, div_self (zero_lt_one.trans hy).ne'])
    have h₄ : v (a - (z / y) ^ (q - 1)) < 1 := by
      have h₅ : a * y ^ (q - 1) - z ^ (q - 1) = (a - (z / y) ^ (q - 1)) * y ^ (q - 1) := by
        rw [div_pow]
        field_simp
      rw [h₅, h₁, map_mul] at hz
      exact (mul_lt_iff_lt_one_left h₀).1 hz
    exact ha₁ (v_sub_lt h₄ h₃)

variable (L K) in
/-- The value group of a C-minimal field is dense, and the residue field is infinite. -/
theorem CMin.ample [CMin L K] : Ample K := ⟨dense L K, infinite_residueField L K⟩

end P0070
