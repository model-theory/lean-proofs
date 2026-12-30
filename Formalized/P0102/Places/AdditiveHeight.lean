module

public import Formalized.P0102.SetHeight
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Additive heights

Let `K` be a field. We consider functions `h` on the finite subsets of `K` that contain `1`, and we
call `h` an *additive height* if it is monotone and `h (S * T) = h S + h T`, where `S * T` is the
set of all products of an element of `S` and an element of `T`. Neither a triangle inequality nor a
product formula is asked for. Examples are the global heights, restricted to these sets, and the
functions `S ↦ log (max |s|)` for an absolute value `|·|` on `K`, where the maximum is taken over
`s ∈ S`. The additive heights form a convex cone.

The main result of this file is a decomposition in this cone. Suppose that `h` is an integral over
absolute values, and let `a ∈ K`. Then `h` is the sum of the integral over the absolute values with
`|a| ≤ 1` and of the integral over the absolute values with `|a| > 1`. We construct the two summands
without the representation as an integral: the first one is
`S ↦ lim (h (S ∪ {b}) - h {1, b})`, where `b` runs through the powers `a ^ 2 ^ k`.

## Main definitions

* `P0102.Places.IsAdditiveHeight h`: the function `h` is an additive height.
* `P0102.Places.lower h a`: the part of the additive height `h` that belongs to the condition
  `|a| ≤ 1`.

## Main results

* `P0102.Places.IsAdditiveHeight.insert_eq`: if a power `z ^ n` is a product of `n` elements of `S`,
  then `h (S ∪ {z}) = h S`.
* `P0102.Places.IsAdditiveHeight.lower`, `P0102.Places.IsAdditiveHeight.sub_lower`: both parts are
  additive heights.
* `P0102.Places.IsAdditiveHeight.lower_pair`, `P0102.Places.IsAdditiveHeight.lower_pair_inv`: the
  value of the first part is `0` at `{1, a}`, and it is `h {1, a⁻¹}` at `{1, a⁻¹}`.
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

universe w

namespace P0102.Places

variable {K : Type w} [Field K] [DecidableEq K]

/-- A function `h` on the finite subsets of the field `K` is an *additive height* if it is monotone
on the sets that contain `1`, and if `h (S * T) = h S + h T` for all sets `S` and `T` that contain
`1`. Only the values at the sets that contain `1` have a meaning; the other values are `0`. -/
structure IsAdditiveHeight (h : Finset K → ℝ) : Prop where
  eq_zero : ∀ {S : Finset K}, 1 ∉ S → h S = 0
  mono : ∀ {S T : Finset K}, 1 ∈ S → S ⊆ T → h S ≤ h T
  mul : ∀ {S T : Finset K}, 1 ∈ S → 1 ∈ T → h (S * T) = h S + h T

theorem one_mem_mul {S T : Finset K} (hS : 1 ∈ S) (hT : 1 ∈ T) : (1 : K) ∈ S * T :=
  Finset.mem_mul.2 ⟨1, hS, 1, hT, one_mul 1⟩

theorem one_mem_pow {S : Finset K} (hS : 1 ∈ S) (n : ℕ) : (1 : K) ∈ S ^ n := by
  simpa using Finset.pow_mem_pow hS (n := n)

namespace IsAdditiveHeight

variable {h h' : Finset K → ℝ} {S T : Finset K} {a b z : K}

/-! ### First consequences -/

theorem singleton_one (hh : IsAdditiveHeight h) : h {1} = 0 := by
  have h1 := hh.mul (Finset.mem_singleton_self 1) (Finset.mem_singleton_self 1)
  rw [Finset.singleton_mul_singleton, one_mul] at h1
  linarith

theorem nonneg (hh : IsAdditiveHeight h) (S : Finset K) : 0 ≤ h S := by
  by_cases hS : 1 ∈ S
  · rw [← hh.singleton_one]
    exact hh.mono (Finset.mem_singleton_self 1) (Finset.singleton_subset_iff.2 hS)
  · exact (hh.eq_zero hS).ge

theorem pow (hh : IsAdditiveHeight h) (hS : 1 ∈ S) (n : ℕ) : h (S ^ n) = n * h S := by
  induction n with
  | zero => rw [pow_zero, ← Finset.singleton_one, hh.singleton_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, hh.mul (one_mem_pow hS n) hS, ih]
    push_cast
    ring

/-- The sum of two additive heights is an additive height. -/
protected theorem add (hh : IsAdditiveHeight h) (hh' : IsAdditiveHeight h') :
    IsAdditiveHeight (h + h') where
  eq_zero hS := by rw [Pi.add_apply, hh.eq_zero hS, hh'.eq_zero hS, add_zero]
  mono hS hST := add_le_add (hh.mono hS hST) (hh'.mono hS hST)
  mul hS hT := by
    simp only [Pi.add_apply, hh.mul hS hT, hh'.mul hS hT]
    ring

/-- A multiple of an additive height by a nonnegative number is an additive height. -/
protected theorem smul (hh : IsAdditiveHeight h) {r : ℝ} (hr : 0 ≤ r) :
    IsAdditiveHeight (r • h) where
  eq_zero hS := by rw [Pi.smul_apply, hh.eq_zero hS, smul_zero]
  mono hS hST := mul_le_mul_of_nonneg_left (hh.mono hS hST) hr
  mul hS hT := by simp only [Pi.smul_apply, hh.mul hS hT, smul_add]

/-- If a power `z ^ n` is a product of `n` elements of `S`, then the additive height does not change
if `z` is added to `S`. -/
theorem insert_eq (hh : IsAdditiveHeight h) (hS : 1 ∈ S) {n : ℕ} (hn : n ≠ 0)
    (hz : z ^ n ∈ S ^ n) : h (insert z S) = h S := by
  refine le_antisymm ?_ (hh.mono hS (Finset.subset_insert z S))
  have h1 : (1 : K) ∈ insert z S := Finset.mem_insert_of_mem hS
  have key (k : ℕ) : insert z S ^ (k + 1) ⊆ insert (z ^ (k + 1)) (S * insert z S ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' _ (k + 1)]
      intro x hx
      obtain ⟨y, hy, u, hu, rfl⟩ := Finset.mem_mul.1 hx
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rcases Finset.mem_insert.1 (ih hu) with rfl | hu'
        · exact Finset.mem_insert.2 (.inl (pow_succ' _ _).symm)
        · obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_mul.1 hu'
          refine Finset.mem_insert_of_mem (Finset.mem_mul.2 ⟨s, hs, y * t, ?_, by ring⟩)
          rw [pow_succ']
          exact Finset.mul_mem_mul (Finset.mem_insert_self _ _) ht
      · exact Finset.mem_insert_of_mem (Finset.mul_mem_mul hy hu)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h2 : insert z S ^ (m + 1 + 1) ⊆ S * insert z S ^ (m + 1) := by
    refine (key (m + 1)).trans (Finset.insert_subset ?_ subset_rfl)
    rw [Nat.succ_eq_add_one, pow_succ'] at hz
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.mem_mul.1 hz
    refine Finset.mem_mul.2 ⟨s, hs, t * z, ?_, ?_⟩
    · rw [pow_succ]
      exact Finset.mul_mem_mul (Finset.pow_subset_pow_left (Finset.subset_insert z S) ht)
        (Finset.mem_insert_self _ _)
    · rw [← mul_assoc, hst, ← pow_succ]
  have h3 := hh.mono (one_mem_pow h1 _) h2
  rw [hh.pow h1, hh.mul hS (one_mem_pow h1 _), hh.pow h1] at h3
  push_cast at h3
  linarith

theorem pair_mul_self (hh : IsAdditiveHeight h) (b : K) : h {1, b * b} = 2 * h {1, b} := by
  have h1 : ({1, b} : Finset K) * {1, b} = insert b {1, b * b} := by
    ext x
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, z, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨1, by simp, x, by simp, by simp⟩, ⟨1, by simp, 1, by simp, by simp⟩,
        ⟨b, by simp, b, by simp, rfl⟩]
  have h2 := hh.insert_eq (S := {1, b * b}) (z := b) (n := 2) (by simp) two_ne_zero (by
    rw [pow_two, pow_two]
    exact Finset.mem_mul.2 ⟨1, by simp, b * b, by simp, one_mul _⟩)
  rw [← h2, ← h1, hh.mul (by simp) (by simp)]
  ring

end IsAdditiveHeight

/-! ### The two parts of an additive height -/

/-- The difference `h (S ∪ {b}) - h {1, b}`. If `h` is an integral over absolute values, then this
is the integral of the maximum of `0` and `log (max |s|) - log |b|` over the absolute values with
`|b| > 1`, plus the integral of `log (max |s|)` over the absolute values with `|b| ≤ 1`. -/
def defect (h : Finset K → ℝ) (b : K) (S : Finset K) : ℝ := h (insert b S) - h {1, b}

open scoped Classical in
/-- The part of the additive height `h` that belongs to the condition `|a| ≤ 1`: the limit of the
numbers `h (S ∪ {b}) - h {1, b}`, where `b` runs through the powers `a ^ 2 ^ k`. -/
noncomputable def lower (h : Finset K → ℝ) (a : K) (S : Finset K) : ℝ :=
  if 1 ∈ S then ⨅ k : ℕ, defect h (a ^ 2 ^ k) S else 0

namespace IsAdditiveHeight

variable {h : Finset K → ℝ} {S T : Finset K} {a b : K}

theorem defect_one (h : Finset K → ℝ) (b : K) : defect h b {1} = 0 := by
  rw [defect, Finset.pair_comm, sub_self]

theorem defect_mono (hh : IsAdditiveHeight h) (hS : 1 ∈ S) (hST : S ⊆ T) :
    defect h b S ≤ defect h b T :=
  sub_le_sub_right (hh.mono (Finset.mem_insert_of_mem hS) (Finset.insert_subset_insert b hST)) _

theorem defect_nonneg (hh : IsAdditiveHeight h) (hS : 1 ∈ S) : 0 ≤ defect h b S := by
  rw [← defect_one h b]
  exact hh.defect_mono (Finset.mem_singleton_self 1) (Finset.singleton_subset_iff.2 hS)

theorem add_defect_le (hh : IsAdditiveHeight h) (hS : 1 ∈ S) (hT : 1 ∈ T) :
    defect h b S + defect h b T ≤ defect h b (S * T) := by
  have h1 : insert b S * insert b T ⊆ insert b (S * T) * {1, b} := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 hx
    rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact Finset.mul_mem_mul (Finset.mem_insert_self _ _) (by simp)
    · exact Finset.mem_mul.2 ⟨z, Finset.mem_insert_of_mem (Finset.mem_mul.2
        ⟨1, hS, z, hz', one_mul z⟩), y, by simp, mul_comm _ _⟩
    · exact Finset.mem_mul.2 ⟨y, Finset.mem_insert_of_mem (Finset.mem_mul.2
        ⟨y, hy', 1, hT, mul_one y⟩), z, by simp, rfl⟩
    · exact Finset.mem_mul.2 ⟨y * z, Finset.mem_insert_of_mem (Finset.mul_mem_mul hy' hz'), 1,
        by simp, mul_one _⟩
  have h2 := hh.mono (one_mem_mul (Finset.mem_insert_of_mem hS) (Finset.mem_insert_of_mem hT)) h1
  rw [hh.mul (Finset.mem_insert_of_mem hS) (Finset.mem_insert_of_mem hT),
    hh.mul (Finset.mem_insert_of_mem (one_mem_mul hS hT)) (by simp)] at h2
  simp only [defect]
  linarith

theorem defect_mul_self_le (hh : IsAdditiveHeight h) (hS : 1 ∈ S) (hT : 1 ∈ T) :
    defect h (b * b) (S * T) ≤ defect h b S + defect h b T := by
  have h1 : insert (b * b) (S * T) ⊆ insert b S * insert b T :=
    Finset.insert_subset (Finset.mul_mem_mul (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _))
      (Finset.mul_subset_mul (Finset.subset_insert _ _) (Finset.subset_insert _ _))
  have h2 := hh.mono (Finset.mem_insert_of_mem (one_mem_mul hS hT)) h1
  rw [hh.mul (Finset.mem_insert_of_mem hS) (Finset.mem_insert_of_mem hT)] at h2
  simp only [defect, hh.pair_mul_self]
  linarith

theorem sub_defect_mono (hh : IsAdditiveHeight h) (hS : 1 ∈ S) (hST : S ⊆ T) :
    h S - defect h b S ≤ h T - defect h b T := by
  have h1 : S * insert b T ⊆ T * insert b S := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 hx
    rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact Finset.mul_mem_mul (hST hy) (Finset.mem_insert_self _ _)
    · exact Finset.mem_mul.2 ⟨z, hz', y, Finset.mem_insert_of_mem hy, mul_comm _ _⟩
  have h2 := hh.mono (one_mem_mul hS (Finset.mem_insert_of_mem (hST hS))) h1
  rw [hh.mul hS (Finset.mem_insert_of_mem (hST hS)),
    hh.mul (hST hS) (Finset.mem_insert_of_mem hS)] at h2
  simp only [defect]
  linarith

theorem antitone_defect (hh : IsAdditiveHeight h) (a : K) (hS : 1 ∈ S) :
    Antitone fun k : ℕ => defect h (a ^ 2 ^ k) S := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h1 := hh.defect_mul_self_le (b := a ^ 2 ^ k) hS (Finset.mem_singleton_self 1)
  rwa [defect_one, add_zero, Finset.singleton_one, mul_one, ← pow_two, ← pow_mul, ← pow_succ] at h1

theorem tendsto_lower (hh : IsAdditiveHeight h) (a : K) (hS : 1 ∈ S) :
    Tendsto (fun k : ℕ => defect h (a ^ 2 ^ k) S) atTop (𝓝 (lower h a S)) := by
  rw [lower, ite_eq_left hS]
  exact tendsto_atTop_ciInf (hh.antitone_defect a hS)
    ⟨0, Set.forall_mem_range.2 fun k => hh.defect_nonneg hS⟩

/-- The part of an additive height that belongs to the condition `|a| ≤ 1` is an additive height. -/
protected theorem lower (hh : IsAdditiveHeight h) (a : K) :
    IsAdditiveHeight (lower h a) where
  eq_zero hS := ite_eq_right hS
  mono hS hST := le_of_tendsto_of_tendsto' (hh.tendsto_lower a hS) (hh.tendsto_lower a (hST hS))
    fun _ => hh.defect_mono hS hST
  mul {S T} hS hT := by
    have h1 := hh.tendsto_lower a (one_mem_mul hS hT)
    have h2 := (hh.tendsto_lower a hS).add (hh.tendsto_lower a hT)
    refine le_antisymm (le_of_tendsto_of_tendsto' (h1.comp (tendsto_add_atTop_nat 1)) h2
      fun k => ?_) (le_of_tendsto_of_tendsto' h2 h1 fun k => hh.add_defect_le hS hT)
    have h3 := hh.defect_mul_self_le (b := a ^ 2 ^ k) hS hT
    rwa [← pow_two, ← pow_mul, ← pow_succ] at h3

/-- The part of an additive height that belongs to the condition `|a| > 1` is an additive height. -/
theorem sub_lower (hh : IsAdditiveHeight h) (a : K) : IsAdditiveHeight (h - lower h a) where
  eq_zero hS := by rw [Pi.sub_apply, hh.eq_zero hS, (hh.lower a).eq_zero hS, sub_zero]
  mono hS hST := le_of_tendsto_of_tendsto' ((hh.tendsto_lower a hS).const_sub _)
    ((hh.tendsto_lower a (hST hS)).const_sub _) fun _ => hh.sub_defect_mono hS hST
  mul hS hT := by
    simp only [Pi.sub_apply, hh.mul hS hT, (hh.lower a).mul hS hT]
    ring

theorem lower_pair (hh : IsAdditiveHeight h) (a : K) : lower h a {1, a} = 0 := by
  refine tendsto_nhds_unique (hh.tendsto_lower a (by simp)) ?_
  refine tendsto_const_nhds.congr fun k => ?_
  have h1 : a ^ 2 ^ k ∈ ({1, a ^ 2 ^ k} : Finset K) ^ 2 ^ k := by
    have h2 : a ^ 2 ^ k ∈ ({1, a ^ 2 ^ k} : Finset K) ^ 1 := by simp
    exact Finset.pow_subset_pow_right (by simp) Nat.one_le_two_pow h2
  rw [defect, show insert (a ^ 2 ^ k) ({1, a} : Finset K) = insert a {1, a ^ 2 ^ k} by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    hh.insert_eq (by simp) (pow_ne_zero k two_ne_zero) h1, sub_self]

theorem lower_pair_inv (hh : IsAdditiveHeight h) (ha : a ≠ 0) :
    lower h a {1, a⁻¹} = h {1, a⁻¹} := by
  refine tendsto_nhds_unique (hh.tendsto_lower a (by simp)) ?_
  refine tendsto_const_nhds.congr fun k => ?_
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = n + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k two_ne_zero)
  rw [hn]
  have h1 : ({1, a⁻¹} : Finset K) * {1, a ^ (n + 1)} =
      insert (a ^ n) (insert (a ^ (n + 1)) {1, a⁻¹}) := by
    have h3 : a⁻¹ * a ^ (n + 1) = a ^ n := by rw [pow_succ', inv_mul_cancel_left₀ ha]
    ext x
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, z, rfl | rfl, rfl⟩ <;> simp [h3]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨a⁻¹, by simp, _, .inr rfl, h3⟩, ⟨1, by simp, _, .inr rfl, one_mul _⟩,
        ⟨1, by simp, 1, by simp, one_mul 1⟩, ⟨a⁻¹, by simp, 1, by simp, mul_one _⟩]
  have h2 : (a ^ n) ^ (n + 1) ∈ (insert (a ^ (n + 1)) {1, a⁻¹} : Finset K) ^ (n + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Finset.pow_subset_pow_right (by simp) n.le_succ
      (Finset.pow_mem_pow (Finset.mem_insert_self _ _))
  have h3 := hh.mul (S := {1, a⁻¹}) (T := {1, a ^ (n + 1)}) (by simp) (by simp)
  rw [h1, hh.insert_eq (by simp) n.succ_ne_zero h2] at h3
  rw [defect, h3, add_sub_cancel_right]

end IsAdditiveHeight

end P0102.Places
