module

public import Formalized.P0102.Field
public import Mathlib.Algebra.Ring.Pointwise.Finset

/-!
# Heights of finite sets

Let `K` be a field with a global height. The height of a finite subset `S` of `K` is the height of
the tuple of its elements, or `0` if all elements of `S` are `0`. So a global height becomes a
function on finite sets, and the axioms become rules for the sets `S + T` and `S * T` of all sums
and of all products of an element of `S` and an element of `T`. The set `S ^ k` is the product of
`k` copies of `S`.

## Main definitions

* `P0102.sums r U`: the set of all sums of `2 ^ r` elements of the finite set `U`.
* `P0102.IsSubadditiveHeight e p`: the function `p` on the finite subsets of a field is a
  subadditive height, that is, it is nonnegative and monotone, `p (S * T) ≤ p S + p T`,
  `p (S + S) ≤ p S + e`, and `p` is `0` for the sets with one element.
* `P0102.GVFHeight.setHeight H S`: the height of the finite set `S`.
* `P0102.IsSubadditiveHeight.toGVFHeight`: the global height that is given by a subadditive height
  with `p (S * T) = p S + p T` for all `S` and `T` that have elements different from `0`.

## Main results

* `P0102.IsSubadditiveHeight.of_sInf`: the construction of subadditive heights as infima.
* `P0102.GVFHeight.isSubadditiveHeight`, `P0102.GVFHeight.setHeight_mul`,
  `P0102.GVFHeight.setHeight_pow`: the height of finite sets is a subadditive height, it is additive
  for products, and the height of `S ^ k` is `k` times the height of `S`.
-/

@[expose] public section

open scoped Pointwise

universe w w'

namespace P0102

/-! ### Sums of elements of a finite set -/

section Sums

variable {F : Type w'} [Field F] [DecidableEq F]

/-- The set of all sums of `2 ^ r` elements of the finite set `U`, with repetitions allowed. -/
def sums (r : ℕ) (U : Finset F) : Finset F := (fun V => V + V)^[r] U

@[simp]
theorem sums_zero (U : Finset F) : sums 0 U = U := rfl

theorem sums_succ (r : ℕ) (U : Finset F) : sums (r + 1) U = sums r U + sums r U :=
  Function.iterate_succ_apply' _ _ _

theorem sums_succ' (r : ℕ) (U : Finset F) : sums (r + 1) U = sums r (U + U) :=
  Function.iterate_succ_apply _ _ _

theorem sums_add (r s : ℕ) (U : Finset F) : sums (r + s) U = sums r (sums s U) :=
  Function.iterate_add_apply _ _ _ _

theorem sums_mono (r : ℕ) {U V : Finset F} (h : U ⊆ V) : sums r U ⊆ sums r V := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [sums_succ, sums_succ]
    exact Finset.add_subset_add ih ih

theorem sums_mono_left {r s : ℕ} (h : r ≤ s) {U : Finset F} (hU : 0 ∈ U) :
    sums r U ⊆ sums s U := by
  induction s, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ s _ ih =>
    rw [sums_succ']
    exact ih.trans (sums_mono s (Finset.subset_add_left U hU))

theorem mul_sums_subset (r : ℕ) (U V : Finset F) : U * sums r V ⊆ sums r (U * V) := by
  induction r with
  | zero => exact subset_rfl
  | succ r ih =>
    rw [sums_succ, sums_succ]
    exact (Finset.mul_add_subset _ _ _).trans (Finset.add_subset_add ih ih)

theorem sums_mul_sums_subset (r s : ℕ) (U V : Finset F) :
    sums r U * sums s V ⊆ sums (r + s) (U * V) := by
  rw [sums_add, mul_comm]
  refine (mul_sums_subset r _ U).trans (sums_mono r ?_)
  rw [mul_comm]
  exact mul_sums_subset s U V

/-- A product of `k` factors, each of which is a sum of two elements of `U`, is a sum of `2 ^ k`
products of `k` elements of `U`. -/
theorem add_self_pow_subset (U : Finset F) (k : ℕ) : (U + U) ^ k ⊆ sums k (U ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Finset.mul_subset_mul_right ih).trans (sums_mul_sums_subset k 1 (U ^ k) U)

/-- If all elements of `A * W` are sums of `2 ^ r` elements of `C * W`, then all elements of
`A ^ k * W` are sums of `2 ^ (r * k)` elements of `C ^ k * W`. -/
theorem pow_mul_subset_sums {A C W : Finset F} {r : ℕ} (h : A * W ⊆ sums r (C * W)) (k : ℕ) :
    A ^ k * W ⊆ sums (r * k) (C ^ k * W) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      A ^ (k + 1) * W = A * (A ^ k * W) := by rw [pow_succ', mul_assoc]
      _ ⊆ sums (r * k) (A * (C ^ k * W)) :=
        (Finset.mul_subset_mul_left ih).trans (mul_sums_subset _ _ _)
      _ = sums (r * k) (C ^ k * (A * W)) := by rw [mul_left_comm]
      _ ⊆ sums (r * k) (sums r (C ^ k * (C * W))) :=
        sums_mono _ ((Finset.mul_subset_mul_left h).trans (mul_sums_subset _ _ _))
      _ = sums (r * (k + 1)) (C ^ (k + 1) * W) := by
        rw [← sums_add, mul_add_one, pow_succ, mul_assoc]

theorem image_sums {K : Type w} [Field K] [DecidableEq K] (g : F →+ K) (r : ℕ) (U : Finset F) :
    (sums r U).image g = sums r (U.image g) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sums_succ, sums_succ, Finset.image_add, ih]

theorem exists_mem_pow_ne_zero {S : Finset F} (hS : ∃ a ∈ S, a ≠ 0) (k : ℕ) :
    ∃ a ∈ S ^ k, a ≠ 0 :=
  let ⟨a, ha, ha0⟩ := hS
  ⟨a ^ k, Finset.pow_mem_pow ha, pow_ne_zero k ha0⟩

end Sums

variable {e : ℝ} {K : Type w} {F : Type w'} [Field K] [Field F] [DecidableEq K] [DecidableEq F]

/-! ### Subadditive heights -/

/-- A function `p` on the finite subsets of the field `F` is a *subadditive height* with
Archimedean error `e` if it is nonnegative and monotone, if `p (S * T) ≤ p S + p T` and
`p (S + S) ≤ p S + e` for all `S` and `T`, and if it is `0` for the sets with one element. -/
structure IsSubadditiveHeight (e : ℝ) (p : Finset F → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ p S
  mono : ∀ {S T}, S ⊆ T → p S ≤ p T
  mul_le : ∀ S T, p (S * T) ≤ p S + p T
  add_self_le : ∀ S, p (S + S) ≤ p S + e
  singleton : ∀ c, p {c} = 0

namespace IsSubadditiveHeight

/-- The construction of subadditive heights as infima. Let `Q` be a relation between finite subsets
of `F` and real numbers, and regard `Q S t` as the statement that `t` is an upper bound for the
height of `S`. If these bounds satisfy the rules for subadditive heights, then their infimum is a
subadditive height. -/
theorem of_sInf {Q : Finset F → ℝ → Prop} (exists_bound : ∀ S, ∃ t, Q S t)
    (nonneg : ∀ {S t}, Q S t → 0 ≤ t) (mono : ∀ {S T t}, S ⊆ T → Q T t → Q S t)
    (mul : ∀ {S T s t}, Q S s → Q T t → Q (S * T) (s + t))
    (add_self : ∀ {S t}, Q S t → Q (S + S) (t + e)) (singleton : ∀ c, Q {c} 0) :
    IsSubadditiveHeight e fun S => sInf {t | Q S t} := by
  have hb (S : Finset F) : BddBelow {t | Q S t} := ⟨0, fun t ht => nonneg ht⟩
  have h0 (S : Finset F) : 0 ≤ sInf {t | Q S t} := Real.sInf_nonneg fun t ht => nonneg ht
  refine ⟨h0, fun {S T} h => ?_, fun S T => ?_, fun S => ?_, fun c => ?_⟩
  · exact csInf_le_csInf (hb S) (exists_bound T) fun t ht => mono h ht
  · rw [← sub_le_iff_le_add]
    refine le_csInf (exists_bound S) fun s hs => ?_
    rw [sub_le_comm]
    refine le_csInf (exists_bound T) fun t ht => ?_
    rw [sub_le_iff_le_add']
    exact csInf_le (hb _) (mul hs ht)
  · rw [← sub_le_iff_le_add]
    refine le_csInf (exists_bound S) fun t ht => ?_
    rw [sub_le_iff_le_add]
    exact csInf_le (hb _) (add_self ht)
  · exact le_antisymm (csInf_le (hb _) (singleton c)) (h0 _)

variable {p : Finset F → ℝ} (hp : IsSubadditiveHeight e p)

include hp

theorem error_nonneg : 0 ≤ e := by
  have h := hp.add_self_le {0}
  rw [hp.singleton, zero_add] at h
  exact (hp.nonneg _).trans h

/-- The value is `0` if no element of the set is different from `0`. -/
theorem eq_zero {S : Finset F} (hS : ∀ a ∈ S, a = 0) : p S = 0 :=
  le_antisymm ((hp.mono fun a ha => Finset.mem_singleton.2 (hS a ha)).trans_eq (hp.singleton 0))
    (hp.nonneg S)

/-- The value does not become smaller if a set is multiplied by a set with an element different from
`0`. -/
theorem le_mul {S : Finset F} (hS : ∃ a ∈ S, a ≠ 0) (T : Finset F) : p T ≤ p (S * T) := by
  obtain ⟨a, ha, ha0⟩ := hS
  calc
    p T = p ({a⁻¹} * ({a} * T)) := by
      rw [← mul_assoc, Finset.singleton_mul_singleton, inv_mul_cancel₀ ha0, Finset.singleton_one,
        one_mul]
    _ ≤ p {a⁻¹} + p ({a} * T) := hp.mul_le _ _
    _ = p ({a} * T) := by rw [hp.singleton, zero_add]
    _ ≤ p (S * T) := hp.mono (Finset.mul_subset_mul_right (Finset.singleton_subset_iff.2 ha))

theorem singleton_mul {c : F} (hc : c ≠ 0) (T : Finset F) : p ({c} * T) = p T :=
  le_antisymm ((hp.mul_le _ _).trans_eq (by rw [hp.singleton, zero_add]))
    (hp.le_mul ⟨c, Finset.mem_singleton_self c, hc⟩ T)

theorem pow_le (S : Finset F) (k : ℕ) : p (S ^ k) ≤ k * p S := by
  induction k with
  | zero => rw [pow_zero, ← Finset.singleton_one, hp.singleton, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [hp.mul_le (S ^ k) S]

theorem sums_le (S : Finset F) (r : ℕ) : p (sums r S) ≤ p S + r * e := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sums_succ]
    push_cast
    linarith [hp.add_self_le (sums r S)]

/-- A subadditive height that is additive for the products of sets with elements different from `0`
gives a global height: the height of a tuple `x ≠ 0` is the value at the set of its entries. -/
noncomputable def toGVFHeight (h : ∀ S T : Finset F, (∃ a ∈ S, a ≠ 0) → (∃ a ∈ T, a ≠ 0) →
    p (S * T) = p S + p T) : GVFHeight e F :=
  .ofNonzero (fun x => p (Finset.univ.image x))
    (fun x _ => hp.nonneg _)
    (by
      rw [show Finset.univ.image ![(1 : F), 1] = {1} by ext a; simp [eq_comm]]
      exact hp.singleton 1)
    (by
      have h1 : ({0, 1} : Finset F) * {0, 1} = {0, 1} := by
        ext a
        simp [Finset.mem_mul, eq_comm]
      have h2 := h {0, 1} {0, 1} ⟨1, by simp⟩ ⟨1, by simp⟩
      rw [h1] at h2
      have h3 : Finset.univ.image ![(1 + 1 : F), 1] ⊆ {0, 1} + {0, 1} := by
        intro a ha
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        fin_cases i
        · exact Finset.add_mem_add (by simp) (by simp)
        · exact Finset.mem_add.2 ⟨0, by simp, 1, by simp, by simp⟩
      linarith [hp.mono h3, hp.add_self_le {0, 1}])
    (fun σ x _ => by rw [← Finset.image_image, Finset.image_univ_equiv])
    (fun {n m} x y hx hy => by
      rw [← h]
      · congr 1
        ext a
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_mul, segre]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
          exact ⟨finProdFinEquiv (i, j), by simp⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        exact ⟨x i, by simp, hi⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
        exact ⟨y i, by simp, hi⟩)
    (fun x y _ => hp.mono fun a ha => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_image.2 ⟨i.castSucc, by simp, by simp⟩)
    (fun {n} x y _ _ _ => by
      refine (hp.mono fun a ha => ?_).trans (hp.add_self_le _)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.add_mem_add (Finset.mem_image.2 ⟨Fin.castAdd n i, by simp, by simp⟩)
        (Finset.mem_image.2 ⟨Fin.natAdd n i, by simp, Fin.append_right x y i⟩))
    (fun x _ => by
      rw [show Finset.univ.image ![x] = {x} by ext a; simp [eq_comm]]
      exact hp.singleton x)

theorem toGVFHeight_toFun (h : ∀ S T : Finset F, (∃ a ∈ S, a ≠ 0) → (∃ a ∈ T, a ≠ 0) →
    p (S * T) = p S + p T) {n : ℕ} {x : Fin n → F} (hx : x ≠ 0) :
    (hp.toGVFHeight h).toFun x = p (Finset.univ.image x) := ite_eq_right hx

end IsSubadditiveHeight

/-! ### The height of a finite set -/

namespace GVFHeight

variable (H : GVFHeight e K)

/-- The height of a finite set `S`: the height of the tuple of its elements, or `0` if all elements
of `S` are `0`. -/
noncomputable def setHeight (S : Finset K) : ℝ := max 0 (H.height fun a : S => (a : K))

omit [DecidableEq K] in
/-- The height of a finite set can be computed with every tuple whose entries are the elements of
the set, in any order and with repetitions. -/
theorem setHeight_eq {ι : Type*} [Finite ι] {S : Finset K} {x : ι → K}
    (h : ∀ a, a ∈ S ↔ ∃ i, x i = a) : H.setHeight S = max 0 (H.height x) := by
  have hf : Function.Surjective fun i => (⟨x i, (h _).2 ⟨i, rfl⟩⟩ : S) := fun ⟨a, ha⟩ =>
    let ⟨i, hi⟩ := (h a).1 ha
    ⟨i, Subtype.ext hi⟩
  rw [setHeight, ← H.height_comp_of_surjective hf]
  rfl

/-- The height of a tuple `x ≠ 0` is the height of the set of its entries. -/
theorem setHeight_image {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    H.setHeight (Finset.univ.image x) = H.toFun x := by
  rw [H.setHeight_eq (x := x) (by simp), max_eq_right (H.height_nonneg hx), height_fin]

/-- The height is additive for the products of finite sets with elements different from `0`. -/
theorem setHeight_mul {S T : Finset K} (hS : ∃ a ∈ S, a ≠ 0) (hT : ∃ a ∈ T, a ≠ 0) :
    H.setHeight (S * T) = H.setHeight S + H.setHeight T := by
  have h0 {S : Finset K} (hS : ∃ a ∈ S, a ≠ 0) : (fun a : S => (a : K)) ≠ 0 :=
    let ⟨a, ha, ha0⟩ := hS
    Function.ne_iff.2 ⟨⟨a, ha⟩, ha0⟩
  rw [H.setHeight_eq (x := fun q : S × T => (q.1 : K) * q.2) (by simp [Finset.mem_mul]),
    H.height_prod (h0 hS) (h0 hT), setHeight, setHeight, max_eq_right (H.height_nonneg (h0 hS)),
    max_eq_right (H.height_nonneg (h0 hT)),
    max_eq_right (add_nonneg (H.height_nonneg (h0 hS)) (H.height_nonneg (h0 hT)))]

/-- The height of finite subsets of `K` is a subadditive height. -/
theorem isSubadditiveHeight : IsSubadditiveHeight e H.setHeight := by
  have mono {S T : Finset K} (h : S ⊆ T) : H.setHeight S ≤ H.setHeight T :=
    max_le_max_left 0 (H.height_comp_le (fun a : S => (⟨a, h a.2⟩ : T)) fun a : T => (a : K))
  have singleton (c : K) : H.setHeight {c} = 0 := by
    rw [H.setHeight_eq (x := fun _ : Unit => c) (by simp [eq_comm])]
    by_cases hc : c = 0
    · rw [show (fun _ : Unit => c) = 0 from funext fun _ => hc, height_zero]
      norm_num
    · rw [H.height_of_unique hc, max_self]
  refine ⟨fun S => le_max_left _ _, mono, fun S T => ?_, fun S => ?_, singleton⟩
  · by_cases h : (∃ a ∈ S, a ≠ 0) ∧ ∃ a ∈ T, a ≠ 0
    · exact (H.setHeight_mul h.1 h.2).le
    · have h1 : S * T ⊆ {0} := by
        intro a ha
        obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.1 ha
        rw [Finset.mem_singleton]
        by_contra h2
        exact h ⟨⟨b, hb, left_ne_zero_of_mul h2⟩, ⟨c, hc, right_ne_zero_of_mul h2⟩⟩
      exact ((mono h1).trans_eq (singleton 0)).trans
        (add_nonneg (le_max_left _ _) (le_max_left _ _))
  · rw [H.setHeight_eq (x := fun q : S × S => (q.1 : K) + q.2) (by simp [Finset.mem_add])]
    refine max_le (add_nonneg (le_max_left _ _) H.error_nonneg) ?_
    refine (H.height_add_le (fun q : S × S => (q.1 : K)) fun q => q.2).trans ?_
    have h := H.height_comp_le (Sum.elim Prod.fst Prod.snd : (S × S) ⊕ (S × S) → S)
      fun a : S => (a : K)
    rw [Sum.comp_elim] at h
    exact add_le_add_left (h.trans (le_max_right _ _)) e

/-- The height of `S ^ k` is `k` times the height of `S`. -/
theorem setHeight_pow (S : Finset K) (k : ℕ) : H.setHeight (S ^ k) = k * H.setHeight S := by
  by_cases hS : ∃ a ∈ S, a ≠ 0
  · induction k with
    | zero =>
      rw [pow_zero, ← Finset.singleton_one, H.isSubadditiveHeight.singleton, Nat.cast_zero,
        zero_mul]
    | succ k ih =>
      rw [pow_succ, H.setHeight_mul (exists_mem_pow_ne_zero hS k) hS, ih]
      push_cast
      ring
  · push Not at hS
    refine le_antisymm (H.isSubadditiveHeight.pow_le S k) ?_
    rw [H.isSubadditiveHeight.eq_zero hS, mul_zero]
    exact H.isSubadditiveHeight.nonneg _

end GVFHeight

end P0102
