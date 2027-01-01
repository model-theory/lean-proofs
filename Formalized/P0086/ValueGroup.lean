module

public import Formalized.Common.Forking
public import Formalized.Common.HahnField.Defs
public import Formalized.Common.RingTerm
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Formalized.Common.FiniteArrays
import Formalized.Common.HahnValuation
import Formalized.Common.NTP2
import Formalized.Common.ValuedFieldEmbedding
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# P0086: the value groups of an NTP₂ field of characteristic `p` are `p`-divisible

Let `K` be an infinite field of characteristic `p`, and let `℘(K)` be the additive group of all
elements `z ^ p - z` of `K`. We show: if the theory of the field `K`, in the language of rings, is
NTP₂, then the quotient `K / ℘(K)` is finite. It follows that the value group of every valuation of
`K` is `p`-divisible. In particular, if the theory of the field `F⟦Γ⟧` of Hahn series is NTP₂, for a
field `F` of characteristic `p` and an ordered abelian group `Γ`, then `p Γ = Γ`.

## Main results

* `P0086.finite_quotient_artinSchreierGroup_of_isNTP2`: if the theory of an infinite field `K` of
  characteristic `p` is NTP₂, then `K / ℘(K)` is finite.
* `P0086.exists_valuation_pow_eq_of_isNTP2` and `P0086.exists_valueGroup_pow_eq_of_isNTP2`: if the
  theory of a field `K` of characteristic `p` is NTP₂, then for every valuation of `K` every element
  of the value group is a `p`-th power. Here the value group is written multiplicatively.
* `P0086.exists_nsmul_eq_of_isNTP2`: if the theory of the field `F⟦Γ⟧` is NTP₂, then for every `γ`
  in `Γ` there is a `δ` with `p δ = γ`.
* `P0086.exists_nsmul_eq_of_isNTP2_hahnSeriesTheory`: the same for the theory
  `HahnField.hahnSeriesTheory Γ F` of the valued field `F⟦Γ⟧`. This follows from the statement for
  the field, because the theory of the field is NTP₂ if the theory of the valued field is NTP₂
  (`HahnField.isNTP2_hahnSeries_of_hahnSeriesTheory`).
* `P0086.not_isNTP2_hahnSeries_int`: for example, the theory of the field `F⟦ℤ⟧` of formal Laurent
  series is not NTP₂.

These results are due to A. Chernikov, I. Kaplan and P. Simon (*Groups and fields with NTP₂*, Proc.
Amer. Math. Soc. 143 (2015), 395–406, arXiv:1212.6213v2, Theorem 3.1 and Proposition 3.2). They
state the first one in the form that an infinite NTP₂ field of characteristic `p` has only finitely
many Artin–Schreier extensions. The proof below does not use their paper.

## The proof

We write `x ≡ y` if `x - y` lies in `℘(K)`. Then `y ^ p ≡ y` for all `y`.

* **Systems of congruences** (`P0086.exists_forall_exists_mul_sub_mem`). Let `K` be infinite. Then
  for every `n` there are `a 0, …, a (n - 1)` in `K` such that all systems of congruences
  `a i * x ≡ b i`, for `i < n`, have a solution `x`. To see this, take elements
  `s 0, …, s (n - 1)` of `K` that are linearly independent over the field with `p` elements, and put
  `a i = s i ^ p ^ (n - 1)`. For a tuple `z` in `K ^ n` let `g z` be the polynomial
  `∑ j, z j * X ^ p ^ j`. It defines an additive map on `K`. So, if it vanishes at all `s i`, then
  it has at least `p ^ n` zeros, and `z = 0` because the degree is less than `p ^ n`. Hence the
  linear map from `K ^ n` to `K ^ n` that sends `z` to the values of `g z` at the `s i` is
  injective, and so it is surjective. Given `b`, choose `z` such that the value of `g z` at `s i` is
  `b i` for all `i`. Then `x = ∑ j, z j ^ p ^ (n - 1 - j)` is a solution, since
  `a i * x = ∑ j, (z j * s i ^ p ^ j) ^ p ^ (n - 1 - j) ≡ ∑ j, z j * s i ^ p ^ j = b i`.
* Suppose that `K / ℘(K)` is infinite, and let `b 0, b 1, …` be elements in different classes. For
  every `n` take the elements `a 0, …, a (n - 1)` from the first step. In the array of the formulas
  `a i * x ≡ b j`, for `i, j < n`, any two formulas in one row `i` are inconsistent, but every
  choice of one formula in each row is consistent. So the formula `y * x ≡ w` in the variables `x`
  and `y, w` has the tree property of the second kind.
* If the value of `s` is not a `p`-th power, and if this value is less than `1`, then the elements
  `s ^ (-(p j + 1))` for `j ∈ ℕ` are in different classes modulo `℘(K)`. Indeed, the value of the
  difference of two of them is the larger one of their values. This is not a `p`-th power, but the
  value of `z ^ p - z` is a `p`-th power if it is greater than `1`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language HahnField Polynomial TauCeti
open scoped HahnSeries WithZero

namespace P0086

/-! ### The additive group of the elements `z ^ p - z` -/

section ArtinSchreier

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The additive group `℘(K)` of all elements `z ^ p - z` of a field `K` of characteristic `p`. -/
def artinSchreierGroup : AddSubgroup K :=
  ((frobenius K p : K →+ K) - AddMonoidHom.id K).range

variable {K p}

theorem mem_artinSchreierGroup_iff {x : K} :
    x ∈ artinSchreierGroup K p ↔ ∃ z, z ^ p - z = x := Iff.rfl

/-- The elements `z ^ p ^ m` and `z` are in the same class modulo the group of the elements
`y ^ p - y`. -/
theorem pow_pow_sub_self_mem_artinSchreierGroup (z : K) (m : ℕ) :
    z ^ p ^ m - z ∈ artinSchreierGroup K p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (z ^ p ^ m) ^ p - z ^ p ^ m ∈ artinSchreierGroup K p := ⟨_, rfl⟩
    simpa [← pow_mul, ← pow_succ] using add_mem h ih

variable (K p)

omit [CharP K p] in
/-- An infinite field of characteristic `p` contains `n` elements that are linearly independent over
the field with `p` elements, for every `n`. -/
theorem exists_linearIndependent_zmod [Infinite K] [Algebra (ZMod p) K] (n : ℕ) :
    ∃ s : Fin n → K, LinearIndependent (ZMod p) s := by
  let B := Module.Basis.ofVectorSpace (ZMod p) K
  have : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod p) K) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have := Module.Finite.of_basis B
    exact not_finite_iff_infinite.2 ‹Infinite K› (Module.finite_of_finite (ZMod p))
  exact ⟨_, B.linearIndependent.comp _
    ((Infinite.natEmbedding _).injective.comp (Fin.val_injective (n := n)))⟩

/-- **Systems of congruences.** Let `K` be an infinite field of characteristic `p`. Then for every
`n` there are elements `a 0, …, a (n - 1)` of `K` such that for all `b 0, …, b (n - 1)` in `K` the
system of congruences `a i * x ≡ b i` modulo the group of the elements `z ^ p - z` has a
solution `x`. -/
theorem exists_forall_exists_mul_sub_mem [Infinite K] (n : ℕ) :
    ∃ a : Fin n → K, ∀ b : Fin n → K, ∃ x, ∀ i, a i * x - b i ∈ artinSchreierGroup K p := by
  have hp := (Fact.out : p.Prime)
  let := ZMod.algebra K p
  obtain ⟨s, hs⟩ := exists_linearIndependent_zmod K p n
  -- the map that sends `z` to the values of the polynomial `∑ j, z j * X ^ p ^ j` at the `s i`
  let g : (Fin n → K) →ₗ[K] (Fin n → K) :=
    Matrix.mulVecLin (Matrix.of fun i j : Fin n => s i ^ p ^ (j : ℕ))
  have hg (z : Fin n → K) (i : Fin n) : g z i = ∑ j, z j * s i ^ p ^ (j : ℕ) := by
    simp [g, Matrix.mulVec, dotProduct, mul_comm]
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun z hz => ?_
    -- the polynomial vanishes on the span of the elements `s i`, which has `p ^ n` elements
    have h₀ : ∑ j : Fin n, C (z j) * X ^ p ^ (j : ℕ) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hs.fintypeLinearCombination_injective
        (fun c => ?_) ?_
      · have h (j : Fin n) : (Fintype.linearCombination (ZMod p) s c) ^ p ^ (j : ℕ) =
            ∑ i, c i • s i ^ p ^ (j : ℕ) := by
          rw [Fintype.linearCombination_apply, sum_pow_char_pow]
          exact Finset.sum_congr rfl fun i _ => ZMod.map_smul (iterateFrobenius K p j) _ _
        have hz' (i : Fin n) : ∑ j, z j * s i ^ p ^ (j : ℕ) = 0 :=
          (hg z i).symm.trans (congrFun hz i)
        simp_rw [eval_finsetSum, eval_C_mul, eval_X_pow, h, Finset.mul_sum, mul_smul_comm]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum, hz', smul_zero, Finset.sum_const_zero]
      · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        refine (natDegree_sum_le_of_forall_le (n := p ^ n - 1) _ _ fun j _ =>
          (natDegree_C_mul_X_pow_le _ _).trans ?_).trans_lt (Nat.sub_one_lt (pow_pos hp.pos n).ne')
        exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right hp.one_lt j.2)
    funext j
    have := congrArg (fun f : K[X] => f.coeff (p ^ (j : ℕ))) h₀
    simpa [coeff_X_pow, (Nat.pow_right_injective hp.two_le).eq_iff, Fin.val_inj] using this
  refine ⟨fun i => s i ^ p ^ (n - 1), fun b => ?_⟩
  obtain ⟨z, rfl⟩ := g.injective_iff_surjective.1 hinj b
  refine ⟨∑ j, z j ^ p ^ (n - 1 - j), fun i => ?_⟩
  rw [hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  convert pow_pow_sub_self_mem_artinSchreierGroup (p := p) (z j * s i ^ p ^ (j : ℕ)) (n - 1 - j)
    using 2
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (by omega), mul_comm]

/-! ### The tree property of the second kind -/

/-- The formula `∃ z, z ^ p + w = y * x + z` in the variables `x` and `y, w`. In a field of
characteristic `p` it says that the element `y * x - w` has the form `z ^ p - z`
(`P0086.realize_artinSchreierFormula`). -/
def artinSchreierFormula : Language.ring.Formula (Fin 1 ⊕ Fin 2) :=
  ∃' ((Ring.termPow (&0) p + .var (.inl (.inr 1))) ='
    (.var (.inl (.inr 0)) * .var (.inl (.inl 0)) + &0))

variable {K p}

theorem realize_artinSchreierFormula [Ring.CompatibleRing K] {x : Fin 1 → K} {a b : K} :
    (artinSchreierFormula p).Realize (Sum.elim x ![a, b]) ↔
      a * x 0 - b ∈ artinSchreierGroup K p := by
  simp only [artinSchreierFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, mem_artinSchreierGroup_iff]
  refine exists_congr fun z => ?_
  have : z ^ p + b = a * x 0 + z ↔ z ^ p - z = a * x 0 - b :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  simpa [Fin.snoc] using this

/-- **Finitely many Artin–Schreier extensions.** Let `K` be an infinite field of characteristic `p`.
If the theory of the field `K`, in the language of rings, is NTP₂, then the quotient of `K` by the
additive group of the elements `z ^ p - z` is finite.

This is a theorem of Chernikov, Kaplan and Simon. -/
theorem finite_quotient_artinSchreierGroup_of_isNTP2 [Infinite K] [Ring.CompatibleRing K]
    (hK : (Language.ring.completeTheory K).IsNTP2) : Finite (K ⧸ artinSchreierGroup K p) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let f := Infinite.natEmbedding (K ⧸ artinSchreierGroup K p)
  choose b hb using fun j => QuotientAddGroup.mk_surjective (f j)
  refine hK _ _ (artinSchreierFormula p)
    (Theory.hasTreePropertyTwo_of_forall_exists_isArray (k := 2) fun m => ?_)
  obtain ⟨a, ha⟩ := exists_forall_exists_mul_sub_mem K p m
  refine ⟨K, inferInstance, inferInstance, inferInstance, fun i j => ![a i, b j], fun i t ht => ?_,
    fun g => ?_⟩
  · -- two formulas in one row
    rintro ⟨x, hx⟩
    obtain ⟨j, l, hjl, rfl⟩ := Finset.card_eq_two.1 ht
    have hj := realize_artinSchreierFormula.1 (hx j (by simp))
    have hl := realize_artinSchreierFormula.1 (hx l (by simp))
    refine hjl (Fin.ext (f.injective ?_))
    rw [← hb, ← hb, QuotientAddGroup.eq]
    convert (artinSchreierGroup K p).sub_mem hj hl using 1
    ring
  · -- a choice of one formula in each row
    obtain ⟨x, hx⟩ := ha fun i => b (g i)
    exact ⟨fun _ => x, fun i => realize_artinSchreierFormula.2 (hx i)⟩

/-! ### The value group -/

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- If `v s < 1`, and if `v s` is not the `p`-th power of a value, then the elements
`s ^ (-(p * j + 1))` for `j ∈ ℕ` are in different classes modulo the group of the elements
`z ^ p - z`. -/
theorem sub_notMem_artinSchreierGroup {s : K} (hs : s ≠ 0) (hs₁ : v s < 1)
    (h : ∀ y, v y ^ p ≠ v s) {j l : ℕ} (hjl : j < l) :
    (s ^ (p * l + 1))⁻¹ - (s ^ (p * j + 1))⁻¹ ∉ artinSchreierGroup K p := by
  have hp := (Fact.out : p.Prime)
  have hs₀ : 0 < v s := v.pos_iff.2 hs
  rw [mem_artinSchreierGroup_iff]
  rintro ⟨z, hz⟩
  -- the value of the difference
  have hlt : p * j + 1 < p * l + 1 := by
    have := (Nat.mul_lt_mul_left hp.pos).2 hjl
    omega
  have h₁ : v (z ^ p - z) = (v s ^ (p * l + 1))⁻¹ := by
    rw [hz, v.map_sub_eq_of_lt_left, map_inv₀, map_pow]
    rw [map_inv₀, map_inv₀, map_pow, map_pow]
    exact (inv_lt_inv₀ (pow_pos hs₀ _) (pow_pos hs₀ _)).2 (pow_lt_pow_right_of_lt_one₀ hs₀ hs₁ hlt)
  have h₂ : 1 < v (z ^ p - z) := by
    rw [h₁]
    exact (one_lt_inv₀ (pow_pos hs₀ _)).2 (pow_lt_one₀ zero_le hs₁ (Nat.succ_ne_zero _))
  -- the value of `z`
  have h₃ : 1 < v z := by
    by_contra! hle
    refine h₂.not_ge ((v.map_sub _ _).trans (max_le ?_ hle))
    rw [map_pow]
    exact pow_le_one₀ zero_le hle
  have h₄ : v z ^ p = (v s ^ (p * l + 1))⁻¹ := by
    rw [← h₁, v.map_sub_eq_of_lt_left, map_pow]
    rw [map_pow]
    exact lt_self_pow₀ h₃ hp.one_lt
  refine h (z * s ^ l)⁻¹ ?_
  rw [map_inv₀, map_mul, map_pow, inv_pow, mul_pow, h₄, ← pow_mul, mul_comm l p, pow_succ]
  field_simp

/-- **The value group is `p`-divisible.** Let `K` be a field of characteristic `p` such that the
theory of the field `K`, in the language of rings, is NTP₂. Then for every valuation `v` of `K`
every value is the `p`-th power of a value. (The values are written multiplicatively.) -/
theorem exists_valuation_pow_eq_of_isNTP2 [Ring.CompatibleRing K]
    (hK : (Language.ring.completeTheory K).IsNTP2) (x : K) : ∃ y, v y ^ p = v x := by
  have hp := (Fact.out : p.Prime)
  by_contra! H
  -- we may assume that `v x < 1`
  obtain ⟨s, hs, hs₁, h⟩ : ∃ s : K, s ≠ 0 ∧ v s < 1 ∧ ∀ y, v y ^ p ≠ v s := by
    have hx : x ≠ 0 := by
      rintro rfl
      exact H 0 (by simp [hp.ne_zero])
    rcases lt_trichotomy (v x) 1 with hx₁ | hx₁ | hx₁
    · exact ⟨x, hx, hx₁, H⟩
    · exact (H 1 (by simp [hx₁])).elim
    · refine ⟨x⁻¹, inv_ne_zero hx, (v.one_lt_val_iff hx).1 hx₁, fun y hy => H y⁻¹ ?_⟩
      rw [map_inv₀, inv_pow, hy, map_inv₀, inv_inv]
  have : Infinite K := .of_injective (fun n : ℕ => s ^ n) fun m n hmn =>
    (pow_right_strictAnti₀ (v.pos_iff.2 hs) hs₁).injective (by simpa using congrArg v hmn)
  -- two of the elements `s ^ (-(p * j + 1))` are in the same class
  have := finite_quotient_artinSchreierGroup_of_isNTP2 (p := p) hK
  obtain ⟨j, l, hjl, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun j : ℕ => QuotientAddGroup.mk (s := artinSchreierGroup K p) (s ^ (p * j + 1))⁻¹
  wlog hlt : j < l generalizing j l
  · exact this l j hjl.symm he.symm (hjl.lt_or_gt.resolve_left hlt)
  refine sub_notMem_artinSchreierGroup v hs hs₁ h hlt ?_
  rw [QuotientAddGroup.eq] at he
  convert he using 1
  ring

/-- **The value group is `p`-divisible**, for a valuation that is given by its valuation ring `V`.
Let `K` be a field of characteristic `p` such that the theory of the field `K` is NTP₂. Then every
element of the value group of `V` is a `p`-th power. (The value group is written multiplicatively
and with an additional element `0`.) -/
theorem exists_valueGroup_pow_eq_of_isNTP2 [Ring.CompatibleRing K]
    (hK : (Language.ring.completeTheory K).IsNTP2) (V : ValuationSubring K) (γ : V.ValueGroup) :
    ∃ δ, δ ^ p = γ := by
  obtain ⟨x, rfl⟩ := V.valuation_surjective γ
  obtain ⟨y, hy⟩ := exists_valuation_pow_eq_of_isNTP2 (p := p) V.valuation hK x
  exact ⟨_, hy⟩

end Valuation

end ArtinSchreier

/-! ### Hahn series -/

section Hahn

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {F : Type*} [Field F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- **If the field `F⟦Γ⟧` is NTP₂, then `Γ` is `p`-divisible.** Let `F` be a field of characteristic
`p`, and let `Γ` be an ordered abelian group. If the theory of the field `F⟦Γ⟧` of Hahn series, in
the language of rings, is NTP₂, then every element of `Γ` is divisible by `p`. -/
theorem exists_nsmul_eq_of_isNTP2 [Ring.CompatibleRing F⟦Γ⟧]
    (h : (Language.ring.completeTheory F⟦Γ⟧).IsNTP2) (γ : Γ) : ∃ δ, p • δ = γ := by
  obtain ⟨y, hy⟩ := exists_valuation_pow_eq_of_isNTP2 (p := p) (HahnSeries.valuation Γ F) h
    (HahnSeries.single γ 1)
  have hy₀ : y ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero,
      HahnSeries.valuation_single _ one_ne_zero] at hy
    exact WithZero.exp_ne_zero hy.symm
  rw [HahnSeries.valuation_single _ one_ne_zero, HahnSeries.valuation_eq_exp_neg_order hy₀,
    ← WithZero.exp_nsmul, WithZero.exp_inj, smul_neg, neg_inj] at hy
  exact ⟨_, hy⟩

/-- **If the valued field `F⟦Γ⟧` is NTP₂, then `Γ` is `p`-divisible.** Let `F` be a field of
characteristic `p`, and let `Γ` be an ordered abelian group. If the theory of the valued field
`F⟦Γ⟧` of Hahn series is NTP₂, then every element of `Γ` is divisible by `p`. -/
theorem exists_nsmul_eq_of_isNTP2_hahnSeriesTheory (h : (hahnSeriesTheory Γ F).IsNTP2) (γ : Γ) :
    ∃ δ, p • δ = γ := by
  let := Ring.compatibleRingOfRing F⟦Γ⟧
  exact exists_nsmul_eq_of_isNTP2 p (isNTP2_hahnSeries_of_hahnSeriesTheory h) γ

include p in
/-- For example, let `F` be a field of characteristic `p`. Then the theory of the field `F⟦ℤ⟧` of
formal Laurent series, in the language of rings, is not NTP₂. -/
theorem not_isNTP2_hahnSeries_int [Ring.CompatibleRing F⟦ℤ⟧] :
    ¬ (Language.ring.completeTheory F⟦ℤ⟧).IsNTP2 := fun h => by
  obtain ⟨n, hn⟩ := exists_nsmul_eq_of_isNTP2 p h 1
  rw [nsmul_eq_mul] at hn
  exact (Fact.out : p.Prime).ne_one
    (Nat.cast_eq_one.1 (Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) hn))

end Hahn

end P0086
