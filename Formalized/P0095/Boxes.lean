module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# P0095: boxes of polynomials

The random variables in the proof of the cutting theorem are values of random polynomials. Let `τ`
be a finite family of elements of a field `K` of characteristic zero. The box with the degree bounds
`m` and the width `n` consists of all polynomials whose degree in the variable `j` is less than
`m j` and whose coefficients are natural numbers less than `n`. We evaluate a uniformly distributed
element of the box at the point `τ`.

* `P0095.Cycle.AlmostInvariant`: the distribution of a random variable changes by at most `ε` under
  the translation by `k`.
* `P0095.Cycle.card_value_eq_mul_le`: a random element of a box of width `n` takes each value with
  probability at most `1 / n`.
* `P0095.Cycle.values`: the values of all polynomials with integer coefficients and given degree
  bounds.
* `P0095.Cycle.eventually_almostInvariant`: the distribution of the values in a box is almost
  invariant under the translation by the value of a polynomial with the same degree bounds, if its
  coefficients are much smaller than the width of the box.
* `P0095.Cycle.exists_division`: division with remainder by the polynomial `X ^ d + c`.
-/

@[expose] public section

open Finset Filter

open scoped BigOperators

namespace P0095.Cycle

/-! ### Almost invariant distributions -/

section AlmostInvariant

variable {α K : Type*}

/-- Let `ω` be uniformly distributed on the finite set `W`. The distribution of the random variable
`X ω` changes by at most `ε` under the translation by `k`. -/
def AlmostInvariant [Add K] (W : Finset α) (X : α → K) (k : K) (ε : ℝ) : Prop :=
  ∀ f : K → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → |𝔼 ω ∈ W, f (X ω + k) - 𝔼 ω ∈ W, f (X ω)| ≤ ε

variable {W J : Finset α} {X : α → K} {k k' : K} {ε ε' : ℝ}

theorem AlmostInvariant.mono [Add K] (h : AlmostInvariant W X k ε) (hε : ε ≤ ε') :
    AlmostInvariant W X k ε' :=
  fun f hf => (h f hf).trans hε

theorem AlmostInvariant.zero [AddMonoid K] (hε : 0 ≤ ε) : AlmostInvariant W X 0 ε :=
  fun f _ => by simpa using hε

theorem AlmostInvariant.add [AddSemigroup K] (h : AlmostInvariant W X k ε)
    (h' : AlmostInvariant W X k' ε') : AlmostInvariant W X (k + k') (ε + ε') := by
  intro f hf
  have h₁ := h (fun v => f (v + k')) fun v => hf _
  have h₂ := h' f hf
  simp only [add_assoc] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem AlmostInvariant.neg [AddGroup K] (h : AlmostInvariant W X k ε) :
    AlmostInvariant W X (-k) ε := by
  intro f hf
  have h₁ := h (fun v => f (v + -k)) fun v => hf _
  simp only [add_assoc, add_neg_cancel, add_zero] at h₁
  rwa [abs_sub_comm]

theorem AlmostInvariant.sum [AddCommMonoid K] {ι : Type*} (s : Finset ι) {k : ι → K} {ε : ι → ℝ}
    (h : ∀ i ∈ s, AlmostInvariant W X (k i) (ε i)) :
    AlmostInvariant W X (∑ i ∈ s, k i) (∑ i ∈ s, ε i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AlmostInvariant.zero le_rfl
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem AlmostInvariant.nsmul [AddCommMonoid K] (h : AlmostInvariant W X k ε) (n : ℕ) :
    AlmostInvariant W X (n • k) (n * ε) := by
  simpa using AlmostInvariant.sum (range n) (k := fun _ => k) (ε := fun _ => ε) fun _ _ => h

/-- If the distribution of `X` is almost invariant under all values of `c * Y`, where `Y` is
independent of `X`, then `X + c * Y` has almost the same distribution as `X`. -/
theorem abs_expect_product_sub_le [Mul K] [Add K] {β : Type*} {J : Finset β} {Y : β → K}
    (hJ : J.Nonempty) {c : K} (h : ∀ j ∈ J, AlmostInvariant W X (Y j * c) ε) {f : K → ℝ}
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |𝔼 ω ∈ W ×ˢ J, f (X ω.1 + Y ω.2 * c) - 𝔼 ω ∈ W, f (X ω)| ≤ ε := by
  rw [expect_product, expect_comm, ← expect_const hJ (𝔼 ω ∈ W, f (X ω)), ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le hJ fun j hj => h j hj f hf)

/-- If the distributions of `X` and `Y` are almost invariant under the translations by `k` and `l`,
and `X` and `Y` are independent, then the distribution of `X + c * Y` is almost invariant under the
translation by `k + c * l`. -/
theorem abs_expect_product_sub_le' [Semiring K] {β : Type*} {J : Finset β} {Y : β → K} {l : K}
    (hW : W.Nonempty) (hJ : J.Nonempty) (h : AlmostInvariant W X k ε)
    (h' : AlmostInvariant J Y l ε') (c : K) {f : K → ℝ} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |𝔼 ω ∈ W ×ˢ J, f (X ω.1 + Y ω.2 * c + (k + l * c)) -
      𝔼 ω ∈ W ×ˢ J, f (X ω.1 + Y ω.2 * c)| ≤ ε + ε' := by
  have h₁ : |𝔼 ω ∈ W ×ˢ J, f (X ω.1 + Y ω.2 * c + (k + l * c)) -
      𝔼 ω ∈ W ×ˢ J, f (X ω.1 + Y ω.2 * c + l * c)| ≤ ε := by
    have swap : ∀ F : α × β → ℝ, 𝔼 ω ∈ W ×ˢ J, F ω = 𝔼 j ∈ J, 𝔼 w ∈ W, F (w, j) :=
      fun F => by rw [expect_product, expect_comm]
    rw [swap, swap, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le hJ fun j _ => ?_)
    refine le_trans (le_of_eq ?_) (h (fun v => f (v + (Y j * c + l * c))) fun v => hf _)
    have h₂ : ∀ w, X w + Y j * c + (k + l * c) = X w + k + (Y j * c + l * c) := fun w => by abel
    simp only [h₂, add_assoc]
  have h₂ : |𝔼 ω ∈ W ×ˢ J, f (X ω.1 + Y ω.2 * c + l * c) -
      𝔼 ω ∈ W ×ˢ J, f (X ω.1 + Y ω.2 * c)| ≤ ε' := by
    rw [expect_product, expect_product, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le hW fun w _ => ?_)
    refine le_trans (le_of_eq ?_) (h' (fun v => f (X w + v * c)) fun v => hf _)
    simp only [add_mul, add_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end AlmostInvariant

/-! ### Boxes -/

section Box

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The exponents of the monomials whose degree in the variable `j` is less than `m j`. -/
def exponents (m : ι → ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun j => range (m j)

/-- Membership in the set of exponents. -/
theorem mem_exponents {m e : ι → ℕ} : e ∈ exponents m ↔ ∀ j, e j < m j := by
  simp [exponents]

/-- The value of the monomial with exponents `e` at the point `τ`. -/
def monomialValue (τ : ι → K) (e : ι → ℕ) : K := ∏ j, τ j ^ e j

/-- The value at the point `τ` of the polynomial with the coefficients `c`. The coefficients are
natural numbers. -/
def value (τ : ι → K) (c : (ι → ℕ) →₀ ℕ) : K := c.sum fun e a => (a : K) * monomialValue τ e

/-- The box with the degree bounds `m` and the width `n`: the set of all polynomials whose degree in
the variable `j` is less than `m j`, for all `j`, and whose coefficients are less than `n`. -/
noncomputable def box (m : ι → ℕ) (n : ℕ) : Finset ((ι → ℕ) →₀ ℕ) :=
  (exponents m).finsupp fun _ => range n

variable {m : ι → ℕ} {n : ℕ} {τ : ι → K}

/-- The value of a polynomial in a box, as a sum over all monomials with the given degree bounds. -/
theorem value_eq_sum {c : (ι → ℕ) →₀ ℕ} (hc : c ∈ box m n) :
    value τ c = ∑ e ∈ exponents m, (c e : K) * monomialValue τ e :=
  Finsupp.sum_of_support_subset _ (mem_finsupp_iff.1 hc).1 _ (by simp)

theorem lt_of_mem_box {c : (ι → ℕ) →₀ ℕ} (hc : c ∈ box m n) {e : ι → ℕ} (he : e ∈ exponents m) :
    c e < n :=
  mem_range.1 ((mem_finsupp_iff.1 hc).2 e he)

theorem box_nonempty (hn : 0 < n) : (box m n).Nonempty :=
  ⟨0, mem_finsupp_iff.2 ⟨by simp, fun e _ => by simpa using hn⟩⟩

omit [DecidableEq ι] in
/-- The value after a change of one coefficient. -/
theorem value_add_single (c : (ι → ℕ) →₀ ℕ) (e : ι → ℕ) (a : ℕ) :
    value τ (c + Finsupp.single e a) = value τ c + a * monomialValue τ e := by
  classical
  rw [value, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_single_index (by simp), value]

/-- To sum over a box, one can first sum over the coefficient of one monomial. -/
theorem sum_box {M : Type*} [AddCommMonoid M] {e : ι → ℕ} (he : e ∈ exponents m)
    (F : ((ι → ℕ) →₀ ℕ) → M) :
    ∑ c ∈ box m n, F c = ∑ c ∈ ((exponents m).erase e).finsupp fun _ => range n,
      ∑ a ∈ range n, F (c + Finsupp.single e a) := by
  classical
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 + Finsupp.single e p.2) (fun c => (c.erase e, c e)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, a⟩ h
    simp only [mem_product, mem_finsupp_iff, box, mem_range] at h ⊢
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have h₄ : c e = 0 := Finsupp.notMem_support_iff.1 fun h => by simpa using h₁ h
    refine ⟨?_, fun e' he' => ?_⟩
    · refine Finsupp.support_add.trans (union_subset (h₁.trans (erase_subset _ _)) ?_)
      exact Finsupp.support_single_subset.trans (by simpa using he)
    · rcases eq_or_ne e' e with rfl | hne
      · simpa [h₄] using h₃
      · simpa [Finsupp.single_apply, hne.symm] using h₂ e' (mem_erase.2 ⟨hne, he'⟩)
  · intro c h
    simp only [mem_product, mem_finsupp_iff, box, mem_range] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨⟨?_, fun e' he' => ?_⟩, h₂ e he⟩
    · rw [Finsupp.support_erase]
      exact erase_subset_erase _ h₁
    · rw [Finsupp.erase_ne (ne_of_mem_erase he')]
      exact h₂ e' (mem_of_mem_erase he')
  · rintro ⟨c, a⟩ h
    simp only [mem_product, mem_finsupp_iff, mem_range] at h
    have h₄ : c e = 0 := Finsupp.notMem_support_iff.1 fun h' => by simpa using h.1.1 h'
    ext e'
    · rcases eq_or_ne e' e with rfl | hne
      · simp [h₄]
      · simp [Finsupp.erase_ne hne]
    · simp [h₄]
  · intro c _
    exact Finsupp.erase_add_single e c
  · intro p _
    rfl

/-- The number of elements of a box is a multiple of its width. -/
theorem card_box {e : ι → ℕ} (he : e ∈ exponents m) :
    #(box m n) = #(((exponents m).erase e).finsupp fun _ => range n) * n := by
  rw [card_eq_sum_ones, sum_box he]
  simp

/-- The distribution of the values of the polynomials in a box is almost invariant under the
translation by the value of a monomial. -/
theorem almostInvariant_monomialValue (hn : 0 < n) {e : ι → ℕ} (he : e ∈ exponents m) :
    AlmostInvariant (box m n) (value τ) (monomialValue τ e) (1 / n) := by
  intro f hf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : (0 : ℝ) < #(box m n) := by exact_mod_cast (box_nonempty (m := m) hn).card_pos
  rw [← expect_sub_distrib, expect_eq_sum_div_card, abs_div, Nat.abs_cast, div_le_div_iff₀ hB hn0,
    one_mul, sum_box he, card_box he]
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ hn0.le
  rw [card_eq_sum_ones]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  have h : ∀ a : ℕ, f (value τ (c + Finsupp.single e a) + monomialValue τ e) -
      f (value τ (c + Finsupp.single e a)) =
      f (value τ c + (a + 1 : ℕ) * monomialValue τ e) - f (value τ c + a * monomialValue τ e) := by
    intro a
    rw [value_add_single]
    push_cast
    ring_nf
  simp only [h]
  rw [sum_range_sub (fun a : ℕ => f (value τ c + a * monomialValue τ e)), abs_le]
  have h₁ := hf (value τ c + n * monomialValue τ e)
  have h₂ := hf (value τ c + (0 : ℕ) * monomialValue τ e)
  constructor <;> linarith

open scoped Classical in
/-- A random polynomial in a box of width `n` takes each value with probability at most `1 / n`. -/
theorem card_value_eq_mul_le [CharZero K] (hm : ∀ j, 0 < m j) (x : K) :
    #{c ∈ box m n | value τ c = x} * n ≤ #(box m n) := by
  have he : (0 : ι → ℕ) ∈ exponents m := mem_exponents.2 hm
  rw [card_box he]
  refine Nat.mul_le_mul_right n ?_
  rw [card_filter, sum_box he, card_eq_sum_ones]
  refine sum_le_sum fun c _ => ?_
  rw [← card_filter, card_le_one]
  intro a ha b hb
  simp only [mem_filter, value_add_single] at ha hb
  have h : (a : K) = b := by
    have h₁ := ha.2.trans hb.2.symm
    simpa [monomialValue] using h₁
  exact_mod_cast h

end Box

/-! ### Values of polynomials with bounded degrees -/

section Values

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {τ : ι → K} {m m' m'' : ι → ℕ}

/-- The values at the point `τ` of all polynomials with integer coefficients whose degree in the
variable `j` is less than `m j`, for all `j`. -/
def values (τ : ι → K) (m : ι → ℕ) : AddSubgroup K :=
  AddSubgroup.closure (monomialValue τ '' {e | ∀ j, e j < m j})

omit [DecidableEq ι] in
theorem monomialValue_mem_values {e : ι → ℕ} (h : ∀ j, e j < m j) :
    monomialValue τ e ∈ values τ m :=
  AddSubgroup.subset_closure ⟨e, h, rfl⟩

omit [DecidableEq ι] in
theorem values_mono (h : ∀ j, m j ≤ m' j) : values τ m ≤ values τ m' :=
  AddSubgroup.closure_mono (Set.image_mono fun _ he j => (he j).trans_le (h j))

omit [DecidableEq ι] in
theorem monomialValue_add (e e' : ι → ℕ) :
    monomialValue τ (e + e') = monomialValue τ e * monomialValue τ e' := by
  simp [monomialValue, pow_add, prod_mul_distrib]

omit [DecidableEq ι] in
/-- The degree of a product in each variable is at most the sum of the degrees of the factors. -/
theorem mul_mem_values {k k' : K} (hk : k ∈ values τ m) (hk' : k' ∈ values τ m')
    (h : ∀ j, m j + m' j ≤ m'' j + 1) : k * k' ∈ values τ m'' := by
  have h₁ : ∀ e : ι → ℕ, (∀ j, e j < m j) → ∀ x ∈ values τ m',
      monomialValue τ e * x ∈ values τ m'' := by
    intro e he
    suffices H : values τ m' ≤ (values τ m'').comap (AddMonoidHom.mulLeft (monomialValue τ e)) from
      fun x hx => H hx
    rw [values, AddSubgroup.closure_le]
    rintro _ ⟨e', he', rfl⟩
    change monomialValue τ e * monomialValue τ e' ∈ values τ m''
    rw [← monomialValue_add]
    refine monomialValue_mem_values fun j => ?_
    have h₁ := he j
    have h₂ := he' j
    have h₃ := h j
    simp only [Pi.add_apply]
    omega
  suffices H : values τ m ≤ (values τ m'').comap (AddMonoidHom.mulRight k') from H hk
  rw [values, AddSubgroup.closure_le]
  rintro _ ⟨e, he, rfl⟩
  exact h₁ e he k' hk'

omit [DecidableEq ι] in
theorem natCast_mem_values (h : ∀ j, 0 < m j) (a : ℕ) : (a : K) ∈ values τ m := by
  have h₁ : monomialValue τ 0 ∈ values τ m := monomialValue_mem_values h
  simpa [monomialValue] using nsmul_mem h₁ a

theorem monomialValue_single (j : ι) (d : ℕ) : monomialValue τ (Pi.single j d) = τ j ^ d := by
  rw [monomialValue, prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem apply_mem_values (h : ∀ j, 2 ≤ m j) (j : ι) : τ j ∈ values τ m := by
  have h₁ : monomialValue τ (Pi.single j 1) ∈ values τ m := monomialValue_mem_values fun i => by
    have := h i
    rcases eq_or_ne i j with rfl | hi
    · simp; omega
    · simp [hi]; omega
  simpa [monomialValue_single] using h₁

omit [DecidableEq ι] in
theorem pow_mem_values {u : K} {ν : ι → ℕ} (hu : u ∈ values τ fun j => ν j + 1) (t : ℕ) :
    u ^ t ∈ values τ fun j => t * ν j + 1 := by
  induction t with
  | zero => simpa using natCast_mem_values (τ := τ) (m := fun _ => 1) (fun _ => one_pos) 1
  | succ t ih =>
    rw [pow_succ]
    exact mul_mem_values ih hu fun j => by ring_nf; omega

/-- If the coefficients of a polynomial `p` occur in `τ`, then the values of `p` are values of
polynomials with bounded degrees. -/
theorem eval_mem_values {p : Polynomial K} {δ : ℕ} (hδ : p.natDegree ≤ δ)
    (hp : ∀ t ≤ p.natDegree, p.coeff t ∈ Set.range τ) {u : K} {ν : ι → ℕ}
    (hu : u ∈ values τ fun j => ν j + 1) : p.eval u ∈ values τ fun j => δ * ν j + 2 := by
  rw [Polynomial.eval_eq_sum_range]
  refine sum_mem fun t ht => ?_
  have ht' : t ≤ p.natDegree := Nat.lt_succ_iff.1 (mem_range.1 ht)
  obtain ⟨j, hj⟩ := hp t ht'
  rw [← hj]
  refine mul_mem_values (apply_mem_values (m := fun _ => 2) (fun _ => le_rfl) j)
    (pow_mem_values hu t) fun i => ?_
  have : t * ν i ≤ δ * ν i := Nat.mul_le_mul_right _ (ht'.trans hδ)
  omega

/-- The distribution of the values of the polynomials in a box is almost invariant under the
translation by a fixed value of a polynomial with the same degree bounds, if the width is large. -/
theorem exists_almostInvariant {k : K} (hk : k ∈ values τ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → AlmostInvariant (box m n) (value τ) k (C / n) := by
  induction hk using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨1, zero_le_one, fun n hn => almostInvariant_monomialValue hn (mem_exponents.2 he)⟩
  | zero => exact ⟨0, le_rfl, fun n _ => AlmostInvariant.zero (by simp)⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC, h⟩ := hx
    obtain ⟨C', hC', h'⟩ := hy
    exact ⟨C + C', by positivity, fun n hn => by rw [add_div]; exact (h n hn).add (h' n hn)⟩
  | neg x _ hx =>
    obtain ⟨C, hC, h⟩ := hx
    exact ⟨C, hC, fun n hn => (h n hn).neg⟩

/-- The same for all linear combinations of given values whose coefficients are at most `l`: the
width has to be larger than `l` by a constant factor. -/
theorem eventually_almostInvariant {E : Finset (ι → ℕ)} {Θ : (ι → ℕ) → K}
    (hΘ : ∀ e ∈ E, Θ e ∈ values τ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C : ℕ in atTop, ∀ l n : ℕ, 0 < n → C * l ≤ n → ∀ c : (ι → ℕ) → ℕ, (∀ e ∈ E, c e ≤ l) →
      AlmostInvariant (box m n) (value τ) (∑ e ∈ E, (c e : K) * Θ e) ε := by
  choose! C hC₀ hC using fun e he => exists_almostInvariant (hΘ e he)
  filter_upwards [eventually_ge_atTop ⌈(∑ e ∈ E, C e) / ε⌉₊] with N hN l n hn hNl c hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ := AlmostInvariant.sum E fun e he => (hC e he n hn).nsmul (c e)
  simp only [nsmul_eq_mul] at h₁
  refine h₁.mono ?_
  have h₂ : ∑ e ∈ E, C e ≤ N * ε := by
    rw [← div_le_iff₀ hε]
    exact Nat.ceil_le.1 hN
  have h₃ : (N : ℝ) * l ≤ n := by exact_mod_cast hNl
  calc ∑ e ∈ E, (c e : ℝ) * (C e / n) ≤ ∑ e ∈ E, (l : ℝ) * (C e / n) := by
        refine sum_le_sum fun e he => ?_
        have h₄ : (c e : ℝ) ≤ l := by exact_mod_cast hc e he
        have h₅ := hC₀ e he
        gcongr
    _ = l * (∑ e ∈ E, C e) / n := by
        rw [← mul_sum, ← Finset.sum_div, mul_div_assoc]
    _ ≤ ε := by
        rw [div_le_iff₀ hn0]
        calc (l : ℝ) * ∑ e ∈ E, C e ≤ l * (N * ε) := by gcongr
          _ = ε * (N * l) := by ring
          _ ≤ ε * n := by gcongr

/-- Division with remainder by the polynomial `X ^ d + c`, where `X` is the variable `i`. The
quotient has the degree bounds `m`, and the remainder has the degree bounds `κ`. -/
theorem exists_division {i : ι} {d : ℕ} (hd : 0 < d) (c : ℤ) {κ : ι → ℕ} (hκ : d ≤ κ i)
    {e : ι → ℕ} (h : ∀ j ≠ i, e j < m j ∧ e j < κ j) (hi : e i < m i + d) :
    ∃ q ∈ values τ m, ∃ ρ ∈ values τ κ, monomialValue τ e = (τ i ^ d + c) * q + ρ := by
  induction hs : e i using Nat.strong_induction_on generalizing e with
  | _ s ih =>
    rcases lt_or_ge (e i) d with hlt | hge
    · refine ⟨0, zero_mem _, monomialValue τ e, monomialValue_mem_values fun j => ?_, by simp⟩
      rcases eq_or_ne j i with rfl | hj
      · exact hlt.trans_le hκ
      · exact (h j hj).2
    · have hne : ∀ j ≠ i, Function.update e i (e i - d) j = e j := fun j hj => by simp [hj]
      have hself : Function.update e i (e i - d) i = e i - d := by simp
      obtain ⟨q, hq, ρ, hρ, hqρ⟩ := ih (e i - d) (by omega) (e := Function.update e i (e i - d))
        (fun j hj => by rw [hne j hj]; exact h j hj) (by rw [hself]; omega) hself
      have h₁ : monomialValue τ e =
          τ i ^ d * monomialValue τ (Function.update e i (e i - d)) := by
        rw [← monomialValue_single, ← monomialValue_add]
        congr 1
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp; omega
        · simp [hj]
      have h₂ : monomialValue τ (Function.update e i (e i - d)) ∈ values τ m :=
        monomialValue_mem_values fun j => by
          rcases eq_or_ne j i with rfl | hj
          · rw [hself]; omega
          · rw [hne j hj]; exact (h j hj).1
      refine ⟨monomialValue τ (Function.update e i (e i - d)) - c * q, sub_mem h₂ ?_, -(c * ρ), ?_,
        ?_⟩
      · simpa using zsmul_mem hq c
      · simpa using zsmul_mem hρ (-c)
      · rw [h₁]
        linear_combination (-(c : K)) * hqρ

end Values

end P0095.Cycle
