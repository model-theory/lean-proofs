module

public import Formalized.P0095.Boxes
public import Mathlib.Order.Filter.Finite

/-!
# P0095: the cycle of random variables

The main result, `P0095.exists_cycle`, gives a cyclic sequence of random variables
`W 0, …, W ℓ = W 0` with values in a field `K` of characteristic zero. Each of them hardly changes
if one adds certain multiples of an independent random variable `J`, and the variables that arise in
this way are almost invariant under translations by the multiples of the values of the next variable
by a small factor `1 / (u - a)`. The paper uses the same relation between two random variables.

The random variables are values of random polynomials in boxes. A step from one box to the next one
uses an element `u` of `K` and the division with remainder by `u - a`. There are two kinds of steps,
as in the paper.

* In all steps but the last one, `u` is of the form `τ i ^ d + b`. The degree bound for the variable
  `i` increases by `d - 2`, and the other ones decrease by two. The width decreases by a constant
  factor (`P0095.Cycle.eventually_isStep`).
* In the last step, `u` is a large natural number. All degree bounds decrease by two, and the width
  increases to its original value (`P0095.Cycle.exists_isStep_natCast`).

If there are `r` variables, then `d = 2 * r + 2` is the right choice: each degree bound increases
once by `d - 2 = 2 * r` and decreases `r` times by two.

The paper has an infinite sequence of random variables in place of the cycle. There, the width has
doubled after `r + 1` steps, and these steps are repeated again and again. So the probabilities of
single values become arbitrarily small.
-/

@[expose] public section

open Finset Filter

open scoped BigOperators

namespace P0095

namespace Cycle

/-! ### One step of the cycle -/

section Step

open Polynomial

/-- The relations between consecutive random variables in the cycle. Let `ω` be uniformly
distributed on `W × J`. For every `p` in `P`, the variable `X ω₁ + X ω₂ * p(u)` has almost the same
distribution as `X ω₁`, and the distribution of `X ω₁ + X ω₂ * (p(u) + 1 / (u - a))` is almost
invariant under the translations by `h x / (u - a)`, where `h` is a value of the next variable and
`x` is in `F`. -/
def IsStep {α K : Type*} [Field K] (X : α → K) (W J W' : Finset α) (u : K) (P : Finset K[X])
    (A : Finset ℕ) (F : Finset K) (ε : ℝ) : Prop :=
  ∀ p ∈ P, ∀ f : K → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    |𝔼 ω ∈ W ×ˢ J, f (X ω.1 + X ω.2 * p.eval u) - 𝔼 ω ∈ W, f (X ω)| ≤ ε ∧
    ∀ a ∈ A, ∀ h ∈ W', ∀ x ∈ F,
      |𝔼 ω ∈ W ×ˢ J, f (X ω.1 + X ω.2 * (p.eval u + (u - a)⁻¹) + X h * x * (u - a)⁻¹) -
        𝔼 ω ∈ W ×ˢ J, f (X ω.1 + X ω.2 * (p.eval u + (u - a)⁻¹))| ≤ ε

/-- A criterion for the relations between consecutive random variables. -/
theorem IsStep.of_almostInvariant {α K : Type*} [Field K] {X : α → K} {W J W' : Finset α} {u : K}
    {P : Finset K[X]} {A : Finset ℕ} {F : Finset K} {ε : ℝ} (hW : W.Nonempty) (hJ : J.Nonempty)
    (h₁ : ∀ p ∈ P, ∀ v ∈ J, AlmostInvariant W X (X v * p.eval u) ε)
    (h₂ : ∀ p ∈ P, ∀ a ∈ A, ∀ h ∈ W', ∀ x ∈ F, ∃ k l : K,
      X h * x * (u - a)⁻¹ = k + l * (p.eval u + (u - a)⁻¹) ∧
        AlmostInvariant W X k (ε / 2) ∧ AlmostInvariant J X l (ε / 2)) :
    IsStep X W J W' u P A F ε := by
  intro p hp f hf
  refine ⟨abs_expect_product_sub_le hJ (h₁ p hp) hf, fun a ha h hh x hx => ?_⟩
  obtain ⟨k, l, hkl, hk, hl⟩ := h₂ p hp a ha h hh x hx
  rw [hkl]
  exact (abs_expect_product_sub_le' hW hJ hk hl _ hf).trans (by linarith)

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {τ : ι → K} {m m' κ : ι → ℕ}
  {P : Finset K[X]} {A : Finset ℕ} {F : Finset K} {δ : ℕ} {ε : ℝ}

/-- A step that uses `u = τ i ^ d + b`. The degree bound for the variable `i` may increase from `m`
to `m'` by less than `d`, and the other degree bounds decrease by at least two. The three widths
differ by a constant factor. -/
theorem eventually_isStep {i : ι} {d : ℕ} (hd : 0 < d)
    (hP : ∀ p ∈ P, p.natDegree ≤ δ ∧ ∀ t ≤ p.natDegree, p.coeff t ∈ Set.range τ)
    (hF : ∀ x ∈ F, x ∈ Set.range τ) {b : ℕ} (hu : ∀ a ∈ A, τ i ^ d + b ≠ a)
    (h₁ : ∀ j ≠ i, m' j < κ j ∧ κ j < m j) (h₂ : d ≤ κ i) (h₃ : m' i < m i + d)
    (h₄ : κ i + δ * d < m i) (hε : 0 < ε) :
    ∀ᶠ C : ℕ in atTop, ∀ n' l n : ℕ, 0 < l → 0 < n → C * n' ≤ l → C * l ≤ n →
      IsStep (value τ) (box m n) (box κ l) (box m' n') (τ i ^ d + b) P A F ε := by
  set u : K := τ i ^ d + b with hu_def
  -- the values `p(u)`
  have hum : u ∈ values τ fun j => (if j = i then d else 0) + 1 := by
    refine add_mem ?_ (natCast_mem_values (fun j => Nat.succ_pos _) b)
    rw [← monomialValue_single]
    refine monomialValue_mem_values fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hpu : ∀ p ∈ P, ∀ k ∈ values τ κ, k * p.eval u ∈ values τ m := by
    intro p hp k hk
    refine mul_mem_values hk (eval_mem_values (hP p hp).1 (hP p hp).2 hum) fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [ite_true]
      omega
    · have := h₁ j hj
      simp only [hj, ite_false]
      omega
  -- the division
  have hdiv : ∀ x ∈ F, ∀ a ∈ A, ∃ q ρ : (ι → ℕ) → K, ∀ e ∈ exponents m',
      q e ∈ values τ m ∧ ρ e ∈ values τ κ ∧ monomialValue τ e * x = (u - a) * q e + ρ e := by
    intro x hx a _
    obtain ⟨j', rfl⟩ := hF x hx
    have h : ∀ e, ∃ q ρ : K, e ∈ exponents m' →
        q ∈ values τ m ∧ ρ ∈ values τ κ ∧ monomialValue τ e * τ j' = (u - a) * q + ρ := by
      intro e
      by_cases he : e ∈ exponents m'
      · have hle : ∀ j, (e + Pi.single j' 1 : ι → ℕ) j ≤ m' j := by
          intro j
          have := mem_exponents.1 he j
          rcases eq_or_ne j j' with rfl | hj
          · simp only [Pi.add_apply, Pi.single_eq_same]
            omega
          · simp only [Pi.add_apply, Pi.single_eq_of_ne hj]
            omega
        obtain ⟨q, hq, ρ, hρ, h⟩ := exists_division (τ := τ) hd ((b : ℤ) - a) h₂
          (e := e + Pi.single j' 1) (m := m)
          (fun j hj => ⟨(hle j).trans_lt ((h₁ j hj).1.trans (h₁ j hj).2),
            (hle j).trans_lt (h₁ j hj).1⟩) ((hle i).trans_lt h₃)
        refine ⟨q, ρ, fun _ => ⟨hq, hρ, ?_⟩⟩
        rw [monomialValue_add, monomialValue_single, pow_one] at h
        rw [h, hu_def]
        push_cast
        ring
      · exact ⟨0, 0, fun h => absurd h he⟩
    choose q ρ h using h
    exact ⟨q, ρ, h⟩
  choose! q ρ hqρ using hdiv
  -- the constant
  have hC₁ := (eventually_all_finset P).2 fun p hp =>
    eventually_almostInvariant (E := exponents κ)
      (fun e he => hpu p hp _ (monomialValue_mem_values (mem_exponents.1 he))) hε
  have hC₂ := (eventually_all_finset F).2 fun x hx => (eventually_all_finset A).2 fun a ha =>
    eventually_almostInvariant (fun e he => (hqρ x hx a ha e he).2.1) (half_pos hε)
  have hC₃ := (eventually_all_finset P).2 fun p hp => (eventually_all_finset F).2 fun x hx =>
    (eventually_all_finset A).2 fun a ha =>
      eventually_almostInvariant (E := exponents m')
        (fun e he => sub_mem (hqρ x hx a ha e he).1 (hpu p hp _ (hqρ x hx a ha e he).2.1))
        (half_pos hε)
  filter_upwards [hC₁, hC₂, hC₃, eventually_ge_atTop 1] with C hC₁ hC₂ hC₃ hC n' l n hl hn hl' hn'
  refine IsStep.of_almostInvariant (box_nonempty hn) (box_nonempty hl) ?_ ?_
  · intro p hp v hv
    rw [value_eq_sum hv, sum_mul]
    simp only [mul_assoc]
    exact hC₁ p hp l n hn hn' v fun e he => (lt_of_mem_box hv he).le
  · intro p hp a ha h hh x hx
    refine ⟨∑ e ∈ exponents m', (h e : K) * (q x a e - ρ x a e * p.eval u),
      ∑ e ∈ exponents m', (h e : K) * ρ x a e, ?_,
      hC₃ p hp x hx a ha n' n hn ?_ h fun e he => (lt_of_mem_box hh he).le,
      hC₂ x hx a ha n' l hl hl' h fun e he => (lt_of_mem_box hh he).le⟩
    · have hs : (u - a) * (u - a)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 (hu a ha))
      rw [value_eq_sum hh]
      simp only [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      linear_combination (h e : K) * (u - a)⁻¹ * (hqρ x hx a ha e he).2.2 +
        (h e : K) * q x a e * hs
    · calc C * n' ≤ l := hl'
        _ ≤ C * l := Nat.le_mul_of_pos_left l hC
        _ ≤ n := hn'

/-- The step that uses a natural number `u = N`. All degree bounds may decrease by two from `m` to
`m'`, and the width may increase by a factor proportional to `N`. The constant `C` does not depend
on `N`. -/
theorem exists_isStep_natCast [CharZero K]
    (hP : ∀ p ∈ P, p.natDegree ≤ δ ∧ ∀ t ≤ p.natDegree, p.coeff t ∈ Set.range τ)
    (hF : ∀ x ∈ F, x ∈ Set.range τ) (h : ∀ j, m' j < κ j ∧ κ j < m j) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ N : ℕ, (∀ a ∈ A, a < N) → ∃ l, 0 < l ∧ ∀ᶠ n : ℕ in atTop, ∀ n',
      (∀ a ∈ A, C * n' ≤ (N - a) * n) →
        IsStep (value τ) (box m n) (box κ l) (box m' n') (N : K) P A F ε := by
  have hFκ : ∀ x ∈ F, ∀ e ∈ exponents m', monomialValue τ e * x ∈ values τ κ := by
    intro x hx e he
    obtain ⟨j', rfl⟩ := hF x hx
    refine mul_mem_values (monomialValue_mem_values (mem_exponents.1 he))
      (apply_mem_values (m := fun _ => 2) (fun _ => le_rfl) j') fun j => ?_
    have := h j
    omega
  have hκm : values τ κ ≤ values τ m := values_mono fun j => (h j).2.le
  obtain ⟨C, hC⟩ := ((eventually_all_finset F).2 fun x hx => eventually_almostInvariant
    (fun e he => hκm (hFκ x hx e he)) (show 0 < ε / 4 by linarith)).exists
  refine ⟨C, fun N hN => ?_⟩
  -- the values `p(N)`
  have hpN : ∀ p ∈ P, ∀ k ∈ values τ κ, k * p.eval (N : K) ∈ values τ m := by
    intro p hp k hk
    refine mul_mem_values hk (eval_mem_values (ν := fun _ => 0) (hP p hp).1 (hP p hp).2
      (natCast_mem_values (fun _ => Nat.succ_pos _) N)) fun j => ?_
    have := h j
    omega
  obtain ⟨C₂, hC₂⟩ := ((eventually_all_finset F).2 fun x hx =>
    eventually_almostInvariant (hFκ x hx) (half_pos hε)).exists
  obtain ⟨C₃, hC₃⟩ := ((eventually_all_finset P).2 fun p hp => (eventually_all_finset F).2
    fun x hx => eventually_almostInvariant (fun e he => hpN p hp _ (hFκ x hx e he))
      (show 0 < ε / 4 by linarith)).exists
  obtain ⟨C₄, hC₄⟩ := ((eventually_all_finset P).2 fun p hp =>
    eventually_almostInvariant (E := exponents κ) (fun e he =>
      hpN p hp _ (monomialValue_mem_values (mem_exponents.1 he))) hε).exists
  have hl : 0 < C₂ * N + 1 := Nat.succ_pos _
  refine ⟨C₂ * N + 1, hl, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C₃ * N),
    eventually_ge_atTop (C₄ * (C₂ * N + 1))] with n hn hn₃ hn₄ n' hn'
  refine IsStep.of_almostInvariant (box_nonempty hn) (box_nonempty hl) ?_ ?_
  · intro p hp v hv
    rw [value_eq_sum hv, sum_mul]
    simp only [mul_assoc]
    exact hC₄ p hp _ n hn hn₄ v fun e he => (lt_of_mem_box hv he).le
  · intro p hp a ha c hc x hx
    have hD : 0 < N - a := Nat.sub_pos_of_lt (hN a ha)
    have hDK : ((N - a : ℕ) : K) = N - a := Nat.cast_sub (hN a ha).le
    have hs : ((N : K) - a) * ((N : K) - a)⁻¹ = 1 := by
      refine mul_inv_cancel₀ ?_
      rw [← hDK]
      exact_mod_cast hD.ne'
    -- quotients and remainders of the coefficients
    have hq : ∀ e ∈ exponents m', c e / (N - a) ≤ n' / (N - a) := fun e he =>
      Nat.div_le_div_right (lt_of_mem_box hc he).le
    have hr : ∀ e ∈ exponents m', c e % (N - a) ≤ N := fun e _ =>
      (Nat.mod_lt _ hD).le.trans (Nat.sub_le _ _)
    have hq' : C * (n' / (N - a)) ≤ n := by
      refine Nat.le_of_mul_le_mul_left ?_ hD
      calc (N - a) * (C * (n' / (N - a))) = C * ((N - a) * (n' / (N - a))) := by ring
        _ ≤ C * n' := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ ≤ (N - a) * n := hn' a ha
    refine ⟨∑ e ∈ exponents m', ((c e / (N - a) : ℕ) : K) * (monomialValue τ e * x) +
        -∑ e ∈ exponents m', ((c e % (N - a) : ℕ) : K) * (monomialValue τ e * x * p.eval (N : K)),
      ∑ e ∈ exponents m', ((c e % (N - a) : ℕ) : K) * (monomialValue τ e * x), ?_, ?_,
      hC₂ x hx N _ hl (Nat.le_succ _) (fun e => c e % (N - a)) hr⟩
    · rw [value_eq_sum hc, ← sum_neg_distrib]
      simp only [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      have h₁ : (c e : K) = ((N : K) - a) * (c e / (N - a) : ℕ) + (c e % (N - a) : ℕ) := by
        rw [← hDK]
        exact_mod_cast (Nat.div_add_mod (c e) (N - a)).symm
      linear_combination monomialValue τ e * x * ((N : K) - a)⁻¹ * h₁ +
        ((c e / (N - a) : ℕ) : K) * monomialValue τ e * x * hs
    · have h₁ := hC x hx _ n hn hq' (fun e => c e / (N - a)) hq
      have h₂ := hC₃ p hp x hx N n hn hn₃ (fun e => c e % (N - a)) hr
      exact (h₁.add h₂.neg).mono (by linarith)

end Step

end Cycle

open Cycle

/-! ### The cycle -/

open Polynomial in
open scoped Classical in
/-- **The cycle of random variables.** Let `F` be a finite subset of a field `K` of characteristic
zero, let `P` be a finite set of polynomials over `K`, and let `A` be a finite set of natural
numbers. There is a cyclic sequence of random variables `val ω` with values in `K`, where `ω` is
uniformly distributed on a finite set `W i`, such that each of them takes each value with
probability less than `1 / 2`, and such that consecutive variables are related as follows. There are
an element `u` of `K` and a random variable `J`, independent of `W i`, such that for all `p` in `P`

* the variable `W i + J * p(u)` has almost the same distribution as `W i`, and
* the distribution of `W i + J * (p(u) + 1 / (u - a))` is almost invariant under the translations by
  `h x / (u - a)`, for all `a` in `A`, all values `h` of the next variable `W (i + 1)` and all `x`
  in `F`.

Here "almost" refers to a given error `ε`. In addition, `u` satisfies a given condition `good`,
which has to be satisfied by `t + b` for every `t` in `K` and all sufficiently large natural numbers
`b`. -/
theorem exists_cycle {K : Type*} [Field K] [CharZero K] (F : Finset K) (P : Finset K[X])
    (A : Finset ℕ) (good : K → Prop) (hgood : ∀ t : K, ∀ᶠ b : ℕ in atTop, good (t + b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Type) (val : α → K) (ℓ : ℕ) (W : ℕ → Finset α), 0 < ℓ ∧ W ℓ = W 0 ∧
      (∀ i, ∀ e : K, 2 * #{ω ∈ W i | val ω = e} < #(W i)) ∧
      ∀ i < ℓ, ∃ (u : K) (J : Finset α), good u ∧ (∀ a ∈ A, u ≠ a) ∧ J.Nonempty ∧
        ∀ p ∈ P, ∀ f : K → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
          |𝔼 ω ∈ W i ×ˢ J, f (val ω.1 + val ω.2 * p.eval u) - 𝔼 ω ∈ W i, f (val ω)| ≤ ε ∧
          ∀ a ∈ A, ∀ h ∈ W (i + 1), ∀ x ∈ F,
            |𝔼 ω ∈ W i ×ˢ J, f (val ω.1 + val ω.2 * (p.eval u + (u - a)⁻¹) +
                val h * x * (u - a)⁻¹) -
              𝔼 ω ∈ W i ×ˢ J, f (val ω.1 + val ω.2 * (p.eval u + (u - a)⁻¹))| ≤ ε := by
  -- the list of all elements of `F` and all coefficients of the polynomials in `P`
  let L : Finset K := F ∪ P.biUnion fun p => (range (p.natDegree + 1)).image p.coeff
  let r : ℕ := #L
  let τ : Fin r → K := fun j => (L.equivFin.symm j : K)
  have hτ : ∀ x ∈ L, x ∈ Set.range τ := fun x hx => ⟨L.equivFin ⟨x, hx⟩, by simp [τ]⟩
  have hF : ∀ x ∈ F, x ∈ Set.range τ := fun x hx => hτ x (mem_union_left _ hx)
  let δ : ℕ := P.sup natDegree
  have hP : ∀ p ∈ P, p.natDegree ≤ δ ∧ ∀ t ≤ p.natDegree, p.coeff t ∈ Set.range τ :=
    fun p hp => ⟨le_sup (f := natDegree) hp, fun t ht => hτ _ (mem_union_right _
      (mem_biUnion.2 ⟨p, hp, mem_image.2 ⟨t, by simpa [Nat.lt_succ_iff] using ht, rfl⟩⟩))⟩
  -- the degree bounds
  let d : ℕ := 2 * r + 2
  let m : ℕ → Fin r → ℕ := fun i j =>
    d + δ * d + 1 + 2 * (r - i) + if (j : ℕ) < i then d else 0
  have hm : ∀ i j, 0 < m i j := fun i j => by simp only [m]; omega
  let κ : Fin r → Fin r → ℕ := fun i j => if j = i then d else m i j - 1
  -- the numbers `b`
  have hA : ∀ t : K, ∀ᶠ b : ℕ in atTop, ∀ a ∈ A, t + b ≠ a := by
    intro t
    refine (eventually_all_finset A).2 fun a _ => ?_
    by_cases h : ∃ b : ℕ, t + b = a
    · obtain ⟨b, hb⟩ := h
      filter_upwards [eventually_gt_atTop b] with b' hb' h'
      have h₁ : (b' : K) = b := by linear_combination h' - hb
      exact hb'.ne' (by exact_mod_cast h₁)
    · exact Eventually.of_forall fun b hb => h ⟨b, hb⟩
  choose b hb using fun i : Fin r => ((hgood (τ i ^ d)).and (hA (τ i ^ d))).exists
  -- the constants
  have hstep : ∀ i : Fin r, ∀ᶠ C : ℕ in atTop, ∀ n' l n : ℕ, 0 < l → 0 < n → C * n' ≤ l →
      C * l ≤ n → IsStep (value τ) (box (m i) n) (box (κ i) l) (box (m (i + 1)) n')
        (τ i ^ d + b i) P A F ε := by
    intro i
    have hi := i.2
    refine eventually_isStep (by omega) hP hF (hb i).2 (fun j hj => ?_) ?_ ?_ ?_ hε
    · have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      have h₁ : ((j : ℕ) < i + 1) ↔ (j : ℕ) < i := by omega
      simp only [κ, m, hj, ite_false, h₁]
      omega
    · simp [κ]
    · simp only [m, Nat.lt_succ_self, ite_true, lt_irrefl, ite_false]
      omega
    · simp only [κ, m, ite_true, lt_irrefl, ite_false]
      omega
  obtain ⟨C, hC, hC₀⟩ := ((eventually_all.2 hstep).and (eventually_ge_atTop 1)).exists
  obtain ⟨C', hC'⟩ := exists_isStep_natCast (τ := τ) (A := A) hP hF (m := m r) (m' := m 0)
    (κ := fun j => m 0 j + 1) (fun j => ⟨Nat.lt_succ_self _, by
      have := j.2
      simp only [m, this, ite_true, Nat.not_lt_zero, ite_false]
      omega⟩) hε
  obtain ⟨N, hN, hNA, hNC⟩ := ((hgood 0).and (((eventually_all_finset A).2 fun a _ =>
    eventually_gt_atTop a).and ((eventually_all_finset A).2 fun a _ =>
      eventually_ge_atTop (C' * C ^ (2 * r) + a)))).exists
  rw [zero_add] at hN
  obtain ⟨l, hl, hn⟩ := hC' N hNA
  obtain ⟨n, hn, hn₃⟩ := (hn.and (eventually_ge_atTop 3)).exists
  -- the widths
  let w : ℕ → ℕ := fun i => C ^ (2 * (r - i)) * n
  have hw : ∀ i, 3 ≤ w i := fun i => hn₃.trans (Nat.le_mul_of_pos_left n (by positivity))
  refine ⟨(Fin r → ℕ) →₀ ℕ, value τ, r + 1, fun i => box (m (i % (r + 1))) (w (i % (r + 1))),
    Nat.succ_pos r, by simp, fun i x => ?_, fun i hi => ?_⟩
  · have h₁ := card_value_eq_mul_le (τ := τ) (n := w (i % (r + 1))) (hm (i % (r + 1))) x
    have h₂ := (box_nonempty (m := m (i % (r + 1))) (n := w (i % (r + 1)))
      (by have := hw (i % (r + 1)); omega)).card_pos
    have h₃ := Nat.mul_le_mul_left #{c ∈ box (m (i % (r + 1))) (w (i % (r + 1))) | value τ c = x}
      (hw (i % (r + 1)))
    beta_reduce
    omega
  · simp only [Nat.mod_eq_of_lt hi]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · -- a step for one of the variables
      have hCw : 0 < C * w (i + 1) := Nat.mul_pos hC₀ (by have := hw (i + 1); omega)
      refine ⟨τ ⟨i, hi⟩ ^ d + b ⟨i, hi⟩, box (κ ⟨i, hi⟩) (C * w (i + 1)), (hb ⟨i, hi⟩).1,
        (hb ⟨i, hi⟩).2, box_nonempty hCw, ?_⟩
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)]
      refine hC ⟨i, hi⟩ _ _ _ hCw (by have := hw i; omega) le_rfl (le_of_eq ?_)
      have h₁ : 2 * (r - i) = 2 * (r - (i + 1)) + 1 + 1 := by omega
      simp only [w, h₁, pow_succ]
      ring
    · -- the last step
      refine ⟨N, box (fun j => m 0 j + 1) l, hN, fun a ha h => ?_, box_nonempty hl, ?_⟩
      · exact (hNA a ha).ne' (by exact_mod_cast h)
      · rw [Nat.mod_self]
        have h₁ : w #L = n := by simp [w, r]
        rw [h₁]
        refine hn _ fun a ha => ?_
        have h₂ : C' * C ^ (2 * r) ≤ N - a := Nat.le_sub_of_add_le (hNC a ha)
        calc C' * w 0 = C' * C ^ (2 * r) * n := by simp only [w, Nat.sub_zero]; ring
          _ ≤ (N - a) * n := Nat.mul_le_mul_right n h₂

end P0095
