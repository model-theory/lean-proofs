module

public import Formalized.P0153.VC
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Statistics.Learning.Rademacher.Basic

/-!
# A sample of bounded size that is good for all sets of a family

The *frequency* `P0153.freq P` of a property `P` of the elements of a nonempty finite set `Ω` is the
number of the elements with the property `P`, divided by the number of all elements of `Ω`. The main
result `P0153.exists_sample` is a form of the theorem of Vapnik and Chervonenkis on uniform
convergence (V. N. Vapnik and A. Ya. Chervonenkis, *On the uniform convergence of relative
frequencies of events to their probabilities*, Theory Probab. Appl. 16 (1971), no. 2, 264–280):

For every `D` and every `ε > 0` there is a number `s` such that the following holds for every family
of subsets of a nonempty finite set `Ω` that has VC-dimension at most `D`. There are `s` elements of
`Ω`, not necessarily different, such that the frequency of every set of the family among these
elements differs from its frequency in `Ω` by at most `ε`.

The point is that `s` does not depend on the family and on `Ω`.

## The proof

This is the usual proof by symmetrization, written with finite sums instead of probabilities.
Suppose that for every sample `ω : Fin s → Ω` there is an `x` such that the frequency of the set of
`x` in the sample is wrong by more than `ε`.

* Compare `ω` with a second sample `ω'`. On average over all `ω'`, the set of `x` has the right
  frequency in `ω'`. So the average over all pairs of samples of the largest difference between the
  numbers of the `i` with `R x (ω i)` and of the `i` with `R x (ω' i)` is more than `ε s`
  (`mul_abs_freq_sub_le`).
* This average does not change if we exchange `ω i` and `ω' i` for some of the `i`. We take the
  average over all sets of such `i`. For a fixed pair of samples, the difference then becomes a sum
  of `s` numbers `-1`, `0`, `1` with random signs. By the lemma of Sauer and Shelah, at most
  `(2 s + 1) ^ D` sequences of such numbers occur for the different `x`. Hence Massart's lemma
  (`TauCeti.inv_two_pow_mul_sum_sum_labelSign_mul_le`) says that the average of the largest absolute
  value is at most `√s √(2 log (2 (2 s + 1) ^ D))` (`sum_abs_diff_le`).
* This is less than `ε s` if `s` is large (`exists_log_lt`).
-/

@[expose] public section

universe u v

open Filter Topology TauCeti

namespace P0153

open scoped Classical in
/-- The frequency of the property `P`: the share of the `o` with the property `P`. -/
noncomputable def freq {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (∑ o, if P o then (1 : ℝ) else 0) / Fintype.card Ω

/-- The frequency is the number of the elements with the property, divided by the number of all
elements. -/
theorem freq_eq {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    freq P = (Finset.univ.filter P).card / Fintype.card Ω := by
  rw [freq, Finset.card_filter, Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp

/-- The size of the sample. -/
private theorem exists_log_lt (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ 2 * Real.log (2 * (2 * s + 1) ^ D) < ε ^ 2 * s := by
  have h₁ : Tendsto (fun s : ℕ => Real.log (2 * s + 1) / s) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) (-1 / 2) 1 (by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos))
    refine this.congr fun s => ?_
    simp only [Function.comp_apply, pow_one]
    ring_nf
  have h₂ : Tendsto (fun s : ℕ => 2 * (Real.log 2 / s + D * (Real.log (2 * s + 1) / s))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
      (h₁.const_mul (D : ℝ))).const_mul 2
  obtain ⟨s, hs, hs₀⟩ :=
    ((h₂.eventually_lt_const (by positivity : 0 < ε ^ 2)).and (eventually_gt_atTop 0)).exists
  have hs₁ : (0 : ℝ) < s := by exact_mod_cast hs₀
  refine ⟨s, hs₀, ?_⟩
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  calc _ = 2 * (Real.log 2 / s + D * (Real.log (2 * s + 1) / s)) * s := by field_simp
    _ < _ := mul_lt_mul_of_pos_right hs hs₁

/-- Comparison of a sample `ω` with all samples `ω'`: the average of `∑ i, f (ω' i)` over all `ω'`
is `s` times the average of `f`. -/
private theorem card_mul_abs_sum_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {s : ℕ} (f : Ω → ℝ)
    (ω : Fin s → Ω) :
    Fintype.card (Fin s → Ω) * |∑ i, f (ω i) - s * ((∑ o, f o) / Fintype.card Ω)| ≤
      ∑ ω' : Fin s → Ω, |∑ i, f (ω i) - ∑ i, f (ω' i)| := by
  classical
  set c := (∑ o, f o) / Fintype.card Ω with hc
  have hc₀ : ∑ o, (f o - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_self]
  have h : ∑ ω' : Fin s → Ω, (∑ i, f (ω' i) - s * c) = 0 := by
    have (ω' : Fin s → Ω) : ∑ i, f (ω' i) - s * c = ∑ i, (f (ω' i) - c) := by
      simp [Finset.sum_sub_distrib]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := Fintype.sum_piFinset_apply (fun o => f o - c) Finset.univ i
    rw [Fintype.piFinset_univ] at this
    rw [this, hc₀, smul_zero]
  calc _ = |∑ ω' : Fin s → Ω, (∑ i, f (ω i) - ∑ i, f (ω' i))| := by
        have (ω' : Fin s → Ω) : ∑ i, f (ω i) - ∑ i, f (ω' i) =
          (∑ i, f (ω i) - s * c) - (∑ i, f (ω' i) - s * c) := by ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, h, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          abs_mul, Nat.abs_cast]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _

open scoped Classical in
/-- `1` if `P` is true, and `0` otherwise. -/
private noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

/-- The number of the `i` with `R x (π i).1` minus the number of the `i` with `R x (π i).2`. -/
private noncomputable def diff {X Ω : Type*} (R : X → Ω → Prop) {s : ℕ} (π : Fin s → Ω × Ω)
    (x : X) : ℝ :=
  ∑ i, (ind (R x (π i).1) - ind (R x (π i).2))

/-- For every pair of samples there is an `x` with the largest difference, because the differences
take only finitely many values. -/
private theorem exists_abs_diff_max {X Ω : Type*} [Nonempty X] (R : X → Ω → Prop) {s : ℕ}
    (π : Fin s → Ω × Ω) : ∃ m, ∀ x, |diff R π x| ≤ |diff R π m| := by
  have hfin : (Set.range fun x => |diff R π x|).Finite := by
    refine (Set.finite_range fun τ : Set (Fin s) × Set (Fin s) =>
      |∑ i, (ind (i ∈ τ.1) - ind (i ∈ τ.2))|).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨({i | R x (π i).1}, {i | R x (π i).2}), rfl⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Set.exists_max_image _ id hfin (Set.range_nonempty _)
  exact ⟨m, fun x => hm _ ⟨x, rfl⟩⟩

/-- **Random signs.** For a fixed pair of samples and a choice of an `x` for every sequence of
signs, the average of the absolute value of the sum of the differences with these signs is small.
This is Massart's lemma for the family of all traces of the relation on the `2 * s` points of the
two samples. The number of the traces is bounded by the lemma of Sauer and Shelah. -/
private theorem inv_two_pow_mul_sum_abs_le {X Ω : Type*} {R : X → Ω → Prop} {D : ℕ}
    (hR : VCDimLE R D) {s : ℕ} (π : Fin s → Ω × Ω) (m : (Fin s → Bool) → X) :
    ((2 : ℝ) ^ s)⁻¹ * ∑ e : Fin s → Bool,
        |∑ i, labelSign (e i) * (ind (R (m e) (π i).1) - ind (R (m e) (π i).2))| ≤
      √s * √(2 * Real.log (2 * (2 * s + 1) ^ D)) := by
  classical
  let y : Fin s × Bool → Ω := fun i => if i.2 then (π i.1).1 else (π i.1).2
  let Tr := Set.range fun x => {i | R x (y i)}
  have : Fintype Tr := Fintype.ofFinite _
  -- a trace and a sign give the vector of the differences, multiplied by the sign
  let a : Bool × Tr → Fin s → ℝ := fun t i =>
    labelSign t.1 * (ind ((i, true) ∈ t.2.1) - ind ((i, false) ∈ t.2.1))
  let Δ : (Fin s → Bool) → ℝ := fun e =>
    ∑ i, labelSign (e i) * (ind (R (m e) (π i).1) - ind (R (m e) (π i).2))
  let τ : (Fin s → Bool) → Bool × Tr := fun e => (decide (0 ≤ Δ e), ⟨_, m e, rfl⟩)
  have hτ (e : Fin s → Bool) : |Δ e| = ∑ i, labelSign (e i) * a (τ e) i := by
    have h : |Δ e| = labelSign (decide (0 ≤ Δ e)) * Δ e := by
      rcases le_or_gt 0 (Δ e) with h | h
      · simp [h, abs_of_nonneg h]
      · simp [not_le.2 h, abs_of_neg h]
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, τ, y, Set.mem_ofPred_eq, ite_true, Bool.false_eq_true, ite_false]
    ring
  have ha (t : Bool × Tr) : √(∑ i, a t i ^ 2) ≤ √s := by
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, a t i ^ 2 ≤ ∑ _i : Fin s, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [sq_le_one_iff_abs_le_one, abs_mul, abs_labelSign, one_mul]
          unfold ind
          split_ifs <;> simp
      _ = s := by simp
  have hcard : (Fintype.card (Bool × Tr) : ℝ) ≤ 2 * (2 * s + 1) ^ D := by
    have := hR.ncard_traces y
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm s] at this
    rw [Fintype.card_prod, Fintype.card_bool]
    exact_mod_cast Nat.mul_le_mul_left 2 this
  have hpos : (0 : ℝ) < Fintype.card (Bool × Tr) := by
    have : Nonempty (Bool × Tr) := ⟨τ fun _ => true⟩
    exact_mod_cast Fintype.card_pos
  calc _ = ((2 : ℝ) ^ s)⁻¹ * ∑ e, ∑ i, labelSign (e i) * a (τ e) i := by simp_rw [← hτ]; rfl
    _ ≤ √s * √(2 * Real.log (Fintype.card (Bool × Tr))) :=
      inv_two_pow_mul_sum_sum_labelSign_mul_le a τ ha
    _ ≤ _ := by gcongr

/-- **Symmetrization.** If we choose an `x` for every pair of samples, then the average of the
absolute values of the differences is small: exchanging the two samples at some of the indices does
not change the average over all pairs, and it changes the signs of the terms of the difference. -/
private theorem sum_abs_diff_le {X Ω : Type*} [Fintype Ω] {R : X → Ω → Prop} {D : ℕ}
    (hR : VCDimLE R D) {s : ℕ} (m : (Fin s → Ω × Ω) → X) :
    ∑ π, |diff R π (m π)| ≤ Fintype.card (Fin s → Ω × Ω) *
      (√s * √(2 * Real.log (2 * (2 * s + 1) ^ D))) := by
  classical
  let swap : (Fin s → Bool) → (Fin s → Ω × Ω) ≃ (Fin s → Ω × Ω) := fun e =>
    Equiv.piCongrRight fun i => if e i then Equiv.refl _ else Equiv.prodComm _ _
  have hswap (e : Fin s → Bool) (π : Fin s → Ω × Ω) (x : X) : diff R (swap e π) x =
      ∑ i, labelSign (e i) * (ind (R x (π i).1) - ind (R x (π i).2)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [swap, Equiv.piCongrRight_apply, Pi.map_apply]
    cases e i <;> simp
  calc ∑ π, |diff R π (m π)|
      = ((2 : ℝ) ^ s)⁻¹ * ∑ e : Fin s → Bool, ∑ π, |diff R (swap e π) (m (swap e π))| := by
        simp_rw [fun e => (swap e).sum_comp fun π => |diff R π (m π)|]
        simp
    _ = ∑ π, ((2 : ℝ) ^ s)⁻¹ * ∑ e : Fin s → Bool, |diff R (swap e π) (m (swap e π))| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _π : Fin s → Ω × Ω, √s * √(2 * Real.log (2 * (2 * s + 1) ^ D)) :=
        Finset.sum_le_sum fun π _ => by
          simp_rw [hswap]
          exact inv_two_pow_mul_sum_abs_le hR π fun e => m (swap e π)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A sequence of pairs is a pair of sequences. -/
private theorem sum_pairs {Ω : Type*} [Fintype Ω] {s : ℕ} (f : (Fin s → Ω × Ω) → ℝ) :
    ∑ ω : Fin s → Ω, ∑ ω' : Fin s → Ω, f (fun i => (ω i, ω' i)) = ∑ π, f π := by
  classical
  rw [← Fintype.sum_prod_type (f := fun p : (Fin s → Ω) × (Fin s → Ω) => f fun i => (p.1 i, p.2 i))]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin s) (fun _ => Ω) fun _ => Ω).symm
    _ _ fun _ => rfl

/-- `s` times the error of the frequency in the sample `ω` is at most the average of the absolute
values of the differences between `ω` and all samples `ω'`. -/
private theorem mul_abs_freq_sub_le {X Ω : Type*} [Fintype Ω] [Nonempty Ω] (R : X → Ω → Prop)
    {s : ℕ} (hs : 0 < s) (ω : Fin s → Ω) (x : X) :
    Fintype.card (Fin s → Ω) * (s * |freq (fun i => R x (ω i)) - freq (R x)|) ≤
      ∑ ω' : Fin s → Ω, |diff R (fun i => (ω i, ω' i)) x| := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine Eq.trans_le ?_
    ((card_mul_abs_sum_sub_le (fun o => ind (R x o)) ω).trans_eq (by simp [diff]))
  rw [← abs_of_pos hs', ← abs_mul, abs_of_pos hs', mul_sub]
  unfold freq ind
  rw [Fintype.card_fin, mul_div_cancel₀ _ hs'.ne']

/-- **A sample of bounded size.** For every `D` and every `ε > 0` there is a number `s > 0` such
that the following holds for every relation `R` between a set `X` and a nonempty finite set `Ω` such
that the sets `{o | R x o}` have VC-dimension at most `D`. There is a sequence `ω` of `s` elements
of `Ω` such that, for every `x`, the share of the `i` with `R x (ω i)` differs from the share of the
`o` with `R x o` by at most `ε`. -/
theorem exists_sample (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, 0 < s ∧
    ∀ {X : Type u} {Ω : Type v} [Fintype Ω] [Nonempty Ω] (R : X → Ω → Prop), VCDimLE R D →
      ∃ ω : Fin s → Ω, ∀ x, |freq (fun i => R x (ω i)) - freq (R x)| ≤ ε := by
  classical
  obtain ⟨s, hs, hlog⟩ := exists_log_lt D hε
  refine ⟨s, hs, fun {X Ω} _ _ R hR => ?_⟩
  by_contra! hcon
  choose x hx using hcon
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hN : (0 : ℝ) < Fintype.card (Fin s → Ω) := by exact_mod_cast Fintype.card_pos
  have : Nonempty X := ⟨x fun _ => Classical.arbitrary Ω⟩
  choose m hm using exists_abs_diff_max R (s := s)
  have h₁ : (Fintype.card (Fin s → Ω) : ℝ) * (Fintype.card (Fin s → Ω) * (s * ε)) <
      Fintype.card (Fin s → Ω) * (Fintype.card (Fin s → Ω) *
        (√s * √(2 * Real.log (2 * (2 * s + 1) ^ D)))) := by
    calc _ = ∑ _ω : Fin s → Ω, (Fintype.card (Fin s → Ω) : ℝ) * (s * ε) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ ω : Fin s → Ω, ∑ ω' : Fin s → Ω, |diff R (fun i => (ω i, ω' i)) (x ω)| :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ =>
            (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hx ω) hs') hN).trans_le
              (mul_abs_freq_sub_le R hs ω (x ω))
      _ ≤ ∑ ω : Fin s → Ω, ∑ ω' : Fin s → Ω,
            |diff R (fun i => (ω i, ω' i)) (m fun i => (ω i, ω' i))| :=
          Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => hm _ _
      _ = ∑ π, |diff R π (m π)| := sum_pairs fun π => |diff R π (m π)|
      _ ≤ _ := sum_abs_diff_le hR m
      _ = _ := by
          rw [Fintype.card_congr (Equiv.arrowProdEquivProdArrow (Fin s) (fun _ => Ω) fun _ => Ω),
            Fintype.card_prod, Nat.cast_mul, mul_assoc]
  have h₂ : s * ε < √s * √(2 * Real.log (2 * (2 * s + 1) ^ D)) :=
    lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h₁ hN.le) hN.le
  have h₃ : s * (ε ^ 2 * s) < s * (2 * Real.log (2 * (2 * s + 1) ^ D)) := by
    have hone : (1 : ℝ) ≤ 2 * (2 * s + 1) ^ D := by
      have := one_le_pow₀ (M₀ := ℝ) (a := 2 * s + 1) (by linarith) (n := D)
      linarith
    calc _ = (s * ε) ^ 2 := by ring
      _ < (√s * √(2 * Real.log (2 * (2 * s + 1) ^ D))) ^ 2 :=
        pow_lt_pow_left₀ h₂ (by positivity) two_ne_zero
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt hs'.le,
          Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg hone))]
  exact (lt_of_mul_lt_mul_left h₃ hs'.le).not_gt hlog

end P0153
