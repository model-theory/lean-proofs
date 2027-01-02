module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith

/-!
# Uniform averages on finite types

We count points over finite vector spaces, their subspaces and their quotients. No
enumeration of a space is part of the construction. We use real-valued expectations so
that all estimates use the same ordered field as the statement of the packing problem.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace P0149

noncomputable section

variable {X Y I : Type*}

/-- Indicator of a single proposition. -/
def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

@[simp] theorem flag_of_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
@[simp] theorem flag_of_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all [flag]

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by
  by_cases h : P <;> simp [h]

theorem flag_le_one (P : Prop) : flag P ≤ 1 := by
  by_cases h : P <;> simp [h]

theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [h]

theorem flag_not (P : Prop) : flag (¬P) = 1 - flag P := by
  by_cases h : P <;> simp [h]

variable [Finite X] [Finite Y]

/-- Average with respect to the uniform distribution. -/
def avg (f : X → ℝ) : ℝ :=
  letI := Fintype.ofFinite X
  𝔼 x, f x

theorem avg_eq [Fintype I] (f : I → ℝ) : avg f = 𝔼 i, f i := by
  unfold avg
  congr! 1
  ext
  simp

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  Finset.expect_le_expect fun x _ => h x

theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  Finset.expect_nonneg fun x _ => h x

@[simp] theorem avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a :=
  @Fintype.expect_const X _ (Fintype.ofFinite X) _ _ _ a

theorem avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g :=
  Finset.expect_add_distrib _ _ _

theorem avg_sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g :=
  Finset.expect_sub_distrib _ _ _

theorem avg_mul (f : X → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c :=
  (Finset.expect_mul _ _ _).symm

theorem mul_avg (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f :=
  (Finset.mul_expect _ _ _).symm

theorem avg_sum (s : Finset I) (f : X → I → ℝ) :
    avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg fun x => f x i :=
  Finset.expect_sum_comm _ _ _

theorem avg_comm (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg fun y => avg fun x => f x y :=
  Finset.expect_comm _ _ _

theorem avg_equiv (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ) (h : ∀ x, f x = g (e x)) :
    avg f = avg g := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [avg_eq, avg_eq]
  exact Fintype.expect_equiv e f g h

theorem avg_prod (f : X × Y → ℝ) : avg f = avg fun x => avg fun y => f (x, y) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  simp_rw [avg_eq]
  rw [← univ_product_univ, Finset.expect_product]

/-- Proportion of the points satisfying a predicate. -/
def freq (P : X → Prop) : ℝ := avg fun x => flag (P x)

theorem freq_card (P : X → Prop) :
    freq P = (Nat.card {x // P x} : ℝ) / Nat.card X := by
  classical
  let _ := Fintype.ofFinite X
  rw [freq, avg_eq, Fintype.expect_eq_sum_div_card]
  simp only [flag, sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem freq_congr {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) : freq P = freq Q :=
  congrArg freq (funext fun x => propext (h x))

theorem freq_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : freq P ≤ freq Q :=
  avg_mono fun x => flag_mono (h x)

theorem freq_nonneg (P : X → Prop) : 0 ≤ freq P := avg_nonneg fun _ => flag_nonneg _

theorem freq_le_one [Nonempty X] (P : X → Prop) : freq P ≤ 1 :=
  (avg_mono (fun x => flag_le_one (P x))).trans_eq (avg_const _)

theorem freq_not [Nonempty X] (P : X → Prop) : freq (fun x => ¬P x) = 1 - freq P := by
  simp_rw [freq, flag_not, avg_sub, avg_const]

theorem freq_equiv (e : X ≃ Y) (P : X → Prop) (Q : Y → Prop) (h : ∀ x, P x ↔ Q (e x)) :
    freq P = freq Q :=
  avg_equiv e _ _ fun x => congrArg flag (propext (h x))

theorem freq_prod (P : X × Y → Prop) : freq P = avg fun x => freq fun y => P (x, y) :=
  avg_prod _

theorem freq_union (P Q : X → Prop) :
    freq (fun x => P x ∨ Q x) ≤ freq P + freq Q := by
  unfold freq
  rw [← avg_add]
  refine avg_mono fun x => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

theorem freq_exists_sum [Fintype I] (P : X → I → Prop) :
    freq (fun x => ∃ i, P x i) ≤ ∑ i, freq fun x => P x i := by
  unfold freq
  rw [← avg_sum univ (fun x i => flag (P x i))]
  refine avg_mono fun x => ?_
  by_cases h : ∃ i, P x i
  · obtain ⟨i, hi⟩ := h
    exact (flag_le_one _).trans ((flag_of_true hi).symm.le.trans
      (single_le_sum (fun j _ => flag_nonneg (P x j)) (mem_univ i)))
  · rw [flag_of_false h]
    exact sum_nonneg fun i _ => flag_nonneg _

theorem freq_exists_le [Finite I] (P : X → I → Prop) {a : ℝ}
    (h : ∀ i, freq (fun x => P x i) ≤ a) :
    freq (fun x => ∃ i, P x i) ≤ Nat.card I * a := by
  let _ := Fintype.ofFinite I
  refine (freq_exists_sum P).trans ?_
  simpa [Nat.card_eq_fintype_card] using sum_le_sum (s := univ) fun i _ => h i

theorem freq_zero {P : X → Prop} (h : ∀ x, ¬P x) : freq P = 0 := by
  have he : IsEmpty {x // P x} := ⟨fun x => h x x.property⟩
  simp [freq_card]

theorem exists_of_freq_pos {P : X → Prop} (h : 0 < freq P) : ∃ x, P x := by
  by_contra! hn
  exact (freq_zero hn).not_gt h

theorem freq_lt_one [Nonempty X] {P : X → Prop} (h : freq P < 1) : ∃ x, ¬P x :=
  exists_of_freq_pos (by rw [freq_not]; exact sub_pos.mpr h)

theorem avg_flag_mul_le {P : X → Prop} {f : X → ℝ} {c : ℝ}
    (h : ∀ x, P x → f x ≤ c) : avg (fun x => flag (P x) * f x) ≤ freq P * c := by
  rw [freq, ← avg_mul]
  refine avg_mono fun x => ?_
  by_cases hx : P x
  · simpa [hx] using h x hx
  · simp [hx]

theorem avg_le_add_freq [Nonempty X] {P : X → Prop} {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, f x ≤ 1) (h : ∀ x, ¬P x → f x ≤ c) :
    avg f ≤ c + freq P := by
  rw [freq, ← avg_const (X := X) c, ← avg_add]
  refine avg_mono fun x => ?_
  by_cases hx : P x
  · rw [flag_of_true hx]
    exact (hf x).trans (le_add_of_nonneg_left hc)
  · simpa [hx] using h x hx

/-- The elementary counting form of Markov's inequality. -/
theorem mul_freq_le_avg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (a : ℝ) :
    a * freq (fun x => a ≤ f x) ≤ avg f := by
  rw [freq, ← mul_avg]
  refine avg_mono fun x => ?_
  by_cases hx : a ≤ f x
  · simp [hx]
  · simpa [hx] using hf x

theorem sum_freq_fibre [Fintype I] [Nonempty X] (f : X → I) :
    (∑ i, freq fun x => f x = i) = 1 := by
  classical
  unfold freq
  rw [← avg_sum univ (fun x i => flag (f x = i))]
  simp [flag]

theorem avg_eq_sum_fibres [Fintype I] (f : X → I) (g : I → ℝ) :
    avg (fun x => g (f x)) = ∑ i, freq (fun x => f x = i) * g i := by
  classical
  simp_rw [freq, ← avg_mul]
  rw [← avg_sum univ (fun x i => flag (f x = i) * g i)]
  simp [flag]

theorem freq_eq_sum_sq [Fintype I] (f : X → I) :
    avg (fun x => freq fun y => f y = f x) = ∑ i, (freq fun y => f y = i) ^ 2 := by
  simpa only [pow_two] using avg_eq_sum_fibres f (fun i => freq fun y => f y = i)

theorem freq_point [Fintype I] (i : I) :
    freq (fun x : I => x = i) = (Nat.card I : ℝ)⁻¹ := by
  classical
  simp [freq_card, Nat.card_eq_fintype_card]

theorem avg_eq_of_equiv {f : X → ℝ} (e : X ≃ X) : avg (fun x => f (e x)) = avg f :=
  avg_equiv e _ f fun _ => rfl

theorem freq_translate [AddGroup X] (P : X → Prop) (a : X) :
    freq (fun x => P (x + a)) = freq P :=
  freq_equiv (Equiv.addRight a) _ _ fun _ => Iff.rfl

end

end P0149
