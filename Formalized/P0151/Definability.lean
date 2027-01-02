module

public import Formalized.P0151.Labels
public import Formalized.P0151.PrimeLanguage

/-!
# A direct Mathlib proof of definability from the label condition

This proof uses the idea of adjacent labels and a finite induction certificate
from S. Z. Fazekas and F. Manea, *Which Skolem Relations Can Be Added to Addition?*,
https://hexagonmath.org/abs/2612.13159, v1, Lemma 15 and the section on unary labels.
It works directly on all natural numbers, including zero. The only language
symbols are addition and primality. No module of the Skolem library is required.
-/

@[expose] public section

namespace P0151.Definability

open PrimeDef

/-- Consecutive labels at the predicted locations for n and n + 1. -/
private def adjacent (v : Fin 10 → ℕ) (n y : ℕ) : Prop :=
  collected v (y + n) ∧ collected v (y + n + (n + n + 2)) ∧
    ∀ z, y + n < z → z < y + n + (n + n + 2) → ¬collected v z

private theorem next_label (i : ℕ) : (i + 1) * (i + 1 + 1) = i * (i + 1) + (i + i + 2) := by ring

/-- The gap between the labels at i and i + 1 is 2i + 2. -/
private theorem adjacent_iff {v : Fin 10 → ℕ} {n k : ℕ}
    (hv : ∀ z, collected v z ↔ ∃ i ≤ k, i * (i + 1) = z) (hn : n < k) (y : ℕ) :
    adjacent v n y ↔ y = n * n := by
  have mono : StrictMono (fun i : ℕ => i * (i + 1)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [next_label]
    omega
  constructor
  · rintro ⟨left, right, gap⟩
    obtain ⟨i, hi, ei⟩ := (hv _).mp left
    obtain ⟨j, hj, ej⟩ := (hv _).mp right
    have lt : i < j := mono.lt_iff_lt.mp (by omega)
    have e : j = i + 1 := by
      by_contra ne
      have mid : (i + 1) * (i + 1 + 1) < j * (j + 1) := mono (show i + 1 < j by omega)
      rw [ej] at mid
      exact gap _ (by rw [next_label, ei]; omega) mid
        ((hv _).mpr ⟨i + 1, by omega, rfl⟩)
    rw [e, next_label, ei] at ej
    have u : i = n := by omega
    rw [u, Nat.mul_add, Nat.mul_one] at ei
    omega
  · rintro rfl
    have e : n * n + n = n * (n + 1) := by ring
    unfold adjacent
    rw [e, ← next_label]
    refine ⟨(hv _).mpr ⟨n, hn.le, rfl⟩, (hv _).mpr ⟨n + 1, hn, rfl⟩, ?_⟩
    intro z lo hi hz
    obtain ⟨j, _, rfl⟩ := (hv z).mp hz
    have := mono.lt_iff_lt.mp lo
    have := mono.lt_iff_lt.mp hi
    omega

/-- A finite certificate must contain the true square at 0, propagate any
claimed square up to n, and have no answer other than y at n. -/
private def certificate (n y : ℕ) : Prop :=
  ∃ v : Fin 10 → ℕ, adjacent v 0 0 ∧
    (∀ i t, i < n → adjacent v i t → adjacent v (i + 1) (t + i + i + 1)) ∧
    (∀ t, adjacent v n t → t = y)

private theorem certificate_iff (h : HasLabels) (n y : ℕ) :
    certificate n y ↔ y = n * n := by
  constructor
  · rintro ⟨v, base, step, stop⟩
    have reach (i : ℕ) (hi : i ≤ n) : adjacent v i (i * i) := by
      induction i with
      | zero => exact base
      | succ i ih =>
        rw [show (i + 1) * (i + 1) = i * i + i + i + 1 by ring]
        exact step i _ hi (ih (by omega))
    exact (stop _ (reach n le_rfl)).symm
  · rintro rfl
    obtain ⟨v, hv⟩ := h (n + 1) (Nat.succ_pos n)
    refine ⟨v, (adjacent_iff hv (Nat.succ_pos n) 0).mpr rfl, ?_,
      fun t => (adjacent_iff hv (Nat.lt_succ_self n) t).mp⟩
    intro i t lt adj
    apply (adjacent_iff hv (by omega : i + 1 < n + 1) _).mpr
    rw [(adjacent_iff hv (Nat.lt_succ_of_lt lt) t).mp adj]
    ring

/-! Definability of the finite certificate. -/

section
variable {α β : Type} {P Q : (α → ℕ) → Prop} {u w : (α → ℕ) → ℕ}

private abbrev Known (R : (α → ℕ) → Prop) := DefSet {x | R x}

private theorem Known.change_iff (h : Known P) (e : ∀ x, P x ↔ Q x) : Known Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

private theorem both (a : Known P) (b : Known Q) : Known (fun x => P x ∧ Q x) :=
  Set.Definable.inter a b

private theorem either (a : Known P) (b : Known Q) : Known (fun x => P x ∨ Q x) :=
  Set.Definable.union a b

private theorem deny (a : Known P) : Known (fun x => ¬P x) :=
  Set.Definable.compl a

private theorem implies (a : Known P) (b : Known Q) : Known (fun x => P x → Q x) :=
  Known.change_iff (either (deny a) b) (fun _ => imp_iff_not_or.symm)

private theorem eq_def (a : DefFun u) (b : DefFun w) : Known (fun x => u x = w x) :=
  Set.DefinableFun.ofPred_eq a b

private theorem lt_def [Finite α] (a : DefFun u) (b : DefFun w) : Known (fun x => u x < w x) :=
  Known.change_iff (deny (le_def b a)) fun _ => not_le

private theorem append [Finite α] (b : Type) (a : DefFun u) :
    DefFun (fun x : α ⊕ b → ℕ => u (x ∘ Sum.inl)) :=
  Set.DefinableFun.comp (g := fun x : α ⊕ b → ℕ => x ∘ Sum.inl)
    (fun i => coordinate (Sum.inl i)) a

private theorem some_tuple [Finite β] {F : (α → ℕ) → (β → ℕ) → Prop}
    (a : Known (fun x : α ⊕ β → ℕ => F (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Known (fun x => ∃ t, F x t) :=
  Set.Definable.exists_of_finite a

private theorem some_value {F : (α → ℕ) → ℕ → Prop}
    (a : Known (fun x : α ⊕ Unit → ℕ => F (x ∘ Sum.inl) (x (.inr ())))) :
    Known (fun x => ∃ t, F x t) :=
  Known.change_iff (Set.Definable.exists_of_finite a) fun _ =>
    ⟨fun ⟨t, ht⟩ => ⟨t (), ht⟩, fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩⟩

private theorem all_values {F : (α → ℕ) → ℕ → Prop}
    (a : Known (fun x : α ⊕ Unit → ℕ => F (x ∘ Sum.inl) (x (.inr ())))) :
    Known (fun x => ∀ t, F x t) :=
  Known.change_iff (Set.Definable.forall_of_finite a) fun _ =>
    ⟨fun h t => h (fun _ => t), fun h t => h (t ())⟩

variable [Finite α] {v : (α → ℕ) → Fin 10 → ℕ}

private theorem collect_def (params : ∀ i, DefFun (fun t => v t i)) (a : DefFun u) :
    Known (fun t => collected (v t) (u t)) := by
  unfold collected
  apply both (le_def a (params 8))
  apply some_value
  apply some_value
  apply some_value
  let J := ((α ⊕ Unit) ⊕ Unit) ⊕ Unit
  have x := coordinate (α := J) (.inl (.inl (.inr ())))
  have y := coordinate (α := J) (.inl (.inr ()))
  have p := coordinate (α := J) (.inr ())
  have h := append Unit (append Unit (append Unit a))
  have s := fun i => append Unit (append Unit (append Unit (params i)))
  have leftRun := both (prime_def x) (both (le_def (s 0) x) (le_def x (s 1)))
  have rightRun := both (prime_def y) (both (le_def (s 2) y) (le_def y (s 3)))
  have lhs := sum_def (sum_def p x) (s 5)
  have rhs := sum_def (sum_def (sum_def (s 7) h) y) (s 4)
  have wrap := either (eq_def lhs rhs)
    (either (eq_def (sum_def lhs (s 6)) rhs) (eq_def lhs (sum_def rhs (s 6))))
  exact both leftRun (both rightRun (both (prime_def p) (both (lt_def (s 9) p) wrap)))

private theorem adjacent_def (params : ∀ i, DefFun (fun t => v t i))
    (a : DefFun u) (b : DefFun w) : Known (fun t => adjacent (v t) (u t) (w t)) := by
  have l := sum_def b a
  have r := sum_def l (sum_def (sum_def a a) (numeral_def 2))
  unfold adjacent
  apply both (collect_def params l)
  apply both (collect_def params r)
  apply all_values
  have z := coordinate (α := α ⊕ Unit) (.inr ())
  exact implies (lt_def (append Unit l) z) (implies (lt_def z (append Unit r))
    (deny (collect_def (v := fun t => v (t ∘ Sum.inl)) (fun i => append Unit (params i)) z)))

/-- The quantifier over ten parameters is internal to the formula. -/
theorem square_def (h : HasLabels) (a : DefFun u) (b : DefFun w) :
    DefSet {x | w x = u x * u x} := by
  apply Known.change_iff (P := fun t => certificate (u t) (w t))
  · unfold certificate
    apply some_tuple
    let J := α ⊕ Fin 10
    let v := fun t : J → ℕ => t ∘ Sum.inr
    have params (i : Fin 10) : DefFun (fun t => v t i) := coordinate (Sum.inr i)
    have n := append (Fin 10) a
    have y := append (Fin 10) b
    apply both (adjacent_def (v := v) params zero_def zero_def)
    apply both
    · apply all_values
      apply all_values
      have i := coordinate (α := (J ⊕ Unit) ⊕ Unit) (.inl (.inr ()))
      have t := coordinate (α := (J ⊕ Unit) ⊕ Unit) (.inr ())
      let v' := fun x : (J ⊕ Unit) ⊕ Unit → ℕ => v (x ∘ Sum.inl ∘ Sum.inl)
      have w' := fun j => append Unit (append Unit (params j))
      have left := adjacent_def (v := v') w' i t
      have right := adjacent_def (v := v') w' (sum_def i one_def)
        (sum_def (sum_def (sum_def t i) i) one_def)
      exact implies (lt_def i (append Unit (append Unit n))) (implies left right)
    · apply all_values
      have t := coordinate (α := J ⊕ Unit) (.inr ())
      have left := adjacent_def (v := fun x => v (x ∘ Sum.inl))
        (fun j => append Unit (params j)) (append Unit n) t
      exact implies left (eq_def t (append Unit y))
  · exact fun t => certificate_iff h _ _

end

/-- Polarization expresses multiplication by three square graphs. -/
private theorem product_iff (x y z : ℕ) : x * y = z ↔
    ∃ t : Fin 3 → ℕ, t 0 = x * x ∧ t 1 = y * y ∧ t 2 = (x + y) * (x + y) ∧
      t 0 + t 1 + (z + z) = t 2 := by
  constructor
  · rintro rfl
    exact ⟨![x * x, y * y, (x + y) * (x + y)], rfl, rfl, rfl, by simp; ring⟩
  · rintro ⟨t, a, b, c, d⟩
    rw [a, b, c, show (x + y) * (x + y) = x * x + y * y + (x * y + x * y) by ring] at d
    omega

/-- The full graph on ℕ in the parameter-free first-order language of addition
and primality. The sole remaining input is the finite label condition. -/
theorem multiplication_definable (h : HasLabels) :
    (∅ : Set ℕ).Definable primeLanguage {x : Fin 3 → ℕ | x 0 * x 1 = x 2} := by
  refine Known.change_iff ?_ (fun x => (product_iff (x 0) (x 1) (x 2)).symm)
  apply some_tuple
  have v := fun i => coordinate (α := Fin 3 ⊕ Fin 3) (.inl i)
  have t := fun i => coordinate (α := Fin 3 ⊕ Fin 3) (.inr i)
  exact both (square_def h (v 0) (t 0)) (both (square_def h (v 1) (t 1))
    (both (square_def h (sum_def (v 0) (v 1)) (t 2))
      (eq_def (sum_def (sum_def (t 0) (t 1)) (sum_def (v 2) (v 2))) (t 2))))

end P0151.Definability
