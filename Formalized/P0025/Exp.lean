module

public import Formalized.P0025.BDioph
import Formalized.P0025.Chain
import Formalized.P0025.Curve
import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.Tactic.LinearCombination

/-!
# P0025: a bounded Diophantine definition of exponentiation

`P0025.exists_exp`: there is a bounded Diophantine relation `E` between four numbers such that
`E x n l z` implies `z = n ^ l`, and such that `E x n l (n ^ l)` holds whenever `n ≥ 2` and `x` is
larger than a tower of exponentials of a fixed height over `n + l`.

By a theorem of Matiyasevich the relation `z = n ^ l` itself is Diophantine, but in the usual
definitions the witnesses are not bounded by a polynomial in `n`, `l` and `z`. With the parameter
`x` a simple definition suffices. Let `(xᵢ, yᵢ)` be the solutions of the Pell equation
`s² - (a² - 1) t² = 1`. It is well known that `yᵢ` is congruent to `i` modulo `a - 1`, that
`xᵢ - yᵢ (a - n)` is congruent to `n ^ i` modulo `2 a n - n² - 1`, and that `a ^ i ≤ xᵢ`. We use the
relation of `P0025.exists_sqrtLog` to choose a number `x₁` such that `x₁²` is equal to `log x` up to
a constant factor, and take `a = C x₁² + x₁ + 3 + n` for a constant `C`. Then all solutions with
`xᵢ ≤ x` have an index `i < a - 1`. So the residue of `yᵢ` modulo `a - 1` determines the index `i`,
and `n ^ i` can be computed from the solution, if we know that `n ^ i` is small in comparison with
`a`. For this we use a second number `w ≤ log log x₁`, which tends to infinity with `x`
(`P0025.exists_iterLog`), and require that `n` and `l` are at most `w`.

At the beginning of the file there are some more closure properties of the class of bounded
Diophantine relations: quantifiers over tuples whose entries are bounded by a polynomial, and the
substitution of polynomials for the variables.
-/

@[expose] public section

namespace P0025

/-! ### Bounded Diophantine relations: bounded quantifiers and substitution -/

section Closure

variable {α β : Type} [Fintype α] [Fintype β]

/-- An existential quantifier over tuples whose entries are explicitly bounded by a polynomial. -/
theorem BDioph.exists_le {R : (α → ℕ) → (β → ℕ) → Prop}
    (hR : BDioph {u : α ⊕ β → ℕ | R (u ∘ Sum.inl) (u ∘ Sum.inr)}) (q : Poly α) :
    BDioph {v : α → ℕ | ∃ w : β → ℕ, (∀ j, (w j : ℤ) ≤ q v) ∧ R v w} := by
  have h : BDioph {u : α ⊕ β → ℕ |
      (∀ j, ((u ∘ Sum.inr) j : ℤ) ≤ q (u ∘ Sum.inl)) ∧ R (u ∘ Sum.inl) (u ∘ Sum.inr)} :=
    (BDioph.forall fun j => BDioph.le (Poly.proj (Sum.inr j)) (q.map Sum.inl)).and hR
  exact h.ex' q fun v w hw => ⟨w, hw.1, hw⟩

/-- Polynomials with values in `ℕ` can be substituted for the variables of a bounded Diophantine
relation. -/
theorem BDioph.subst {S : Set (β → ℕ)} (hS : BDioph S) (f : β → (α → ℕ) → ℕ)
    (hf : ∀ i, IsPoly fun v => (f i v : ℤ)) : BDioph {v : α → ℕ | (fun i => f i v) ∈ S} := by
  obtain ⟨P, hP⟩ : ∃ P : β → Poly α, ∀ i v, P i v = f i v :=
    ⟨fun i => ⟨_, hf i⟩, fun _ _ => rfl⟩
  have h : BDioph {u : α ⊕ β → ℕ |
      (∀ i, ((u (Sum.inr i) : ℕ) : ℤ) = P i (u ∘ Sum.inl)) ∧ u ∘ Sum.inr ∈ S} :=
    (BDioph.forall fun i => BDioph.eq (Poly.proj (Sum.inr i)) ((P i).map Sum.inl)).and
      (hS.reindex Sum.inr)
  refine (h.ex' (∑ i, P i) fun v w hw => ⟨w, fun j => ?_, hw⟩).congr fun v => ?_
  · rw [← polyEval_apply, map_sum]
    refine (hw.1 j).le.trans (Finset.single_le_sum (f := fun i => polyEval v (P i))
      (fun i _ => ?_) (Finset.mem_univ j))
    rw [polyEval_apply, hP]
    exact Int.natCast_nonneg _
  · constructor
    · rintro ⟨w, hw, hwS⟩
      have h₁ : (fun i => f i v) = w :=
        funext fun i => (Int.natCast_inj.1 ((hw i).trans (hP i v))).symm
      change (fun i => f i v) ∈ S
      rwa [h₁]
    · intro hv
      exact ⟨fun i => f i v, fun i => (hP i v).symm, hv⟩

omit [Fintype β] in
/-- Substitution of polynomials in a relation between four numbers. -/
theorem BDioph.subst₄ {R : ℕ → ℕ → ℕ → ℕ → Prop}
    (hR : BDioph {v : Fin 4 → ℕ | R (v 0) (v 1) (v 2) (v 3)}) {f₀ f₁ f₂ f₃ : (α → ℕ) → ℕ}
    (h₀ : IsPoly fun v => (f₀ v : ℤ)) (h₁ : IsPoly fun v => (f₁ v : ℤ))
    (h₂ : IsPoly fun v => (f₂ v : ℤ)) (h₃ : IsPoly fun v => (f₃ v : ℤ)) :
    BDioph {v | R (f₀ v) (f₁ v) (f₂ v) (f₃ v)} :=
  hR.subst ![f₀, f₁, f₂, f₃] fun i => by fin_cases i <;> assumption

end Closure

namespace Exp

/-! ### Some estimates -/

/-- The inequality `w * w ≤ 2 ^ w` for `w ≥ 4`. -/
theorem mul_self_le_two_pow {w : ℕ} (hw : 4 ≤ w) : w * w ≤ 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    rw [pow_succ]
    nlinarith

/-- If `n` and `l` are at most `log log y`, then `n ^ l ≤ y`. -/
theorem pow_le_of_two_pow_two_pow_le {n l w y : ℕ} (hw : 4 ≤ w) (hn : n ≤ w) (hl : l ≤ w)
    (h : 2 ^ 2 ^ w ≤ y) : n ^ l ≤ y :=
  calc n ^ l ≤ (2 ^ w) ^ l := Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) _
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_right (Nat.two_pow_pos _) hl
    _ = 2 ^ (w * w) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ w := Nat.pow_le_pow_right two_pos (mul_self_le_two_pow hw)
    _ ≤ y := h

/-- The modulus `2 a n - n² - 1` is at least `2 b` if `a = b + n`. -/
theorem two_mul_le_modulus {n b : ℕ} (hn : 1 ≤ n) : (2 * b : ℤ) ≤ n * n + 2 * b * n - 1 := by
  have h₁ : (2 * b * 1 : ℤ) ≤ 2 * b * n := by
    gcongr
    exact_mod_cast hn
  have h₂ : (1 : ℤ) ≤ n * n := by exact_mod_cast Nat.mul_pos hn hn
  omega

/-! ### The definition of exponentiation -/

/-- The condition on the witnesses `x₁, w, s, t, j, e₁, e₂` in the definition of `z = n ^ l` with
the parameter `x`. Here `x₁²` is `log x` up to a constant factor, and `n, l ≤ w ≤ log log x₁`.
The pair `(s, t)` is a solution of the Pell equation `s² - (a² - 1) t² = 1` for
`a = C x₁² + x₁ + 3 + n`, with `s ≤ x`. The numbers `t` and `l` are congruent modulo `a - 1`, and
`t (a - n) + z` and `s` are congruent modulo `2 a n - n² - 1`. -/
def Cond (R R₂ : ℕ → ℕ → Prop) (C x n l z x₁ w s t j e₁ e₂ : ℕ) : Prop :=
  R x x₁ ∧ R₂ x₁ w ∧ 4 ≤ w ∧ 1 ≤ n ∧ n ≤ w ∧ l ≤ w ∧ z ≤ x₁ ∧ z ≤ x ∧ s ≤ x ∧
  s * s + t * t = (C * x₁ ^ 2 + x₁ + 3 + n) * (C * x₁ ^ 2 + x₁ + 3 + n) * (t * t) + 1 ∧
  t = l + (C * x₁ ^ 2 + x₁ + 2 + n) * j ∧
  (t * (C * x₁ ^ 2 + x₁ + 3) + z - s : ℤ) =
    (n * n + 2 * (C * x₁ ^ 2 + x₁ + 3) * n - 1) * (e₁ - e₂)

/-- The definition is correct: the condition implies `z = n ^ l`. -/
theorem Cond.eq_pow {R R₂ : ℕ → ℕ → Prop} {C x n l z x₁ w s t j e₁ e₂ : ℕ}
    (hR : ∀ x m, R x m → x ≤ 2 ^ (C * m ^ 2)) (hR₂ : ∀ x m, R₂ x m → 2 ^ 2 ^ m ≤ x)
    (h : Cond R R₂ C x n l z x₁ w s t j e₁ e₂) : z = n ^ l := by
  obtain ⟨h₁, h₂, hw, hn, hnw, hlw, hz, -, hs, hp, ht, hd⟩ := h
  replace h₁ := hR _ _ h₁
  replace h₂ := hR₂ _ _ h₂
  have hpow : n ^ l ≤ x₁ := pow_le_of_two_pow_two_pow_le hw hnw hlw h₂
  have hwx : w ≤ x₁ := (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le.trans h₂
  have hA' : (C * x₁ ^ 2 : ℤ) = (C * x₁ ^ 2 : ℕ) := by push_cast; rfl
  rw [hA'] at hd
  clear hA'
  generalize C * x₁ ^ 2 = A at *
  have a1 : 1 < A + x₁ + 3 + n := by omega
  obtain ⟨i, rfl, rfl⟩ := Pell.eq_pell a1 ((Curve.pell_iff a1).1 hp)
  -- the index of the solution is less than `a - 1`, so it is equal to `l`
  have hi : i ≤ A := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_ (hs.trans h₁))
    exact (Nat.pow_le_pow_left a1 i).trans (Pell.xn_ge_a_pow a1 i)
  have hil : i = l := by
    have h₃ := Pell.yn_modEq_a_sub_one a1 i
    rw [show A + x₁ + 3 + n - 1 = A + x₁ + 2 + n by omega, ht] at h₃
    refine Nat.ModEq.eq_of_lt_of_lt (h₃.symm.trans ?_) (by omega) (by omega)
    simp [Nat.ModEq]
  subst hil
  -- so `z` and `n ^ l` are congruent, and both are smaller than the modulus
  have h₃ := Pell.x_sub_y_dvd_pow a1 n i
  have h₄ : ((n * n + 2 * (A + x₁ + 3) * n - 1 : ℤ)) ∣ (n ^ i : ℕ) - z := by
    have h₅ : (2 * ((A + x₁ + 3 + n : ℕ) : ℤ) * n - n * n - 1) =
        n * n + 2 * (A + x₁ + 3) * n - 1 := by push_cast; ring
    rw [h₅] at h₃
    have h₆ := h₃.sub (Dvd.intro _ hd.symm)
    convert h₆ using 1
    simp only [Pell.yz, Pell.xz]
    push_cast
    ring
  have h₇ : ((n ^ i : ℕ) : ℤ) - z = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h₄ ?_
    have hD := two_mul_le_modulus (b := A + x₁ + 3) hn
    push_cast at hD
    rw [abs_lt]
    constructor <;> omega
  omega

/-- If `x` is large in comparison with `x₁`, `n` and `l`, then there are witnesses for `z = n ^ l`,
and they are bounded by a polynomial in `x`. -/
theorem exists_cond {R R₂ : ℕ → ℕ → Prop} {C x n l x₁ w : ℕ} (hC : C ≠ 0)
    (h₁ : R x x₁) (hx : 2 ^ x₁ ^ 2 ≤ x ^ C) (h₂ : R₂ x₁ w) (hx₁ : 2 ^ 2 ^ w ≤ x₁)
    (hn : 1 ≤ n) (hw : n + l + (3 * C + 7) ≤ w) :
    ∃ s t j e₁ e₂, (x₁ ≤ x ∧ w ≤ x ∧ s ≤ x ∧ t ≤ x ∧ j ≤ x ∧ e₁ ≤ x * (x + 1) ∧ e₂ ≤ x) ∧
      Cond R R₂ C x n l (n ^ l) x₁ w s t j e₁ e₂ := by
  have hpow : n ^ l ≤ x₁ :=
    pow_le_of_two_pow_two_pow_le (by omega) (by omega) (by omega) hx₁
  have hww : w * w ≤ x₁ := (mul_self_le_two_pow_two_pow w).trans hx₁
  have h7w : 7 * w ≤ x₁ := (Nat.mul_le_mul_right w (by omega)).trans hww
  have h₃ : 3 * w * C ≤ x₁ := by
    refine le_trans ?_ hww
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right w (by omega)
  -- the powers of `2 a` up to the exponent `w` are at most `x`
  have h₄ : 2 * (C * x₁ ^ 2 + x₁ + 3 + n) ≤ x₁ ^ 3 := by
    have h₅ : (2 * C + 1) * x₁ ^ 2 ≤ x₁ * x₁ ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h₆ : 6 * x₁ ≤ x₁ ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    calc 2 * (C * x₁ ^ 2 + x₁ + 3 + n) ≤ (2 * C + 1) * x₁ ^ 2 := by
          rw [add_mul, one_mul, mul_assoc]
          omega
      _ ≤ x₁ ^ 3 := h₅.trans_eq (pow_succ' _ _).symm
  have h₅ : (2 * (C * x₁ ^ 2 + x₁ + 3 + n)) ^ w ≤ x := by
    refine (Nat.pow_le_pow_iff_left hC).1 ?_
    calc ((2 * (C * x₁ ^ 2 + x₁ + 3 + n)) ^ w) ^ C ≤ ((x₁ ^ 3) ^ w) ^ C :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left h₄ _) _
      _ = x₁ ^ (3 * w * C) := by rw [← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ (2 ^ x₁) ^ (3 * w * C) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (x₁ * (3 * w * C)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ x₁ ^ 2 := Nat.pow_le_pow_right two_pos (by rw [sq]; exact Nat.mul_le_mul_left _ h₃)
      _ ≤ x ^ C := hx
  have h₆ : 2 * (C * x₁ ^ 2 + x₁ + 3 + n) ≤ x := (Nat.le_self_pow (by omega) _).trans h₅
  clear hx h₄
  unfold Cond
  have hA' : (C * x₁ ^ 2 : ℤ) = (C * x₁ ^ 2 : ℕ) := by push_cast; rfl
  simp only [hA']
  clear hA'
  generalize C * x₁ ^ 2 = A at *
  -- the solution with the index `l`
  have a1 : 1 < A + x₁ + 3 + n := by omega
  have hp := (Curve.pell_iff a1).2 (Pell.pell_eq a1 l)
  have hs : Pell.xn a1 l ≤ x :=
    (Curve.xn_le_pow a1 l).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h₅)
  have ht : Pell.yn a1 l ≤ x := by
    refine le_trans (Nat.mul_self_le_mul_self_iff.1 ?_) hs
    have h₇ : 2 * (Pell.yn a1 l * Pell.yn a1 l) ≤
        (A + x₁ + 3 + n) * (A + x₁ + 3 + n) * (Pell.yn a1 l * Pell.yn a1 l) := by
      refine Nat.mul_le_mul_right _ (le_trans (by omega : 2 ≤ (A + x₁ + 3 + n) * 1) ?_)
      exact Nat.mul_le_mul_left _ a1.le
    omega
  obtain ⟨j, hj⟩ : A + x₁ + 2 + n ∣ Pell.yn a1 l - l := by
    have h₇ := Pell.yn_modEq_a_sub_one a1 l
    rw [show A + x₁ + 3 + n - 1 = A + x₁ + 2 + n by omega] at h₇
    exact (Nat.modEq_iff_dvd' (Pell.yn_ge_n a1 l)).1 h₇.symm
  have hj' : Pell.yn a1 l = l + (A + x₁ + 2 + n) * j := by
    have := Pell.yn_ge_n a1 l
    omega
  obtain ⟨e, he⟩ := Pell.x_sub_y_dvd_pow a1 n l
  have hD := two_mul_le_modulus (b := A + x₁ + 3) hn
  have he' : (Pell.yn a1 l * (A + x₁ + 3) + (n ^ l : ℕ) - Pell.xn a1 l : ℤ) =
      (n * n + 2 * (A + x₁ + 3) * n - 1) * e := by
    simp only [Pell.yz, Pell.xz] at he
    push_cast at he ⊢
    linear_combination he
  push_cast at hD
  replace hD : (1 : ℤ) ≤ n * n + 2 * (A + x₁ + 3) * n - 1 := by omega
  have h₇ : (Pell.yn a1 l * (A + x₁ + 3) : ℤ) ≤ x * x := by
    exact_mod_cast Nat.mul_le_mul ht (by omega : A + x₁ + 3 ≤ x)
  have h₈ : (0 : ℤ) ≤ Pell.yn a1 l * (A + x₁ + 3) := by positivity
  have he₁ : e ≤ x * x + x := by
    rcases le_total e 0 with h | h
    · exact h.trans (by positivity)
    · have := le_mul_of_one_le_left h hD
      omega
  have he₂ : -e ≤ x := by
    rcases le_total 0 e with h | h
    · exact (neg_nonpos.2 h).trans (by positivity)
    · have := le_mul_of_one_le_left (neg_nonneg.2 h) hD
      rw [mul_neg, ← he'] at this
      omega
  refine ⟨Pell.xn a1 l, Pell.yn a1 l, j, e.toNat, (-e).toNat, ⟨?_, ?_, hs, ht, ?_, ?_, ?_⟩,
    h₁, h₂, by omega, hn, by omega, by omega, hpow, by omega, hs, hp, hj', ?_⟩
  · omega
  · omega
  · refine le_trans ?_ ht
    rw [hj']
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _)
  · rw [Int.toNat_le]
    push_cast
    rw [mul_add, mul_one]
    exact he₁
  · rw [Int.toNat_le]
    exact he₂
  · rw [Int.toNat_sub_toNat_neg]
    exact he'

end Exp

/-- There is a bounded Diophantine relation `E` such that `E x n l z` implies `z = n ^ l` (and
`z ≤ x`), and such that `E x n l (n ^ l)` is true for all `n ≥ 2` and `l` if `x` is larger than a
tower of exponentials of a fixed height over `n + l`. -/
theorem exists_exp : ∃ (E : ℕ → ℕ → ℕ → ℕ → Prop) (s : ℕ),
    BDioph {v : Fin 4 → ℕ | E (v 0) (v 1) (v 2) (v 3)} ∧
    (∀ x n l z, E x n l z → z = n ^ l ∧ z ≤ x) ∧
    ∀ x n l, 2 ≤ n → tower s (n + l + s) ≤ x → E x n l (n ^ l) := by
  obtain ⟨R, C, X₀, hRd, hRe, hR⟩ := exists_sqrtLog
  obtain ⟨R₂, X₂, s₂, hR₂d, hR₂e, hR₂⟩ := exists_iterLog 2
  have hC : C ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hRe (max X₀ 2) (le_max_left _ _)
    have h₁ := (hR _ _ hm).2
    rw [zero_mul, pow_zero] at h₁
    exact absurd ((le_max_right X₀ 2).trans h₁) (by decide)
  obtain ⟨s, hs⟩ : TowerBdd fun u =>
      2 ^ (C * tower s₂ (u + (3 * C + 7 + s₂)) ^ 2) + (X₀ + 2 ^ (C * X₂ ^ 2) + 1) :=
    ((TowerBdd.const 2).pow ((TowerBdd.const C).mul
      ((TowerBdd.id.tower s₂ _).pow (.const 2)))).add (.const _)
  refine ⟨fun x n l z => ∃ u : Fin 7 → ℕ, (∀ i, (u i : ℤ) ≤ x * (x + 1)) ∧
    Exp.Cond R R₂ C x n l z (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6), s, ?_, ?_, ?_⟩
  · refine BDioph.exists_le (α := Fin 4) (β := Fin 7) (R := fun v u =>
      Exp.Cond R R₂ C (v 0) (v 1) (v 2) (v 3) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6)) ?_
      (Poly.proj 0 * (Poly.proj 0 + 1))
    have h₁ : BDioph {v : Fin 4 ⊕ Fin 7 → ℕ | R (v (.inl 0)) (v (.inr 0))} :=
      hRd.reindex (γ := Fin 4 ⊕ Fin 7) ![.inl 0, .inr 0]
    have h₂ : BDioph {v : Fin 4 ⊕ Fin 7 → ℕ | R₂ (v (.inr 0)) (v (.inr 1))} :=
      hR₂d.reindex (γ := Fin 4 ⊕ Fin 7) ![.inr 0, .inr 1]
    unfold Exp.Cond
    bdioph
  · rintro x n l z ⟨u, -, hu⟩
    exact ⟨hu.eq_pow (fun x m h => (hR x m h).2) (fun x m h => (hR₂ x m h).1),
      hu.2.2.2.2.2.2.2.1⟩
  · intro x n l hn hx
    obtain ⟨hx₀, hx₂, hx₃⟩ : X₀ ≤ x ∧ 2 ^ (C * X₂ ^ 2) < x ∧
        2 ^ (C * tower s₂ (n + l + (3 * C + 7 + s₂)) ^ 2) < x := by
      replace hx := (hs (n + l)).trans hx
      beta_reduce at hx
      generalize 2 ^ (C * X₂ ^ 2) = y at hx ⊢
      generalize 2 ^ (C * tower s₂ (n + l + (3 * C + 7 + s₂)) ^ 2) = y' at hx ⊢
      omega
    obtain ⟨x₁, h₁⟩ := hRe x hx₀
    obtain ⟨h₁', h₁''⟩ := hR x x₁ h₁
    have hx₁ : X₂ ≤ x₁ := by
      by_contra! h
      exact hx₂.not_ge (h₁''.trans (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h.le 2))))
    obtain ⟨w, h₂⟩ := hR₂e x₁ hx₁
    obtain ⟨h₂', h₂''⟩ := hR₂ x₁ w h₂
    have hw : n + l + (3 * C + 7) ≤ w := by
      by_contra! h
      have h₃ := h₂''.trans (tower_mono (show w + s₂ ≤ n + l + (3 * C + 7 + s₂) by omega))
      exact hx₃.not_ge (h₁''.trans (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h₃ 2))))
    obtain ⟨s', t, j, e₁, e₂, hb, h⟩ :=
      Exp.exists_cond (l := l) hC h₁ h₁' h₂ h₂' (by omega : 1 ≤ n) hw
    refine ⟨![x₁, w, s', t, j, e₁, e₂], fun i => ?_, h⟩
    have hxx : x ≤ x * (x + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆⟩ := hb
    have : ![x₁, w, s', t, j, e₁, e₂] i ≤ x * (x + 1) := by
      fin_cases i
      exacts [b₀.trans hxx, b₁.trans hxx, b₂.trans hxx, b₃.trans hxx, b₄.trans hxx, b₅,
        b₆.trans hxx]
    exact_mod_cast this

end P0025
