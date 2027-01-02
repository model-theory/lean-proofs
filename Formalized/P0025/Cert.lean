module

public import Formalized.P0025.BDioph
public import Formalized.P0025.Digits
import Formalized.P0025.Exp
import PaperLib.NumberTheory.Diophantine.BoundedQuantifier

/-!
# P0025: a polynomial without zeros in a box

For a polynomial `Q (k, y₁, …, y_r)` with integer coefficients, the statement "`Q (k, y) ≠ 0` for
all `y` in the box `[0, m] ^ r`" is a bounded universal statement about `m` and `k`. We show that it
has a bounded Diophantine certificate, if a number `x` is given that is large in comparison with `m`
and `k` (`P0025.exists_noZeroCert`): there is a bounded Diophantine relation `Cert` such that
`Cert x m k` implies the statement, and such that `Cert x m k` holds if the statement is true and
`x` is larger than a tower of exponentials of a fixed height over `m + k`.

The certificate consists of the numbers that occur in `P0025.forall_evalAt_ne_zero_iff`: the powers
`β j = b ^ ((m + 1) ^ j)` for `j ≤ r`, the sums `S j i = ∑ τ ≤ m, τ ^ i * (β j) ^ τ`, and the two
numbers `ρ` and `Y` whose binomial coefficient has to be odd. The powers are defined by the relation
`E` of `P0025.exists_exp`, the sums by linear equations. That a binomial coefficient is odd is
expressed by a few more powers (`P0025.exists_oddChoose`).
-/

@[expose] public section

open Finset

namespace P0025

/-! ### Odd binomial coefficients -/

/-- The condition on the witnesses in the definition of "the binomial coefficient of `n` and `k` is
odd" by means of the relation `E x n l z`, which defines `z = n ^ l`. Here `v = 2 ^ n`, and the
binomial coefficient `2 * D + 1` is a digit of `W = (v + 2) ^ n` in base `v + 1`. -/
def OddChooseCond (E : ℕ → ℕ → ℕ → ℕ → Prop) (x n k v U W A D B : ℕ) : Prop :=
  E x 2 n v ∧ E x (v + 1) k U ∧ E x (v + 2) n W ∧
  W = (A * (v + 1) + (2 * D + 1)) * U + B ∧ B < U ∧ 2 * D < v

/-- There is a bounded Diophantine relation `O` such that `O x n k` implies that the binomial
coefficient of `n` and `k` is odd, and such that the converse is true if `x` is larger than a tower
of exponentials of a fixed height over `n + k`. -/
theorem exists_oddChoose : ∃ (O : ℕ → ℕ → ℕ → Prop) (s : ℕ),
    BDioph {v : Fin 3 → ℕ | O (v 0) (v 1) (v 2)} ∧
    (∀ x n k, O x n k → Odd (n.choose k)) ∧
    ∀ x n k, tower s (n + k + s) ≤ x → Odd (n.choose k) → O x n k := by
  obtain ⟨E, s, hEd, hE, hEe⟩ := exists_exp
  obtain ⟨s', hs'⟩ : TowerBdd fun t => tower s (2 ^ t + t + (2 + s)) :=
    (((TowerBdd.const 2).pow .id).add .id).tower s (2 + s)
  refine ⟨fun x n k => ∃ w : Fin 6 → ℕ, (∀ i, (w i : ℤ) ≤ x) ∧
    OddChooseCond E x n k (w 0) (w 1) (w 2) (w 3) (w 4) (w 5), s', ?_, ?_, ?_⟩
  · refine BDioph.exists_le (α := Fin 3) (β := Fin 6) (R := fun v w =>
      OddChooseCond E (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) ?_ (Poly.proj 0)
    unfold OddChooseCond
    refine (BDioph.subst₄ hEd ?_ ?_ ?_ ?_).and ((BDioph.subst₄ hEd ?_ ?_ ?_ ?_).and
      ((BDioph.subst₄ hEd ?_ ?_ ?_ ?_).and (by bdioph)))
    all_goals is_poly
  · rintro x n k ⟨w, -, h₁, h₂, h₃, h₄, h₅, h₆⟩
    rw [Nat.choose_eq_div_pow_mod, ← (hE _ _ _ _ h₁).1, ← (hE _ _ _ _ h₂).1,
      ← (hE _ _ _ _ h₃).1, h₄, mul_comm _ (w 1), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt h₅, add_zero, mul_comm (w 3), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨w 4, rfl⟩
  · intro x n k hx hodd
    have hx' := (hs' (n + k)).trans hx
    have hn : 2 ^ n ≤ 2 ^ (n + k) := Nat.pow_le_pow_right two_pos (by omega)
    have hp := Nat.two_pow_pos n
    have h₁ : E x 2 n (2 ^ n) :=
      hEe x 2 n le_rfl ((tower_mono (by omega)).trans hx')
    have h₂ : E x (2 ^ n + 1) k ((2 ^ n + 1) ^ k) :=
      hEe x _ k (by omega) ((tower_mono (by omega)).trans hx')
    have h₃ : E x (2 ^ n + 2) n ((2 ^ n + 2) ^ n) :=
      hEe x _ n (by omega) ((tower_mono (by omega)).trans hx')
    obtain ⟨D, hD⟩ := hodd
    have h₄ := Nat.choose_eq_div_pow_mod n k
    have hU : 0 < (2 ^ n + 1) ^ k := Nat.pow_pos (Nat.succ_pos _)
    have h₅ := Nat.div_add_mod ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) (2 ^ n + 1)
    have h₆ := Nat.div_add_mod ((2 ^ n + 2) ^ n) ((2 ^ n + 1) ^ k)
    have h₇ := Nat.mod_lt ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) (Nat.succ_pos (2 ^ n))
    rw [← h₄, hD] at h₅ h₇
    refine ⟨![2 ^ n, (2 ^ n + 1) ^ k, (2 ^ n + 2) ^ n,
      (2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k / (2 ^ n + 1), D, (2 ^ n + 2) ^ n % (2 ^ n + 1) ^ k],
      fun i => ?_, h₁, h₂, h₃, ?_, Nat.mod_lt _ hU, show 2 * D < 2 ^ n by omega⟩
    · have hv := (hE _ _ _ _ h₁).2
      have hW := (hE _ _ _ _ h₃).2
      refine Int.ofNat_le.2 ?_
      fin_cases i
      · exact hv
      · exact (hE _ _ _ _ h₂).2
      · exact hW
      · exact (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hW)
      · change D ≤ x
        omega
      · exact (Nat.mod_le _ _).trans hW
    · change (2 ^ n + 2) ^ n = ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k / (2 ^ n + 1) * (2 ^ n + 1) +
        (2 * D + 1)) * (2 ^ n + 1) ^ k + (2 ^ n + 2) ^ n % (2 ^ n + 1) ^ k
      rw [mul_comm (_ / _ / _), h₅, mul_comm, h₆]

/-! ### The certificate -/

/-- The condition on the numbers `β j`, `S j i`, `ρ` and `Y` of a certificate for "`Q (k, y) ≠ 0`
for all `y` in the box `[0, m] ^ r`", where `Q (k, y) ^ 2 ≤ 2 ^ e` in this box. The relation
`E x n l z` defines `z = n ^ l`, and `O x n k` defines "the binomial coefficient of `n` and `k` is
odd". -/
def CertCond {r d : ℕ} (Q : MvPolynomial (Option (Fin r)) ℤ) (E : ℕ → ℕ → ℕ → ℕ → Prop)
    (O : ℕ → ℕ → ℕ → Prop) (x m k e : ℕ) (β : Fin (r + 1) → ℕ) (S : Fin r → Fin (d + 1) → ℕ)
    (ρ Y : ℕ) : Prop :=
  E x 2 (e + 1) (β 0) ∧ (∀ j : Fin r, E x (β j.castSucc) (m + 1) (β j.succ)) ∧
  (∀ (j : Fin r) (i : Fin (d + 1)),
    β j.castSucc * ∑ l : Fin (d + 1), (i : ℕ).choose l * S j l + 0 ^ (i : ℕ) =
      S j i + (m + 1) ^ (i : ℕ) * β j.succ) ∧
  2 * ρ + 2 * ∏ j, S j 0 = β 0 * ∏ j, S j 0 ∧
  ∑ μ ∈ (Q ^ 2).support, (Q ^ 2).coeff μ * (k : ℤ) ^ μ none *
    ∏ j : Fin r, (S j (Fin.ofNat (d + 1) (μ (some j))) : ℤ) = Y + ∏ j : Fin r, (S j 0 : ℤ) ∧
  O x ρ Y

/-- The certificate is correct. -/
theorem CertCond.forall_evalAt_ne_zero {r d : ℕ} {Q : MvPolynomial (Option (Fin r)) ℤ}
    {E : ℕ → ℕ → ℕ → ℕ → Prop} {O : ℕ → ℕ → ℕ → Prop} {x m k e : ℕ} {β : Fin (r + 1) → ℕ}
    {S : Fin r → Fin (d + 1) → ℕ} {ρ Y : ℕ} (hE : ∀ x n l z, E x n l z → z = n ^ l)
    (hO : ∀ x n k, O x n k → Odd (n.choose k))
    (hd : ∀ μ ∈ (Q ^ 2).support, ∀ j, μ (some j) ≤ d) (he : 1 ≤ e)
    (hQ : ∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ^ 2 ≤ 2 ^ e)
    (h : CertCond Q E O x m k e β S ρ Y) :
    ∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hβ : ∀ j : Fin (r + 1), β j = (2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ) := fun j => by
    induction j using Fin.induction with
    | zero => rw [hE _ _ _ _ h₁, Fin.val_zero, pow_zero, pow_one]
    | succ j ih =>
      rw [hE _ _ _ _ (h₂ j), ih, Fin.val_succ, pow_succ (m + 1), pow_mul, Fin.val_castSucc]
  have hS : ∀ j i, S j i = geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) i := fun j i => by
    refine eq_geom ?_ (fun i => ?_) i
    · exact (Nat.le_self_pow e.succ_ne_zero 2).trans
        (Nat.le_self_pow (pow_ne_zero _ m.succ_ne_zero) _)
    · have h₇ := h₃ j i
      rwa [hE _ _ _ _ (h₂ j), hβ, Fin.val_castSucc] at h₇
  simp only [hS, Fin.val_zero] at h₄ h₅
  have hρ : ρ = (2 ^ e - 1) *
      ∏ j : Fin r, geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) 0 := by
    rw [hβ, Fin.val_zero, pow_zero, pow_one] at h₄
    generalize ∏ j : Fin r, geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) 0 = I at h₄ ⊢
    rw [pow_succ', mul_assoc] at h₄
    rw [Nat.sub_mul, one_mul]
    omega
  refine (forall_evalAt_ne_zero_iff Q he hQ).1 ⟨Y, h₅ ▸ sum_congr rfl fun μ hμ => ?_,
    hρ ▸ hO _ _ _ h₆⟩
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hd μ hμ j))]

/-- If the polynomial has no zero in the box, then there is a certificate, provided that the
relations `E` and `O` hold for the numbers that occur in it. -/
theorem exists_certCond {r d : ℕ} {Q : MvPolynomial (Option (Fin r)) ℤ}
    {E : ℕ → ℕ → ℕ → ℕ → Prop} {O : ℕ → ℕ → ℕ → Prop} {x m k e : ℕ}
    (hd : ∀ μ ∈ (Q ^ 2).support, ∀ j, μ (some j) ≤ d) (he : 1 ≤ e)
    (hQ : ∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ^ 2 ≤ 2 ^ e)
    (h : ∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ≠ 0)
    {β : Fin (r + 1) → ℕ} (hβ : ∀ j : Fin (r + 1), β j = (2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ))
    {S : Fin r → Fin (d + 1) → ℕ} (hS : ∀ j i, S j i = geom (m + 1) (β j.castSucc) i)
    {ρ : ℕ} (hρ : ρ = (2 ^ e - 1) * ∏ j, S j 0)
    (h₁ : E x 2 (e + 1) (2 ^ (e + 1)))
    (h₂ : ∀ j : Fin r, E x (β j.castSucc) (m + 1) (β j.castSucc ^ (m + 1)))
    (h₃ : ∀ Y ≤ ρ, Odd (ρ.choose Y) → O x ρ Y) :
    ∃ Y ≤ ρ, CertCond Q E O x m k e β S ρ Y := by
  obtain ⟨Y, hY, hodd⟩ := (forall_evalAt_ne_zero_iff Q he hQ).2 h
  have hS' : ∀ j i, S j i = geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) i := fun j i => by
    rw [hS, hβ, Fin.val_castSucc]
  have hβ' : ∀ j : Fin r, β j.succ = β j.castSucc ^ (m + 1) := fun j => by
    rw [hβ, hβ, Fin.val_succ, Fin.val_castSucc, pow_succ (m + 1), pow_mul]
  have hodd' : Odd (ρ.choose Y) := by
    simpa only [hρ, hS', Fin.val_zero] using hodd
  have hYρ : Y ≤ ρ := by
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at hodd'
    exact Nat.not_odd_zero hodd'
  refine ⟨Y, hYρ, ?_, fun j => ?_, fun j i => ?_, ?_, ?_, h₃ Y hYρ hodd'⟩
  · rwa [hβ, Fin.val_zero, pow_zero, pow_one]
  · rw [hβ']
    exact h₂ j
  · simp only [hS]
    rw [hβ', geom_eq]
  · rw [hρ, hβ, Fin.val_zero, pow_zero, pow_one]
    generalize ∏ j, S j 0 = I
    have := Nat.mul_le_mul_right I (Nat.two_pow_pos e)
    rw [pow_succ', mul_assoc, Nat.sub_mul, one_mul]
    omega
  · simp only [hS']
    refine Eq.trans (sum_congr rfl fun μ hμ => ?_) hY
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hd μ hμ j))]

/-- The square of `Q (k, y)` is bounded by a polynomial in `k` and `m` for all `y` in the box
`[0, m] ^ r`. -/
theorem exists_sq_evalAt_le {r : ℕ} (Q : MvPolynomial (Option (Fin r)) ℤ) :
    ∃ N c : ℕ, ∀ (k m : ℕ) (y : Fin r → ℕ), (∀ j, y j ≤ m) →
      evalAt Q k y ^ 2 ≤ ((N * (1 + k + r * m) ^ c) ^ 2 : ℕ) := by
  obtain ⟨p, hp⟩ := exists_poly_eval Q
  obtain ⟨N, c, h⟩ := exists_abs_le_polyBound p
  refine ⟨N, c, fun k m y hy => ?_⟩
  have h₁ : |evalAt Q k y| ≤ ((N * (1 + k + r * m) ^ c : ℕ) : ℤ) := by
    rw [evalAt, ← hp fun o => o.elim k y]
    refine (h _).trans (Int.ofNat_le.2 ?_)
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [Fintype.sum_option, add_assoc]
    have : ∑ j : Fin r, y j ≤ r * m := by
      simpa using sum_le_card_nsmul univ y m fun j _ => hy j
    simpa using this
  rw [Nat.cast_pow]
  exact sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2

/-- A finite sum of polynomial functions is a polynomial function. -/
theorem isPoly_sum {α ι : Type} (s : Finset ι) {f : ι → (α → ℕ) → ℤ} (h : ∀ i, IsPoly (f i)) :
    IsPoly fun v => ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPoly.const 0
  | insert i s hi ih => simpa only [sum_insert hi] using isPoly_add (h i) ih

/-- A finite product of polynomial functions is a polynomial function. -/
theorem isPoly_prod {α ι : Type} (s : Finset ι) {f : ι → (α → ℕ) → ℤ} (h : ∀ i, IsPoly (f i)) :
    IsPoly fun v => ∏ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPoly.const 1
  | insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih

/-- The variables for the witnesses in the condition `CertCond`: the numbers `β j`, the numbers
`S j i`, and the two numbers `ρ` and `Y`. -/
abbrev CertVar (r d : ℕ) : Type := (Fin (r + 1) ⊕ Fin r × Fin (d + 1)) ⊕ Fin 2

/-- The condition `CertCond` is bounded Diophantine, for an exponent `e` that is a polynomial in `k`
and `m`. -/
theorem bdioph_certCond {r d N c : ℕ} (Q : MvPolynomial (Option (Fin r)) ℤ)
    {E : ℕ → ℕ → ℕ → ℕ → Prop} {O : ℕ → ℕ → ℕ → Prop}
    (hE : BDioph {v : Fin 4 → ℕ | E (v 0) (v 1) (v 2) (v 3)})
    (hO : BDioph {v : Fin 3 → ℕ | O (v 0) (v 1) (v 2)}) :
    BDioph {u : Fin 3 ⊕ CertVar r d → ℕ |
      CertCond Q E O (u (.inl 0)) (u (.inl 1)) (u (.inl 2))
        ((N * (1 + u (.inl 2) + r * u (.inl 1)) ^ c) ^ 2 + 1) (fun j => u (.inr (.inl (.inl j))))
        (fun j i => u (.inr (.inl (.inr (j, i))))) (u (.inr (.inr 0))) (u (.inr (.inr 1)))} := by
  have hO' : BDioph {u : Fin 3 ⊕ CertVar r d → ℕ |
      O (u (.inl 0)) (u (.inr (.inr 0))) (u (.inr (.inr 1)))} :=
    hO.reindex (γ := Fin 3 ⊕ CertVar r d) ![.inl 0, .inr (.inr 0), .inr (.inr 1)]
  unfold CertCond
  refine (hE.subst₄ ?_ ?_ ?_ ?_).and ((BDioph.forall fun j => hE.subst₄ ?_ ?_ ?_ ?_).and
    ((BDioph.forall fun j => BDioph.forall fun i => bdioph_nat_eq ?_ ?_).and
    ((bdioph_nat_eq ?_ ?_).and ((bdioph_eq ?_ ?_).and hO'))))
  all_goals push_cast
  all_goals repeat first
    | exact IsPoly.proj _
    | exact IsPoly.const _
    | apply isPoly_add
    | apply IsPoly.mul
    | apply isPoly_pow
    | (apply isPoly_sum; intro)
    | (apply isPoly_prod; intro)

/-- There is a bounded Diophantine relation `Cert` such that `Cert x m k` implies that the
polynomial `Q (k, ·)` has no zero in the box `[0, m] ^ r`, and such that the converse is true if `x`
is larger than a tower of exponentials of a fixed height over `m + k`. -/
theorem exists_noZeroCert {r : ℕ} (Q : MvPolynomial (Option (Fin r)) ℤ) :
    ∃ (Cert : ℕ → ℕ → ℕ → Prop) (s : ℕ),
      BDioph {v : Fin 3 → ℕ | Cert (v 0) (v 1) (v 2)} ∧
      (∀ x m k, Cert x m k → ∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ≠ 0) ∧
      ∀ x m k, tower s (m + k + s) ≤ x →
        (∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ≠ 0) → Cert x m k := by
  obtain ⟨E, s₁, hEd, hE, hEe⟩ := exists_exp
  obtain ⟨O, s₂, hOd, hO, hOe⟩ := exists_oddChoose
  obtain ⟨N, c, hQ⟩ := exists_sq_evalAt_le Q
  obtain ⟨d, hd⟩ : ∃ d, ∀ μ ∈ (Q ^ 2).support, ∀ j, μ (some j) ≤ d :=
    ⟨(Q ^ 2).support.sup fun μ => univ.sup fun j => μ (some j), fun μ hμ j =>
      (le_sup (f := fun j => μ (some j)) (mem_univ j)).trans
        (le_sup (f := fun μ => univ.sup fun j => μ (some j)) hμ)⟩
  have hQ' : ∀ (k m : ℕ) (y : Fin r → ℕ), (∀ j, y j ≤ m) →
      evalAt Q k y ^ 2 ≤ 2 ^ ((N * (1 + k + r * m) ^ c) ^ 2 + 1) := fun k m y hy => by
    refine (hQ k m y hy).trans ?_
    exact_mod_cast (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  -- bounds for the exponent, for the powers `β j`, for the sums `S j i`, and for `ρ`
  obtain ⟨e, he, heb⟩ : ∃ e : ℕ → ℕ, (∀ m k, (N * (1 + k + r * m) ^ c) ^ 2 + 1 ≤ e (m + k)) ∧
      TowerBdd e :=
    ⟨fun t => (N * (1 + t + r * t) ^ c) ^ 2 + 1, fun m k => by dsimp only; gcongr <;> omega,
      (((TowerBdd.const N).mul ((((TowerBdd.const 1).add .id).add
        ((TowerBdd.const r).mul .id)).pow (.const c))).pow (.const 2)).add (.const 1)⟩
  obtain ⟨B, hB, hBb⟩ : ∃ B : ℕ → ℕ, (∀ m k, ∀ j ≤ r,
      (2 ^ ((N * (1 + k + r * m) ^ c) ^ 2 + 1 + 1)) ^ (m + 1) ^ j ≤ B (m + k)) ∧ TowerBdd B := by
    refine ⟨fun t => (2 ^ (e t + 1)) ^ (t + 1) ^ r, fun m k j hj => ?_,
      ((TowerBdd.const 2).pow (heb.add (.const 1))).pow
        ((TowerBdd.id.add (.const 1)).pow (.const r))⟩
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (he m k))) _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) ?_)
    exact (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hj)
  obtain ⟨T, hT, hTb⟩ : ∃ T : ℕ → ℕ, (∀ t, (t + 1) * ((t + 1) ^ d * B t) = T t) ∧ TowerBdd T :=
    ⟨_, fun _ => rfl,
      (TowerBdd.id.add (.const 1)).mul (((TowerBdd.id.add (.const 1)).pow (.const d)).mul hBb)⟩
  obtain ⟨P, hP, hPb⟩ : ∃ P : ℕ → ℕ, (∀ t, 2 ^ e t * T t ^ r = P t) ∧ TowerBdd P :=
    ⟨_, fun _ => rfl, ((TowerBdd.const 2).pow heb).mul (hTb.pow (.const r))⟩
  obtain ⟨s, hs⟩ := (((TowerBdd.const 2).add (heb.add (.const 1))).add
    ((hBb.add (TowerBdd.id.add (.const 1))).add (hTb.add (hPb.add hPb)))).tower
      (s₁ + s₂) (s₁ + s₂)
  refine ⟨fun x m k => ∃ w : CertVar r d → ℕ, (∀ i, (w i : ℤ) ≤ x) ∧
    CertCond Q E O x m k ((N * (1 + k + r * m) ^ c) ^ 2 + 1) (fun j => w (.inl (.inl j)))
      (fun j i => w (.inl (.inr (j, i)))) (w (.inr 0)) (w (.inr 1)), s, ?_, ?_, ?_⟩
  · exact BDioph.exists_le (α := Fin 3) (β := CertVar r d) (R := fun v w =>
      CertCond Q E O (v 0) (v 1) (v 2) ((N * (1 + v 2 + r * v 1) ^ c) ^ 2 + 1)
        (fun j => w (.inl (.inl j))) (fun j i => w (.inl (.inr (j, i)))) (w (.inr 0)) (w (.inr 1)))
      (bdioph_certCond Q hEd hOd) (Poly.proj 0)
  · rintro x m k ⟨w, -, hw⟩
    exact hw.forall_evalAt_ne_zero (fun x n l z h => (hE x n l z h).1) hO hd
      (Nat.le_add_left _ _) (hQ' k m)
  · intro x m k hx h
    -- `x` is large in comparison with all numbers that occur in the certificate
    have hx' : ∀ a, a ≤ 2 + (e (m + k) + 1) + (B (m + k) + (m + k + 1) +
        (T (m + k) + (P (m + k) + P (m + k)))) →
        a ≤ x ∧ tower s₁ (a + s₁) ≤ x ∧ tower s₂ (a + s₂) ≤ x := fun a ha => by
      have h₁ := (hs (m + k)).trans hx
      exact ⟨(le_tower _ _).trans ((tower_mono (by omega)).trans h₁),
        (tower_le_tower (Nat.le_add_right s₁ s₂) _).trans ((tower_mono (by omega)).trans h₁),
        (tower_le_tower (Nat.le_add_left s₂ s₁) _).trans ((tower_mono (by omega)).trans h₁)⟩
    have hem := he m k
    have hBm := hB m k
    have hQm := hQ' k m
    have he₀ : 1 ≤ (N * (1 + k + r * m) ^ c) ^ 2 + 1 := Nat.le_add_left _ _
    generalize (N * (1 + k + r * m) ^ c) ^ 2 + 1 = e₀ at hem hBm hQm he₀ ⊢
    obtain ⟨β, hβ⟩ : ∃ β : Fin (r + 1) → ℕ, ∀ j, β j = (2 ^ (e₀ + 1)) ^ (m + 1) ^ (j : ℕ) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : Fin r → Fin (d + 1) → ℕ, ∀ j i, S j i = geom (m + 1) (β j.castSucc) i :=
      ⟨_, fun _ _ => rfl⟩
    have hβ₂ : ∀ j, 2 ≤ β j := fun j => by
      rw [hβ]
      exact (Nat.le_self_pow e₀.succ_ne_zero 2).trans
        (Nat.le_self_pow (pow_ne_zero _ m.succ_ne_zero) _)
    have hβB : ∀ j, β j ≤ B (m + k) := fun j => by
      rw [hβ]
      exact hBm j (Nat.le_of_lt_succ j.2)
    have hST : ∀ j i, S j i ≤ T (m + k) := fun j i => by
      have h₂ : β j.castSucc ^ (m + 1) = β j.succ := by
        rw [hβ, hβ, Fin.val_succ, Fin.val_castSucc, pow_succ (m + 1), pow_mul]
      rw [hS, ← hT]
      refine (geom_le i.is_le (one_le_two.trans (hβ₂ _)) (h₂.trans_le (hβB _))).trans ?_
      gcongr <;> omega
    have hρP : (2 ^ e₀ - 1) * ∏ j, S j 0 ≤ P (m + k) := by
      rw [← hP]
      refine Nat.mul_le_mul ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right two_pos hem)) ?_
      exact (prod_le_pow_card _ _ _ fun j _ => hST j 0).trans_eq (by simp)
    obtain ⟨Y, hYρ, hY⟩ := exists_certCond (E := E) (O := O) (x := x) hd he₀ hQm h hβ hS rfl
      (hEe x 2 _ le_rfl (hx' _ (by omega)).2.1)
      (fun j => hEe x _ _ (hβ₂ _) (hx' _ (by have := hβB j.castSucc; omega)).2.1)
      fun Y hY => hOe x _ _ (hx' _ (by omega)).2.2
    refine ⟨Sum.elim (Sum.elim β fun p => S p.1 p.2) ![(2 ^ e₀ - 1) * ∏ j, S j 0, Y], ?_, hY⟩
    rintro ((j | ⟨j, i⟩) | i) <;> refine Int.ofNat_le.2 ?_
    · exact (hx' (β j) (by have := hβB j; omega)).1
    · exact (hx' (S j i) (by have := hST j i; omega)).1
    · fin_cases i
      · exact (hx' ((2 ^ e₀ - 1) * ∏ j, S j 0) (by omega)).1
      · exact (hx' Y (by omega)).1

end P0025
