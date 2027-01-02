module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.Dioph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P0025: bounded Diophantine relations

A set `S` of tuples of natural numbers is *Diophantine* if there is a polynomial `p` with integer
coefficients such that `v ∈ S` if and only if `p (v, w) = 0` for some tuple `w` of natural numbers.
It is *bounded Diophantine* (`P0025.BDioph`) if, moreover, for every `v ∈ S` there is such a witness
`w` that is bounded by a fixed polynomial in `v`. Let `R` be a bounded Diophantine relation, and let
`q` be a polynomial. If it is true that for all `v` there is some `w ≤ q(v)` with `R(v, w)`, then
this statement can be written as a sentence of the theory `∀E₁(ℕ)`.

We show that this class of relations contains the polynomial equations and inequalities and is
closed under conjunction, disjunction, renaming of variables, and existential quantifiers for which
there is a polynomial bound. The polynomials are those of Mathlib's file on Diophantine sets.

The tactic `is_poly` proves that a function is a polynomial, and the tactic `bdioph` proves that a
relation that is composed of equations and inequalities between polynomials, by conjunctions and
disjunctions, is bounded Diophantine.

At the end we define the function `P0025.tower r k = 2 ^ 2 ^ … ^ k`.
-/

@[expose] public section

namespace P0025

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-! ### Polynomial bounds -/

/-- The polynomial bound `N * (1 + ∑ i, v i) ^ d`. -/
def polyBound {α : Type} [Fintype α] (N d : ℕ) (v : α → ℕ) : ℕ := N * (1 + ∑ i, v i) ^ d

/-- The bound `polyBound N d` increases with `N` and with `d`. -/
theorem polyBound_mono {N N' d d' : ℕ} (hN : N ≤ N') (hd : d ≤ d') (v : α → ℕ) :
    polyBound N d v ≤ polyBound N' d' v :=
  Nat.mul_le_mul hN (Nat.pow_le_pow_right (by omega) hd)

/-- Every entry of a tuple is at most `polyBound 1 1` of the tuple. -/
theorem le_polyBound (v : α → ℕ) (i : α) : v i ≤ polyBound 1 1 v := by
  have := Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
  rw [polyBound, one_mul, pow_one]
  omega

/-- Every polynomial function is bounded by a function `P0025.polyBound N d`. -/
theorem exists_abs_le_polyBound (p : Poly α) : ∃ N d : ℕ, ∀ v, |p v| ≤ (polyBound N d v : ℤ) := by
  induction p using Poly.induction with
  | H1 i => exact ⟨1, 1, fun v => by simpa using le_polyBound v i⟩
  | H2 n => exact ⟨n.natAbs, 0, fun v => by simp [polyBound]⟩
  | H3 f g hf hg =>
    obtain ⟨N, d, h⟩ := hf
    obtain ⟨N', d', h'⟩ := hg
    refine ⟨N + N', d + d', fun v => ?_⟩
    have h₁ : polyBound N d v + polyBound N' d' v ≤ polyBound (N + N') (d + d') v := by
      have h₂ : polyBound N d v ≤ N * (1 + ∑ i, v i) ^ (d + d') :=
        polyBound_mono le_rfl (Nat.le_add_right d d') v
      have h₃ : polyBound N' d' v ≤ N' * (1 + ∑ i, v i) ^ (d + d') :=
        polyBound_mono le_rfl (Nat.le_add_left d' d) v
      exact (Nat.add_le_add h₂ h₃).trans_eq (add_mul _ _ _).symm
    calc |(f - g) v| = |f v - g v| := rfl
      _ ≤ |f v| + |g v| := abs_sub _ _
      _ ≤ polyBound N d v + polyBound N' d' v := add_le_add (h v) (h' v)
      _ ≤ polyBound (N + N') (d + d') v := by exact_mod_cast h₁
  | H4 f g hf hg =>
    obtain ⟨N, d, h⟩ := hf
    obtain ⟨N', d', h'⟩ := hg
    refine ⟨N * N', d + d', fun v => ?_⟩
    calc |(f * g) v| = |f v| * |g v| := abs_mul _ _
      _ ≤ polyBound N d v * polyBound N' d' v :=
        mul_le_mul (h v) (h' v) (abs_nonneg _) (Int.natCast_nonneg _)
      _ = polyBound (N * N') (d + d') v := by
        simp only [polyBound]
        push_cast
        ring

/-! ### Bounded Diophantine sets -/

/-- A set of tuples of natural numbers is *bounded Diophantine* if there are an integer polynomial
`p` and a polynomial bound such that `p (v, w) = 0` implies `v ∈ S`, and for every `v ∈ S` there is
some `w` below the bound with `p (v, w) = 0`. -/
def BDioph {α : Type} [Fintype α] (S : Set (α → ℕ)) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (p : Poly (α ⊕ β)) (N d : ℕ),
    (∀ v w, p (Sum.elim v w) = 0 → v ∈ S) ∧
    ∀ v ∈ S, ∃ w : β → ℕ, (∀ j, w j ≤ polyBound N d v) ∧ p (Sum.elim v w) = 0

/-- A set with the same elements as a bounded Diophantine set is bounded Diophantine. -/
theorem BDioph.congr {S S' : Set (α → ℕ)} (h : BDioph S) (H : ∀ v, v ∈ S ↔ v ∈ S') :
    BDioph S' := by
  rwa [← Set.ext H]

/-- The set of zeros of a polynomial is bounded Diophantine. -/
theorem BDioph.eq_zero (p : Poly α) : BDioph {v | p v = 0} :=
  ⟨Empty, inferInstance, p.map Sum.inl, 0, 0, fun _ _ h => h, fun _ h => ⟨nofun, nofun, h⟩⟩

/-- An equation between two polynomials defines a bounded Diophantine set. -/
theorem BDioph.eq (p q : Poly α) : BDioph {v | p v = q v} :=
  (BDioph.eq_zero (p - q)).congr fun v => sub_eq_zero (a := p v) (b := q v)

/-- An inequality `p ≤ q` between two polynomials defines a bounded Diophantine set. -/
theorem BDioph.le (p q : Poly α) : BDioph {v | p v ≤ q v} := by
  obtain ⟨N, d, h⟩ := exists_abs_le_polyBound (q - p)
  refine ⟨Unit, inferInstance, (q - p).map Sum.inl - Poly.proj (Sum.inr ()), N, d,
    fun v w hv => ?_, fun v hv => ⟨fun _ => (q v - p v).toNat, fun _ => ?_, ?_⟩⟩
  · have hv' : q v - p v - w () = 0 := hv
    change p v ≤ q v
    omega
  · have h' : |q v - p v| ≤ (polyBound N d v : ℤ) := h v
    have := le_abs_self (q v - p v)
    change (q v - p v).toNat ≤ polyBound N d v
    omega
  · have hv' : p v ≤ q v := hv
    change q v - p v - ((q v - p v).toNat : ℤ) = 0
    omega

/-- An inequality `p < q` between two polynomials defines a bounded Diophantine set. -/
theorem BDioph.lt (p q : Poly α) : BDioph {v | p v < q v} :=
  (BDioph.le (p + 1) q).congr fun v => Int.add_one_le_iff (a := p v) (b := q v)

/-- An inequality `p ≠ q` between two polynomials defines a bounded Diophantine set. -/
theorem BDioph.ne (p q : Poly α) : BDioph {v | p v ≠ q v} :=
  (BDioph.lt 0 ((p - q) * (p - q))).congr fun v => by
    change 0 < (p v - q v) * (p v - q v) ↔ p v ≠ q v
    rw [mul_self_pos, sub_ne_zero]

/-- The conjunction of two bounded Diophantine relations is bounded Diophantine. -/
theorem BDioph.and {P Q : (α → ℕ) → Prop} (hP : BDioph {v | P v}) (hQ : BDioph {v | Q v}) :
    BDioph {v | P v ∧ Q v} := by
  obtain ⟨β, _, p, N, d, h₁, h₂⟩ := hP
  obtain ⟨γ, _, q, N', d', h₁', h₂'⟩ := hQ
  have e₁ : ∀ (v : α → ℕ) (w : β ⊕ γ → ℕ),
      Sum.elim v w ∘ Sum.map id Sum.inl = Sum.elim v (w ∘ Sum.inl) := fun v w =>
    funext fun | .inl _ => rfl | .inr _ => rfl
  have e₂ : ∀ (v : α → ℕ) (w : β ⊕ γ → ℕ),
      Sum.elim v w ∘ Sum.map id Sum.inr = Sum.elim v (w ∘ Sum.inr) := fun v w =>
    funext fun | .inl _ => rfl | .inr _ => rfl
  refine ⟨β ⊕ γ, inferInstance, p.map (Sum.map id Sum.inl) * p.map (Sum.map id Sum.inl) +
    q.map (Sum.map id Sum.inr) * q.map (Sum.map id Sum.inr), N + N', d + d', fun v w h => ?_,
    fun v ⟨hv, hv'⟩ => ?_⟩
  · have h' : p (Sum.elim v w ∘ Sum.map id Sum.inl) * p (Sum.elim v w ∘ Sum.map id Sum.inl) +
        q (Sum.elim v w ∘ Sum.map id Sum.inr) * q (Sum.elim v w ∘ Sum.map id Sum.inr) = 0 := h
    rw [e₁, e₂, mul_self_add_mul_self_eq_zero] at h'
    exact ⟨h₁ _ _ h'.1, h₁' _ _ h'.2⟩
  · obtain ⟨w, hw, hpw⟩ := h₂ v hv
    obtain ⟨w', hw', hqw⟩ := h₂' v hv'
    refine ⟨Sum.elim w w', ?_, ?_⟩
    · rintro (j | j)
      · exact (hw j).trans (polyBound_mono (by omega) (by omega) v)
      · exact (hw' j).trans (polyBound_mono (by omega) (by omega) v)
    · change p (Sum.elim v (Sum.elim w w') ∘ Sum.map id Sum.inl) * _ +
        q (Sum.elim v (Sum.elim w w') ∘ Sum.map id Sum.inr) * _ = 0
      rw [e₁, e₂, Sum.elim_comp_inl, Sum.elim_comp_inr, hpw, hqw]
      simp

/-- The disjunction of two bounded Diophantine relations is bounded Diophantine. -/
theorem BDioph.or {P Q : (α → ℕ) → Prop} (hP : BDioph {v | P v}) (hQ : BDioph {v | Q v}) :
    BDioph {v | P v ∨ Q v} := by
  obtain ⟨β, _, p, N, d, h₁, h₂⟩ := hP
  obtain ⟨γ, _, q, N', d', h₁', h₂'⟩ := hQ
  have e₁ : ∀ (v : α → ℕ) (w : β ⊕ γ → ℕ),
      Sum.elim v w ∘ Sum.map id Sum.inl = Sum.elim v (w ∘ Sum.inl) := fun v w =>
    funext fun | .inl _ => rfl | .inr _ => rfl
  have e₂ : ∀ (v : α → ℕ) (w : β ⊕ γ → ℕ),
      Sum.elim v w ∘ Sum.map id Sum.inr = Sum.elim v (w ∘ Sum.inr) := fun v w =>
    funext fun | .inl _ => rfl | .inr _ => rfl
  refine ⟨β ⊕ γ, inferInstance, p.map (Sum.map id Sum.inl) * q.map (Sum.map id Sum.inr), N + N',
    d + d', fun v w h => ?_, ?_⟩
  · have h' : p (Sum.elim v w ∘ Sum.map id Sum.inl) * q (Sum.elim v w ∘ Sum.map id Sum.inr) = 0 := h
    rw [e₁, e₂, mul_eq_zero] at h'
    exact h'.imp (h₁ _ _) (h₁' _ _)
  · rintro v (hv | hv)
    · obtain ⟨w, hw, hpw⟩ := h₂ v hv
      refine ⟨Sum.elim w fun _ => 0, ?_, ?_⟩
      · rintro (j | j)
        · exact (hw j).trans (polyBound_mono (by omega) (by omega) v)
        · exact Nat.zero_le _
      · change p (Sum.elim v (Sum.elim w _) ∘ Sum.map id Sum.inl) * _ = 0
        rw [e₁, Sum.elim_comp_inl, hpw, zero_mul]
    · obtain ⟨w, hw, hqw⟩ := h₂' v hv
      refine ⟨Sum.elim (fun _ => 0) w, ?_, ?_⟩
      · rintro (j | j)
        · exact Nat.zero_le _
        · exact (hw j).trans (polyBound_mono (by omega) (by omega) v)
      · change _ * q (Sum.elim v (Sum.elim _ w) ∘ Sum.map id Sum.inr) = 0
        rw [e₂, Sum.elim_comp_inr, hqw, mul_zero]

/-- Renaming and identification of variables. -/
theorem BDioph.reindex {S : Set (α → ℕ)} (hS : BDioph S) (f : α → γ) :
    BDioph {v : γ → ℕ | v ∘ f ∈ S} := by
  obtain ⟨β, _, p, N, d, h₁, h₂⟩ := hS
  have e : ∀ (v : γ → ℕ) (w : β → ℕ),
      Sum.elim v w ∘ Sum.map f id = Sum.elim (v ∘ f) w := fun v w =>
    funext fun | .inl _ => rfl | .inr _ => rfl
  refine ⟨β, inferInstance, p.map (Sum.map f id), N * (1 + Fintype.card α) ^ d, d,
    fun v w h => h₁ _ w ?_, fun v hv => ?_⟩
  · rw [← e]
    exact h
  · obtain ⟨w, hw, hpw⟩ := h₂ _ hv
    refine ⟨w, fun j => (hw j).trans ?_, ?_⟩
    · have h₃ : ∑ i, (v ∘ f) i ≤ Fintype.card α * ∑ i, v i := by
        rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ (f i))
      have h₄ : 1 + ∑ i, (v ∘ f) i ≤ (1 + Fintype.card α) * (1 + ∑ i, v i) := by
        rw [show (1 + Fintype.card α) * (1 + ∑ i, v i) =
          1 + Fintype.card α * ∑ i, v i + (Fintype.card α + ∑ i, v i) by ring]
        exact (Nat.add_le_add_left h₃ 1).trans (Nat.le_add_right _ _)
      calc N * (1 + ∑ i, (v ∘ f) i) ^ d ≤ N * ((1 + Fintype.card α) * (1 + ∑ i, v i)) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄ d)
        _ = N * (1 + Fintype.card α) ^ d * (1 + ∑ i, v i) ^ d := by rw [mul_pow, mul_assoc]
    · change p (Sum.elim v w ∘ Sum.map f id) = 0
      rw [e, hpw]

/-- An existential quantifier over tuples preserves bounded Diophantine sets if, whenever there is a
witness, there is one that satisfies a polynomial bound. -/
theorem BDioph.ex {S : Set (α ⊕ β → ℕ)} (hS : BDioph S) (N d : ℕ)
    (hb : ∀ v w, Sum.elim v w ∈ S → ∃ w', (∀ j, w' j ≤ polyBound N d v) ∧ Sum.elim v w' ∈ S) :
    BDioph {v : α → ℕ | ∃ w : β → ℕ, Sum.elim v w ∈ S} := by
  obtain ⟨γ, _, p, N', d', h₁, h₂⟩ := hS
  have e : ∀ (v : α → ℕ) (w : β ⊕ γ → ℕ), Sum.elim v w ∘ Equiv.sumAssoc α β γ =
      Sum.elim (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := fun v w =>
    funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl
  refine ⟨β ⊕ γ, inferInstance, p.map (Equiv.sumAssoc α β γ),
    N + N' * (1 + Fintype.card β * N) ^ d', d + (d + 1) * d', fun v w h => ⟨w ∘ Sum.inl, ?_⟩,
    fun v ⟨w, hw⟩ => ?_⟩
  · refine h₁ _ (w ∘ Sum.inr) ?_
    rw [← e]
    exact h
  · obtain ⟨w', hw', hS'⟩ := hb v w hw
    obtain ⟨u, hu, hpu⟩ := h₂ _ hS'
    refine ⟨Sum.elim w' u, ?_, ?_⟩
    · rintro (j | j)
      · exact (hw' j).trans (polyBound_mono (by omega) (by omega) v)
      · refine (hu j).trans (le_trans ?_
          (polyBound_mono (Nat.le_add_left _ N) (Nat.le_add_left _ d) v))
        have h₃ : ∑ i, w' i ≤ Fintype.card β * (N * (1 + ∑ i, v i) ^ d) := by
          rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i _ => hw' i
        have h₄ : 1 ≤ (1 + ∑ i, v i) ^ d := Nat.one_le_pow _ _ (by omega)
        have h₅ : 1 + ∑ i, Sum.elim v w' i ≤
            (1 + Fintype.card β * N) * (1 + ∑ i, v i) ^ (d + 1) := by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          have h₆ : (1 + ∑ i, v i) ^ d ≤ (1 + ∑ i, v i) ^ (d + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h₇ : 1 + ∑ i, v i ≤ (1 + ∑ i, v i) ^ (d + 1) := by
            rw [pow_succ]
            exact Nat.le_mul_of_pos_left _ (by omega)
          calc 1 + (∑ i, v i + ∑ i, w' i)
              ≤ (1 + ∑ i, v i) ^ (d + 1) +
                Fintype.card β * (N * (1 + ∑ i, v i) ^ (d + 1)) := by
                rw [← add_assoc]
                exact Nat.add_le_add h₇ (h₃.trans
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₆)))
            _ = (1 + Fintype.card β * N) * (1 + ∑ i, v i) ^ (d + 1) := by ring
        calc N' * (1 + ∑ i, Sum.elim v w' i) ^ d'
            ≤ N' * ((1 + Fintype.card β * N) * (1 + ∑ i, v i) ^ (d + 1)) ^ d' :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₅ d')
          _ = N' * (1 + Fintype.card β * N) ^ d' * (1 + ∑ i, v i) ^ ((d + 1) * d') := by
              rw [mul_pow, ← pow_mul, mul_assoc]
    · change p (Sum.elim v (Sum.elim w' u) ∘ Equiv.sumAssoc α β γ) = 0
      rw [e, Sum.elim_comp_inl, Sum.elim_comp_inr, hpu]

/-- A version of `BDioph.ex` for a relation between two tuples. -/
theorem BDioph.exists {R : (α → ℕ) → (β → ℕ) → Prop}
    (hR : BDioph {u : α ⊕ β → ℕ | R (u ∘ Sum.inl) (u ∘ Sum.inr)}) (N d : ℕ)
    (hb : ∀ v w, R v w → ∃ w', (∀ j, w' j ≤ polyBound N d v) ∧ R v w') :
    BDioph {v : α → ℕ | ∃ w : β → ℕ, R v w} :=
  BDioph.ex hR N d hb

/-- A version of `BDioph.ex` in which the bound for the witnesses is any polynomial. -/
theorem BDioph.ex' {S : Set (α ⊕ β → ℕ)} (hS : BDioph S) (q : Poly α)
    (hb : ∀ v w, Sum.elim v w ∈ S → ∃ w', (∀ j, (w' j : ℤ) ≤ q v) ∧ Sum.elim v w' ∈ S) :
    BDioph {v : α → ℕ | ∃ w : β → ℕ, Sum.elim v w ∈ S} := by
  obtain ⟨N, d, h⟩ := exists_abs_le_polyBound q
  refine hS.ex N d fun v w hw => ?_
  obtain ⟨w', hw', hS'⟩ := hb v w hw
  exact ⟨w', fun j => Int.ofNat_le.1 ((hw' j).trans ((le_abs_self _).trans (h v))), hS'⟩

/-- The conjunction of a finite family of bounded Diophantine relations is bounded Diophantine. -/
theorem BDioph.forall {ι : Type} [Fintype ι] {P : ι → (α → ℕ) → Prop}
    (h : ∀ i, BDioph {v | P i v}) : BDioph {v | ∀ i, P i v} := by
  classical
  have H : ∀ s : Finset ι, BDioph {v | ∀ i ∈ s, P i v} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (BDioph.eq_zero 0).congr fun v => by simp
    | insert i s _ ih => exact ((h i).and ih).congr fun v => by simp
  exact (H Finset.univ).congr fun v => by simp

/-! ### Polynomials of Mathlib's type `MvPolynomial` -/

/-- Evaluation of polynomials at a tuple of natural numbers, as a ring homomorphism. -/
def polyEval {α : Type} (v : α → ℕ) : Poly α →+* ℤ where
  toFun p := p v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The homomorphism `polyEval v` maps a polynomial to its value at `v`. -/
@[simp]
theorem polyEval_apply {α : Type} (v : α → ℕ) (p : Poly α) : polyEval v p = p v := rfl

/-- Every polynomial with integer coefficients defines a polynomial function of type `Poly`. -/
theorem exists_poly_eval {σ : Type} (Q : MvPolynomial σ ℤ) :
    ∃ p : Poly σ, ∀ v : σ → ℕ, p v = MvPolynomial.eval (fun i => (v i : ℤ)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Poly.const a, fun v => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    exact ⟨p + q, fun v => by rw [map_add, ← hp, ← hq]; rfl⟩
  | mul_X P i hP =>
    obtain ⟨p, hp⟩ := hP
    exact ⟨p * Poly.proj i, fun v => by rw [map_mul, ← hp, MvPolynomial.eval_X]; rfl⟩

/-! ### Tactics for polynomials and for bounded Diophantine relations -/

omit [Fintype α] in
/-- The sum of two polynomial functions is a polynomial function. -/
theorem isPoly_add {f g : (α → ℕ) → ℤ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun v => f v + g v := hf.add hg

omit [Fintype α] in
/-- The negative of a polynomial function is a polynomial function. -/
theorem isPoly_neg {f : (α → ℕ) → ℤ} (hf : IsPoly f) : IsPoly fun v => -f v := hf.neg

omit [Fintype α] in
/-- A power of a polynomial function is a polynomial function. -/
theorem isPoly_pow {f : (α → ℕ) → ℤ} (hf : IsPoly f) (n : ℕ) : IsPoly fun v => f v ^ n := by
  induction n with
  | zero => simpa using IsPoly.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- An equation between two polynomial functions defines a bounded Diophantine set. -/
theorem bdioph_eq {f g : (α → ℕ) → ℤ} (hf : IsPoly f) (hg : IsPoly g) :
    BDioph {v | f v = g v} := BDioph.eq ⟨f, hf⟩ ⟨g, hg⟩

/-- An inequality `f ≤ g` between polynomial functions defines a bounded Diophantine set. -/
theorem bdioph_le {f g : (α → ℕ) → ℤ} (hf : IsPoly f) (hg : IsPoly g) :
    BDioph {v | f v ≤ g v} := BDioph.le ⟨f, hf⟩ ⟨g, hg⟩

/-- An inequality `f < g` between polynomial functions defines a bounded Diophantine set. -/
theorem bdioph_lt {f g : (α → ℕ) → ℤ} (hf : IsPoly f) (hg : IsPoly g) :
    BDioph {v | f v < g v} := BDioph.lt ⟨f, hf⟩ ⟨g, hg⟩

/-- An inequality `f ≠ g` between polynomial functions defines a bounded Diophantine set. -/
theorem bdioph_ne {f g : (α → ℕ) → ℤ} (hf : IsPoly f) (hg : IsPoly g) :
    BDioph {v | f v ≠ g v} := BDioph.ne ⟨f, hf⟩ ⟨g, hg⟩

/-- An equation between two polynomial functions with values in `ℕ` defines a bounded
Diophantine set. -/
theorem bdioph_nat_eq {f g : (α → ℕ) → ℕ} (hf : IsPoly fun v => (f v : ℤ))
    (hg : IsPoly fun v => (g v : ℤ)) : BDioph {v | f v = g v} :=
  (bdioph_eq hf hg).congr fun _ => Int.natCast_inj

/-- An inequality `f ≤ g` between polynomial functions with values in `ℕ` defines a bounded
Diophantine set. -/
theorem bdioph_nat_le {f g : (α → ℕ) → ℕ} (hf : IsPoly fun v => (f v : ℤ))
    (hg : IsPoly fun v => (g v : ℤ)) : BDioph {v | f v ≤ g v} :=
  (bdioph_le hf hg).congr fun _ => Int.ofNat_le

/-- An inequality `f < g` between polynomial functions with values in `ℕ` defines a bounded
Diophantine set. -/
theorem bdioph_nat_lt {f g : (α → ℕ) → ℕ} (hf : IsPoly fun v => (f v : ℤ))
    (hg : IsPoly fun v => (g v : ℤ)) : BDioph {v | f v < g v} :=
  (bdioph_lt hf hg).congr fun _ => Int.ofNat_lt

/-- An inequality `f ≠ g` between polynomial functions with values in `ℕ` defines a bounded
Diophantine set. -/
theorem bdioph_nat_ne {f g : (α → ℕ) → ℕ} (hf : IsPoly fun v => (f v : ℤ))
    (hg : IsPoly fun v => (g v : ℤ)) : BDioph {v | f v ≠ g v} :=
  (bdioph_ne hf hg).congr fun _ => Int.natCast_inj.not

/-- The tactic `is_poly` proves that a function of a tuple of natural numbers with values in `ℤ` is
a polynomial. -/
macro "is_poly" : tactic => `(tactic| (
  try push_cast
  repeat first
    | assumption
    | exact IsPoly.proj _
    | exact IsPoly.const _
    | apply isPoly_add
    | apply IsPoly.sub
    | apply IsPoly.mul
    | apply isPoly_pow
    | apply isPoly_neg))

/-- The tactic `bdioph` proves that a relation is bounded Diophantine if it is composed, by `∧` and
`∨`, of hypotheses of the context and of relations `=`, `≤`, `<`, `≠` between polynomials with
values in `ℕ` or `ℤ`. -/
macro "bdioph" : tactic => `(tactic| (
  repeat first
    | assumption
    | apply BDioph.and
    | apply BDioph.or
    | (focus (apply bdioph_nat_eq <;> is_poly; done))
    | (focus (apply bdioph_nat_le <;> is_poly; done))
    | (focus (apply bdioph_nat_lt <;> is_poly; done))
    | (focus (apply bdioph_nat_ne <;> is_poly; done))
    | (focus (apply bdioph_eq <;> is_poly; done))
    | (focus (apply bdioph_le <;> is_poly; done))
    | (focus (apply bdioph_lt <;> is_poly; done))
    | (focus (apply bdioph_ne <;> is_poly; done))))

/-! ### Towers of powers of two -/

/-- The function `tower r k = 2 ^ 2 ^ … ^ k`, with `r` twos. -/
def tower : ℕ → ℕ → ℕ
  | 0, k => k
  | r + 1, k => 2 ^ tower r k

/-- A function is bounded by a tower of fixed height if `f k ≤ tower s (k + s)` for all `k`, for
some `s`. -/
def TowerBdd (f : ℕ → ℕ) : Prop := ∃ s, ∀ k, f k ≤ tower s (k + s)

/-- A tower is monotone in its argument. -/
theorem tower_mono {r : ℕ} : Monotone (tower r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih => exact fun _ _ h => Nat.pow_le_pow_right two_pos (ih h)

/-- A tower is at least its argument. -/
theorem le_tower (r k : ℕ) : k ≤ tower r k := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans Nat.lt_two_pow_self.le

/-- A tower on top of a tower is a tower. -/
theorem tower_tower (r s k : ℕ) : tower r (tower s k) = tower (r + s) k := by
  induction r with
  | zero => rw [Nat.zero_add, tower]
  | succ r ih => rw [Nat.add_right_comm, tower, tower, ih]

/-- A tower is monotone in its height. -/
theorem tower_le_tower {r s : ℕ} (h : r ≤ s) (k : ℕ) : tower r k ≤ tower s k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← tower_tower]
  exact tower_mono (le_tower t k)

/-- Adding `c` to a tower gives at most the tower on the argument increased by `c`. -/
theorem tower_add_le (r k c : ℕ) : tower r k + c ≤ tower r (k + c) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    calc 2 ^ tower r k + c ≤ 2 ^ tower r k + 2 ^ tower r k * c :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _
      _ = 2 ^ tower r k * (c + 1) := by ring
      _ ≤ 2 ^ tower r k * 2 ^ c := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2 ^ (tower r k + c) := (pow_add _ _ _).symm
      _ ≤ 2 ^ tower r (k + c) := Nat.pow_le_pow_right two_pos ih

/-- The inequality `2 n ≤ 2 ^ n`. -/
theorem two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right 2 Nat.lt_two_pow_self

/-- The inequality `n * n ≤ 2 ^ 2 ^ n`. -/
theorem mul_self_le_two_pow_two_pow (n : ℕ) : n * n ≤ 2 ^ 2 ^ n :=
  calc n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * n) := by rw [two_mul, pow_add]
    _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right two_pos (two_mul_le_two_pow n)

namespace TowerBdd

variable {f g : ℕ → ℕ}

/-- A function below a function with a tower bound has a tower bound. -/
theorem mono (hg : TowerBdd g) (h : ∀ k, f k ≤ g k) : TowerBdd f :=
  hg.imp fun _ hs k => (h k).trans (hs k)

/-- Constant functions have tower bounds. -/
theorem const (c : ℕ) : TowerBdd fun _ => c :=
  ⟨c, fun k => (Nat.le_add_left c k).trans (le_tower c _)⟩

/-- The identity has a tower bound. -/
theorem id : TowerBdd fun k => k := ⟨0, fun _ => le_rfl⟩

/-- Two functions with tower bounds have a common bound, and there is a higher tower above any
given number of exponentiations of this bound. -/
theorem exists_common (hf : TowerBdd f) (hg : TowerBdd g) (r : ℕ) :
    ∃ (T : ℕ → ℕ) (s : ℕ), (∀ k, f k ≤ T k) ∧ (∀ k, g k ≤ T k) ∧
      ∀ k, P0025.tower r (T k) ≤ P0025.tower s (k + s) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨fun k => P0025.tower (s + t) (k + (s + t)), r + (s + t), fun k => ?_, fun k => ?_,
    fun k => ?_⟩
  · exact (hs k).trans ((tower_le_tower (Nat.le_add_right s t) _).trans (tower_mono (by omega)))
  · exact (ht k).trans ((tower_le_tower (Nat.le_add_left t s) _).trans (tower_mono (by omega)))
  · rw [tower_tower]
    exact tower_mono (by omega)

/-- The sum of two functions with tower bounds has a tower bound. -/
theorem add (hf : TowerBdd f) (hg : TowerBdd g) : TowerBdd fun k => f k + g k := by
  obtain ⟨T, s, h₁, h₂, h₃⟩ := exists_common hf hg 1
  refine ⟨s, fun k => le_trans ?_ (h₃ k)⟩
  calc f k + g k ≤ T k + T k := Nat.add_le_add (h₁ k) (h₂ k)
    _ = 2 * T k := (two_mul _).symm
    _ ≤ 2 ^ T k := two_mul_le_two_pow _

/-- The product of two functions with tower bounds has a tower bound. -/
theorem mul (hf : TowerBdd f) (hg : TowerBdd g) : TowerBdd fun k => f k * g k := by
  obtain ⟨T, s, h₁, h₂, h₃⟩ := exists_common hf hg 2
  exact ⟨s, fun k => (Nat.mul_le_mul (h₁ k) (h₂ k)).trans
    ((mul_self_le_two_pow_two_pow _).trans (h₃ k))⟩

/-- A power `f ^ g` of functions with tower bounds has a tower bound. -/
theorem pow (hf : TowerBdd f) (hg : TowerBdd g) : TowerBdd fun k => f k ^ g k := by
  obtain ⟨T, s, h₁, h₂, h₃⟩ := exists_common hf hg 3
  refine ⟨s, fun k => le_trans ?_ (h₃ k)⟩
  calc f k ^ g k ≤ (2 ^ T k) ^ g k :=
        Nat.pow_le_pow_left ((h₁ k).trans Nat.lt_two_pow_self.le) _
    _ ≤ (2 ^ T k) ^ T k := Nat.pow_le_pow_right (Nat.two_pow_pos _) (h₂ k)
    _ = 2 ^ (T k * T k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ 2 ^ T k := Nat.pow_le_pow_right two_pos (mul_self_le_two_pow_two_pow _)

/-- A tower of fixed height on a function with a tower bound has a tower bound. -/
theorem tower (r c : ℕ) (hf : TowerBdd f) : TowerBdd fun k => P0025.tower r (f k + c) := by
  obtain ⟨T, s, h₁, -, h₃⟩ := exists_common (hf.add (const c)) (const 0) r
  exact ⟨s, fun k => (tower_mono (h₁ k)).trans (h₃ k)⟩

end TowerBdd

end P0025
