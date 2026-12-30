module

public import Formalized.P0095.CutPosGroups
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

/-!
# P0095: finite groups of polynomial values that lead to larger and larger groups

Let `K` be a field of characteristic `p > 0` with an element `θ` that is transcendental over the
prime field. The main result is `P0095.CutPos.exists_leads_card`: some finite additive subgroup of
`K` leads, in finitely many steps of the relation `P0095.CutPos.Leads`, to finite groups with
arbitrarily many elements.

The groups consist of the values of all polynomials with integer coefficients and with given bounds
for the degrees in the single variables (`P0095.Cycle.values`). They are finite because the
characteristic is positive (`P0095.CutPos.finite_values`). The variables stand for the element `θ`
and for finitely many other elements `τ j` of `K`. All of them are transcendental over the prime
field. This is possible because an algebraic element `x` can be written as `(x + θ) - θ`.

There is one step for each variable. In the step for the variable `i`, the element `u` of the
relation is a power `τ i ^ d`, and we divide by `τ i ^ d - θ ^ k`
(`P0095.CutPos.exists_division_pow`). Since `τ i` is transcendental, `u` is different from finitely
many given elements if `d` is large. The degree bound for the variable `i` increases, and the other
degree bounds decrease by a constant that does not depend on `d` (`P0095.CutPos.leads_values`). If
`d` is large, then after one step for each variable all degree bounds have returned to their old
values, except that the bound for the variable `θ` has increased by one. This is repeated again and
again.
-/

@[expose] public section

open Finset Polynomial

namespace P0095

namespace CutPos

open P0095.Cycle

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- In positive characteristic there are only finitely many values of polynomials with integer
coefficients and given degree bounds at a given point. -/
theorem finite_values (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (τ : ι → K) (m : ι → ℕ) :
    Finite (values τ m) := by
  have hfin : (monomialValue τ '' {e | ∀ j, e j < m j}).Finite :=
    ((exponents m).finite_toSet.subset fun e he => mem_exponents.2 he).image _
  have := Module.Finite.span_of_finite (ZMod p) hfin
  have : Finite (Submodule.span (ZMod p) (monomialValue τ '' {e | ∀ j, e j < m j})) :=
    Module.finite_of_finite (ZMod p)
  have hle : values τ m ≤ (Submodule.span (ZMod p)
      (monomialValue τ '' {e | ∀ j, e j < m j})).toAddSubgroup :=
    (AddSubgroup.closure_le _).2 Submodule.subset_span
  exact Finite.of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)

variable {τ : ι → K} {m m' κ : ι → ℕ} {i i₀ : ι} {d k : ℕ}

/-- Division with remainder of a monomial by `X i ^ d - X i₀ ^ k`, where `k < d`. The quotient has
the degree bounds `m`, and the remainder has the degree bounds `κ`. A factor `X i ^ d` is replaced
by `X i₀ ^ k` until the degree in `X i` is less than `d`. -/
theorem exists_division_pow (hk : k < d) (hκ : d ≤ κ i) (hκm : ∀ j ≠ i, κ j ≤ m j) {e : ι → ℕ}
    (h : ∀ j ≠ i, e j + (if j = i₀ then k * (e i / d) else 0) < κ j) (hi : e i < m i + d) :
    ∃ q ∈ values τ m, ∃ R ∈ values τ κ,
      monomialValue τ e = (τ i ^ d - τ i₀ ^ k) * q + R := by
  induction hs : e i using Nat.strong_induction_on generalizing e with
  | _ s ih =>
    rcases lt_or_ge (e i) d with hlt | hge
    · refine ⟨0, zero_mem _, monomialValue τ e, monomialValue_mem_values fun j => ?_, by simp⟩
      rcases eq_or_ne j i with rfl | hj
      · exact hlt.trans_le hκ
      · exact (Nat.le_add_right _ _).trans_lt (h j hj)
    · -- one factor `X i ^ d` is split off
      have hne : ∀ j ≠ i, Function.update e i (e i - d) j = e j := fun j hj => by simp [hj]
      have hself : Function.update e i (e i - d) i = e i - d := by simp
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
          · rw [hne j hj]
            exact ((Nat.le_add_right _ _).trans_lt (h j hj)).trans_le (hκm j hj)
      have hlt : (Function.update e i (e i - d) + Pi.single i₀ k : ι → ℕ) i < e i := by
        rw [Pi.add_apply, hself]
        rcases eq_or_ne i i₀ with rfl | hi₀
        · rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hi₀]; omega
      obtain ⟨q, hq, R, hR, hqR⟩ := ih _ (hlt.trans_eq hs)
        (e := Function.update e i (e i - d) + Pi.single i₀ k) (fun j hj => by
          have h₃ := h j hj
          rw [Pi.add_apply, hne j hj]
          rcases eq_or_ne j i₀ with rfl | hj₀
          · have h₄ : e i / d = (e i - d) / d + 1 := by
              rw [Nat.div_eq_sub_div (by omega) hge]
            simp only [ite_true, Pi.add_apply, hself, Pi.single_eq_same,
              Pi.single_eq_of_ne hj.symm, add_zero] at h₃ ⊢
            rw [h₄, mul_add, mul_one] at h₃
            omega
          · simpa [hj₀] using h₃) (hlt.trans hi) rfl
      refine ⟨monomialValue τ (Function.update e i (e i - d)) + q, add_mem h₂ hq, R, hR, ?_⟩
      rw [monomialValue_add, monomialValue_single] at hqR
      rw [h₁]
      linear_combination hqR

/-- **One step.** Suppose that the coefficients of the polynomials in `P`, and the elements of `F`,
are values of polynomials of degree at most one in each variable, and that the elements of `A` are
powers of `τ i₀` with exponents less than `D`. The step for the variable `i` uses `u = τ i ^ d`. It
may increase the degree bound for the variable `i` by `d - (D * N + 2)`, and it decreases the other
degree bounds by `D * N + 2`. This constant does not depend on `d`. If `i` is different from `i₀`,
then the new degree bound for the variable `i` has to be at most `N * d`. -/
theorem leads_values (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {P : Finset K[X]}
    {A F Ξ : Finset K} {D N δ : ℕ}
    (hP : ∀ f ∈ P, f.natDegree ≤ δ ∧ ∀ t, f.coeff t ∈ values τ fun _ => 2)
    (hF : ∀ x ∈ F, x ∈ values τ fun _ => 2) (hA : ∀ a ∈ A, ∃ k < D, a = τ i₀ ^ k) (hD : D ≤ d)
    (hu : τ i ^ d ∉ Ξ) (h₁ : ∀ j ≠ i, m' j + (D * N + 2) ≤ m j)
    (h₂ : m' i + (D * N + 2) ≤ m i + d) (h₃ : (δ + 1) * d + (D * N + 2) ≤ m i)
    (h₄ : i ≠ i₀ → m' i ≤ N * d) : Leads P A F Ξ (values τ m) (values τ m') := by
  refine ⟨finite_values p τ m', τ i ^ d, hu, values τ fun j => if j = i then d else m j - 1,
    finite_values p τ _, fun f hf j hj => ?_, fun a ha h hh x hx => ?_⟩
  · -- the value of the polynomial `f` at `τ i ^ d`
    have h₅ : f.eval (τ i ^ d) ∈ values τ fun j => (if j = i then δ * d else 0) + 2 := by
      rw [eval_eq_sum_range]
      refine sum_mem fun t ht => mul_mem_values ((hP f hf).2 t)
        (m' := fun j => (if j = i then t * d else 0) + 1) ?_ fun j => ?_
      · rw [← pow_mul, ← monomialValue_single]
        refine monomialValue_mem_values fun j => ?_
        rcases eq_or_ne j i with rfl | hj
        · simp [mul_comm]
        · simp [hj]
      · have h₆ : t * d ≤ δ * d := Nat.mul_le_mul_right d
          ((Nat.lt_succ_iff.1 (mem_range.1 ht)).trans (hP f hf).1)
        split_ifs <;> omega
    refine mul_mem_values hj h₅ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [ite_true]
      rw [add_mul, one_mul] at h₃
      omega
    · have := h₁ j hj
      simp only [hj, ite_false]
      omega
  · -- the division
    obtain ⟨k, hk, rfl⟩ := hA a ha
    have h₅ : (values τ fun j => m' j + 1) ≤
        (values τ m).map (AddMonoidHom.mulLeft (τ i ^ d - τ i₀ ^ k)) ⊔
          values τ fun j => if j = i then d else m j - 1 := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨e, he, rfl⟩
      have he' : ∀ j, e j ≤ m' j := fun j => Nat.lt_succ_iff.1 (he j)
      obtain ⟨q, hq, R, hR, h⟩ := exists_division_pow (τ := τ) (m := m) (i₀ := i₀)
        (κ := fun j => if j = i then d else m j - 1) (hk.trans_le hD) (i := i) (by simp)
        (fun j hj => by simp [hj]) (e := e) (fun j hj => by
          have h₆ := h₁ j hj
          have h₇ := he' j
          simp only [hj, ite_false]
          split_ifs with hj₀
          · have h₈ : e i / d ≤ N := Nat.div_le_of_le_mul (by
              rw [mul_comm]
              exact (he' i).trans (h₄ fun h => hj (hj₀.trans h.symm)))
            have h₉ : k * (e i / d) ≤ D * N := Nat.mul_le_mul hk.le h₈
            omega
          · omega) (by have := he' i; omega)
      rw [SetLike.mem_coe, h]
      exact add_mem (AddSubgroup.mem_sup_left ⟨q, hq, rfl⟩) (AddSubgroup.mem_sup_right hR)
    have h₆ : h * x ∈ values τ fun j => m' j + 1 := mul_mem_values hh (hF x hx) fun j => by omega
    obtain ⟨_, ⟨q, hq, rfl⟩, R, hR, h⟩ := AddSubgroup.mem_sup.1 (h₅ h₆)
    exact ⟨q, hq, R, hR, h.symm⟩

/-! ### Larger and larger groups -/

/-- Different powers of a transcendental element are different. -/
theorem pow_injective_of_transcendental {R A : Type*} [CommRing R] [Nontrivial R] [Ring A]
    [Algebra R A] {t : A} (ht : Transcendental R t) : Function.Injective fun n : ℕ => t ^ n := by
  intro a b hab
  have h := transcendental_iff_injective.1 ht (a₁ := X ^ a) (a₂ := X ^ b) (by simpa using hab)
  simpa using congrArg natDegree h

/-- The choice of the variables. Let `θ` be transcendental over the prime field, and let `L` be a
finite set. There is a finite family of transcendental elements that contains `θ`, such that every
element of `L` is the value of a polynomial of degree at most one in each variable. -/
theorem exists_variables {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {θ : K}
    (hθ : Transcendental (ZMod p) θ) (L : Finset K) :
    ∃ τ : Option L → K, τ none = θ ∧ (∀ o, Transcendental (ZMod p) (τ o)) ∧
      ∀ x ∈ L, x ∈ values τ fun _ => 2 := by
  classical
  -- an algebraic element `x` is replaced by `x + θ`
  let τ : Option L → K := fun o =>
    o.elim θ fun x => if IsAlgebraic (ZMod p) (x : K) then x + θ else x
  refine ⟨τ, rfl, ?_, fun x hx => ?_⟩
  · rintro (_ | x)
    · exact hθ
    · by_cases hx : IsAlgebraic (ZMod p) (x : K)
      · simp only [τ, Option.elim, hx, ite_true]
        exact fun h => hθ (by simpa using h.sub hx)
      · simp only [τ, Option.elim, hx, ite_false]
        exact hx
  · have h₁ : ∀ o, τ o ∈ values τ fun _ => 2 := apply_mem_values fun _ => le_rfl
    by_cases hx' : IsAlgebraic (ZMod p) x
    · simpa [τ, hx'] using sub_mem (h₁ (some ⟨x, hx⟩)) (h₁ none)
    · simpa [τ, hx'] using h₁ (some ⟨x, hx⟩)

/-- The degree bounds in the round with the number `w`, after the steps for the variables in `s`.
Each step decreases the bounds for the other variables by `c`, and it increases the bound for its
own variable by `c` times the number of the other variables. The bound for the variable `i₀` gains
one more in each round. -/
def bounds (i₀ : ι) (b c w : ℕ) (s : Finset ι) (j : ι) : ℕ :=
  b + c * (Fintype.card ι - #s) + (if j ∈ s then c * Fintype.card ι else 0) +
    if j = i₀ then (w + if j ∈ s then 1 else 0) else 0

theorem bounds_univ (i₀ : ι) (b c w : ℕ) : bounds i₀ b c w univ = bounds i₀ b c (w + 1) ∅ := by
  ext j
  simp [bounds]

/-- **The rounds.** Under the assumptions of `P0095.CutPos.leads_values` on the sets `P`, `F` and
`A`, let all variables be transcendental over the prime field. After one step for each variable, the
degree bound for the variable `i₀` has increased by one, and the other degree bounds have returned
to their old values. -/
theorem reflTransGen_leads_values (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {P : Finset K[X]}
    {A F Ξ : Finset K} {D δ : ℕ}
    (hP : ∀ f ∈ P, f.natDegree ≤ δ ∧ ∀ t, f.coeff t ∈ values τ fun _ => 2)
    (hF : ∀ x ∈ F, x ∈ values τ fun _ => 2) (hA : ∀ a ∈ A, ∃ k < D, a = τ i₀ ^ k)
    (hτ : ∀ j, Transcendental (ZMod p) (τ j)) :
    ∃ b c : ℕ, 0 < b ∧ ∀ w, Relation.ReflTransGen (Leads P A F Ξ) (values τ (bounds i₀ b c 0 ∅))
      (values τ (bounds i₀ b c w ∅)) := by
  let r : ℕ := Fintype.card ι
  let c : ℕ := D * (δ + 3) + 2
  obtain ⟨d, hd, hdΞ⟩ : ∃ d, max D (c * r + 1) ≤ d ∧ ∀ j, τ j ^ d ∉ Ξ := by
    refine ((Filter.eventually_ge_atTop _).and (Filter.eventually_all.2 fun j => ?_)).exists
    rw [← Nat.cofinite_eq_atTop]
    exact (pow_injective_of_transcendental (hτ j)).tendsto_cofinite.eventually
      Ξ.finite_toSet.compl_mem_cofinite
  have hdD : D ≤ d := (le_max_left _ _).trans hd
  have hdc : c * r + 1 ≤ d := (le_max_right _ _).trans hd
  let m : ℕ → Finset ι → ι → ℕ := bounds i₀ ((δ + 1) * d + c) c
  -- the steps of one round
  have hround : ∀ w s, Relation.ReflTransGen (Leads P A F Ξ) (values τ (m w ∅))
      (values τ (m w s)) := by
    intro w s
    induction s using Finset.induction_on with
    | empty => exact .refl
    | insert i s hi ih =>
      have h₁ : #s + 1 ≤ r := by
        rw [← card_insert_of_notMem hi]
        exact card_le_univ _
      have h₂ : c * (r - #s) = c * (r - (#s + 1)) + c := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have h₃ : c * (r - #s) ≤ c * r := Nat.mul_le_mul_left c (Nat.sub_le _ _)
      refine ih.tail (leads_values (i := i) (N := δ + 3) p hP hF hA hdD (hdΞ i)
        (fun j hj => ?_) ?_ ?_ fun h => ?_)
      · simp only [m, bounds, card_insert_of_notMem hi, mem_insert, hj, false_or]
        change _ + c * (r - (#s + 1)) + _ + _ + c ≤ _ + c * (r - #s) + _ + _
        omega
      · simp only [m, bounds, card_insert_of_notMem hi, mem_insert_self, hi, ite_true, ite_false]
        change _ + c * (r - (#s + 1)) + c * r + _ + c ≤ _ + c * (r - #s) + _ + _ + d
        split_ifs <;> omega
      · simp only [m, bounds]
        change _ + c ≤ _
        omega
      · simp only [m, bounds, card_insert_of_notMem hi, mem_insert_self, h, ite_true, ite_false]
        change _ + c * (r - (#s + 1)) + c * r + 0 ≤ _
        have h₄ : (δ + 3) * d = (δ + 1) * d + d + d := by ring
        omega
  refine ⟨(δ + 1) * d + c, c, by omega, fun w => ?_⟩
  induction w with
  | zero => exact .refl
  | succ w ih =>
    have h₁ := hround w univ
    rw [show m w univ = m (w + 1) ∅ from bounds_univ _ _ _ _] at h₁
    exact ih.trans h₁

/-- If the variable `i₀` is transcendental, then the group of all values with positive degree bounds
has at least as many elements as the degree bound for `i₀` says, because it contains the powers of
this variable. -/
theorem le_card_values (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (h : Transcendental (ZMod p) (τ i₀)) (hm : ∀ j, 0 < m j) : m i₀ ≤ Nat.card (values τ m) := by
  have := finite_values p τ m
  have hmem : ∀ t : Fin (m i₀), τ i₀ ^ (t : ℕ) ∈ values τ m := by
    intro t
    rw [← monomialValue_single]
    refine monomialValue_mem_values fun j => ?_
    rcases eq_or_ne j i₀ with rfl | hj
    · simp
    · simpa [hj] using hm j
  calc m i₀ = Nat.card (Fin (m i₀)) := (Nat.card_fin _).symm
    _ ≤ _ := Nat.card_le_card_of_injective (fun t => (⟨_, hmem t⟩ : values τ m))
      fun a b hab => Fin.ext (pow_injective_of_transcendental h (congrArg Subtype.val hab))

/-- **Larger and larger groups.** Let `θ` be an element of a field `K` of characteristic `p > 0`
that is transcendental over the prime field. Let `P` be a finite set of polynomials over `K`, and
let `A`, `F` and `Ξ` be finite subsets of `K` such that the elements of `A` are powers of `θ`. There
is a finite group that leads, in finitely many steps, to finite groups with arbitrarily many
elements. -/
theorem exists_leads_card (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {θ : K}
    (hθ : Transcendental (ZMod p) θ) (P : Finset K[X]) (A F Ξ : Finset K)
    (hA : ∀ a ∈ A, ∃ k : ℕ, a = θ ^ k) :
    ∃ V : AddSubgroup K, Finite V ∧ ∀ n : ℕ, ∃ V' : AddSubgroup K,
      Relation.ReflTransGen (Leads P A F Ξ) V V' ∧ n ≤ Nat.card V' := by
  classical
  -- the variables generate the elements of `F` and the coefficients of the polynomials
  obtain ⟨τ, rfl, hτ, hL⟩ := exists_variables hθ
    (F ∪ P.biUnion fun f => (range (f.natDegree + 1)).image f.coeff)
  have hP : ∀ f ∈ P, f.natDegree ≤ P.sup natDegree ∧ ∀ t, f.coeff t ∈ values τ fun _ => 2 := by
    refine fun f hf => ⟨le_sup (f := natDegree) hf, fun t => ?_⟩
    rcases le_or_gt t f.natDegree with ht | ht
    · exact hL _ (mem_union_right _ (mem_biUnion.2
        ⟨f, hf, mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le ht))⟩))
    · rw [coeff_eq_zero_of_natDegree_lt ht]
      exact zero_mem _
  choose! k hk using hA
  obtain ⟨b, c, hb, h⟩ := reflTransGen_leads_values (Ξ := Ξ) (D := A.sup k + 1) p hP
    (fun x hx => hL x (mem_union_left _ hx))
    (fun a ha => ⟨k a, Nat.lt_succ_of_le (le_sup (f := k) ha), hk a ha⟩) hτ
  refine ⟨_, finite_values p τ _, fun n => ⟨_, h n, le_trans ?_ (le_card_values p (hτ none)
    fun j => ?_)⟩⟩
  · simp only [bounds, ite_true]
    omega
  · simp only [bounds]
    omega

end CutPos

end P0095
