module

public import Formalized.Common.IndependenceProperty
public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.Algebra.Ring.MvPolynomial
public import TauCeti.ModelTheory.Algebra.ValuedField.Theory
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Quantifier-free formulas are NIP in valued fields

Let `v` be a valuation of a field `K`. We count the sets that are cut out by conditions of the form
`v (f x) ≤ v (g x)`, where `f` and `g` are polynomials. The bounds do not depend on `K` and `v`, and
the proof does not use quantifier elimination for algebraically closed valued fields.

## Main results

* `Valuation.ncard_range_pattern_le`: let `f i` and `g i` be polynomials of total degree at most
  `d`, where `i` runs through a finite set `ι` and the variables are indexed by a finite set `σ`. If
  `x` runs through `K ^ σ`, then there are at most `(d * |ι| + |σ| choose |σ|)` different sets
  `{i | v (f i x) ≤ v (g i x)}`.
* `Valuation.ncard_range_trace_le` and `Valuation.not_forall_exists_trace_eq`: let `θ(x, y)` be a
  Boolean combination of such conditions. The number of sets that `θ` cuts out on `N` parameters is
  at most a polynomial in `N` of degree at most `|σ|`, and so `θ` does not shatter large finite
  sets.
* `FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_valuation_le`: the quantifier-free
  formulas of the language of valued fields `TauCeti.valLang` are such Boolean combinations.
* `FirstOrder.Language.BoundedFormula.IsQF.exists_forall_not_hasIndependencePropertyAt` and
  `FirstOrder.Language.BoundedFormula.IsQF.not_hasIndependenceProperty`: quantifier-free formulas do
  not have the independence property in theories of valued fields.

## The proof

A larger value of `v` means a larger absolute value. Suppose that the sets
`S j = {i | v (f i (x j)) ≤ v (g i (x j))}` are pairwise different for the points `x j`. For every
`j` let `H j` be the product over all `i` of the one of `f i` and `g i` that has the larger value at
`x j`; if both are zero at `x j`, we take `1` instead. The products `H j` are linearly independent,
see `Valuation.linearIndependent_prod_lead`. Indeed, in a nontrivial relation `∑ j, c j * H j = 0`
we look at the indices `j` with `c j ≠ 0`. Among them we choose `k` such that the number of `i` with
`f i (x k) = g i (x k) = 0` is maximal, then `v (c k)` is maximal, and then the number of elements
of `S k` is minimal. At the point `x k` the term `c k * H k` is larger than all the other terms, and
so the sum is not zero. The total degree of `H j` is at most `d * |ι|`. So the number of points is
at most the dimension of the space of all polynomials of total degree at most `d * |ι|`.

L. Rónyai, L. Babai and M. K. Ganapathy, *On the number of zero-patterns of a sequence of
polynomials*, J. Amer. Math. Soc. 14 (2001), 717–735, count the sets `{i | f i x = 0}` by linearly
independent products. This is the case `g i = 0`. For `d ≥ 2` their bound is slightly better.
-/

@[expose] public section

open Finset MvPolynomial

namespace Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-! ### Linear independence -/

section Points

variable {A : Type*} [CommRing A] [Algebra K A] {e e' : A →ₐ[K] K} {a b : A}

open Classical in
/-- Let `e` be a point of the `K`-algebra `A` with values in `K`, that is, a homomorphism from `A`
to `K`. Of two elements `a` and `b` of `A`, we choose the one whose value at `e` has the larger
absolute value, and `b` if both have the same one. If both values are zero, we choose `1`. -/
noncomputable def lead (e : A →ₐ[K] K) (a b : A) : A :=
  if v (e b) < v (e a) then a else if e b = 0 then 1 else b

/-- The chosen element does not vanish at the point `e`. -/
theorem apply_lead_ne_zero (e : A →ₐ[K] K) (a b : A) : e (v.lead e a b) ≠ 0 := by
  unfold lead
  split_ifs with h₁ h₂
  · exact fun h => by simp [h] at h₁
  · simp
  · exact h₂

/-- If `a` and `b` both vanish at `e'`, but not both at `e`, then the element that is chosen at `e`
vanishes at `e'`. -/
theorem apply_lead_eq_zero (h : ¬ (e a = 0 ∧ e b = 0)) (h' : e' a = 0 ∧ e' b = 0) :
    e' (v.lead e a b) = 0 := by
  unfold lead
  split_ifs with h₁ h₂
  · exact h'.1
  · refine absurd ⟨?_, h₂⟩ h
    simpa [h₂] using h₁
  · exact h'.2

/-- At the point `e'`, the element that is chosen at `e'` is at least as large as the one that is
chosen at `e`. -/
theorem apply_lead_le (h : (e a = 0 ∧ e b = 0) ↔ (e' a = 0 ∧ e' b = 0)) :
    v (e' (v.lead e a b)) ≤ v (e' (v.lead e' a b)) := by
  by_cases h₀ : e a = 0 ∧ e b = 0
  · have h₀' := h.1 h₀
    simp [lead, h₀.1, h₀.2, h₀'.1, h₀'.2]
  · have h₀' := h.not.1 h₀
    have h₁ : v (e' (v.lead e a b)) ≤ max (v (e' a)) (v (e' b)) := by
      unfold lead
      split_ifs with h₁ h₂
      · exact le_max_left _ _
      · refine absurd ⟨?_, h₂⟩ h₀
        simpa [h₂] using h₁
      · exact le_max_right _ _
    refine h₁.trans ?_
    unfold lead
    split_ifs with h₂ h₃
    · exact max_le le_rfl h₂.le
    · refine absurd ⟨?_, h₃⟩ h₀'
      simpa [h₃] using h₂
    · exact max_le (not_lt.1 h₂) le_rfl

/-- At the point `e'`, the element that is chosen at `e'` is larger than the one that is chosen at
`e`, if `b` is chosen at `e` and `a` is larger than `b` at `e'`. -/
theorem apply_lead_lt (h : (e a = 0 ∧ e b = 0) ↔ (e' a = 0 ∧ e' b = 0))
    (h₁ : v (e a) ≤ v (e b)) (h₂ : v (e' b) < v (e' a)) :
    v (e' (v.lead e a b)) < v (e' (v.lead e' a b)) := by
  have h₀' : ¬ (e' a = 0 ∧ e' b = 0) := fun h => by simp [h.1, h.2] at h₂
  have h₃ : e b ≠ 0 := fun h₃ => h₀' (h.1 ⟨by simpa [h₃] using h₁, h₃⟩)
  rwa [lead, ite_eq_right h₁.not_gt, ite_eq_right h₃, lead, ite_eq_left h₂]

/-- If `a i ≤ b i` for all `i`, one of these inequalities is strict and no `b i` is `0`, then the
product of the `a i` is smaller than the product of the `b i`. -/
theorem _root_.Finset.prod_lt_prod_of_ne_zero {ι : Type*} {s : Finset ι} {a b : ι → Γ₀}
    (h : ∀ i ∈ s, a i ≤ b i) (h₀ : ∀ i ∈ s, b i ≠ 0) (hlt : ∃ i ∈ s, a i < b i) :
    ∏ i ∈ s, a i < ∏ i ∈ s, b i := by
  classical
  obtain ⟨i, hi, hi'⟩ := hlt
  rw [← mul_prod_erase s a hi, ← mul_prod_erase s b hi]
  have h₁ : ∏ j ∈ s.erase i, b j ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => h₀ j (mem_of_mem_erase hj)
  calc a i * ∏ j ∈ s.erase i, a j ≤ a i * ∏ j ∈ s.erase i, b j :=
        mul_le_mul' le_rfl (prod_le_prod fun j hj => h j (mem_of_mem_erase hj))
    _ < b i * ∏ j ∈ s.erase i, b j := by
        gcongr
        exact h₁.pos

/-- **Different patterns give linearly independent products.** Let `f i` and `g i` be elements of a
commutative algebra `A` over a valued field `K`, and let `e j` be points of `A` with values in `K`
such that the sets `{i | v (e j (f i)) ≤ v (e j (g i))}` are pairwise different. For every `j` we
take the product over all `i` of the one of `f i` and `g i` that is larger at the point `e j`, see
`Valuation.lead`. These products are linearly independent over `K`. -/
theorem linearIndependent_prod_lead {ι J : Type*} [Fintype ι] (e : J → A →ₐ[K] K) (f g : ι → A)
    (h : Function.Injective fun j => {i | v (e j (f i)) ≤ v (e j (g i))}) :
    LinearIndependent K fun j => ∏ i, v.lead (e j) (f i) (g i) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra! hne
  obtain ⟨j₀, hj₀, hcj₀⟩ := hne
  let Z (j : J) : Finset ι := {i | e j (f i) = 0 ∧ e j (g i) = 0}
  let S (j : J) : Finset ι := {i | v (e j (f i)) ≤ v (e j (g i))}
  -- we choose a coefficient `c k ≠ 0` for which `Z k` is as large as possible, then `v (c k)` is as
  -- large as possible, and then `S k` is as small as possible
  obtain ⟨k, hk, hmax⟩ := ({j ∈ s | c j ≠ 0} : Finset J).exists_max_image
    (fun j => toLex (#(Z j), toLex (v (c j), OrderDual.toDual #(S j)))) ⟨j₀, by simp [hj₀, hcj₀]⟩
  rw [mem_filter] at hk
  let H (j : J) : A := ∏ i, v.lead (e j) (f i) (g i)
  have hHk : e k (H k) ≠ 0 := by
    simpa only [H, map_prod, prod_ne_zero_iff] using fun i _ => v.apply_lead_ne_zero _ _ _
  -- at the point `e k`, the term with the index `k` is larger than all the other ones
  have key : ∀ j ∈ s \ {k}, v (c j * e k (H j)) < v (c k * e k (H k)) := by
    intro j hj
    rw [mem_sdiff, mem_singleton] at hj
    have hpos : 0 < v (c k * e k (H k)) := v.pos_iff.2 (mul_ne_zero hk.2 hHk)
    by_cases hcj : c j = 0
    · simpa [hcj] using hpos
    by_cases hZ : Z k ⊆ Z j
    swap
    · -- some `f i` and `g i` are both zero at `e k`, but not both zero at `e j`
      obtain ⟨i, hi, hi'⟩ := not_subset.1 hZ
      have h₁ : e k (H j) = 0 := by
        rw [map_prod]
        exact prod_eq_zero (mem_univ i)
          (v.apply_lead_eq_zero (by simpa [Z] using hi') (by simpa [Z] using hi))
      simpa [h₁] using hpos
    have h₁ := hmax j (by simp [hj.1, hcj])
    rw [Prod.Lex.toLex_le_toLex] at h₁
    have hZ' : Z k = Z j := eq_of_subset_of_card_le hZ (h₁.elim le_of_lt fun h => h.1.le)
    replace h₁ := (h₁.resolve_left (by simp [hZ'])).2
    rw [Prod.Lex.toLex_le_toLex] at h₁
    have hZi (i : ι) : (e j (f i) = 0 ∧ e j (g i) = 0) ↔ (e k (f i) = 0 ∧ e k (g i) = 0) := by
      simpa [Z] using (Finset.ext_iff.1 hZ' i).symm
    have hle : ∀ i ∈ univ, v (e k (v.lead (e j) (f i) (g i))) ≤
        v (e k (v.lead (e k) (f i) (g i))) := fun i _ => v.apply_lead_le (hZi i)
    have hHv (j' : J) : v (e k (H j')) = ∏ i, v (e k (v.lead (e j') (f i) (g i))) := by
      simp only [H, map_prod]
    rw [map_mul, map_mul]
    rcases h₁ with h₁ | ⟨h₁, h₂⟩
    · calc v (c j) * v (e k (H j)) ≤ v (c j) * v (e k (H k)) := by
            rw [hHv, hHv]
            exact mul_le_mul' le_rfl (prod_le_prod hle)
        _ < v (c k) * v (e k (H k)) := by
            gcongr
            exact v.pos_iff.2 hHk
    · -- some `i` belongs to `S j` and not to `S k`
      have hS : ¬ S j ⊆ S k := fun hS => hj.2 <| h <| by
        have h₃ : S j = S k := eq_of_subset_of_card_le hS h₂
        ext i
        simpa [S] using Finset.ext_iff.1 h₃ i
      obtain ⟨i, hi, hi'⟩ := not_subset.1 hS
      dsimp only at h₁
      rw [h₁]
      gcongr
      · exact v.pos_iff.2 hk.2
      · rw [hHv, hHv]
        refine prod_lt_prod_of_ne_zero hle (fun i _ => v.ne_zero_iff.2 (v.apply_lead_ne_zero _ _ _))
          ⟨i, mem_univ i, v.apply_lead_lt (hZi i) (by simpa [S] using hi) (by simpa [S] using hi')⟩
  have h₁ := congrArg (e k) hc
  rw [map_sum, map_zero] at h₁
  simp only [map_smul, smul_eq_mul] at h₁
  have h₂ := v.map_sum_eq_of_lt hk.1 key
  rw [h₁, map_zero, eq_comm, map_eq_zero] at h₂
  exact mul_ne_zero hk.2 hHk h₂

end Points

/-! ### Counting patterns and traces -/

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- **Counting patterns.** Let `f i` and `g i` be polynomials of total degree at most `d` over a
valued field `K`. If `x` runs through `K ^ σ`, then there are at most `(d * |ι| + |σ| choose |σ|)`
different sets of the form `{i | v (f i x) ≤ v (g i x)}`. -/
theorem ncard_range_pattern_le (f g : ι → MvPolynomial σ K) {d : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) :
    (Set.range fun x : σ → K => {i | v (eval x (f i)) ≤ v (eval x (g i))}).ncard ≤
      (d * Fintype.card ι + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [← TauCeti.finrank_restrictTotalDegree σ K]
  choose x hx using fun s : Set.range fun x : σ → K =>
    {i | v (eval x (f i)) ≤ v (eval x (g i))} => s.2
  have hli := v.linearIndependent_prod_lead (fun s => aeval (x s)) f g fun s t h =>
    Subtype.ext ((hx s).symm.trans (Eq.trans h (hx t)))
  have hlead (s) (i : ι) : (v.lead (aeval (x s)) (f i) (g i)).totalDegree ≤ d := by
    unfold lead
    split_ifs
    exacts [hf i, by simp, hg i]
  have hmem (s) : ∏ i, v.lead (aeval (x s)) (f i) (g i) ∈
      restrictTotalDegree σ K (d * Fintype.card ι) := by
    rw [mem_restrictTotalDegree]
    refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun i _ => hlead s i).trans ?_)
    simp [mul_comm]
  have hli' : LinearIndependent K fun s => (⟨_, hmem s⟩ : restrictTotalDegree σ K _) :=
    .of_comp (Submodule.subtype _) hli
  have := Fintype.ofFinite (Set.range fun x : σ → K => {i | v (eval x (f i)) ≤ v (eval x (g i))})
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hli'.fintype_card_le_finrank

variable {κ β R : Type*} [Fintype κ] [CommSemiring R] [Algebra R K]

/-- **Counting traces.** Let `θ(x, y)` be a Boolean combination of the conditions
`v (P k (x, y)) ≤ v (Q k (x, y))`, where the `P k` and `Q k` are polynomials of total degree at most
`d`. For finitely many parameters `c l`, let `m` be the number of parameters times the number of
conditions. If `x` runs through `K ^ σ`, then there are at most `(d * m + |σ| choose |σ|)` different
sets of the form `{l | θ(x, c l)}`. -/
theorem ncard_range_trace_le (P Q : κ → MvPolynomial (σ ⊕ β) R) {d : ℕ}
    (hP : ∀ k, (P k).totalDegree ≤ d) (hQ : ∀ k, (Q k).totalDegree ≤ d)
    (θ : Set κ → Prop) (c : ι → β → K) :
    (Set.range fun x : σ → K => {l : ι | θ {k | v (aeval (Sum.elim x (c l)) (P k)) ≤
      v (aeval (Sum.elim x (c l)) (Q k))}}).ncard ≤
      (d * (Fintype.card ι * Fintype.card κ) + Fintype.card σ).choose (Fintype.card σ) := by
  -- we substitute the parameters and get polynomials in the variables `x`
  let F (p : κ → MvPolynomial (σ ⊕ β) R) (a : ι × κ) : MvPolynomial σ K :=
    aeval (Sum.elim X (C ∘ c a.1)) (p a.2)
  have hF (p : κ → MvPolynomial (σ ⊕ β) R) (a : ι × κ) (x : σ → K) :
      eval x (F p a) = aeval (Sum.elim x (c a.1)) (p a.2) :=
    (aeval_sumElim (S := K) (T := K) (p a.2) (c a.1) x).symm
  have hdeg (p : κ → MvPolynomial (σ ⊕ β) R) (a : ι × κ) :
      (F p a).totalDegree ≤ (p a.2).totalDegree := by
    refine (totalDegree_aeval_le (D := 1) _ ?_).trans (mul_one _).le
    rintro (i | j) -
    · simp
    · simp
  have h := v.ncard_range_pattern_le (F P) (F Q) (fun a => (hdeg P a).trans (hP a.2))
    (fun a => (hdeg Q a).trans (hQ a.2))
  rw [Fintype.card_prod] at h
  refine le_trans ?_ h
  let T (s : Set (ι × κ)) : Set ι := {l | θ {k | (l, k) ∈ s}}
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_image_le (f := T))
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  simp only [T, hF, Set.mem_ofPred_eq]

/-- **No large shattered sets.** Let `θ(x, y)` be as in `Valuation.ncard_range_trace_le`. If `N` is
so large that `(d * (N * |κ|) + |σ| choose |σ|) < 2 ^ N`, then for `N` parameters `c l` it is
impossible that all sets of indices have the form `{l | θ(x, c l)}`. All sufficiently large `N`
satisfy this condition, see `Nat.eventually_choose_lt_two_pow`; it does not depend on the valued
field. -/
theorem not_forall_exists_trace_eq (P Q : κ → MvPolynomial (σ ⊕ β) R) {d : ℕ}
    (hP : ∀ k, (P k).totalDegree ≤ d) (hQ : ∀ k, (Q k).totalDegree ≤ d) (θ : Set κ → Prop) {N : ℕ}
    (hN : (d * (N * Fintype.card κ) + Fintype.card σ).choose (Fintype.card σ) < 2 ^ N)
    (c : Fin N → β → K) :
    ¬ ∀ s : Set (Fin N), ∃ x : σ → K, ∀ l, θ {k | v (aeval (Sum.elim x (c l)) (P k)) ≤
      v (aeval (Sum.elim x (c l)) (Q k))} ↔ l ∈ s := by
  intro h
  have h₁ := v.ncard_range_trace_le P Q hP hQ θ c
  have h₂ : (Set.range fun x : σ → K => {l | θ {k | v (aeval (Sum.elim x (c l)) (P k)) ≤
      v (aeval (Sum.elim x (c l)) (Q k))}}) = Set.univ :=
    Set.eq_univ_of_forall fun s => (h s).imp fun x hx => Set.ext hx
  rw [h₂, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin] at h₁
  exact absurd h₁ hN.not_ge

/-- For fixed `d`, `m` and `n`, the number `(d * (N * m) + n choose n)` is smaller than `2 ^ N` for
all sufficiently large `N`. -/
theorem _root_.Nat.eventually_choose_lt_two_pow (d m n : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, (d * (N * m) + n).choose n < 2 ^ N := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt n (one_lt_two (α := ℝ))).const_mul
    (((d * m + n : ℕ) : ℝ) ^ n)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const one_pos, Filter.eventually_ge_atTop 1] with N hN hN1
  rw [← mul_div_assoc, div_lt_one (by positivity), ← mul_pow] at hN
  have h₁ : (d * (N * m) + n).choose n ≤ (d * (N * m) + n) ^ n := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
  have h₂ : d * (N * m) + n ≤ (d * m + n) * N := by
    rw [add_mul, mul_right_comm, mul_assoc d]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right n hN1) _
  exact (h₁.trans (Nat.pow_le_pow_left h₂ n)).trans_lt (by exact_mod_cast hN)

end Valuation

/-! ### Quantifier-free formulas -/

namespace FirstOrder.Language

open TauCeti Structure

universe u

/-- The language of valued fields has no function symbols besides those of the language of rings. -/
instance isRelational_valDvdRel : IsRelational ⟨fun _ => Empty, ValDvdRel⟩ :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- In every structure for the language of valued fields that expands a ring, the value of a term is
the value of a polynomial with integer coefficients. -/
theorem Term.realize_eq_aeval_toMvPolynomial_of_isExpansionOn {K γ : Type*} [CommRing K]
    [S : valLang.Structure K] [Ring.CompatibleRing K]
    [(LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K] (t : valLang.Term γ) (z : γ → K) :
    t.realize z = aeval z t.toMvPolynomial := by
  let := (LHom.sumInr : ⟨fun _ => Empty, ValDvdRel⟩ →ᴸ valLang).reduct K
  have h : S = sumStructure Language.ring ⟨fun _ => Empty, ValDvdRel⟩ K := by
    refine Structure.ext ?_ ?_
    · funext n f x
      rcases f with f | f
      · exact (LHom.sumInl : Language.ring →ᴸ valLang).map_onFunction f x
      · exact f.elim
    · funext n r x
      rcases r with r | r
      · exact r.elim
      · rfl
  have h₁ := t.realize_eq_aeval_toMvPolynomial (R := K) z
  rwa [← h] at h₁

/-- Every model of the theory of valued fields is a field with the structure that is given by one of
its valuation rings. -/
theorem exists_valStructure_eq (M : Type*) [S : valLang.Structure M] [M ⊨ Theory.valuedField] :
    ∃ (_ : Field M) (V : ValuationSubring M), V.valStructure = S := by
  let := (LHom.sumInl : Language.ring →ᴸ valLang).reduct M
  have : M ⊨ Theory.field := model_field_of_model_valuedField
  let := Field.fieldOfModelField M
  let := Field.compatibleRingOfModelField M
  refine ⟨inferInstance, valuationSubringOfModel, Structure.ext ?_ ?_⟩
  · funext n f x
    rcases f with f | f
    · refine (congrFun (valuationSubringOfModel.valStructure_funMap f) x).trans ?_
      cases f with
      | add => exact (Ring.CompatibleRing.funMap_add x).symm
      | mul => exact (Ring.CompatibleRing.funMap_mul x).symm
      | neg => exact (Ring.CompatibleRing.funMap_neg x).symm
      | zero => exact (Ring.CompatibleRing.funMap_zero x).symm
      | one => exact (Ring.CompatibleRing.funMap_one x).symm
    · exact f.elim
  · funext n r x
    rcases r with r | r
    · exact r.elim
    · cases r
      have h := relMap_valDvd_iff_exists (x 0) (x 1)
      rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl] at h
      exact propext ((valuationSubringOfModel.valStructure_relMap_valDvd_iff_exists x).trans h.symm)

/-- **Quantifier-free formulas of the language of valued fields.** Every quantifier-free formula is
a Boolean combination of finitely many conditions `v (P k z) ≤ v (Q k z)`, where the `P k` and `Q k`
are polynomials with integer coefficients. These polynomials and the Boolean combination do not
depend on the valued field. -/
theorem BoundedFormula.IsQF.exists_realize_iff_valuation_le {γ : Type*} {φ : valLang.Formula γ}
    (hφ : φ.IsQF) :
    ∃ (m : ℕ) (P Q : Fin m → MvPolynomial γ ℤ) (θ : Set (Fin m) → Prop),
      ∀ (K : Type u) [Field K] (V : ValuationSubring K) (z : γ → K),
        letI := V.valStructure
        φ.Realize z ↔ θ {k | V.valuation (aeval z (P k)) ≤ V.valuation (aeval z (Q k))} := by
  -- the value of a term is the value of a polynomial
  have key (t : valLang.Term (γ ⊕ Fin 0)) : ∃ p : MvPolynomial γ ℤ,
      ∀ (K : Type u) [Field K] (V : ValuationSubring K) (z : γ → K) (xs : Fin 0 → K),
        letI := V.valStructure
        t.realize (Sum.elim z xs) = aeval z p := by
    refine ⟨rename (Sum.elim id Fin.elim0) t.toMvPolynomial, fun K _ V z xs => ?_⟩
    let := Ring.compatibleRingOfRing K
    let := V.valStructure
    have := V.valStructure_isExpansionOn
    rw [t.realize_eq_aeval_toMvPolynomial_of_isExpansionOn, aeval_rename]
    congr 2
    ext (i | i)
    exacts [rfl, i.elim0]
  induction hφ with
  | falsum => exact ⟨0, Fin.elim0, Fin.elim0, fun _ => False, fun K _ V z => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨p₁, h₁⟩ := key t₁
      obtain ⟨p₂, h₂⟩ := key t₂
      refine ⟨1, fun _ => p₁ - p₂, fun _ => 0, fun s => 0 ∈ s, fun K _ V z => ?_⟩
      have h : aeval z p₁ = aeval z p₂ ↔ V.valuation (aeval z (p₁ - p₂)) ≤
          V.valuation (aeval z (0 : MvPolynomial γ ℤ)) := by simp [sub_eq_zero]
      rw [← h₁ K V z default, ← h₂ K V z default] at h
      exact h
    | rel R ts =>
      rcases R with R | R
      · exact R.elim
      cases R
      choose p hp using fun i => key (ts i)
      refine ⟨1, fun _ => p 1, fun _ => p 0, fun s => 0 ∈ s, fun K _ V z => ?_⟩
      let := V.valStructure
      have h : V.valuation (aeval z (p 1)) ≤ V.valuation (aeval z (p 0)) ↔
          ∃ a ∈ V, a * aeval z (p 0) = aeval z (p 1) := by
        rw [V.valuation_le_iff]
        simp
      rw [← hp 0 K V z default, ← hp 1 K V z default] at h
      refine Iff.trans ?_ ((V.valStructure_relMap_valDvd_iff_exists
        fun i => (ts i).realize (Sum.elim z default)).trans ?_)
      · exact Iff.rfl
      · rw [← h, hp 0 K V z default, hp 1 K V z default]
        exact Iff.rfl
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨m₁, P₁, Q₁, θ₁, h₁⟩ := ih₁
    obtain ⟨m₂, P₂, Q₂, θ₂, h₂⟩ := ih₂
    refine ⟨m₁ + m₂, Fin.append P₁ P₂, Fin.append Q₁ Q₂,
      fun s => θ₁ (Fin.castAdd m₂ ⁻¹' s) → θ₂ (Fin.natAdd m₁ ⁻¹' s), fun K _ V z => ?_⟩
    simpa [Set.preimage] using imp_congr (h₁ K V z) (h₂ K V z)

/-- **Quantifier-free formulas do not have the independence property, uniformly in all valued
fields.** Let `φ(x; y)` be a quantifier-free formula of the language of valued fields, where `x` is
a finite tuple. If `N` is large, then in no valued field `M` there are `N` tuples `b₁, …, b_N` with
the following property: for every set `I` of indices, some tuple `a` of `M` satisfies `φ(a; b_i)`
for the indices `i` in `I` and for no other ones. -/
theorem BoundedFormula.IsQF.exists_forall_not_hasIndependencePropertyAt {α β : Type*} [Finite α]
    {φ : valLang.Formula (α ⊕ β)} (hφ : φ.IsQF) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (M : Type u) [valLang.Structure M] [M ⊨ Theory.valuedField],
      ¬ φ.HasIndependencePropertyAt M N := by
  have := Fintype.ofFinite α
  obtain ⟨m, P, Q, θ, h⟩ := hφ.exists_realize_iff_valuation_le
  let d := univ.sup fun k => max (P k).totalDegree (Q k).totalDegree
  have hd (k : Fin m) : max (P k).totalDegree (Q k).totalDegree ≤ d :=
    le_sup (f := fun k => max (P k).totalDegree (Q k).totalDegree) (mem_univ k)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (Nat.eventually_choose_lt_two_pow d m (Fintype.card α))
  refine ⟨N₀, fun N hN M S _ ⟨c, hc⟩ => ?_⟩
  obtain ⟨_, V, rfl⟩ := exists_valStructure_eq M
  exact V.valuation.not_forall_exists_trace_eq P Q (fun k => (le_max_left _ _).trans (hd k))
    (fun k => (le_max_right _ _).trans (hd k)) θ (by simpa using hN₀ N hN) c
    fun s => (hc s).imp fun x hx l => (h M V _).symm.trans (hx l)

/-- **Quantifier-free formulas are NIP in valued fields.** Let `T` be a theory of valued fields,
possibly with more axioms. A quantifier-free formula `φ(x; y)` of the language of valued fields,
where `x` is a finite tuple, does not have the independence property in `T`. -/
theorem BoundedFormula.IsQF.not_hasIndependenceProperty {α β : Type*} [Finite α]
    {φ : valLang.Formula (α ⊕ β)} (hφ : φ.IsQF) {T : valLang.Theory}
    (hT : Theory.valuedField ⊆ T) : ¬ T.HasIndependenceProperty φ := by
  intro h
  obtain ⟨N₀, hN₀⟩ := hφ.exists_forall_not_hasIndependencePropertyAt
  obtain ⟨M, _, _, hM, h'⟩ := h N₀
  have := hM.mono hT
  exact hN₀ N₀ le_rfl M h'

end FirstOrder.Language
