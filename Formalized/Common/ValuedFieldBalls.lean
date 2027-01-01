module

public import Formalized.Common.ValuedFieldEmbedding
public import Formalized.Common.ValuedFieldQE
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Definable sets in one variable in algebraically closed valued fields

Let `K` be an algebraically closed field with a nontrivial valuation, and let `θ(x; c)` be a formula
of the language of valued fields, where `x` is one variable. We show that there are finitely many
balls in `K` such that the truth of `θ(x; c)` depends only on the question in which of these balls
`x` lies. The number of these balls is bounded independently of the parameters `c` and of the
field `K`.

* `ValuationSubring.SameBalls`: two elements lie in the same balls with the centre `r` and the
  radius `v s`.
* `ValuationSubring.valuation_lt_valuation_sub_iff`: a form of the ultrametric inequality.
* `ValuationSubring.exists_forall_eval_iff`: the statement for the conditions `v (P x) ≤ v (Q x)`,
  where `P` and `Q` are polynomials of bounded degree.
* `ValuationSubring.exists_forall_realize_iff`: the statement for formulas.

*Proof.* By quantifier elimination we have to consider finitely many conditions
`v (P k x) ≤ v (Q k x)`. Let `r` be the root of these polynomials that is closest to `x`. Then
`v (P k x)` is a monomial in `v (x - r)`, and this monomial depends only on the position of
`v (x - r)` with respect to the distances of `r` from the other roots. So one needs the balls around
the roots whose radii are the distances of the roots, and for the comparison of the monomials
finitely many other radii.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure TauCeti
open scoped Polynomial

universe u

namespace ValuationSubring

section Polynomials

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- The elements `x` and `y` lie in the same of the two balls with the centre `r` and the radius
`v s`: the closed ball of all `z` with `v (z - r) ≤ v s` and the open ball of all `z` with
`v (z - r) < v s`. -/
def SameBalls (x y r s : K) : Prop :=
  (V.valuation (x - r) ≤ V.valuation s ↔ V.valuation (y - r) ≤ V.valuation s) ∧
    (V.valuation (x - r) < V.valuation s ↔ V.valuation (y - r) < V.valuation s)

/-- A polynomial of degree at most `d` has at most `d` roots. -/
private theorem exists_roots (d : ℕ) (p : K[X]) (hp : p.natDegree ≤ d) :
    ∃ f : Fin d → K, ∀ r ∈ p.roots, ∃ i, f i = r := by
  refine ⟨fun i => p.roots.toList.getD i 0, fun r hr => ?_⟩
  obtain ⟨n, hn, h⟩ := List.mem_iff_getElem.1 (Multiset.mem_toList.2 hr)
  have hn' : n < d := hn.trans_le ((Multiset.length_toList _).trans_le (p.card_roots'.trans hp))
  exact ⟨⟨n, hn'⟩, (List.getD_eq_getElem _ _ hn).trans h⟩

variable {V}

/-- If `x` and `y` lie in the same balls around `r`, then the values of `x - r` and `y - r` have the
same position with respect to the radii of these balls. -/
theorem SameBalls.samePosition {x y r s : K} (h : V.SameBalls x y r s) :
    SamePosition V V (RingHom.id K) (RingHom.id K) (x - r) (y - r) s :=
  ⟨by simpa only [not_lt] using! not_congr h.2, h.1⟩

variable (V) in
/-- The element `a` is closer to `0` than to `b` if and only if its value is smaller than that
of `b`. -/
theorem valuation_lt_valuation_sub_iff {a b : K} :
    V.valuation a < V.valuation (b - a) ↔ V.valuation a < V.valuation b := by
  constructor
  · intro h
    rwa [← V.valuation.map_add_eq_of_lt_left h, sub_add_cancel] at h
  · intro h
    rwa [V.valuation.map_sub_eq_of_lt_left h]

/-- If `r` is an element of a family that is closest to `x`, then the distance of `x` from any
element `r'` of the family is the maximum of the distances of `r` from `x` and from `r'`. -/
private theorem valuation_sub_eq_max {x r r' : K}
    (h : V.valuation (x - r) ≤ V.valuation (x - r')) :
    V.valuation (x - r') = max (V.valuation (x - r)) (V.valuation (r - r')) := by
  have h₁ : x - r' = (x - r) + (r - r') := by ring
  rcases eq_or_ne (V.valuation (x - r)) (V.valuation (r - r')) with h₂ | h₂
  · refine le_antisymm (h₁ ▸ V.valuation.map_add _ _) ?_
    rw [← h₂, max_self]
    exact h
  · rw [h₁, V.valuation.map_add_of_distinct_val h₂]

/-- Suppose that `r` is closer to `x` than `r'`, or at the same distance, and that `x` and `y` lie
in the same balls around `r` and around `r'` with the radius `v (r - r')`. Then the distance of `y`
from `r'` is the maximum of the distances of `r` from `y` and from `r'`, too. -/
private theorem valuation_sub_eq_max_of_sameBalls {x y r r' : K}
    (h : V.valuation (x - r) ≤ V.valuation (x - r')) (h₁ : V.SameBalls x y r (r - r'))
    (h₂ : V.SameBalls x y r' (r' - r)) :
    V.valuation (y - r') = max (V.valuation (y - r)) (V.valuation (r - r')) := by
  rw [SameBalls, V.valuation.map_sub_swap r' r] at h₂
  have h₃ : y - r' = (y - r) + (r - r') := by ring
  rcases eq_or_ne (V.valuation (y - r)) (V.valuation (r - r')) with h₄ | h₄
  · -- then `x` has the same distance from `r`, and so from `r'`
    have h₅ : V.valuation (x - r) = V.valuation (r - r') :=
      le_antisymm (h₁.1.2 h₄.le) (not_lt.1 fun h' => (h₁.2.1 h').ne h₄)
    have h₆ : V.valuation (x - r') = V.valuation (r - r') := by
      rw [valuation_sub_eq_max h, h₅, max_self]
    rw [h₄, max_self]
    exact le_antisymm (h₂.1.1 h₆.le) (not_lt.1 fun h' => (h₂.2.2 h').ne h₆)
  · rw [h₃, V.valuation.map_add_of_distinct_val h₄]

/-- Let `r i`, for `i ∈ ι`, be elements of an algebraically closed valued field. Consider finitely
many conditions `v (P k x) ≤ v (Q k x)` such that the `r i` contain all roots of the polynomials
`P k` and `Q k`. Fix an index `i` and sets `A` and `B` of indices. Then there are elements `g k`
such that the truth of the conditions depends only on the position of the value of `x - r i` with
respect to the values of the `g k`, if `r i` is closest to `x` among the `r i'`, and the value
of `x - r i` has the position with respect to the values of the `r i - r i'` that is given by `A`
and `B`. -/
private theorem exists_thresholds [IsAlgClosed K] {ι κ : Type} (r : ι → K) (P Q : κ → K[X])
    (hP : ∀ k, ∀ z ∈ (P k).roots, ∃ i, r i = z) (hQ : ∀ k, ∀ z ∈ (Q k).roots, ∃ i, r i = z)
    (i : ι) (A B : Set ι) : ∃ g : κ → K, ∀ x y : K,
      (∀ z ∈ ({x, y} : Set K), z ≠ r i ∧ (∀ i', V.valuation (z - r i') =
          max (V.valuation (z - r i)) (V.valuation (r i - r i'))) ∧
        ∀ i', (V.valuation (r i - r i') ≤ V.valuation (z - r i) ↔ i' ∈ A) ∧
          (V.valuation (z - r i) ≤ V.valuation (r i - r i') ↔ i' ∈ B)) →
      (∀ k, V.SameBalls x y (r i) (g k)) →
      ∀ k, V.valuation ((P k).eval x) ≤ V.valuation ((Q k).eval x) ↔
        V.valuation ((P k).eval y) ≤ V.valuation ((Q k).eval y) := by
  -- take one element `b` with this position, if there is one
  by_cases hb : ∃ b : K, b ≠ r i ∧ (∀ i', V.valuation (b - r i') =
      max (V.valuation (b - r i)) (V.valuation (r i - r i'))) ∧
    ∀ i', (V.valuation (r i - r i') ≤ V.valuation (b - r i) ↔ i' ∈ A) ∧
      (V.valuation (b - r i) ≤ V.valuation (r i - r i') ↔ i' ∈ B)
  swap
  · exact ⟨fun _ => 0, fun x y h => (hb ⟨x, h x (Set.mem_insert _ _)⟩).elim⟩
  obtain ⟨b, hbr, hbm, hbp⟩ := hb
  -- the values of the polynomials as monomials in the value of `x - r i`, and the thresholds for
  -- the comparison of these monomials
  have mono (p : K[X]) (hp : ∀ z ∈ p.roots, ∃ i, r i = z) : ∃ (a : K) (m : ℕ), ∀ z : K,
      (∀ i', V.valuation (z - r i') = max (V.valuation (z - r i)) (V.valuation (r i - r i'))) →
      (∀ i', (V.valuation (r i - r i') ≤ V.valuation (z - r i) ↔ i' ∈ A) ∧
        (V.valuation (z - r i) ≤ V.valuation (r i - r i') ↔ i' ∈ B)) →
      V.valuation (p.eval z) = V.valuation a * V.valuation (z - r i) ^ m := by
    obtain ⟨a, m, -, h⟩ := exists_valuation_eval₂_eq (V := V) (W := V) (ι := RingHom.id K)
      (ψ := RingHom.id K) p (r i) (b := b) (y := b - r i) fun z hz => by
        obtain ⟨i', rfl⟩ := hp z hz
        exact hbm i'
    refine ⟨a, m, fun z hz hz' => ?_⟩
    rw [← Polynomial.eval₂_id]
    refine h z (z - r i) (fun w hw => ?_) fun w hw => ?_
    · obtain ⟨i', rfl⟩ := hp w hw
      exact ⟨(hbp i').1.trans (hz' i').1.symm, (hbp i').2.trans (hz' i').2.symm⟩
    · obtain ⟨i', rfl⟩ := hp w hw
      exact hz i'
  choose a m ham using fun k => mono (P k) (hP k)
  choose a' m' ham' using fun k => mono (Q k) (hQ k)
  choose g hg using fun k => exists_threshold (V := V) (W := V) (ι := RingHom.id K)
    (ψ := RingHom.id K) (fun _ _ => Iff.rfl) (a k) (a' k) (m k) (m' k)
  refine ⟨g, fun x y hxy h k => ?_⟩
  obtain ⟨hx, hx', hx''⟩ := hxy x (Set.mem_insert _ _)
  obtain ⟨hy, hy', hy''⟩ := hxy y (Set.mem_insert_of_mem _ rfl)
  rw [ham k x hx' hx'', ham k y hy' hy'', ham' k x hx' hx'', ham' k y hy' hy'']
  exact hg k (x - r i) (y - r i) (sub_ne_zero.2 hx) (sub_ne_zero.2 hy) (h k).samePosition

/-- **Conditions on the values of polynomials in one variable.** For finitely many pairs of
polynomials of degree at most `d` there are finitely many balls such that the truth of the
conditions `v (P k x) ≤ v (Q k x)` depends only on the question in which of these balls `x` lies.
The number of the balls depends only on `d` and on the number of the pairs. -/
theorem exists_forall_eval_iff (κ : Type) [Finite κ] (d : ℕ) : ∃ (J : Type) (_ : Finite J),
    ∀ (K : Type*) [Field K] [IsAlgClosed K] (V : ValuationSubring K) (P Q : κ → K[X]),
      (∀ k, (P k).natDegree ≤ d ∧ (Q k).natDegree ≤ d) →
      ∃ r s : J → K, ∀ x y : K, (∀ j, V.SameBalls x y (r j) (s j)) →
        ∀ k, V.valuation ((P k).eval x) ≤ V.valuation ((Q k).eval x) ↔
          V.valuation ((P k).eval y) ≤ V.valuation ((Q k).eval y) := by
  -- the roots have names in `ι`; the element `none` stands for `0`
  let ι : Type := Option (κ × (Fin d ⊕ Fin d))
  refine ⟨(ι × ι) ⊕ ((ι × Set ι × Set ι) × κ), inferInstance, fun K _ _ V P Q hPQ => ?_⟩
  choose f hf using fun k => exists_roots d (P k) (hPQ k).1
  choose f' hf' using fun k => exists_roots d (Q k) (hPQ k).2
  let r : ι → K := fun i => i.elim 0 fun p => Sum.elim (f p.1) (f' p.1) p.2
  have hP (k : κ) (z) (hz : z ∈ (P k).roots) : ∃ i, r i = z := by
    obtain ⟨i, hi⟩ := hf k z hz
    exact ⟨some (k, .inl i), hi⟩
  have hQ (k : κ) (z) (hz : z ∈ (Q k).roots) : ∃ i, r i = z := by
    obtain ⟨i, hi⟩ := hf' k z hz
    exact ⟨some (k, .inr i), hi⟩
  choose g hg using fun i A B => exists_thresholds (V := V) r P Q hP hQ i A B
  refine ⟨Sum.elim (fun p => r p.1) fun p => r p.1.1,
    Sum.elim (fun p => r p.1 - r p.2) fun p => g p.1.1 p.1.2.1 p.1.2.2 p.2, fun x y h => ?_⟩
  have h₁ (i i' : ι) : V.SameBalls x y (r i) (r i - r i') := h (.inl (i, i'))
  -- the element `r i` that is closest to `x`
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => V.valuation (x - r i)
  have h₀ : x = r i ↔ y = r i := by
    simpa [sub_eq_zero] using (h₁ i i).1
  rcases eq_or_ne x (r i) with hx | hx
  · intro k
    rw [hx, h₀.1 hx]
  refine hg i {i' | V.valuation (r i - r i') ≤ V.valuation (x - r i)}
    {i' | V.valuation (x - r i) ≤ V.valuation (r i - r i')} x y ?_
    fun k => h (.inr ((i, _, _), k))
  rintro z (rfl | rfl)
  · exact ⟨hx, fun i' => valuation_sub_eq_max (hi i'), fun i' => ⟨Iff.rfl, Iff.rfl⟩⟩
  · exact ⟨fun hy => hx (h₀.2 hy),
      fun i' => valuation_sub_eq_max_of_sameBalls (hi i') (h₁ i i') (h₁ i' i),
      fun i' => ⟨(h₁ i i').samePosition.1.symm, (h₁ i i').samePosition.2.symm⟩⟩

end Polynomials

/-- If one substitutes elements `c b` of a field for all variables of a polynomial with integer
coefficients except for one variable, then one gets a polynomial in one variable. The degree of this
polynomial is bounded independently of the elements `c b`. -/
private theorem exists_polynomial {β K : Type*} [Field K] (P : MvPolynomial (Fin 1 ⊕ β) ℤ)
    (c : β → K) : ∃ p : K[X], p.natDegree ≤ P.totalDegree ∧
      ∀ x : K, p.eval x = MvPolynomial.aeval (Sum.elim ![x] c) P := by
  let f : Fin 1 ⊕ β → K[X] := Sum.elim (fun _ => Polynomial.X) fun b => Polynomial.C (c b)
  refine ⟨MvPolynomial.aeval f (P.map (algebraMap ℤ K)), ?_, fun x => ?_⟩
  · refine (MvPolynomial.aeval_natDegree_le (n := 1) _
      (Finset.sup_mono (MvPolynomial.support_map_subset _ P)) f ?_).trans_eq (mul_one _)
    rintro (i | b)
    · exact Polynomial.natDegree_X_le
    · exact (Polynomial.natDegree_C _).le.trans zero_le_one
  · rw [MvPolynomial.aeval_map_algebraMap, ← Polynomial.coe_evalRingHom, MvPolynomial.map_aeval,
      MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i
      rcases i with i | b
      · obtain rfl := Subsingleton.elim i 0
        simp [f]
      · simp [f]

/-- **Definable sets in one variable in algebraically closed valued fields.** Let `θ(x; y)` be a
formula of the language of valued fields, where `x` is one variable. For every algebraically closed
field with a nontrivial valuation and every tuple `c` of its elements there are finitely many balls
such that the truth of `θ(x; c)` depends only on the question in which of these balls `x` lies. The
balls are indexed by a finite set `J` that does not depend on the field and on the tuple `c`. -/
theorem exists_forall_realize_iff {β : Type} (θ : valLang.Formula (Fin 1 ⊕ β)) :
    ∃ (J : Type) (_ : Finite J), ∀ (K : Type u) [Field K] [IsAlgClosed K] (V : ValuationSubring K),
      V ≠ ⊤ → ∀ c : β → K, ∃ r s : J → K, ∀ x y : K, (∀ j, V.SameBalls x y (r j) (s j)) →
        (V.Realize θ (Sum.elim ![x] c) ↔ V.Realize θ (Sum.elim ![y] c)) := by
  obtain ⟨ψ, hψ, hθ⟩ := exists_isQF_realize_iff.{u} θ
  obtain ⟨m, P, Q, S, hS⟩ := hψ.exists_realize_iff_valuation_le
  let d : ℕ := Finset.univ.sup fun k => max (P k).totalDegree (Q k).totalDegree
  have hd (k : Fin m) : max (P k).totalDegree (Q k).totalDegree ≤ d :=
    Finset.le_sup (f := fun k => max (P k).totalDegree (Q k).totalDegree) (Finset.mem_univ k)
  obtain ⟨J, hJ, h⟩ := exists_forall_eval_iff (Fin m) d
  refine ⟨J, hJ, fun K _ _ V hV c => ?_⟩
  choose p hp hp' using fun k => exists_polynomial (P k) c
  choose q hq hq' using fun k => exists_polynomial (Q k) c
  obtain ⟨r, s, hrs⟩ := h K V p q fun k =>
    ⟨(hp k).trans ((le_max_left _ _).trans (hd k)), (hq k).trans ((le_max_right _ _).trans (hd k))⟩
  refine ⟨r, s, fun x y hxy => ?_⟩
  have key := hrs x y hxy
  simp only [hp', hq'] at key
  rw [hθ K V hV, hθ K V hV]
  refine (hS K V _).trans (Iff.trans (iff_of_eq (congrArg S (Set.ext fun k => ?_))) (hS K V _).symm)
  exact key k

end ValuationSubring
