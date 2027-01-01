module

public import Formalized.P0077.Tame
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0077: the theory is stable

We show that no formula has the order property in a model of `P0077.theory` (`P0077.isStable`).
Suppose that `φ(aᵢ; bⱼ)` is true exactly for `i < j`. By quantifier elimination
(`P0077.exists_forall_realize_iff`), the truth of `φ(a; b)` depends only on finitely many conditions
of the following two kinds: a condition on a single component of the tuple `(a, b)`, or the
condition that two components are equivalent for one of the equivalence relations `=`, `E₁` and
`E₂`. An equivalence relation does not have the order property. More precisely, if we fix a
nonprincipal ultrafilter on the indices, then for almost all `i` the following is true for almost
all `j`: all these conditions have the same truth value for `(aᵢ, bⱼ)` as for `(aⱼ, bᵢ)`
(`P0077.eventually_eventually_iff`). So there are `i < j` such that `φ(aᵢ; bⱼ)` and `φ(aⱼ; bᵢ)` are
equivalent. This is a contradiction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter

namespace P0077

/-- An equivalence relation `R` does not have the order property, in the following strong form. Let
`a` and `b` be sequences and `U` an ultrafilter on the indices. For almost all `i`, the following is
true for almost all `j`: we have `R (a i) (b j)` if and only if `R (a j) (b i)`. -/
theorem eventually_eventually_iff {X : Type*} {R : X → X → Prop} (hR : Equivalence R)
    (U : Ultrafilter ℕ) (a b : ℕ → X) :
    ∀ᶠ i in U, ∀ᶠ j in U, (R (a i) (b j) ↔ R (a j) (b i)) := by
  have key (a b : ℕ → X) (h : ∀ᶠ i in U, ∀ᶠ j in U, R (a i) (b j)) :
      ∀ᶠ i in U, ∀ᶠ j in U, R (b i) (a j) := by
    obtain ⟨k, hk⟩ := h.exists
    have h' : ∀ᶠ i in U, R (a i) (a k) := by
      filter_upwards [h] with i hi
      obtain ⟨j, hj, hj'⟩ := (hi.and hk).exists
      exact hR.trans hj (hR.symm hj')
    filter_upwards [hk] with i hi
    filter_upwards [h'] with j hj
    exact hR.trans (hR.symm hi) (hR.symm hj)
  by_cases h : ∀ᶠ i in U, ∀ᶠ j in U, R (a i) (b j)
  · filter_upwards [h, key a b h] with i h₁ h₂
    filter_upwards [h₁, h₂] with j h₁ h₂
    exact iff_of_true h₁ (hR.symm h₂)
  · have h' : ¬ ∀ᶠ i in U, ∀ᶠ j in U, R (b i) (a j) := fun h' => h (key b a h')
    simp only [← Ultrafilter.eventually_not] at h h'
    filter_upwards [h, h'] with i h₁ h₂
    filter_upwards [h₁, h₂] with j h₁ h₂
    exact iff_of_false h₁ fun h => h₂ (hR.symm h)

/-- **The theory is stable.** -/
theorem isStable : theory.IsStable := by
  rintro m k φ ⟨M, _, _, _, a, b, hab⟩
  obtain ⟨n, hn⟩ := exists_forall_realize_iff φ
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU (p : ℕ → Prop) : ∀ᶠ i in U, ∀ᶠ j in U, (p i ↔ p j) := by
    rcases U.em p with h | h
    · filter_upwards [h] with i hi
      filter_upwards [h] with j hj using iff_of_true hi hj
    · filter_upwards [h] with i hi
      filter_upwards [h] with j hj using iff_of_false hi hj
  have unary (p : M → Prop) (s : Fin m ⊕ Fin k) :
      ∀ᶠ i in U, ∀ᶠ j in U, (p (Sum.elim (a i) (b j) s) ↔ p (Sum.elim (a j) (b i) s)) := by
    rcases s with s | s
    · exact hU fun i => p (a i s)
    · exact (hU fun i => p (b i s)).mono fun i h => h.mono fun j h => h.symm
  have binary (R : M → M → Prop) (hR : Equivalence R) (s t : Fin m ⊕ Fin k) :
      ∀ᶠ i in U, ∀ᶠ j in U, (R (Sum.elim (a i) (b j) s) (Sum.elim (a i) (b j) t) ↔
        R (Sum.elim (a j) (b i) s) (Sum.elim (a j) (b i) t)) := by
    rcases s with s | s <;> rcases t with t | t
    · exact hU fun i => R (a i s) (a i t)
    · exact eventually_eventually_iff hR U (fun i => a i s) fun i => b i t
    · exact (eventually_eventually_iff hR U (fun i => b i s) fun i => a i t).mono
        fun i h => h.mono fun j h => h.symm
    · exact (hU fun i => R (b i s) (b i t)).mono fun i h => h.mono fun j h => h.symm
  have key : ∀ᶠ i in U, ∀ᶠ j in U, ∀ δ : BasicFormula (Fin m ⊕ Fin k) n,
      (δ.Holds (Sum.elim (a i) (b j)) ↔ δ.Holds (Sum.elim (a j) (b i))) := by
    simp only [eventually_all]
    intro δ
    cases δ with
    | eq s t => exact binary _ eq_equivalence s t
    | eqv₁ s t => exact binary _ (isMarked M).equivalence₁ s t
    | eqv₂ s t => exact binary _ (isMarked M).equivalence₂ s t
    | mark i s => exact unary (· ∈ P M i) s
    | count i a s => exact unary (fun x => {y | y ∈ P M i ∧ E₂ M x y}.ncard = a + 1) s
  obtain ⟨i, hi⟩ := key.exists
  obtain ⟨j, hj, hij⟩ := (hi.and (Nat.hyperfilter_le_atTop (eventually_gt_atTop i))).exists
  exact lt_asymm hij ((hab j i).1 ((hn M _ _ hj).1 ((hab i j).2 hij)))

end P0077
