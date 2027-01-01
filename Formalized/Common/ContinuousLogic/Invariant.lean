module

public import Formalized.Common.ContinuousLogic.Saturated
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Invariant functions that are approximated by formulas

Let `N` be a saturated structure and let `A` be a small subset of `N`. Suppose that a real function
`g` on tuples from `N` is approximated uniformly by a formula with arbitrary parameters, and that
`g c` depends only on the type of `c` over `A`. Then `g` is also approximated uniformly by a formula
with parameters from `A` (`ContinuousLogic.IsSaturated.exists_formula_of_invariant`).

By saturation, `g` is almost constant on the sets of tuples at which finitely many formulas over `A`
have almost the same values. So `g` is almost a continuous function of these values. As in the
extension theorem of McShane for Lipschitz functions, an infimum of cones is such a function.
-/

public section

open FirstOrder Set Filter Topology Cardinal

universe u v w

namespace ContinuousLogic

variable {L : Language.{u, v}} {N : Type w} [Structure L N] [Nonempty N] {κ : Cardinal.{w}}

/-- If two tuples are not distinguished by finitely many formulas over `A`, up to a small error,
then `g` has almost the same value at these tuples. -/
theorem IsSaturated.exists_finset_of_invariant (hN : IsSaturated L κ N) (hκ : ℵ₀ ≤ κ) {A : Set N}
    (hA : #A < κ) {ζ γ : Type} [Finite ζ] [Finite γ] {g : (ζ → N) → ℝ}
    (hg : ∀ c c', SameType L A c c' → g c = g c') (G : Formula L (ζ ⊕ γ)) (a : γ → N) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ c, |g c - G.realize (Sum.elim c a)| ≤ ε) :
    ∃ (s : Finset (Formula L (ζ ⊕ A))) (δ : ℝ), 0 < δ ∧ ∀ c c' : ζ → N,
      (∀ χ ∈ s, |χ.realize (Sum.elim c (↑)) - χ.realize (Sum.elim c' (↑))| ≤ δ) →
        |g c - g c'| ≤ 5 * ε := by
  classical
  by_contra! hcon
  choose c c' hc hcc' using fun i : Finset (Formula L (ζ ⊕ A)) × ℕ =>
    hcon i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
  let V : Ultrafilter (Finset (Formula L (ζ ⊕ A)) × ℕ) := Ultrafilter.of atTop
  have hV : (V : Filter (Finset (Formula L (ζ ⊕ A)) × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have hB : #(A ∪ range a : Set N) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ hA ((finite_range a).mk_lt_aleph0.trans_le hκ))
  obtain ⟨d, hd⟩ := hN.exists_tendsto V hκ hB fun i => Sum.elim (c i) (c' i)
  let e : ζ → N := d ∘ Sum.inl
  let e' : ζ → N := d ∘ Sum.inr
  -- the two halves of the limit have the same type over `A`
  have h1 : SameType L A e e' := fun χ => by
    let f : A → (A ∪ range a : Set N) := fun x => ⟨x, .inl x.2⟩
    have h2 := hd (χ.relabel (Sum.map Sum.inl f) - χ.relabel (Sum.map Sum.inr f))
    simp only [Formula.realize_sub, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inl,
      Sum.elim_comp_inr] at h2
    have h3 : Tendsto (fun i : Finset (Formula L (ζ ⊕ A)) × ℕ =>
        χ.realize (Sum.elim (c i) (↑)) - χ.realize (Sum.elim (c' i) (↑))) V (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        ((tendsto_snd.comp prod_atTop_atTop_eq.ge).mono_left hV))
      filter_upwards [hV (Ici_mem_atTop (({χ}, 0) : Finset (Formula L (ζ ⊕ A)) × ℕ))] with i hi
      exact hc i χ (hi.1 (by simp))
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h3)
  -- but the formula `G` distinguishes them
  let f : γ → (A ∪ range a : Set N) := fun x => ⟨a x, .inr ⟨x, rfl⟩⟩
  have h2 := hd (G.relabel (Sum.map Sum.inl f) - G.relabel (Sum.map Sum.inr f)).abs
  simp only [Formula.realize_abs, Formula.realize_sub, Formula.realize_relabel, Sum.elim_comp_map,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at h2
  have h3 : 3 * ε ≤ |G.realize (Sum.elim e a) - G.realize (Sum.elim e' a)| := by
    refine ge_of_tendsto' h2 fun i => ?_
    have h4 := hcc' i
    have h5 := abs_le.1 (h (c i))
    have h6 := abs_le.1 (h (c' i))
    change 3 * ε ≤ |G.realize (Sum.elim (c i) a) - G.realize (Sum.elim (c' i) a)|
    rcases lt_abs.1 h4 with h4 | h4
    · exact le_abs.2 (.inl (by linarith))
    · exact le_abs.2 (.inr (by linarith))
  have h4 := abs_le.1 (h e)
  have h5 := abs_le.1 (h e')
  rw [hg e e' h1] at h4
  have : |G.realize (Sum.elim e a) - G.realize (Sum.elim e' a)| ≤ 2 * ε :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- An invariant function that is approximated by a formula with arbitrary parameters is also
approximated by a formula with parameters from the small set over which it is invariant. -/
theorem IsSaturated.exists_formula_of_invariant (hN : IsSaturated L κ N) (hκ : ℵ₀ ≤ κ) {A : Set N}
    (hA : #A < κ) {ζ γ : Type} [Finite ζ] [Finite γ] {g : (ζ → N) → ℝ}
    (hg : ∀ c c', SameType L A c c' → g c = g c') (G : Formula L (ζ ⊕ γ)) (a : γ → N) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ c, |g c - G.realize (Sum.elim c a)| ≤ ε) :
    ∃ D : Formula L (ζ ⊕ A), ∀ c, |g c - D.realize (Sum.elim c (↑))| ≤ 5 * ε := by
  obtain ⟨s, δ, hδ, hs⟩ := hN.exists_finset_of_invariant hκ hA hg G a hε h
  obtain ⟨C, hC⟩ : ∃ C, ∀ c, |g c| ≤ C := by
    obtain ⟨C, hC⟩ := G.exists_abs_realize_le (N := N)
    refine ⟨C + ε, fun c => ?_⟩
    have := abs_add_le (g c - G.realize (Sum.elim c a)) (G.realize (Sum.elim c a))
    rw [sub_add_cancel] at this
    linarith [h c, hC (Sum.elim c a)]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  -- the values of the formulas in `s`
  let T : (ζ → N) → Fin s.card → ℝ := fun c k => (s.equivFin.symm k).1.realize (Sum.elim c (↑))
  let Λ : NNReal := ⟨2 * C / δ, by positivity⟩
  have hb : ∀ t : Fin s.card → ℝ, BddBelow (range fun c' => g c' + Λ * dist t (T c')) := fun t =>
    ⟨-C, by
      rintro _ ⟨c', rfl⟩
      have := (abs_le.1 (hC c')).1
      have : 0 ≤ Λ * dist t (T c') := by positivity
      dsimp only
      linarith⟩
  have hu : Continuous fun t : Fin s.card → ℝ => ⨅ c', g c' + Λ * dist t (T c') := by
    refine (LipschitzWith.of_le_add_mul Λ fun t t' => ?_).continuous
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun c' => ?_
    have h1 := ciInf_le (hb t) c'
    have h2 : (Λ : ℝ) * dist t (T c') ≤ Λ * dist t t' + Λ * dist t' (T c') := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) Λ.2
    linarith
  refine ⟨.conn ⟨_, hu⟩ fun k => (s.equivFin.symm k).1, fun c => ?_⟩
  have h1 : (⨅ c', g c' + Λ * dist (T c) (T c')) ≤ g c := by
    simpa using ciInf_le (hb (T c)) c
  have h2 : g c - 5 * ε ≤ ⨅ c', g c' + Λ * dist (T c) (T c') := by
    refine le_ciInf fun c' => ?_
    rcases le_or_gt (dist (T c) (T c')) δ with hd | hd
    · have h3 := (abs_le.1 (hs c c' fun χ hχ => by
        have := (dist_le_pi_dist (T c) (T c') (s.equivFin ⟨χ, hχ⟩)).trans hd
        simpa [T, Real.dist_eq] using this)).2
      have h4 : 0 ≤ Λ * dist (T c) (T c') := by positivity
      linarith
    · have h3 : 2 * C ≤ Λ * dist (T c) (T c') := by
        calc 2 * C = 2 * C / δ * δ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hd.le Λ.2
      linarith [(abs_le.1 (hC c)).2, (abs_le.1 (hC c')).1]
  change |g c - ⨅ c', g c' + Λ * dist (T c) (T c')| ≤ 5 * ε
  exact abs_le.2 ⟨by linarith, by linarith⟩

end ContinuousLogic
