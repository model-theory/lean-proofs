module

public import Formalized.P0021.Limits
public import Formalized.P0021.OneVariable

/-!
# Almost all points of the open unit ball

Let `K` be an algebraically closed field with a nontrivial valuation. The open unit ball
`{x | v x < 1}` is a subgroup of the additive group of `K`. In this file we study the filter
`P0021.ballFilter K` of the sets that contain all points of this ball that are close enough to its
boundary, that is, all `x` with `ρ < v x < 1` for some `ρ < 1`. We say that a condition holds for
*almost all* `x` in the ball if it holds eventually along this filter. The filter takes the place of
a generic point of the ball:

* for every definable condition, almost all points satisfy it, or almost all points do not satisfy
  it (`P0021.eventually_ball_or`);
* the quantifier "for almost all `x`" is definable (`P0021.def_eventually_ball`);
* the filter is invariant under the translations by elements of the ball
  (`P0021.eventually_ball_add_iff`);
* finite sets do not matter (`P0021.ballFilter_le_cofinite`).

We also show that an infinite definable subgroup of the additive group of `K` contains a ball around
`0` (`P0021.exists_ball_subset_of_addSubgroup`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

variable (K) in
/-- The filter of the sets that contain all points of the open unit ball that are close enough to
the boundary of the ball. -/
def ballFilter : Filter K := annFilter 0

/-- A set belongs to the filter if it contains all points of an annulus `{x | ρ < v x < 1}`. -/
theorem mem_ballFilter {S : Set K} :
    S ∈ ballFilter K ↔ ∃ ρ : Γ K, ρ < 1 ∧ ∀ x : K, ρ < v x → v x < 1 → x ∈ S := by
  rw [ballFilter, mem_annFilter, Gen]
  simp only [sub_zero]

/-- Almost all points of the ball belong to the ball. -/
theorem eventually_ball : ∀ᶠ x in ballFilter K, v x < 1 :=
  mem_ballFilter.2 ⟨0, zero_lt_one, fun _ _ hx => hx⟩

/-- The filter is invariant under the translations by elements of the ball. -/
theorem eventually_ball_add_iff {t : K} (ht : v t < 1) {P : K → Prop} :
    (∀ᶠ x in ballFilter K, P (x + t)) ↔ ∀ᶠ x in ballFilter K, P x := by
  have key {t : K} (ht : v t < 1) {P : K → Prop} (h : ∀ᶠ x in ballFilter K, P x) :
      ∀ᶠ x in ballFilter K, P (x + t) := by
    obtain ⟨ρ, hρ, h⟩ := mem_ballFilter.1 h
    refine mem_ballFilter.2 ⟨max ρ (v t), max_lt hρ ht, fun x hx hx' => ?_⟩
    have h₁ : v (x + t) = v x := v.map_add_eq_of_lt_left ((le_max_right _ _).trans_lt hx)
    exact h _ (h₁ ▸ (le_max_left _ _).trans_lt hx) (h₁ ▸ hx')
  refine ⟨fun h => ?_, key ht⟩
  simpa using key (t := -t) (by rwa [Valuation.map_neg]) h

/-- The filter is invariant under `x ↦ -x`. -/
theorem eventually_ball_neg_iff {P : K → Prop} :
    (∀ᶠ x in ballFilter K, P (-x)) ↔ ∀ᶠ x in ballFilter K, P x := by
  have key {P : K → Prop} (h : ∀ᶠ x in ballFilter K, P x) : ∀ᶠ x in ballFilter K, P (-x) := by
    obtain ⟨ρ, hρ, h⟩ := mem_ballFilter.1 h
    exact mem_ballFilter.2 ⟨ρ, hρ, fun x hx hx' => h _ (by rwa [Valuation.map_neg])
      (by rwa [Valuation.map_neg])⟩
  exact ⟨fun h => by simpa using key h, key⟩

/-- The quantifier "for almost all points of the ball" is definable. -/
theorem def_eventually_ball {X : Type*} [PlotSpace valLang K X] {P : X → K → Prop}
    (hP : Def[K] fun p : X × K => P p.1 p.2) : Def[K] fun x => ∀ᶠ y in ballFilter K, P x y :=
  def_gen (O := fun x => {y | P x y}) (a := fun _ => 0) (g := fun _ => 1) (.ofPred hP)
    (by fun_prop) (.const_sort _)

/-- The quantifier "for some points of the ball close to its boundary" is definable. -/
theorem def_frequently_ball {X : Type*} [PlotSpace valLang K X] {P : X → K → Prop}
    (hP : Def[K] fun p : X × K => P p.1 p.2) : Def[K] fun x => ∃ᶠ y in ballFilter K, P x y :=
  .not (def_eventually_ball (P := fun x y => ¬ P x y) hP.not)

variable [IsAlgClosed K]

instance neBot_ballFilter : (ballFilter K).NeBot := by
  refine neBot_iff.2 fun h => ?_
  obtain ⟨ρ, hρ, h⟩ := mem_ballFilter.1 (empty_mem_iff_bot.2 h)
  obtain ⟨x, hx, hx', -⟩ := exists_v_sub_mem hρ 0 finite_empty
  simp only [sub_zero] at hx hx'
  exact h x hx hx'

omit [IsAlgClosed K] in
/-- Finite sets do not matter for almost all points of the ball. -/
theorem ballFilter_le_cofinite : ballFilter K ≤ cofinite := by
  refine le_cofinite_iff_eventually_ne.2 fun a => ?_
  rcases lt_or_ge (v a) 1 with ha | ha
  · exact mem_ballFilter.2 ⟨v a, ha, fun x hx _ h => (h ▸ hx).ne rfl⟩
  · exact mem_ballFilter.2 ⟨0, zero_lt_one, fun x _ hx h => (h ▸ hx).not_ge ha⟩

/-- A definable condition is true for almost all points of the ball, or it is false for almost all
points of the ball. -/
theorem eventually_ball_or {P : K → Prop} (hP : Def[K] P) :
    (∀ᶠ x in ballFilter K, P x) ∨ ∀ᶠ x in ballFilter K, ¬ P x :=
  gen_or_gen_compl (O := {x | P x}) hP 0 one_ne_zero

/-- If a definable condition does not hold for almost all points of the ball, then it fails for
almost all points. -/
theorem not_eventually_ball {P : K → Prop} (hP : Def[K] P) :
    (¬ ∀ᶠ x in ballFilter K, P x) ↔ ∀ᶠ x in ballFilter K, ¬ P x := by
  refine ⟨fun h => (eventually_ball_or hP).resolve_left h, fun h h' => ?_⟩
  obtain ⟨x, hx, hx'⟩ := (h.and h').exists
  exact hx hx'

/-- If a definable condition holds for some points of the ball arbitrarily close to its boundary,
then it holds for almost all points of the ball. -/
theorem frequently_ball_iff {P : K → Prop} (hP : Def[K] P) :
    (∃ᶠ x in ballFilter K, P x) ↔ ∀ᶠ x in ballFilter K, P x :=
  ⟨fun h => (eventually_ball_or hP).resolve_right h, fun h => h.frequently⟩

/-- If almost all points satisfy one of finitely many definable conditions, then there is one of
these conditions that almost all points satisfy. -/
theorem exists_eventually_ball {ι : Type*} [Finite ι] {P : ι → K → Prop} (hP : ∀ i, Def[K] (P i))
    (h : ∀ᶠ x in ballFilter K, ∃ i, P i x) : ∃ i, ∀ᶠ x in ballFilter K, P i x := by
  by_contra! hn
  have h₁ : ∀ᶠ x in ballFilter K, ∀ i, ¬ P i x :=
    eventually_all.2 fun i => (not_eventually_ball (hP i)).1 (not_eventually.2 (hn i))
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := (h.and h₁).exists
  exact hx i hi

/-- A set that contains almost all points of the ball is infinite. -/
theorem infinite_of_eventually_ball {S : Set K} (h : ∀ᶠ x in ballFilter K, x ∈ S) :
    S.Infinite := fun hS => by
  obtain ⟨x, hx, hx'⟩ := (h.and (ballFilter_le_cofinite hS.compl_mem_cofinite)).exists
  exact hx' hx

/-- An infinite definable subset of `K` contains a ball. -/
theorem exists_ball_subset {S : Set K} (hS : DefSet[K] S) (hinf : S.Infinite) :
    ∃ a ∈ S, ∃ ρ : Γ K, ρ ≠ 0 ∧ ∀ x, v (x - a) < ρ → x ∈ S := by
  obtain ⟨N, hN⟩ := exists_ball_K (X := K) (S := fun _ => S) (by fun_prop (disch := assumption))
  exact (hN 0).resolve_left fun h => hinf (finite_of_encard_le_coe h)

/-- An infinite definable subgroup of the additive group of `K` contains a ball around `0`. -/
theorem exists_ball_subset_of_addSubgroup {H : AddSubgroup K} (hH : DefSet[K] (H : Set K))
    (hinf : (H : Set K).Infinite) : ∃ ρ : Γ K, ρ ≠ 0 ∧ ∀ x, v x < ρ → x ∈ H := by
  obtain ⟨a, ha, ρ, hρ, h⟩ := exists_ball_subset hH hinf
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  have h₁ : a + x ∈ H := h (a + x) (by simpa using hx)
  simpa using H.sub_mem h₁ ha

end P0021
