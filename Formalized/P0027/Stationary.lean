module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# P0027: some facts about the order type `ω₁`

Let `α` be a well-order of cardinality `ℵ₁` such that every initial segment is countable.

* `P0027.exists_recursion`: recursion along a well-order, for a step that is given by an existence
  statement.
* `P0027.isClub_closed`: closing off. For every function `F : α → α` the set of all indices `a` with
  `F b < a` for all `b < a` is a club.
* `P0027.exists_stationary_fun`: there is a function `f : α → ℕ` such that all sets `{a | i ≤ f a}`
  are stationary. The paper uses Solovay's theorem that `ω₁` is the union of `ℵ₁` disjoint
  stationary sets. Here the function `f` is enough, and its existence has a short proof.
-/

@[expose] public section

open Cardinal Order Set

namespace P0027

/-- Recursion along a well-order. The relation `R a f x` says that `x` is a possible value at `a`,
if the values at all `b < a` are given by `f`. If there is a possible value whenever all earlier
values are possible, then there is a function that has only possible values. -/
theorem exists_recursion {α X : Type*} [LinearOrder α] [WellFoundedLT α] [Nonempty X]
    {R : α → (α → X) → X → Prop}
    (hcongr : ∀ a f f' x, (∀ b < a, f b = f' b) → R a f x → R a f' x)
    (h : ∀ a f, (∀ b < a, R b f (f b)) → ∃ x, R a f x) : ∃ f, ∀ a, R a f (f a) := by
  classical
  have x₀ : X := Classical.arbitrary X
  let F (a : α) (ih : ∀ b, b < a → X) : X :=
    if h : ∃ x, R a (fun b ↦ if hb : b < a then ih b hb else x₀) x then h.choose else x₀
  let f : α → X := wellFounded_lt.fix F
  have hf (a : α) : f a = F a fun b _ ↦ f b := wellFounded_lt.fix_eq F a
  refine ⟨f, fun a ↦ ?_⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have h₁ (b : α) (hb : b < a) : f b = if _ : b < a then f b else x₀ := by simp [hb]
    obtain ⟨x, hx⟩ := h a f ih
    have h₂ : ∃ x, R a (fun b ↦ if _ : b < a then f b else x₀) x := ⟨x, hcongr a _ _ x h₁ hx⟩
    refine hcongr a _ _ _ (fun b hb ↦ (h₁ b hb).symm) ?_
    rw [hf a]
    simp only [F, h₂, dite_true]
    exact h₂.choose_spec

section

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] [IsRegularCardinalOrder α]

theorem cof_ne_aleph0 (hα : #α = ℵ₁) : Order.cof α ≠ ℵ₀ := by
  rw [Order.cof_eq_cardinalMk, hα]
  exact aleph0_lt_aleph_one.ne'

theorem noMaxOrder_of_mk_eq (hα : #α = ℵ₁) : NoMaxOrder α := by
  have : Nonempty α := by
    rw [← mk_ne_zero_iff, hα]; exact aleph_pos 1 |>.ne'
  refine (noTopOrder_iff_noMaxOrder α).1 (Order.one_lt_cof_iff.1 ?_)
  rw [Order.cof_eq_cardinalMk, hα]; exact one_lt_aleph0.trans aleph0_lt_aleph_one

/-- Closing off under a function. -/
theorem isClub_closed (hα : #α = ℵ₁) (F : α → α) : IsClub {a | ∀ b < a, F b < a} :=
  have := noMaxOrder_of_mk_eq hα
  IsClub.diag (cof_ne_aleph0 hα) fun b ↦ isClub_Ioi (F b)

/-- Every countable set has a strict upper bound. -/
theorem exists_forall_lt (hα : #α = ℵ₁) {s : Set α} (hs : s.Countable) : ∃ a, ∀ b ∈ s, b < a := by
  have := noMaxOrder_of_mk_eq hα
  by_contra! h
  refine (Order.cof_le (s := s) fun a ↦ ?_).not_gt ?_
  · exact h a
  · rw [Order.cof_eq_cardinalMk, hα]
    exact (le_aleph0_iff_set_countable.mpr hs).trans_lt aleph0_lt_aleph_one

/-- There is a function `f : α → ℕ` such that all sets `{a | i ≤ f a}` meet every club. For the
proof we choose for every `a` a one-to-one function from `{b | b < a}` to `ℕ`, and we look at the
values of all these functions at one place `b`. -/
theorem exists_stationary_fun (hα : #α = ℵ₁) (hIio : ∀ a : α, (Iio a).Countable) :
    ∃ f : α → ℕ, ∀ i, ∀ C, IsClub C → ∃ a ∈ C, i ≤ f a := by
  classical
  choose e he using fun a ↦ Set.countable_iff_exists_injOn.mp (hIio a)
  by_contra! hcon
  choose i C hC hi using fun b ↦ hcon fun a ↦ e a b
  -- infinitely many `b` have the same bound
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, {b | i b = i₀}.Infinite := by
    by_contra! h
    have h₁ : (Set.univ : Set α).Countable := by
      have : (Set.univ : Set α) = ⋃ i₀, {b | i b = i₀} := by ext b; simp
      rw [this]
      exact countable_iUnion fun i₀ ↦ (h i₀).countable
    have h₂ : #α ≤ ℵ₀ := by
      rw [← mk_univ]; exact le_aleph0_iff_set_countable.mpr h₁
    rw [hα] at h₂
    exact h₂.not_gt aleph0_lt_aleph_one
  obtain ⟨s, hs, hcard⟩ := hi₀.exists_subset_card_eq (i₀ + 1)
  -- the values at one place are different, and they are too small
  have := noMaxOrder_of_mk_eq hα
  have hclub : IsClub (⋂ b : s, C b ∩ Ioi (b : α)) :=
    IsClub.iInter_of_countable (cof_ne_aleph0 hα) fun b ↦
      (hC b).inter (cof_ne_aleph0 hα) (isClub_Ioi _)
  have hne : Nonempty α := ⟨(hi₀.nonempty).some⟩
  obtain ⟨a, ha⟩ := hclub.nonempty
  have ha' (b : α) (hb : b ∈ s) : a ∈ C b ∧ b < a := mem_iInter.mp ha ⟨b, hb⟩
  have h₁ := Finset.card_le_card_of_injOn (s := s) (t := Finset.range i₀) (e a)
    (fun b hb ↦ by
      have h₂ := hi b a (ha' b hb).1
      have h₃ : i b = i₀ := hs hb
      simpa [h₃] using h₂) fun b hb b' hb' h ↦ he a (ha' b hb).2 (ha' b' hb').2 h
  rw [hcard, Finset.card_range] at h₁
  omega

end

end P0027
