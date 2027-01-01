module

public import Formalized.Common.WeakElimination
public import Formalized.P0059.Theory
import Formalized.Common.Monster.Saturated
import Formalized.P0059.Copies

/-!
# Weak elimination of imaginaries

The theory of Problem P0059 has weak elimination of imaginaries:
`P0059.hasWeakEliminationOfImaginaries_theory`.

Let `E` be a definable equivalence relation on tuples in a monster model, let `a` be a tuple, and
let `C` be the set of the points that are obtained from `a` by the functions and that have only
finitely many images under the automorphisms that preserve the class of `a`. We show that every
tuple `a'` with the same type over `C` as `a` is equivalent to `a`.

By Neumann's lemma there is an automorphism that preserves the class of `a` and moves all other
points that are obtained from `a` to points that are not obtained from `a`. Let `a₁` be the image of
`a`. So the points that are obtained both from `a` and from `a₁` belong to `C`. Suppose that `a` and
`a'` are not equivalent. By `P0059.exists_copies_not_equiv` there are copies of the model that agree
on all points that are obtained from `a₁`, such that the copies of `a` are pairwise not equivalent.
But each of them is equivalent to the copy of `a₁`, and all copies of `a₁` are equal. This is a
contradiction.
-/

public section

universe w

namespace P0059

open Cardinal FirstOrder Language Rounded

/-- **The class of a tuple is determined by algebraic points.** Let `E` define an equivalence
relation in a monster model, and let the set `C` contain all points that are obtained from the tuple
`a` and have only finitely many images under the automorphisms that preserve the class of `a`. Then
all tuples with the same type over `C` as `a` are equivalent to `a`. -/
theorem realize_of_sameTypeOver {κ : Cardinal.{w}} {𝕄 : Type w} [(lang line).Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ theory] (h : (lang line).IsMonster κ 𝕄) (hκ : ℵ₀ < κ)
    {F : Family line 𝕄} (hF : F.Fits) {n : ℕ} {E : (lang line).Formula (Fin n ⊕ Fin n)}
    (hE : Equivalence fun a b : Fin n → 𝕄 => E.Realize (Sum.elim a b)) {a a' : Fin n → 𝕄}
    {C : Set 𝕄} (hC : ∀ p, {y | ∃ σ : 𝕄 ≃[lang line] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧
      σ (F.at a p) = y}.Finite → F.at a p ∈ C)
    (haa' : (lang line).SameTypeOver C a a') : E.Realize (Sum.elim a a') := by
  by_contra hno
  have hE' (M : Type w) [(lang line).Structure M] [Nonempty M] [M ⊨ theory] :
      Equivalence fun b b' : Fin n → M => E.Realize (Sum.elim b b') :=
    (isComplete_theory.models_elementarily_equivalent 𝕄 M).equivalence_realize hE
  -- an equivalent tuple that has only points of `C` in common with `a`
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_equiv_forall_notMem hκ.le hE (a := a)
    (J := {p : List ℕ × Fin n // {y | ∃ σ : 𝕄 ≃[lang line] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧
      σ (F.at a p) = y}.Infinite}) (x := fun p => F.at a p) (lift_mk_lt_of_countable hκ)
    (fun p => p.2) (D := Set.range (F.at a)) ((Set.countable_range _).le_aleph0.trans_lt hκ)
  have hat (p : List ℕ × Fin n) : F.at (σ ∘ a) p = σ (F.at a p) := (hF.embeds_equiv σ).at_comp a p
  have hsub : Set.range (F.at a) ∩ Set.range (F.at (σ ∘ a)) ⊆ C := by
    rintro _ ⟨⟨q, rfl⟩, p, hp⟩
    have hfin : {y | ∃ σ : 𝕄 ≃[lang line] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧
        σ (F.at a p) = y}.Finite := by
      by_contra hinf
      exact hσ' ⟨p, hinf⟩ ⟨q, by rw [← hp, hat]⟩
    refine hC q (hfin.subset ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨τ.comp σ, hE.trans hτ ?_, by rw [← hp, hat]; rfl⟩
    have := (τ.sameType (Sum.elim a (σ ∘ a)) E).1 hσ
    rwa [Sum.comp_elim] at this
  have hST : (lang line).SameType
      (Sum.elim a' (↑) : Fin n ⊕ ↥(Set.range (F.at a) ∩ Set.range (F.at (σ ∘ a))) → 𝕄)
      (Sum.elim a (↑)) := by
    have := SameType.comp haa'.symm (Sum.map id (Set.inclusion hsub))
    rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this
  obtain ⟨V, _, _, _, j, hj, hjb⟩ := exists_copies_not_equiv hF hE' hno (F.closed_range_at _) hST
  -- all copies of `a` are equivalent to one tuple
  have key (i : ℕ) : E.Realize (Sum.elim (j i ∘ a) (j 0 ∘ σ ∘ a)) := by
    have := ((j i).map_formula E _).2 hσ
    rwa [Sum.comp_elim, show j i ∘ σ ∘ a = j 0 ∘ σ ∘ a from
      funext fun x => hj _ _ _ ⟨([], x), rfl⟩] at this
  exact hjb 0 1 one_pos ((hE' V).trans (key 0) ((hE' V).symm (key 1)))

/-- **The theory has weak elimination of imaginaries.** -/
theorem hasWeakEliminationOfImaginaries_theory : theory.HasWeakEliminationOfImaginaries := by
  refine Theory.hasWeakEliminationOfImaginaries_of_isMonster (κ := ℵ₁) aleph0_lt_aleph_one.le
    fun 𝕄 _ _ _ h n E hE a => ?_
  obtain ⟨F, hF⟩ := isFamily_of_model 𝕄
  let C : Set 𝕄 := {x | x ∈ Set.range (F.at a) ∧
    {y | ∃ σ : 𝕄 ≃[lang line] 𝕄, E.Realize (Sum.elim a (σ ∘ a)) ∧ σ x = y}.Finite}
  have hsub : C ⊆ Set.range (F.at a) := fun x hx => hx.1
  have hC : #C < ℵ₁ := ((Set.countable_range _).mono hsub).le_aleph0.trans_lt aleph0_lt_aleph_one
  exact h.exists_tuple_of_forall_sameTypeOver aleph0_lt_aleph_one.le (C := C) hC (fun x hx => hx.2)
    fun a' ha' => realize_of_sameTypeOver h aleph0_lt_aleph_one hF hE (C := C)
      (fun p hp => ⟨⟨p, rfl⟩, hp⟩) ha'

end P0059
