module

public import Formalized.Common.Monster.Types
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# The size of type-definable sets

Let `κ` be an uncountable cardinal. In a `κ`-saturated structure, an infinite set of `n`-tuples that
is type-definable over fewer than `κ` parameters has at least `κ` elements
(`FirstOrder.Language.IsSaturated.le_mk_of_typeDefinable`). In particular no countably infinite set
is type-definable over such a set of parameters. There is no condition on the number of formulas.

For definable sets see `FirstOrder.Language.IsSaturated.le_mk_of_definable₁` in
`Formalized.Common.Monster.Size`.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

/-- Let `κ` be an uncountable cardinal. In a `κ`-saturated structure, an infinite set of `n`-tuples
that is type-definable over fewer than `κ` parameters has at least `κ` elements. -/
theorem IsSaturated.le_mk_of_typeDefinable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]
    {κ : Cardinal.{w}} (h𝕄 : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ) {A : Set 𝕄} (hA : #A < κ) {n : ℕ}
    {X : Set (Fin n → 𝕄)} (hX : A.TypeDefinable L X) (hinf : X.Infinite) : κ ≤ #X := by
  by_contra! hcard
  obtain ⟨𝓕, h𝓕, rfl⟩ := hX
  -- Otherwise there are fewer than `κ` entries of elements of the set, and by saturation the set
  -- contains an element that is different from all its elements.
  let B : Set 𝕄 := A ∪ ⋃ s : ⋂₀ 𝓕, range s.1
  have hB : #B < κ := by
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA ?_)
    refine ((mk_iUnion_le_sum_mk.trans (sum_le_sum _ (fun _ => ℵ₀) fun s : ⋂₀ 𝓕 =>
      (countable_range s.1).le_aleph0))).trans_lt ?_
    rw [sum_const']
    exact mul_lt_of_lt hκ.le hcard hκ
  obtain ⟨x, hx⟩ := h𝕄.sInter_nonempty hκ.le hB (lift_mk_lt_of_finite hκ.le)
    (𝓕 := 𝓕 ∪ {Y | ∃ s ∈ ⋂₀ 𝓕, Y = {s}ᶜ}) (by
      rintro _ (hY | ⟨s, hs, rfl⟩)
      · exact (h𝓕 _ hY).mono subset_union_left
      · refine Definable.compl (definable_iff_exists_formula_sum.2
          ⟨Formula.iInf fun i => (Term.var (Sum.inr i)).equal (Term.var (Sum.inl
            ⟨s i, Or.inr (mem_iUnion_of_mem ⟨s, hs⟩ (mem_range_self i))⟩)), ?_⟩)
        ext x
        simp [Formula.realize_iInf, funext_iff]) (by
      intro S hS
      -- the infinite set contains a tuple that is not excluded by finitely many conditions
      obtain ⟨x, hx, hxS⟩ := hinf.exists_notMem_finite
        (S.finite_toSet.preimage (f := fun s : Fin n → 𝕄 => ({s}ᶜ : Set (Fin n → 𝕄)))
          fun s _ t _ hst => singleton_injective (compl_injective hst))
      refine ⟨x, fun Y hY => ?_⟩
      rcases hS hY with h | ⟨s, -, rfl⟩
      · exact hx Y h
      · rintro rfl
        exact hxS hY)
  exact hx {x}ᶜ (Or.inr ⟨x, fun Y hY => hx Y (Or.inl hY), rfl⟩) rfl

end FirstOrder.Language
