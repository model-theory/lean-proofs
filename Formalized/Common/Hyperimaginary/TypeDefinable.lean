module

public import Formalized.Common.Hyperimaginary

/-!
# Type-definable sets and conjugates over hyperimaginaries

Let `𝕄` be a monster model in `Type (l + 1)`; small sets are those that are in bijection with a type
in `Type l` (see `Formalized.Common.Hyperimaginary`).

* `FirstOrder.Language.IsSaturated.iInter_nonempty_of_typeDefinable`: compactness for families of
  type-definable sets.
* `FirstOrder.Language.HyperSort.typeDefinable_rel_left`: the class of a tuple `c` is
  type-definable over the members of `c`.
* `FirstOrder.Language.IsMonster.typeDefinable_setOf_conjugate`: the conjugates of a small family
  of elements over a set of hyperimaginaries form a type-definable set, if the family contains
  representatives of these hyperimaginaries.
-/

@[expose] public section

universe u v w l u₁ u₂

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- **Compactness for type-definable sets.** Let `M` be `κ`-saturated and let `X i` be sets of
`J`-tuples that are type-definable over one set `A` with fewer than `κ` elements, where `J` has
fewer than `κ` elements. If any finitely many of the sets `X i` have a common element, then all of
them have a common element. -/
theorem IsSaturated.iInter_nonempty_of_typeDefinable {κ : Cardinal.{w}} {M : Type w} [L.Structure M]
    (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ) {J : Type u₂}
    (hJ : lift.{w} #J < lift.{u₂} κ) {γ : Type*} {X : γ → Set (J → M)}
    (hX : ∀ i, A.TypeDefinable L (X i)) (hfin : ∀ s : Finset γ, (⋂ i ∈ s, X i).Nonempty) :
    (⋂ i, X i).Nonempty := by
  classical
  choose 𝓕 h𝓕 hX using hX
  obtain ⟨x, hx⟩ : (⋂ p : Σ i, 𝓕 i, (p.2 : Set (J → M))).Nonempty := by
    refine h.iInter_nonempty hκ hA hJ (fun p => h𝓕 p.1 p.2 p.2.2) fun s => ?_
    obtain ⟨x, hx⟩ := hfin (s.image Sigma.fst)
    refine ⟨x, Set.mem_iInter₂.2 fun p hp => ?_⟩
    have := Set.mem_iInter₂.1 hx p.1 (Finset.mem_image_of_mem _ hp)
    rw [hX] at this
    exact this p.2 p.2.2
  refine ⟨x, Set.mem_iInter.2 fun i => ?_⟩
  rw [hX]
  exact fun Y hY => Set.mem_iInter.1 hx ⟨i, Y, hY⟩

/-- The class of a tuple `c` is type-definable over the members of `c`. -/
theorem HyperSort.typeDefinable_rel_left {M : Type w} [L.Structure M]
    (S : HyperSort.{u, v, w, l} L M) (c : S.Index → M) :
    (Set.range c).TypeDefinable L {x : S.Index → M | S.rel c x} := by
  obtain ⟨𝓕, h𝓕, h⟩ := S.typeDefinable
  refine ⟨(fun Y => {x | Sum.elim c x ∈ Y}) '' 𝓕, ?_, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.1 (h𝓕 Y hY)
    refine Set.definable_iff_exists_formula_sum.2
      ⟨φ.relabel (Sum.map (fun i => ⟨c i, i, rfl⟩) id), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  · ext x
    have := Set.ext_iff.1 h (Sum.elim c x)
    simpa using this

variable {𝕄 : Type (l + 1)} [L.Structure 𝕄]

/-- Let `A` be a set of hyperimaginaries, and let `W` be a small set of elements that contains the
members of a representative of each `e ∈ A`. The conjugates over `A` of the family of all elements
of `W` form a set that is type-definable over `W`. -/
theorem IsMonster.typeDefinable_setOf_conjugate (h : L.IsMonster univ.{l, l + 1} 𝕄)
    {A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} {W : Set 𝕄} [Small.{l} W]
    (hW : ∀ e ∈ A, Set.range e.rep ⊆ W) : W.TypeDefinable L
      {x : W → 𝕄 | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ ∀ w : W, σ w = x w} := by
  let r (e : A) : e.1.sort.Index → W := fun i => ⟨e.1.rep i, hW e e.2 ⟨i, rfl⟩⟩
  have : {x : W → 𝕄 | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ ∀ w : W, σ w = x w} =
      {x | L.SameTypeOver ∅ (↑) x} ∩
        ⋂ e : A, (fun x => x ∘ r e) ⁻¹' {y | e.1.sort.rel e.1.rep y} := by
    ext x
    constructor
    · rintro ⟨σ, hσ, hx⟩
      obtain rfl : σ ∘ (↑) = x := funext hx
      exact ⟨σ.sameTypeOver (A := ∅) (by simp) _, Set.mem_iInter.2 fun e =>
        e.1.sort.rel.symm' (Hyperimaginary.map_eq_self_iff.1 (hσ e e.2))⟩
    · rintro ⟨hx, hxA⟩
      obtain ⟨σ, hσ⟩ := h.exists_equiv_of_sameType (lift_mk_lt_lift_univ _)
        (sameTypeOver_empty_iff.1 hx)
      obtain rfl : σ ∘ (↑) = x := funext hσ
      exact ⟨σ, fun e he => Hyperimaginary.map_eq_self_iff.2
        (e.sort.rel.symm' (Set.mem_iInter.1 hxA ⟨e, he⟩)), hσ⟩
  rw [this]
  exact ((Set.typeDefinable_setOf_sameTypeOver _).mono (Set.empty_subset _)).inter <| .iInter
    fun e => ((e.1.sort.typeDefinable_rel_left _).mono (hW e e.2)).preimage_comp _

end FirstOrder.Language
