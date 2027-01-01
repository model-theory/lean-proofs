module

public import Formalized.Common.Hyperimaginary.TypeDefinable
import Formalized.Vendor.PaperLib.GroupTheory.NeumannSeparation
import Mathlib.Algebra.Group.Action.End

/-!
# Conjugates of hyperimaginaries in a monster model

Let `𝕄` be a monster model in `Type (l + 1)`; small sets are those that are in bijection with a type
in `Type l` (see `Formalized.Common.Hyperimaginary`).

* `FirstOrder.Language.IsMonster.exists_fixesAll_finite_orbit`: a version of Neumann's lemma for
  automorphisms that fix a small set of hyperimaginaries.
* `FirstOrder.Language.Hyperimaginary.IsImaginary.finite_orbit`: an imaginary with a small number of
  conjugates has only finitely many conjugates.
-/

@[expose] public section

universe u v l

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄]

/-- The group of the permutations of `𝕄` that are given by automorphisms over `A`. -/
private def permFixing (A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) :
    Subgroup (_root_.Equiv.Perm 𝕄) where
  carrier := {g | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ ⇑σ = g}
  one_mem' := ⟨Equiv.refl L 𝕄, fixesAll_refl A, rfl⟩
  mul_mem' := by
    rintro g g' ⟨σ, hσ, h⟩ ⟨σ', hσ', h'⟩
    refine ⟨σ.comp σ', hσ.comp hσ', ?_⟩
    rw [_root_.Equiv.Perm.coe_mul, ← h, ← h']
    exact funext fun x => Equiv.comp_apply _ _ _
  inv_mem' := by
    rintro g ⟨σ, hσ, h⟩
    refine ⟨σ.symm, hσ.symm, funext fun x => ?_⟩
    rw [_root_.Equiv.Perm.eq_inv_iff_eq, ← h]
    exact σ.apply_symm_apply x

/-- **Neumann's lemma over hyperimaginaries.** Let `A` be a small set of hyperimaginaries, and let
`P` and `Q` be small sets of elements of the monster model. Some automorphism over `A` moves all
elements of `P` that have infinitely many conjugates over `A` out of `Q`. -/
theorem IsMonster.exists_fixesAll_finite_orbit (h : L.IsMonster univ.{l, l + 1} 𝕄)
    (A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) [Small.{l} A] (P Q : Set 𝕄) [Small.{l} P]
    [Small.{l} Q] : ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧
      ∀ p ∈ P, σ p ∈ Q → {y | ∃ τ : 𝕄 ≃[L] 𝕄, FixesAll τ A ∧ τ p = y}.Finite := by
  let W : Set 𝕄 := P ∪ ⋃ e : A, Set.range e.1.rep
  have hW : ∀ e ∈ A, Set.range e.rep ⊆ W := fun e he =>
    (Set.subset_iUnion (fun e : A => Set.range e.1.rep) ⟨e, he⟩).trans Set.subset_union_right
  let P' : Set P := {p | {y | ∃ τ : 𝕄 ≃[L] 𝕄, FixesAll τ A ∧ τ p = y}.Infinite}
  -- look for a family that is conjugate to `W` over `A`, and in which no element of `P'` is in `Q`
  let X : Option (P' × Q) → Set (W → 𝕄) := fun i =>
    i.elim {x | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ ∀ w : W, σ w = x w}
      fun p => {x | x ⟨p.1, .inl p.1.1.2⟩ = p.2}ᶜ
  obtain ⟨x, hx⟩ : (⋂ i, X i).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le (A := ↑(W ∪ Q))
      (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (_ | p)
      · exact (h.typeDefinable_setOf_conjugate hW).mono Set.subset_union_left
      · exact ((Set.Definable.singleton_of_mem L (Set.mem_union_right W p.2.2)).preimage_comp
          fun _ : Fin 1 => (⟨p.1, .inl p.1.1.2⟩ : W)).compl.typeDefinable
    · -- the lemma for finite sets, applied to the elements that occur in `s`
      obtain ⟨⟨g, σ, hσ, hg⟩, hdisj⟩ :=
        PaperLib.MulAction.exists_disjoint_smul_of_infinite_orbit_on (G := permFixing (L := L) A)
          (Γ := (fun p : P' × Q => (p.1 : 𝕄)) '' s.eraseNone)
          (Δ := (fun p : P' × Q => (p.2 : 𝕄)) '' s.eraseNone) (by
            rintro _ ⟨p, -, rfl⟩ hfin
            refine p.1.2 (hfin.subset ?_)
            rintro _ ⟨σ, hσ, rfl⟩
            exact ⟨⟨σ.toEquiv, σ, hσ, rfl⟩, rfl⟩)
          (s.eraseNone.finite_toSet.image _) (s.eraseNone.finite_toSet.image _)
      refine ⟨σ ∘ (↑), Set.mem_iInter₂.2 ?_⟩
      rintro (_ | p) hi
      · exact ⟨σ, hσ, fun _ => rfl⟩
      · intro hp
        have hps := Finset.mem_coe.2 (Finset.mem_eraseNone.2 hi)
        exact Set.disjoint_left.1 hdisj ⟨_, ⟨p, hps, rfl⟩, (congrFun hg p.1).symm⟩
          ⟨p, hps, hp.symm⟩
  rw [Set.mem_iInter] at hx
  obtain ⟨σ, hσ, hσx⟩ := hx none
  refine ⟨σ, hσ, fun p hp hpQ => by_contra fun hinf => ?_⟩
  exact hx (some (⟨⟨p, hp⟩, hinf⟩, ⟨σ p, hpQ⟩)) (hσx ⟨p, .inl hp⟩).symm

/-- An imaginary with a small number of conjugates has only finitely many conjugates. Otherwise it
would have, by compactness, more conjugates than any given small set has elements. -/
theorem Hyperimaginary.IsImaginary.finite_orbit (h : L.IsMonster univ.{l, l + 1} 𝕄)
    {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄} (he : e.IsImaginary)
    (hs : Small.{l} {e' | ∃ σ : 𝕄 ≃[L] 𝕄, e.map σ = e'}) :
    {e' | ∃ σ : 𝕄 ≃[L] 𝕄, e.map σ = e'}.Finite := by
  classical
  set O := {e' | ∃ σ : 𝕄 ≃[L] 𝕄, e.map σ = e'}
  by_contra hinf
  have : Infinite O := Set.infinite_coe_iff.2 hinf
  -- a small set `I` with more elements than the orbit `O`
  let I : Type l := Set (Shrink.{l} O)
  -- look for representatives of conjugates of `e`, indexed by `I`, that are pairwise not equivalent
  let X : I ⊕ {p : I × I // p.1 ≠ p.2} → Set (I × e.sort.Index → 𝕄) :=
    Sum.elim (fun i => {x | L.SameTypeOver ∅ e.rep fun m => x (i, m)})
      fun p => {x | e.sort.rel (fun m => x (p.1.1, m)) fun m => x (p.1.2, m)}ᶜ
  obtain ⟨x, hx⟩ : (⋂ i, X i).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le (A := ∅)
      (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (i | p)
      · exact (Set.typeDefinable_setOf_sameTypeOver e.rep).preimage_comp fun m => (i, m)
      · exact (he.2.preimage_comp
          (Sum.elim (fun m => (p.1.1, m)) fun m => (p.1.2, m))).compl.typeDefinable
    · -- different conjugates for the finitely many indices that occur in `s`
      obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1
        (s.toRight.image (·.1.1) ∪ s.toRight.image (·.1.2)).countable_toSet
      let g : I → O := fun i => Infinite.natEmbedding O (f i)
      choose σ hσ using fun i => (g i).2
      refine ⟨fun p => σ p.1 (e.rep p.2), Set.mem_iInter₂.2 ?_⟩
      rintro (i | p) hi
      · exact (σ i).sameTypeOver (A := ∅) (by simp) _
      · intro hp
        have hps := Finset.mem_toRight.2 hi
        refine p.2 (hf (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hps)))
          (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hps)))
          ((Infinite.natEmbedding O).injective (Subtype.ext ?_)))
        change (g p.1.1).1 = (g p.1.2).1
        rw [← hσ, ← hσ, map_eq_of, map_eq_of, of_eq_of]
        exact hp
  rw [Set.mem_iInter] at hx
  choose σ hσ using fun i : I => h.exists_equiv_of_sameType (lift_mk_lt_lift_univ _)
    (sameTypeOver_empty_iff.1 (hx (.inl i)))
  refine Function.cantor_injective (fun i : I => equivShrink O ⟨e.map (σ i), σ i, rfl⟩) ?_
  intro i j hij
  have hij : e.map (σ i) = e.map (σ j) := congrArg Subtype.val ((equivShrink O).injective hij)
  rw [map_eq_of, map_eq_of, of_eq_of, show σ i ∘ e.rep = _ from funext (hσ i),
    show σ j ∘ e.rep = _ from funext (hσ j)] at hij
  exact by_contra fun hne => hx (.inr ⟨(i, j), hne⟩) hij

end FirstOrder.Language
