module

public import Formalized.Common.Hyperimaginary.Simple
import Formalized.Common.Simple.LocalRank

/-!
# Existence of nonforking extensions over hyperimaginaries

Let `T` be a simple theory. No type over a set `S` of hyperimaginaries forks over `S`.

* `FirstOrder.Language.Theory.IsSimple.not_forksOver_empty`: this fact, with the definition of
  forking by automorphisms.
* `FirstOrder.Language.IsMonster.exists_notDivides`: in a monster model of `T`, every small set of
  elements has a conjugate over `S` whose type over any given small set does not divide over `S`.

The proof is the usual one: the local rank of the set of the conjugates of a tuple over `S` is
finite, but a formula that divides over `S` and holds for conjugates of this rank would show that
the rank is larger.
-/

@[expose] public section

universe u v w l u₁

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- **Existence.** In a model of a simple theory no type over a set `S` of hyperimaginaries forks
over `S`. -/
theorem Theory.IsSimple.not_forksOver_empty {T : L.Theory} (hT : T.IsSimple) {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] (S : Set (Hyperimaginary.{u, v, w, l} L M)) {α : Type u₁}
    (a : α → M) : ¬ ForksOver S ∅ a := by
  classical
  rintro ⟨𝓓, hfin, h𝓓, ha⟩
  obtain ⟨r, D, -, rfl⟩ := hfin.fin_param
  -- the definable sets are given by formulas in finitely many variables
  choose hdef k σ hσ hk using fun l : Fin r => h𝓓 (D l) ⟨l, rfl⟩
  choose n m f d φ _ _ hD using fun l => (hdef l).exists_fin
  have hV : (⋃ l, Set.range (f l)).Finite := Set.finite_iUnion fun l => Set.finite_range (f l)
  obtain ⟨N, g, hg, hgV⟩ := hV.fin_param
  have h₁ : ∀ l i, ∃ j, g j = f l i := fun l i => by
    have : f l i ∈ Set.range g := hgV ▸ Set.mem_iUnion.2 ⟨l, i, rfl⟩
    exact this
  choose h hh using h₁
  let ψ : ∀ l, L.Formula (Fin N ⊕ Fin (m l)) := fun l => (φ l).relabel (Sum.map (h l) id)
  have hψ : ∀ l (x : α → M) (d' : Fin (m l) → M),
      (ψ l).Realize (Sum.elim (x ∘ g) d') ↔ (φ l).Realize (Sum.elim (x ∘ f l) d') := by
    intro l x d'
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc,
      show g ∘ h l = f l from funext (hh l), Function.comp_id]
  have hψσ : ∀ l (τ : M ≃[L] M) (x : Fin N → M), (ψ l).Realize (Sum.elim x (τ.symm ∘ d l)) ↔
      (ψ l).Realize (Sum.elim (τ ∘ x) (d l)) := fun l τ x => by
    rw [τ.sameType (Sum.elim x (τ.symm ∘ d l)) (ψ l), Sum.comp_elim]
    refine iff_of_eq (congrArg (fun y => (ψ l).Realize (Sum.elim (τ ∘ x) y)) (funext fun i => ?_))
    exact τ.apply_symm_apply _
  -- the conjugates of the formulas are inconsistent
  have hincons : ∀ l (s : Finset ℕ), s.card = Finset.univ.sup k → ¬ ∃ x : Fin N → M,
      ∀ j ∈ s, (ψ l).Realize (Sum.elim x ((σ l j).symm ∘ d l)) := fun l =>
    Formula.not_exists_of_card_le (Finset.le_sup (Finset.mem_univ l)) fun s hs ⟨x, hx⟩ => by
      refine hk l s hs ⟨Function.extend g x fun _ => Classical.arbitrary M, fun j hj => ?_⟩
      have h₂ := (hψσ l (σ l j) x).1 (hx j hj)
      have h₃ : σ l j ∘ x = (σ l j ∘ Function.extend g x fun _ => Classical.arbitrary M) ∘ g := by
        rw [Function.comp_assoc, Function.extend_comp hg]
      rw [h₃, hψ] at h₂
      rw [hD]
      exact h₂
  -- so the rank of the set of the conjugates of `a` is infinite
  let O : Set (Fin N → M) := {x | ∃ τ : M ≃[L] M, FixesAll τ S ∧ x = (τ ∘ a) ∘ g}
  have key : ∀ p : ℕ, LocalRankGE ψ (Finset.univ.sup k) p O := fun p => by
    induction p with
    | zero => exact ⟨_, Equiv.refl L M, fixesAll_refl S, rfl⟩
    | succ p ih =>
      obtain ⟨l, hl⟩ := ih.exists_inter
        (Y := fun l => {x | (ψ l).Realize (Sum.elim x (d l))}) (by
          rintro _ ⟨τ, hτ, rfl⟩
          obtain ⟨_, ⟨l, rfl⟩, hl⟩ := ha τ (by rwa [Set.union_empty])
          rw [hD] at hl
          exact ⟨l, (hψ l _ _).2 hl⟩)
      refine ⟨l, fun j => (σ l j).symm ∘ d l, hincons l, fun j => ?_⟩
      refine (hl.image (σ l j).symm).mono ?_
      rintro _ ⟨_, ⟨⟨τ, hτ, rfl⟩, hx⟩, rfl⟩
      refine ⟨⟨(σ l j).symm.comp τ, (hσ l j).symm.comp hτ, rfl⟩, ?_⟩
      refine (hψσ l (σ l j) _).2 ?_
      rw [← Function.comp_assoc, show σ l j ∘ (σ l j).symm = id from
        funext (σ l j).apply_symm_apply, Function.id_comp]
      exact hx
  obtain ⟨p, hp⟩ := hT.exists_not_localRankGE (M := M) ψ (Finset.univ.sup k)
  exact hp ((key p).mono (Set.subset_univ _))

/-- In a monster model of a simple theory, every small set `W` of elements has, over a small set `S`
of hyperimaginaries, a conjugate whose type over a given small set `B` does not divide over `S`. -/
theorem IsMonster.exists_notDivides {𝕄 : Type (l + 1)} [L.Structure 𝕄] [Nonempty 𝕄]
    (h : L.IsMonster univ.{l, l + 1} 𝕄) (hT : (L.completeTheory 𝕄).IsSimple)
    (S B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) [Small.{l} S] [Small.{l} B] (W : Set 𝕄)
    [Small.{l} W] : ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ S ∧
      NotDivides (Hyperimaginary.map σ '' Hyperimaginary.ofSet L W) S B := by
  have h₁ := h.independent_of_not_forksOver (hT.not_forksOver_empty S ((↑) : W → 𝕄))
  obtain ⟨σ, hσ, h₂⟩ := h₁ B inferInstance (Set.empty_subset B)
  rw [Subtype.range_coe] at h₂
  exact ⟨σ, hσ.mono Set.subset_union_left, h₂⟩

end FirstOrder.Language
