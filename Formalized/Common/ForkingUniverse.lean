module

public import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.Simple.Supersimple

/-!
# Forking in models that lie in different universes

Let `f : N → 𝕄` be an elementary embedding of a structure `N` in the least universe that contains
the language into a monster model `𝕄`, which can lie in any universe. We show that independence over
a finite subset of `N` is the same in `N` and in `𝕄`
(`FirstOrder.Language.forkIndep_image_iff_of_finite`). So independence of finite tuples can be
transferred from one monster model of a theory to another one in a different universe.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {N : Type (max u v)} [L.Structure N] [Nonempty N] {α β : Type}
  [Finite α] {φ : L.Formula (α ⊕ β)} {b : β → N} {C : Set N}

/-- If a formula divides over a set in `N`, then it divides over this set in every elementary
extension of `N`, also in a larger universe. -/
theorem Formula.Divides.comp_of_small {M : Type w} [L.Structure M] (f : N ↪ₑ[L] M)
    (h : φ.Divides b C) : φ.Divides (f ∘ b) (f '' C) := by
  obtain ⟨N₁, _, e, k, c, hc, hk⟩ := h
  obtain ⟨P, _, f₁, g, h⟩ := e.exists_amalgam f
  refine ⟨P, inferInstance, g, k, fun i => f₁ ∘ c i, fun i => ?_, fun s hs => ?_⟩
  · rw [← Set.image_comp, ← Function.comp_assoc, ← h, Set.image_comp, Function.comp_assoc]
    exact (sameTypeOver_comp_iff f₁).2 (hc i)
  · rintro ⟨x, hx⟩
    exact hk s hs (f₁.exists_forall_realize hx)

/-- If a formula forks over a set in `N`, then it forks over this set in every elementary extension
of `N`, also in a larger universe. -/
theorem Formula.Forks.comp_of_small {M : Type w} [L.Structure M] (f : N ↪ₑ[L] M)
    (h : φ.Forks b C) : φ.Forks (f ∘ b) (f '' C) := by
  obtain ⟨N₁, _, e, r, n, ψ, d, hd, hφ⟩ := h
  have : Nonempty N₁ := Nonempty.map e inferInstance
  obtain ⟨P, _, f₁, g, h⟩ := e.exists_amalgam f
  refine ⟨P, inferInstance, g, r, n, ψ, fun l => f₁ ∘ d l, fun l => ?_, fun x hx => ?_⟩
  · rw [← Set.image_comp, ← h, Set.image_comp]
    exact (hd l).comp_of_small f₁
  · -- otherwise there is such a tuple in `N₁`
    by_contra! hne
    let θ : Option (Fin r) → L.Formula (α ⊕ N₁) := fun o =>
      o.elim (φ.relabel (Sum.map id (e ∘ b))) fun l => ((ψ l).relabel (Sum.map id (d l))).not
    obtain ⟨y, hy⟩ := f₁.exists_forall_realize (φ := θ) (b := fun _ => id) (a := x)
      (s := Finset.univ) (by
        rintro (_ | l) -
        · have := congrArg (· ∘ b) h
          simp only [Function.comp_assoc] at this
          simpa [θ, Formula.realize_relabel, Sum.elim_comp_map, this] using hx
        · simpa [θ, Formula.realize_relabel, Sum.elim_comp_map] using hne l)
    obtain ⟨l, hl⟩ := hφ y (by
      simpa [θ, Formula.realize_relabel, Sum.elim_comp_map] using hy none (Finset.mem_univ _))
    have := hy (some l) (Finset.mem_univ _)
    simp only [θ, Option.elim_some, Formula.realize_not, Formula.realize_relabel,
      Sum.elim_comp_map, Function.comp_id, Function.id_comp] at this
    exact this hl

variable {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ]

include κ

/-- If a formula forks over a finite set in a monster model that is an elementary extension of `N`,
then it forks over this set in `N`. -/
theorem Formula.Forks.of_comp_of_finite (f : N ↪ₑ[L] 𝕄) (hC : C.Finite) {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → N} (h : φ.Forks (f ∘ b) (f '' C)) :
    φ.Forks b C := by
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : SmallerThan κ (f '' C) :=
    have := (hC.image f).to_subtype
    inferInstance
  obtain ⟨r, c, -, rfl⟩ := hC.fin_param
  -- another small elementary substructure in which the formula forks
  obtain ⟨S, hS, h'⟩ := h.exists_countable
  obtain ⟨N', _, f', hf'⟩ := exists_elementaryEmbedding_of_countable (L := L) 𝕄
    (s := S ∪ (range (f ∘ b) ∪ range (f ∘ c)))
    (hS.union ((countable_range _).union (countable_range _)))
  have : Nonempty N' := (f'.elementarilyEquivalent.nonempty_iff).2 inferInstance
  choose b' hb' using fun i => hf' (.inr (.inl (mem_range_self (f := f ∘ b) i)))
  choose c' hc' using fun i => hf' (.inr (.inr (mem_range_self (f := f ∘ c) i)))
  have h₁ : φ.Forks b' (range c') := by
    refine h' N' f' (subset_union_left.trans hf') b' (range c') (funext hb') ?_
    rw [← range_comp, ← range_comp, show f' ∘ c' = f ∘ c from funext hc']
  -- the two substructures have a common elementary extension
  have h₂ : L.SameType (Sum.elim b c) (Sum.elim b' c') := by
    have := (f.sameType (Sum.elim b c)).trans (by
      rw [Sum.comp_elim, ← show f' ∘ b' = f ∘ b from funext hb',
        ← show f' ∘ c' = f ∘ c from funext hc', ← Sum.comp_elim]
      exact (f'.sameType (Sum.elim b' c')).symm)
    exact this
  obtain ⟨P, _, j, j', hj⟩ := h₂.exists_amalgam
  have hb : j ∘ b = j' ∘ b' := congrArg (· ∘ Sum.inl) hj
  have hc : j ∘ c = j' ∘ c' := congrArg (· ∘ Sum.inr) hj
  refine (Formula.forks_comp_iff j).1 ?_
  rw [hb, ← range_comp, hc, range_comp]
  exact (Formula.forks_comp_iff j').2 h₁

/-- Independence over a finite subset of a structure `N` in the least universe is the same in `N`
and in every monster model that is an elementary extension of `N`. -/
theorem forkIndep_image_iff_of_finite (f : N ↪ₑ[L] 𝕄) {A B : Set N} (hC : C.Finite) :
    L.ForkIndep (f '' C) (f '' A) (f '' B) ↔ L.ForkIndep C A B := by
  constructor
  · intro h n m φ a b ha hb hφ hf
    refine h φ (f ∘ a) (f ∘ b) (fun i => mem_image_of_mem f (ha i)) (fun i => ?_) ?_
      (hf.comp_of_small f)
    · rw [← image_union]
      exact mem_image_of_mem f (hb i)
    · rwa [← Sum.comp_elim, f.map_formula]
  · intro h n m φ a b ha hb hφ hf
    choose a' ha' haa' using ha
    rw [← image_union] at hb
    choose b' hb' hbb' using hb
    obtain rfl : f ∘ a' = a := funext haa'
    obtain rfl : f ∘ b' = b := funext hbb'
    rw [← Sum.comp_elim, f.map_formula] at hφ
    exact h φ a' b' ha' hb' hφ (hf.of_comp_of_finite f hC)

end FirstOrder.Language
