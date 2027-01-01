module

public import Formalized.Common.NSOP1.KimAmalgamation
public import Formalized.Common.NSOP1.KimSets
public import Formalized.Common.SimpleNSOP1
import Formalized.Common.Simple.LocalRank

/-!
# Simple theories in a monster model

Let `𝕄` be a monster model whose theory is simple. Then nonforking independence is the same as
Kim-independence, over every small set. So the theorems on Kim-independence in NSOP₁ theories give
the usual calculus of nonforking.

* `FirstOrder.Language.IsSimpleIn`: the theory of `𝕄` is simple.
* `FirstOrder.Language.IsSimpleIn.hasExistenceIn`: no type over a set forks over this set.
* `FirstOrder.Language.IsMorleySequenceOver.not_exists_forall_realize`: Kim's lemma. If `φ(x; b₀)`
  divides over `E`, then the formulas `φ(x; bᵢ)` are inconsistent for every Morley sequence
  `b₀, b₁, …` over `E`. Otherwise the local rank of the set of all common solutions of
  `φ(x; bⱼ), φ(x; bⱼ₊₁), …` is at least `j`, for every `j`.
* `FirstOrder.Language.forkIndep_iff_kimIndepSet`: nonforking independence and Kim-independence
  agree.
* `FirstOrder.Language.ForkIndep.symm`, `FirstOrder.Language.ForkIndep.trans`: symmetry and
  transitivity.
* `FirstOrder.Language.ForkIndep.exists_conjOver`: the independence theorem over models.

See B. Kim, *Forking in simple unstable theories*, J. London Math. Soc. 57 (1998), 257–267, and
B. Kim and A. Pillay, *Simple theories*, Ann. Pure Appl. Logic 88 (1997), 149–164.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C D E : Set 𝕄} {γ : Type u₁}

variable (L 𝕄) in
/-- The theory of `𝕄` is **simple**: no formula has the tree property. -/
class IsSimpleIn : Prop where
  isSimple : (L.completeTheory 𝕄).IsSimple

/-- A model of a simple theory has a simple theory. -/
theorem Theory.IsSimple.isSimpleIn {T : L.Theory} (hT : T.IsSimple) [Nonempty 𝕄] [𝕄 ⊨ T] :
    IsSimpleIn L 𝕄 :=
  ⟨fun m n φ ⟨M, _, _, hM, h⟩ =>
    hT m n φ ⟨M, inferInstance, inferInstance, hM.mono completeTheory.subset, h⟩⟩

/-- A simple theory is NSOP₁. -/
instance (priority := 100) IsSimpleIn.isNSOP1In [h : IsSimpleIn L 𝕄] : IsNSOP1In L 𝕄 := by
  rcases isEmpty_or_nonempty 𝕄 with h𝕄 | h𝕄
  · refine ⟨fun m n φ ⟨b, hb, hb'⟩ => ?_⟩
    obtain ⟨a, ha⟩ := hb [false]
    obtain ⟨a', ha'⟩ := hb [true]
    exact hb' [] [false] (List.prefix_refl _)
      ⟨a, ha _ (List.prefix_refl _), Subsingleton.elim a' a ▸ ha' _ (List.prefix_refl _)⟩
  · exact h.isSimple.isNSOP1.isNSOP1In

/-- **The existence axiom.** In a simple theory no type over a set forks over this set. -/
instance (priority := 100) IsSimpleIn.hasExistenceIn [h : IsSimpleIn L 𝕄] :
    HasExistenceIn L 𝕄 := by
  rcases isEmpty_or_nonempty 𝕄 with h𝕄 | h𝕄
  · exact ⟨fun C A n m φ a b _ _ hφ =>
      Formula.not_forks_of_mem_acl (fun i => isEmptyElim (a i)) hφ⟩
  · exact h.isSimple.hasExistence.hasExistenceIn

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]

include κ

/-- **Kim's lemma.** Let `b₀, b₁, …` be a Morley sequence over `E`. If `φ(x; b₀)` divides over `E`,
then no tuple satisfies all formulas `φ(x; bᵢ)`. -/
theorem IsMorleySequenceOver.not_exists_forall_realize [SmallerThan κ E] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : ℕ → Fin m → 𝕄} (hb : L.IsMorleySequenceOver E b)
    (h : φ.Divides (b 0) E) : ¬ ∃ a, ∀ i, φ.Realize (Sum.elim a (b i)) := by
  rintro ⟨a, ha⟩
  obtain ⟨d, hd, hd₀, hdiv⟩ := divides_iff_exists_isIndiscernibleSeq.1 h
  obtain _ | _ := isEmpty_or_nonempty 𝕄
  · exact hdiv ⟨a, fun i => Subsingleton.elim (b i) (d i) ▸ ha i⟩
  obtain ⟨k, hk⟩ := hd.exists_card hdiv
  obtain ⟨r, hr⟩ := (IsSimpleIn.isSimple (L := L) (𝕄 := 𝕄)).exists_not_localRankGE (M := 𝕄)
    (fun _ : Unit => φ) k
  -- the rank of the set of common solutions of `φ(x; bⱼ), φ(x; bⱼ₊₁), …` is at least `j`
  suffices key : ∀ j, LocalRankGE (fun _ : Unit => φ) k j
      {x : Fin n → 𝕄 | ∀ i, j ≤ i → φ.Realize (Sum.elim x (b i))} from
    hr ((key r).mono (subset_univ _))
  intro j
  induction j with
  | zero => exact ⟨a, fun i _ => ha i⟩
  | succ j ih =>
    -- the copy of `d` that begins with `bⱼ` can be moved over `E ∪ {bⱼ}`, so that it becomes
    -- indiscernible over the terms after `bⱼ`
    obtain ⟨τ, hτ, hτj⟩ := hb.1.conjOver 0 j
    have hind : L.ForkIndep E (entries b (Ici (j + 1))) (range (τ ∘ d 0)) := by
      rw [hd₀, hτj, ← entries_singleton]
      exact hb.forkIndep_entries fun i hi l hl => mem_singleton_iff.1 hl ▸ hi
    obtain ⟨σ, hσ, hσd⟩ := hind.exists_fixes_isIndiscernibleSeq (b := fun i => τ ∘ d i)
      (by simpa only [hτ.image_eq] using hd.image τ)
    have hσb : σ ∘ τ ∘ d 0 = b j := by
      rw [hσ.comp_eq fun l => .inr (mem_range_self l), hd₀, hτj]
    refine LocalRankGE.succ_of_conjOver (C := E ∪ entries b (Ici (j + 1))) (i := ())
      (d := b j) (c := fun i => σ ∘ τ ∘ d i) (fun ρ hρ x hx i hi => ?_)
      (fun i => hσb ▸ hσd.conjOver 0 i) ?_ ?_
    · rw [← hρ.comp_eq (a := b i) fun l => .inr (apply_mem_entries hi l), ← Sum.comp_elim,
        StrongHomClass.realize_formula]
      exact hx i hi
    · rintro s hs ⟨x, hx⟩
      refine hk s hs ⟨τ.symm ∘ σ.symm ∘ x, fun i hi => ?_⟩
      rw [Equiv.realize_sumElim_symm, Equiv.realize_sumElim_symm]
      exact hx i hi
    · exact ih.mono fun x hx => ⟨fun i hi => hx i (Nat.le_of_succ_le hi), hx j le_rfl⟩

/-- In a simple theory nonforking independence and Kim-independence agree. -/
theorem forkIndep_iff_kimIndepSet [SmallerThan κ E] [SmallerThan κ A] [SmallerThan κ B] :
    L.ForkIndep E A B ↔ L.KimIndepSet E A B := by
  refine ⟨ForkIndep.kimIndepSet, fun h n m φ a b ha hb hφ hf => ?_⟩
  -- a disjunction of formulas that divide over `E`; by Kim's lemma they also Kim-divide
  obtain ⟨r, K, ψ, d, hψ, hd⟩ := forks_iff_exists_divides.1 hf
  refine h φ a b ha hb hφ (kimSmallSet_isIdealAt E φ b r (fun _ => n) K ψ (fun _ => id) d
    (fun l => ?_) hd)
  obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L E (d l)
  exact ⟨c, hc, hc₀, hc.not_exists_forall_realize (hc₀ ▸ hψ l)⟩

/-- **Symmetry.** -/
theorem ForkIndep.symm [SmallerThan κ E] [SmallerThan κ A] [SmallerThan κ B]
    (h : L.ForkIndep E A B) : L.ForkIndep E B A :=
  forkIndep_iff_kimIndepSet.2 (forkIndep_iff_kimIndepSet.1 h).symm

/-- **Transitivity.** -/
theorem ForkIndep.trans [SmallerThan κ E] [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D]
    (h : L.ForkIndep E A B) (h' : L.ForkIndep (E ∪ B) A D) : L.ForkIndep E A (B ∪ D) :=
  forkIndep_iff_kimIndepSet.2
    ((forkIndep_iff_kimIndepSet.1 h).trans (forkIndep_iff_kimIndepSet.1 h'))

/-- **The independence theorem** over a small model `C`. -/
theorem ForkIndep.exists_conjOver [IsModelSet L C] [SmallerThan κ C] [SmallerThan κ A]
    [SmallerThan κ B] [SmallerThan κ γ] {a a' : γ → 𝕄} (haa' : L.ConjOver C a a')
    (h : L.ForkIndep C (range a) A) (h' : L.ForkIndep C (range a') B) (hAB : L.ForkIndep C A B) :
    ∃ a'' : γ → 𝕄, L.ConjOver (C ∪ A) a a'' ∧ L.ConjOver (C ∪ B) a' a'' ∧
      L.ForkIndep C (range a'') (A ∪ B) := by
  simp only [forkIndep_iff_kimIndepSet, kimIndepSet_iff_kimIndepModel] at h h' hAB ⊢
  exact h.exists_conjOver haa' h' hAB

end FirstOrder.Language
