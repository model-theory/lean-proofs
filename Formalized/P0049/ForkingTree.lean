module

public import Formalized.Common.Supersimple
public import Formalized.P0049.Tree
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.OmegaStable.Supersimple
import Formalized.Common.Simple.Basic

/-!
# Simple theories that are not supersimple

* `FirstOrder.Language.Theory.exists_isFormulaTree_of_not_isSupersimple`: if the theory `T` is
  simple but not supersimple, then there is an infinite tree of formulas `φⱼ(x; y)`, for `j ∈ ℕ`.

Let `tp(a/B)` be a type that forks over every finite subset of `B`. Then there is an increasing
sequence of finite subsets `A₀ ⊆ A₁ ⊆ …` of `B` such that `tp(a/Aⱼ₊₁)` contains a formula
`φⱼ(x; bⱼ)` that divides over `Aⱼ`. The conjugates of `bⱼ` over `Aⱼ` along which `φⱼ` is
inconsistent give the nodes of the tree at the level `j`.
-/

public section

universe u v

open Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- If `T` is simple but not supersimple, then in some model of `T` there is a tree of formulas
whose levels are the natural numbers. -/
theorem exists_isFormulaTree_of_not_isSupersimple (hT : T.IsSimple) (h : ¬ T.IsSupersimple) :
    ∃ (𝕄 : Type (max u v)) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄) (_ : 𝕄 ⊨ T) (m : ℕ) (K k : ℕ → ℕ)
      (φ : ∀ j, L.Formula (Fin m ⊕ Fin (K j))) (b : (ℕ → ℕ) → ∀ j, Fin (K j) → 𝕄),
        (∀ j, k j ≠ 0) ∧ IsFormulaTree φ k univ b := by
  simp only [IsSupersimple, hT, true_and, not_forall, not_exists, not_and, not_not] at h
  obtain ⟨M, _, _, _, m, a, B, H⟩ := h
  obtain ⟨𝕄, _, f, κ, _, _, -, -⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M ∅ (Fin 0)
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : IsSimpleIn L 𝕄 := hT.isSimpleIn
  -- over every finite subset of `B` the type of `a` over `B` contains a formula that divides
  have H' (A : {A : Set 𝕄 // A.Finite ∧ A ⊆ f '' B}) : ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n))
      (b : Fin n → 𝕄) (k : ℕ) (τ : ℕ → 𝕄 ≃[L] 𝕄), range b ⊆ f '' B ∧
        φ.Realize (Sum.elim (f ∘ a) b) ∧ (∀ i, (τ i).Fixes A.1) ∧
          ∀ I : Finset ℕ, I.card = k → ¬ ∃ x, ∀ i ∈ I, φ.Realize (Sum.elim x (τ i ∘ b)) := by
    obtain ⟨A, hA, hAB⟩ := A
    obtain ⟨A₀, hA₀, rfl⟩ := subset_image_iff.1 hAB
    have hA₀' : A₀.Finite := hA.of_finite_image f.injective.injOn
    have h₁ : ¬ L.ForkIndep (f '' A₀) (range (f ∘ a)) (f '' B) := by
      rw [range_comp, forkIndep_image_iff, forkIndep_range_iff, not_not,
        union_eq_self_of_subset_left hA₀]
      exact H A₀ hA₀ hA₀'
    rw [forkIndep_range_iff, not_not, union_eq_self_of_subset_left hAB] at h₁
    obtain ⟨n, φ, b, hb, hφ, hfork⟩ := h₁
    have := hA.to_subtype
    obtain ⟨k, c, hc, hk⟩ := (Formula.divides_iff_exists_conjOver (κ := κ)).1
      (hfork.divides_of_isSimpleIn (κ := κ))
    choose τ hτ hτc using hc
    refine ⟨n, φ, b, k, τ, range_subset_iff.2 hb, hφ, hτ, fun I hI ⟨x, hx⟩ => hk I hI ⟨x, ?_⟩⟩
    exact fun i hi => hτc i ▸ hx i hi
  choose n φ b k τ hb hφ hτ hk using H'
  -- a sequence of finite sets
  let A : ℕ → {A : Set 𝕄 // A.Finite ∧ A ⊆ f '' B} := Nat.rec ⟨∅, finite_empty, empty_subset _⟩
    fun _ A => ⟨A.1 ∪ range (b A), A.2.1.union (finite_range _), union_subset A.2.2 (hb A)⟩
  have hA : Monotone fun j => (A j).1 := monotone_nat_of_le_succ fun j => subset_union_left
  have hbA (j : ℕ) : range (b (A j)) ⊆ (A (j + 1)).1 := subset_union_right
  -- the automorphisms that belong to the branches
  let σ (η : ℕ → ℕ) : ℕ → 𝕄 ≃[L] 𝕄 := Nat.rec (.refl L 𝕄) fun j σ => σ.comp (τ (A j) (η j))
  have hσ (η : ℕ → ℕ) (j : ℕ) : σ η (j + 1) = (σ η j).comp (τ (A j) (η j)) := rfl
  have hσ' (η η' : ℕ → ℕ) (j : ℕ) (h : ∀ i < j, η i = η' i) : σ η j = σ η' j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [hσ, hσ, ih fun i hi => h i (hi.trans j.lt_succ_self), h j j.lt_succ_self]
  refine ⟨𝕄, inferInstance, inferInstance, inferInstance, m, fun j => n (A j), fun j => k (A j),
    fun j => φ (A j), fun η j => σ η (j + 1) ∘ b (A j), fun j h₀ => ?_,
    ⟨fun η η' j h => ?_, fun η F _ => ?_, fun η j _ I hI => ?_⟩⟩
  · exact hk (A j) ∅ (by rw [Finset.card_empty]; exact h₀.symm) ⟨f ∘ a, by simp⟩
  · rw [hσ' η η' (j + 1) fun i hi => h i (Nat.lt_succ_iff.1 hi)]
  · obtain ⟨N, hN⟩ : ∃ N, ∀ j ∈ F, j + 1 ≤ N :=
      ⟨F.sup id + 1, fun j hj => Nat.succ_le_succ (Finset.le_sup (f := id) hj)⟩
    refine ⟨σ η N ∘ f ∘ a, fun j hj => ?_⟩
    have h₁ : σ η N ∘ b (A j) = σ η (j + 1) ∘ b (A j) := by
      replace hN := hN j hj
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih =>
        rw [hσ, Equiv.comp_comp, (hτ (A N) (η N)).comp_eq fun i =>
          hA hN (hbA j (mem_range_self i))]
        exact ih
    change (φ (A j)).Realize (Sum.elim (σ η N ∘ f ∘ a) (σ η (j + 1) ∘ b (A j)))
    rw [← h₁, ← Sum.comp_elim]
    exact ((σ η N).toElementaryEmbedding.map_formula _ _).2 (hφ (A j))
  · rintro ⟨x, hx⟩
    refine hk (A j) I hI ⟨(σ η j).symm ∘ x, fun i hi => ?_⟩
    have := hx i hi
    rw [hσ, hσ' (Function.update η j i) η j fun l hl => Function.update_of_ne hl.ne _ _,
      Function.update_self, Equiv.comp_comp] at this
    exact (Equiv.realize_sumElim_symm (σ η j) x _).2 this

end FirstOrder.Language.Theory
