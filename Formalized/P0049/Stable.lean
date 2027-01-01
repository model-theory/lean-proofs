module

public import Formalized.Common.Forking
public import Formalized.Common.IndependenceProperty
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
import Formalized.Common.DividingLines
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.Simple.Calculus
import Formalized.Common.Simple.Sequences
import Formalized.Common.StableSimple
import Formalized.P0049.Amalgamation

/-!
# Stable theories are the simple NIP theories

* `FirstOrder.Language.Theory.isStable_iff`: a theory is stable if and only if it is simple and NIP.

Let `T` be simple and NIP, and suppose that `φ(x; y)` has the order property. Then there is an
indiscernible sequence of pairs `(aᵢ, bᵢ)` in a monster model such that `φ(aᵢ; bⱼ)` is true for
`i < j` and false for `i > j`. One can arrange that it is a Morley sequence over a model `M`. Then
`a₀` and `a₁` have the same type over `M`, and so have `b₀` and `b₁`. The type of `a₀` over
`M ∪ {b₁}` does not fork over `M`, and neither does the type of `a₁` over `M ∪ {b₀}`. An
automorphism over `M` that maps `b₀` to `b₁` gives two different types over `M ∪ {b₁}` that do not
fork over `M` and have the same restriction to `M`. This is impossible in a simple NIP theory.
-/

public section

universe u v

open Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- Simple NIP theories are stable. -/
theorem IsSimple.isStable (hT : T.IsSimple) (hT' : T.IsNIP) : T.IsStable := by
  rintro m n φ ⟨M, _, _, _, a, b, hab⟩
  obtain ⟨𝕄, _, f, κ, _, _, -, -⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M ∅ (Fin 0)
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : IsSimpleIn L 𝕄 := hT.isSimpleIn
  let c (i : ℕ) : Fin m ⊕ Fin n → 𝕄 := f ∘ Sum.elim (a i) (b i)
  have hc (i j : ℕ) : φ.Realize (Sum.elim (c i ∘ Sum.inl) (c j ∘ Sum.inr)) ↔ i < j := by
    rw [← hab i j, ← f.map_formula, Sum.comp_elim]
    rfl
  -- an indiscernible sequence of pairs with the same property
  obtain ⟨c', hc'⟩ := exists_isExtraction L c ∅
  let ψ (i j : Fin 2) : L.Formula (Fin 0 ⊕ (Fin 2 × (Fin m ⊕ Fin n))) :=
    φ.relabel (Sum.elim (fun x => Sum.inr (i, Sum.inl x)) fun y => Sum.inr (j, Sum.inr y))
  have hψ (i j : Fin 2) (g : Fin 2 → ℕ) (c : ℕ → Fin m ⊕ Fin n → 𝕄) (z : Fin 0 → 𝕄) :
      (ψ i j).Realize (Sum.elim z fun p => c (g p.1) p.2) ↔
        φ.Realize (Sum.elim (c (g i) ∘ Sum.inl) (c (g j) ∘ Sum.inr)) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    rfl
  have hg : StrictMono (fun i : Fin 2 => (i : ℕ)) := fun _ _ h => h
  have h₀₁ : φ.Realize (Sum.elim (c' 0 ∘ Sum.inl) (c' 1 ∘ Sum.inr)) := by
    by_contra h
    obtain ⟨g, hg, h'⟩ := hc'.exists_realize (ψ 0 1).not (d := Fin.elim0) (fun i => i.elim0) hg
      (by rw [Formula.realize_not, hψ]; exact h)
    rw [Formula.realize_not, hψ, hc] at h'
    exact h' (hg Fin.zero_lt_one)
  have h₁₀ : ¬ φ.Realize (Sum.elim (c' 1 ∘ Sum.inl) (c' 0 ∘ Sum.inr)) := by
    intro h
    obtain ⟨g, hg, h'⟩ := hc'.exists_realize (ψ 1 0) (d := Fin.elim0) (fun i => i.elim0) hg
      (by rw [hψ]; exact h)
    rw [hψ, hc] at h'
    exact h'.not_gt (hg Fin.zero_lt_one)
  -- it is a Morley sequence over some set `E`
  obtain ⟨e, he, hec⟩ := hc'.isIndiscernibleSeq.exists_continuation_left
  obtain rfl : (fun i => e (Sum.inrₗ i)) = c' := funext hec
  have hmor := he.isMorleySequenceOver_inr
  set E := firstHalf ∅ e
  set c' := fun i => e (Sum.inrₗ i)
  -- and, after an automorphism over `E`, over a model `N`
  obtain ⟨N, hN, hNκ, hEN, hNc⟩ := exists_isModelSet_forkIndep L E (range (c' 0))
  obtain ⟨σ, hσ, hind, hfork⟩ := hNc.exists_fixes_isIndiscernibleSeq_entries hmor.1
  rw [union_eq_self_of_subset_left hEN] at hind
  let d (i : ℕ) : Fin m ⊕ Fin n → 𝕄 := σ ∘ c' i
  have hd₀₁ : φ.Realize (Sum.elim (d 0 ∘ Sum.inl) (d 1 ∘ Sum.inr)) := by
    have := (σ.toElementaryEmbedding.map_formula φ _).2 h₀₁
    rwa [Sum.comp_elim] at this
  have hd₁₀ : ¬ φ.Realize (Sum.elim (d 1 ∘ Sum.inl) (d 0 ∘ Sum.inr)) := by
    intro h
    refine h₁₀ ((σ.toElementaryEmbedding.map_formula φ _).1 ?_)
    rw [Sum.comp_elim]
    exact h
  have hd : L.ForkIndep E (range (d 1)) (range (d 0)) :=
    ((isMorleySequenceOver_iff.1 (hmor.image_of_fixes (hσ.mono subset_union_left))).2 1).mono_right
      (range_subset_entries (a := fun i => σ ∘ c' i) (mem_Iio.2 zero_lt_one))
  have hdN : L.ForkIndep E N (range (d 0) ∪ range (d 1)) := hfork.mono_right
    (union_subset (range_subset_entries (a := fun i => σ ∘ c' i) (mem_univ 0))
      (range_subset_entries (a := fun i => σ ∘ c' i) (mem_univ 1)))
  have h₁ : L.ForkIndep N (range (d 1)) (range (d 0)) := by indep only [hd, hdN, hEN]
  have h₂ : L.ForkIndep N (range (d 0)) (range (d 1)) := h₁.symm
  -- the two extensions of the type of the first components
  obtain ⟨τ, hτ, hτd⟩ := hind.conjOver 0 1
  have hy : τ ∘ d 0 ∘ Sum.inr = d 1 ∘ Sum.inr := congrArg (· ∘ Sum.inr) hτd
  have hx : L.ForkIndep N (range (τ ∘ d 1 ∘ Sum.inl)) (range (d 1 ∘ Sum.inr)) := by
    have h := (h₁.mono_left (range_comp_subset_range Sum.inl (d 1))).mono_right
      (range_comp_subset_range Sum.inr (d 0))
    have h' := h.image_of_fixes forkSmall_isInvariant hτ
    rwa [← range_comp, ← range_comp, hy] at h'
  have hconj : L.ConjOver N (d 0 ∘ Sum.inl) (τ ∘ d 1 ∘ Sum.inl) :=
    ((hind.conjOver 0 1).comp Sum.inl).trans ⟨τ, hτ, rfl⟩
  have key := conjOver_of_forkIndep_of_isNIP hT' hconj
    ((h₂.mono_left (range_comp_subset_range Sum.inl (d 0))).mono_right
      (range_comp_subset_range Sum.inr (d 1))) hx
  have h := (key.realize_iff φ (d := d 1 ∘ Sum.inr) fun i => .inr (mem_range_self i)).1 hd₀₁
  refine hd₁₀ ((τ.toElementaryEmbedding.map_formula φ _).1 ?_)
  rw [Sum.comp_elim]
  change φ.Realize (Sum.elim (τ ∘ d 1 ∘ Sum.inl) (τ ∘ d 0 ∘ Sum.inr))
  rwa [hy]

/-- **Stable theories are the simple NIP theories.** -/
theorem isStable_iff : T.IsStable ↔ T.IsSimple ∧ T.IsNIP :=
  ⟨fun h => ⟨h.isSimple, h.isNIP⟩, fun h => h.1.isStable h.2⟩

end FirstOrder.Language.Theory
