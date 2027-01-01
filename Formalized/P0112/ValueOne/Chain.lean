module

public import Formalized.Common.Simple.RankNonforking
public import Formalized.Common.Simple.Sequences
import Formalized.Common.Simple.Regular

/-!
# Types with `F_Mb(p) = 1`: a configuration of three tuples

Let `𝕄` be a monster model of a simple theory, and let `a` be a tuple whose type over `A` has finite
SU-rank. We assume that one term is enough for this type: if `a₀, a₁, …` is an indiscernible
sequence over `A` in the type of `a` and if `a₁` is independent from `a₀` over `A`, then the
sequence is a Morley sequence over `A`. Let `b` be a tuple such that `a` is not independent from `b`
over `A`. Then there is a conjugate `u` of `a` over `A` that is independent from `b` over `A ∪ {a}`
and from `a` over `A ∪ {b}`, but not independent from `a` over `A`
(`P0112.exists_forkIndep_of_forall_isMorleySequenceOver`).

For the proof we consider sets `x₀, x₁, x₂, …` that begin with `a` and `b`, such that any two
neighbours are conjugates of `a` and `b`, in one order or the other. If `xₙ` and `xₙ₊₁` are given,
then `xₙ₊₂` is a copy of `xₙ` over `A ∪ xₙ₊₁`. The assumption on the type of `a` shows that `a`
depends on all `xₙ`. The rank of `a` over `A ∪ xₙ` increases with `n`, and it is bounded. So it is
the same for some `n` and `n + 1`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {A X Y Z : Set 𝕄}
  {α : Type u₁} {β : Type u₂} {a : α → 𝕄} {b : β → 𝕄}

variable (L) in
/-- The pair of the sets `X` and `Y` is conjugate over `A` to the pair of `a` and `b`, in one order
or the other. The tuple `a` is not independent from `Y` over `A`, but it is independent from `Y`
over `A ∪ X`. -/
structure IsGoodPair (A : Set 𝕄) (a : α → 𝕄) (b : β → 𝕄) (X Y : Set 𝕄) : Prop where
  exists_fixes : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ((X = σ '' range a ∧ Y = σ '' range b) ∨
    (X = σ '' range b ∧ Y = σ '' range a))
  forkIndep : L.ForkIndep (A ∪ X) (range a) Y
  not_forkIndep : ¬ L.ForkIndep A (range a) Y

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ A]
  [SmallerThan κ α] [SmallerThan κ β]

include κ

/-- The next member of the sequence. -/
theorem IsGoodPair.exists_next (h : IsGoodPair L A a b X Y)
    (ha : ∀ I : ℕ → α → 𝕄, L.IsIndiscernibleSeq A I → I 0 = a →
      L.ForkIndep A (range (I 1)) (range (I 0)) → L.IsMorleySequenceOver A I) :
    ∃ Z, IsGoodPair L A a b Y Z := by
  obtain ⟨⟨ρ₀, hρ₀, hXY⟩, h₁, h₂⟩ := h
  have hX : SmallerThan κ X := by
    obtain h | h := hXY <;> rw [h.1] <;> infer_instance
  have hY : SmallerThan κ Y := by
    obtain h | h := hXY <;> rw [h.2] <;> infer_instance
  -- a Morley sequence over `A ∪ Y` that begins with `a`
  obtain ⟨I, hI, hI₀, hIX⟩ := ForkIndep.exists_isMorleySequenceOver_cons (L := L) (C := A ∪ Y)
    (B := ∅) (E := range a ∪ X) (forkIndep_of_subset (empty_subset _) _) a
  rw [union_empty] at hI
  have hind := (isMorleySequenceOver_iff.1 hI).1
  replace hIX : L.ForkIndep (A ∪ Y) (range (I 1)) (range a ∪ X) :=
    hIX.mono_left fun _ ⟨k, hk⟩ => ⟨1, mem_Ici.2 le_rfl, k, hk⟩
  -- an automorphism over `A ∪ Y` that maps `a` to the second member
  obtain ⟨τ, hτ, hτI⟩ := hind.conjOver 0 1
  obtain ⟨ρ, hρ, hρX⟩ := exists_fixes_forkIndep L (A ∪ Y ∪ range (I 1)) (τ '' X) (range a ∪ X)
  have hσ : (ρ.comp τ).Fixes (A ∪ Y) := (hρ.mono subset_union_left).comp hτ
  have hσa : (ρ.comp τ) ∘ a = I 1 := by
    rw [← hI₀, Equiv.comp_comp, hτI, Equiv.fixes_range_iff.1 (hρ.mono subset_union_right)]
  rw [← Language.Equiv.image_comp] at hρX
  set σ := ρ.comp τ
  have hσA := (hσ.mono subset_union_left).image_eq
  have hσY := (hσ.mono subset_union_right).image_eq
  refine ⟨σ '' X, ⟨σ.comp ρ₀, (hσ.mono subset_union_left).comp hρ₀, ?_⟩,
    by indep only [hIX, hρX], fun h₃ => h₂ ?_⟩
  · have h₃ (D : Set 𝕄) : σ.comp ρ₀ '' D = σ '' (ρ₀ '' D) := Language.Equiv.image_comp σ ρ₀ D
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := hXY
    · exact .inr ⟨by rw [h₃, ← h', hσY], by rw [h₃, ← h]⟩
    · exact .inl ⟨by rw [h₃, ← h', hσY], by rw [h₃, ← h]⟩
  · have h₄ : L.ForkIndep (A ∪ σ '' X) (range (I 1)) Y := by
      have := h₁.image forkSmall_isInvariant σ
      rwa [image_union, hσA, hσY, ← range_comp, hσa] at this
    have h₅ : L.ForkIndep A (range (I 1)) (range (I 0)) := by
      rw [hI₀]
      indep only [h₃, h₄, hIX, hρX]
    have h₆ := (ha I (hind.mono subset_union_left) hI₀ h₅).forkIndep_of_isIndiscernibleSeq hind
    refine ForkIndep.symm (h₆.mono_right ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨0, mem_univ 0, k, by rw [hI₀]⟩

/-- Let one term be enough for the type of `a` over `A`, and let this type have finite rank. If `a`
is not independent from `b` over `A`, then some conjugate `u` of `a` over `A` is not independent
from `a` over `A`, but it is independent from `b` over `A ∪ {a}` and from `a` over `A ∪ {b}`. -/
theorem exists_forkIndep_of_forall_isMorleySequenceOver {n : ℕ}
    (hn : ¬ L.ForkRankGE κ n (range a) A)
    (ha : ∀ I : ℕ → α → 𝕄, L.IsIndiscernibleSeq A I → I 0 = a →
      L.ForkIndep A (range (I 1)) (range (I 0)) → L.IsMorleySequenceOver A I)
    (hab : ¬ L.ForkIndep A (range a) (range b)) :
    ∃ u : α → 𝕄, L.ConjOver A a u ∧ L.ForkIndep (A ∪ range a) (range u) (range b) ∧
      L.ForkIndep (A ∪ range b) (range u) (range a) ∧ ¬ L.ForkIndep A (range u) (range a) := by
  have hsmall {X Y : Set 𝕄} (h : IsGoodPair L A a b X Y) : SmallerThan κ X ∧ SmallerThan κ Y := by
    obtain ⟨⟨σ, -, h | h⟩, -, -⟩ := h <;> rw [h.1, h.2] <;> exact ⟨inferInstance, inferInstance⟩
  -- a good pair such that `a` is independent from `X` over `A ∪ Y`
  obtain ⟨X, Y, hXY, hYX⟩ : ∃ X Y, IsGoodPair L A a b X Y ∧ L.ForkIndep (A ∪ Y) (range a) X := by
    by_contra! hno
    suffices h : ∀ n, ∃ X Y, IsGoodPair L A a b X Y ∧ L.ForkRankGE κ n (range a) (A ∪ Y) by
      obtain ⟨X, Y, h₁, h₂⟩ := h n
      obtain ⟨_, _⟩ := hsmall h₁
      exact hn (h₂.mono subset_union_left)
    intro n
    induction n with
    | zero => exact ⟨range a, range b, ⟨⟨.refl L 𝕄, .refl A, .inl (by simp)⟩,
        forkIndep_of_subset subset_union_right _, hab⟩, trivial⟩
    | succ n ih =>
      obtain ⟨X, Y, h₁, h₂⟩ := ih
      obtain ⟨Z, hZ⟩ := h₁.exists_next ha
      obtain ⟨_, _⟩ := hsmall hZ
      exact ⟨Y, Z, hZ, A ∪ Z ∪ Y, inferInstance, subset_union_left,
        fun h => hno _ _ hZ (h.mono_right subset_union_right),
        (h₂.of_forkIndep hZ.forkIndep).mono (by
          rw [union_assoc, union_comm Z, ← union_assoc])⟩
  obtain ⟨_, _⟩ := hsmall hXY
  have hX : ¬ L.ForkIndep A (range a) X := fun h => hXY.not_forkIndep (by
    have := hXY.forkIndep
    indep only [h, this])
  -- we move this pair to the pair of `a` and `b`
  obtain ⟨⟨σ, hσ, h⟩, h₁, h₂⟩ := hXY
  have key {D E : Set 𝕄} (h : L.ForkIndep (A ∪ σ '' D) (range a) (σ '' E)) :
      L.ForkIndep (A ∪ D) (range (σ.symm ∘ a)) E := by
    have := h.image forkSmall_isInvariant σ.symm
    rwa [image_union, hσ.symm.image_eq, Language.Equiv.symm_image_image,
      Language.Equiv.symm_image_image, ← range_comp] at this
  have key' {E : Set 𝕄} (h : ¬ L.ForkIndep A (range a) (σ '' E)) :
      ¬ L.ForkIndep A (range (σ.symm ∘ a)) E := fun h' => h (by
    have := h'.image_of_fixes forkSmall_isInvariant hσ
    rwa [← range_comp, Equiv.comp_symm_comp] at this)
  refine ⟨σ.symm ∘ a, ⟨σ.symm, hσ.symm, rfl⟩, ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact ⟨key h₁, key hYX, key' hX⟩
  · exact ⟨key hYX, key h₁, key' h₂⟩

end P0112
