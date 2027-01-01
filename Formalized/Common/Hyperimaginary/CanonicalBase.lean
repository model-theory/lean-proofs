module

public import Formalized.Common.Hyperimaginary.Rank
public import Formalized.Common.Simple.Parallel
import Formalized.Common.Simple.TypeDefinable

/-!
# Canonical bases in simple theories

Let `𝕄` be a monster model of a simple theory, let `a` be a small tuple and `B` a small set of
elements. Two Lascar strong types are *parallel* if they are connected by a chain of common
nonforking extensions (`FirstOrder.Language.Parallel`). The *canonical base* of the strong type of
`a` over `B` is a hyperimaginary `e` such that an automorphism fixes `e` if and only if it fixes the
class of all strong types that are parallel to the given one. It is determined up to
interdefinability.

* `FirstOrder.Language.IsCanonicalBase`: this notion.
* `FirstOrder.Language.exists_isCanonicalBase`: canonical bases exist. This theorem is due to
  B. Hart, B. Kim and A. Pillay (*Coordinatisation and canonical bases in simple theories*, J. Symb.
  Log. 65 (2000), 293–309).

The other theorems are about the SU-rank of the canonical base `e` over a set `A ⊆ B`.

* `FirstOrder.Language.IsCanonicalBase.not_suRankGE_one`: if the type of `a` over `B` does not fork
  over `A`, then the rank is `0`.
* `FirstOrder.Language.IsCanonicalBase.suRankGE`: a lower bound. If the type of `a` over `B` forks
  over `A`, but the first `m` terms of a sequence of realizations of the strong type are independent
  over `A`, then the rank is at least `m`.
* `FirstOrder.Language.IsCanonicalBase.not_suRankGE_two`: an upper bound. If the type of `a` over
  `A` has rank at most `2`, the type of `a` over `B` is not algebraic, and the first two terms of a
  Morley sequence over `B` in the strong type are not independent over `A`, then the rank is at most
  `1`.

The bounds are proved without the usual facts on canonical bases (`a` is independent from `B` over
`e`, and `e` is bounded over `B`) and without the Lascar inequalities for hyperimaginaries. Instead
we use that parallel types fork over the same subsets of their domains
(`FirstOrder.Language.Parallel.forkIndep`), and we replace `e` by representatives.

For the existence we may assume that `B` is a model, enumerated by `m`. Then `e` is the class of `m`
modulo the relation "`σ(m)` and `τ(m)` give parallel types". This relation is type-definable: any
two parallel conjugates of the type of `a` over `m` have common nonforking extensions with a third
conjugate, and nonforking over a tuple of a given type is a closed condition.
-/

@[expose] public section

universe u v l u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

open Hyperimaginary

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄] {γ : Type u₁}
  {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄} {a a' : γ → 𝕄} {A B B' : Set 𝕄}

/-- The hyperimaginary `e` is a **canonical base** of the Lascar strong type of the tuple `a` over
the set `B`: an automorphism fixes `e` if and only if it maps this strong type to a parallel one. -/
def IsCanonicalBase (e : Hyperimaginary.{u, v, l + 1, l} L 𝕄) (a : γ → 𝕄) (B : Set 𝕄) : Prop :=
  ∀ σ : 𝕄 ≃[L] 𝕄, e.map σ = e ↔ L.Parallel Cardinal.univ.{l, l + 1} (σ ∘ a, σ '' B) (a, B)

/-- Parallel strong types have the same canonical bases. -/
theorem IsCanonicalBase.of_parallel (he : IsCanonicalBase e a B)
    (h : L.Parallel Cardinal.univ.{l, l + 1} (a, B) (a', B')) :
    IsCanonicalBase e a' B' := fun σ => by
  rw [he σ]
  exact ⟨fun h' => ((h.image σ).symm.trans h').trans h,
    fun h' => ((h.image σ).trans h').trans h.symm⟩

/-- Two canonical bases of the same strong type are interdefinable, so they have the same rank. -/
theorem IsCanonicalBase.suRank_eq {e' : Hyperimaginary.{u, v, l + 1, l} L 𝕄}
    (he : IsCanonicalBase e a B) (he' : IsCanonicalBase e' a B)
    (S : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : suRank {e} S = suRank {e'} S :=
  suRank_congr fun σ => by
    simp only [FixesAll, forall_mem_singleton]
    exact (he σ).trans (he' σ).symm

variable [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] [IsSimpleIn L 𝕄]
  [SmallerThan Cardinal.univ.{l, l + 1} γ]

omit [SmallerThan Cardinal.univ.{l, l + 1} γ] in
/-- If the type of `a` over `B ⊇ A` does not fork over `A`, then the canonical base of the strong
type of `a` over `B` has SU-rank `0` over `A`. -/
theorem IsCanonicalBase.not_suRankGE_one [SmallerThan Cardinal.univ.{l, l + 1} A]
    [SmallerThan Cardinal.univ.{l, l + 1} B] (he : IsCanonicalBase e a B) (hAB : A ⊆ B)
    (h : L.ForkIndep A (range a) B) : ¬ SURankGE 1 {e} (ofSet L A) := by
  rintro ⟨B', hB', -, hf, -⟩
  refine hf (independent_of_forall_right hB' fun W _ => ?_)
  -- a model `N ⊇ A` that is independent from `W` over `A`
  obtain ⟨N, _, _, hAN, hN⟩ := exists_isModelSet_forkIndep L A W
  refine (independent_ofSet_iff.2 hN).of_forall_fixesAll fun σ hσ => ?_
  rintro _ rfl
  exact (he σ).2 ((Parallel.of_forkIndep hAB h).symm.of_fixes hAN (fixesAll_ofSet_iff.1 hσ))

/-- **The lower bound for the rank.** Let `e` be the canonical base of the strong type of `a` over
`B ⊇ A`, and let `c₀, c₁, …` have parallel strong types over `B`. Suppose that these types fork over
`A`, but that `c₀, …, cₘ₋₁` are independent over `A`. Then the SU-rank of `e` over `A` is at least
`m`. -/
theorem IsCanonicalBase.suRankGE [SmallerThan Cardinal.univ.{l, l + 1} A]
    [SmallerThan Cardinal.univ.{l, l + 1} B] (he : IsCanonicalBase e a B) (hAB : A ⊆ B)
    {c : ℕ → γ → 𝕄}
    (hc : ∀ i, L.Parallel Cardinal.univ.{l, l + 1} (c i, B) (a, B))
    (hf : ∀ i, ¬ L.ForkIndep A (range (c i)) B) {m : ℕ}
    (hm : ∀ i < m, L.ForkIndep A (range (c i)) (entries c (Iio i))) :
    SURankGE m {e} (ofSet L A) := by
  suffices h : ∀ j ≤ m, SURankGE j {e} (ofSet L (A ∪ entries c (Iio (m - j)))) by
    simpa using h m le_rfl
  intro j
  induction j with
  | zero => exact fun _ => trivial
  | succ j ih =>
    intro hj
    obtain ⟨i, hi⟩ : ∃ i, m = i + (j + 1) := ⟨m - (j + 1), by omega⟩
    have hi₁ : m - (j + 1) = i := by omega
    have hi₂ : m - j = i + 1 := by omega
    rw [hi₁]
    have ih := ih (Nat.le_of_succ_le hj)
    rw [hi₂] at ih
    refine ⟨_, smallerThan_univ_iff.1 (inferInstanceAs (SmallerThan _ ↥(ofElem '' _))),
      image_mono (union_subset_union_right _ (entries_mono (Iio_subset_Iio i.le_succ))),
      fun h => ?_, ih⟩
    -- a representative `x` of `e` that is independent from `cᵢ`
    obtain ⟨x, hx, hxi⟩ := h.exists_rep
    have hci : range (c i) ⊆ A ∪ entries c (Iio (i + 1)) :=
      (range_subset_entries i.lt_succ_self).trans subset_union_right
    -- a parallel strong type over a set `ρ(B)` that is independent from `cᵢ`
    obtain ⟨ρ, hρ, hρB⟩ := exists_fixes_forkIndep L (A ∪ entries c (Iio i) ∪ range x) B
      (range (c i))
    have hρe : e.map ρ = e := by
      rw [← hx, map_of, hρ.comp_eq fun k => .inr ⟨k, rfl⟩]
    have hpar := ((he ρ).1 hρe).trans (hc i).symm
    have hAρ : A ⊆ ρ '' B := ((hρ.mono (subset_union_left.trans
      subset_union_left)).image_eq).symm.subset.trans (image_mono hAB)
    have h₁ := hm i (by omega)
    exact hf i (hpar.forkIndep hAρ hAB (by indep only [h₁, hxi, hρB, hci]))

/-- **The upper bound for the rank.** Let `e` be the canonical base of the strong type of `a` over
`B ⊇ A`. Suppose that the SU-rank of `a` over `A` is at most `2`, that `a` is not algebraic over
`B`, and that `c₀` and `c₁` are two realizations of the strong type of `a` over `B` that are
independent over `B`, but not over `A`. Then the SU-rank of `e` over `A` is at most `1`. -/
theorem IsCanonicalBase.not_suRankGE_two [SmallerThan Cardinal.univ.{l, l + 1} A]
    [SmallerThan Cardinal.univ.{l, l + 1} B] (he : IsCanonicalBase e a B) (hAB : A ⊆ B)
    (hr : ¬ L.ForkRankGE Cardinal.univ.{l, l + 1} 3 (range a) A)
    (ha : ¬ L.ForkIndep B (range a) (range a))
    {c₀ c₁ : γ → 𝕄} (hc₀ : L.SameLascarType B a c₀) (hc₁ : L.SameLascarType B a c₁)
    (hcB : L.ForkIndep B (range c₁) (range c₀)) (hcA : ¬ L.ForkIndep A (range c₁) (range c₀)) :
    ¬ SURankGE 2 {e} (ofSet L A) := by
  intro h
  obtain ⟨D₁, D₂, _, _, hAD, hDD, hf₁, hf₂⟩ := h.exists_ofSet
  -- all realizations of the strong type have the properties of `a`
  have hconj {c : γ → 𝕄} (hc : L.SameLascarType B a c) :
      ¬ L.ForkRankGE Cardinal.univ.{l, l + 1} 3 (range c) A ∧
        ¬ L.ForkIndep B (range c) (range c) := by
    obtain ⟨σ, hσ, rfl⟩ := conjOver_iff_sameTypeOver.2 hc.sameTypeOver
    refine ⟨by rwa [range_comp, ForkRankGE.image_iff (hσ.mono hAB)], fun h' => ha ?_⟩
    have := h'.image_of_fixes forkSmall_isInvariant hσ.symm
    simpa only [← range_comp, Equiv.symm_comp_comp] using this
  -- the type of `c₁` over `B` does not fork over `A` and `c₀`
  have h₁ : L.ForkIndep (A ∪ range c₀) (range c₁) B := by
    by_contra hno
    refine (hconj hc₁).1 ⟨A ∪ range c₀, inferInstance, subset_union_left,
      fun h' => hcA (h'.mono_right subset_union_right), B ∪ range c₀, inferInstance,
      union_subset_union_left _ hAB, fun h' => hno (h'.mono_right subset_union_left),
      B ∪ range c₀ ∪ range c₁, inferInstance, subset_union_left, fun h₂ => ?_, trivial⟩
    exact (hconj hc₁).2 (by indep only [h₂, hcB])
  -- so the strong type of `c₁` over `A` and `c₀` is parallel to the given one
  have hpar₁ : L.Parallel Cardinal.univ.{l, l + 1} (a, B) (c₁, B) := .of_sameLascarType hc₁
  have hpar : L.Parallel Cardinal.univ.{l, l + 1} (c₁, A ∪ range c₀) (a, B) :=
    ((Parallel.of_forkIndep (C := A ∪ range c₀ ∪ B) subset_union_left (by indep only [h₁])).trans
      (Parallel.of_forkIndep (B := B) (C := A ∪ range c₀ ∪ B) subset_union_right
        (by indep only [hcB, hAB])).symm).trans hpar₁.symm
  -- a copy `w` of `c₀` that is not algebraic over `D₂`; the automorphism fixes `e`
  obtain ⟨N, _, _, hBN, hN⟩ := exists_isModelSet_forkIndep L B (range c₀)
  obtain ⟨ρ, hρ, hρD⟩ := exists_fixes_forkIndep L N (range c₀) D₂
  have hρpar : L.Parallel Cardinal.univ.{l, l + 1} (ρ ∘ a, ρ '' B) (a, B) :=
    (hpar₁.trans hpar₁.symm).of_fixes hBN hρ
  have hw : ¬ L.ForkIndep D₂ (ρ '' range c₀) (ρ '' range c₀) := fun h' => by
    have h₂ := h'.of_self (E := N ∪ ρ '' range c₀)
    have h₃ : L.ForkIndep N (ρ '' range c₀) (ρ '' range c₀) := by indep only [h₂, hρD]
    have h₄ := h₃.image_of_fixes forkSmall_isInvariant hρ.symm
    rw [Equiv.symm_image_image] at h₄
    exact (hconj hc₀).2 (by indep only [h₄, hN, hBN])
  have hwr := mt (ForkRankGE.image_iff (hρ.mono (hAB.trans hBN))).1 (hconj hc₀).1
  have hwpar := (hpar.image ρ).trans hρpar
  have hAw : ρ '' (A ∪ range c₀) = A ∪ ρ '' range c₀ := by
    rw [image_union, (hρ.mono (hAB.trans hBN)).image_eq]
  dsimp only at hwpar
  rw [hAw] at hwpar
  -- everything that is independent from `w` over a set `D ⊇ A` is independent from `e`
  have key (D D' : Set 𝕄) [SmallerThan Cardinal.univ.{l, l + 1} D]
      [SmallerThan Cardinal.univ.{l, l + 1} D'] (hAD : A ⊆ D)
      (h' : L.ForkIndep D (ρ '' range c₀) D') : Independent {e} (ofSet L D) (ofSet L D') := by
    obtain ⟨P, _, _, hP, hPD⟩ := exists_isModelSet_forkIndep L (D ∪ ρ '' range c₀) D'
    have h₂ : L.ForkIndep D P D' := by indep only [h', hPD]
    refine (independent_ofSet_iff.2 h₂).of_forall_fixesAll fun σ hσ => ?_
    rintro _ rfl
    exact (he σ).2 (hwpar.symm.of_fixes ((union_subset_union_left _ hAD).trans hP)
      (fixesAll_ofSet_iff.1 hσ))
  exact hwr ⟨D₁, inferInstance, hAD, fun h' => hf₁ (key A D₁ Subset.rfl h'), D₂, inferInstance, hDD,
    fun h' => hf₂ (key D₁ D₂ hAD h'), D₂ ∪ ρ '' range c₀, inferInstance, subset_union_left,
    fun h' => hw (h'.mono_right subset_union_right), trivial⟩

/-! ### Existence -/

section Existence

variable {ι : Type l} {m x y z : ι → 𝕄}

omit [L.BigMonster Cardinal.univ.{l, l + 1} 𝕄] [IsSimpleIn L 𝕄] in
theorem isModelSet_range_of_forall_eq [IsModelSet L (range m)] {σ : 𝕄 ≃[L] 𝕄}
    (hσ : ∀ i, σ (m i) = x i) : IsModelSet L (range x) := by
  obtain rfl : σ ∘ m = x := funext hσ
  rw [range_comp]
  infer_instance

omit [L.BigMonster Cardinal.univ.{l, l + 1} 𝕄] [SmallerThan Cardinal.univ.{l, l + 1} γ] in
/-- Let `m` enumerate a model. The type of `σ(a)` over `σ(m)` depends only on `σ(m)`. -/
theorem Parallel.of_forall_eq [IsModelSet L (range m)] {σ τ : 𝕄 ≃[L] 𝕄} (hσ : ∀ i, σ (m i) = x i)
    (hτ : ∀ i, τ (m i) = x i) :
    L.Parallel Cardinal.univ.{l, l + 1} (σ ∘ a, range x) (τ ∘ a, range x) := by
  have : IsModelSet L (range x) := isModelSet_range_of_forall_eq hσ
  have hfix : (τ.comp σ.symm).Fixes (range x) := by
    rintro _ ⟨i, rfl⟩
    change τ (σ.symm (x i)) = x i
    rw [← hσ i, σ.symm_apply_apply, hτ, hσ]
  have h := SameLascarType.of_fixes (E := range x) Subset.rfl hfix (σ ∘ a)
  rw [Equiv.comp_comp, Equiv.symm_comp_comp] at h
  exact .of_sameLascarType h

/-- Let `m` enumerate a model. The pairs `(σ(m), τ(m))` such that the types of `σ(a)` over `σ(m)`
and of `τ(a)` over `τ(m)` have a common nonforking extension form a type-definable set. -/
theorem typeDefinable_setOf_parallelStep (a : γ → 𝕄) (m : ι → 𝕄) [IsModelSet L (range m)] :
    (∅ : Set 𝕄).TypeDefinable L {w : ι ⊕ ι → 𝕄 | ∃ σ τ : 𝕄 ≃[L] 𝕄,
      (∀ i, σ (m i) = w (.inl i)) ∧ (∀ i, τ (m i) = w (.inr i)) ∧
        L.ParallelStep Cardinal.univ.{l, l + 1} (σ ∘ a, range fun i => w (.inl i))
          (τ ∘ a, range fun i => w (.inr i))} := by
  let f : (ι ⊕ ι) ⊕ γ → (ι ⊕ ι) ⊕ γ := Sum.map Sum.swap id
  have h := typeDefinable_setOf_forkIndep (L := L) a m
  convert (h.inter (h.preimage_comp f)).exists_sumElim using 1
  ext w
  constructor
  · rintro ⟨σ, τ, hσ, hτ, _, _, _, _, d, ⟨θ, hθ, hθd⟩, ⟨θ', hθ', hθd'⟩, h₃, h₄⟩
    refine ⟨d, ⟨θ.comp σ, fun i => ?_, fun g => congr_fun hθd g, h₃⟩,
      θ'.comp τ, fun i => ?_, fun g => congr_fun hθd' g, h₄⟩
    · exact (congrArg θ (hσ i)).trans (hθ _ ⟨i, rfl⟩)
    · exact (congrArg θ' (hτ i)).trans (hθ' _ ⟨i, rfl⟩)
  · rintro ⟨d, ⟨σ, hσ, hσd, h₃⟩, τ, hτ, hτd, h₄⟩
    replace hσ : ∀ i, σ (m i) = w (.inl i) := hσ
    replace hτ : ∀ i, τ (m i) = w (.inr i) := hτ
    have h₁ : IsModelSet L (range fun i => w (.inl i)) := isModelSet_range_of_forall_eq hσ
    have h₂ : IsModelSet L (range fun i => w (.inr i)) := isModelSet_range_of_forall_eq hτ
    obtain rfl : σ ∘ a = d := funext hσd
    have hτd' : τ ∘ a = σ ∘ a := funext hτd
    refine ⟨σ, τ, hσ, hτ, h₁, inferInstance, h₂, inferInstance, σ ∘ a, .refl _ _, ?_, h₃, h₄⟩
    rw [hτd']
    exact .refl _ _

/-- Let `m` enumerate a model. The pairs `(σ(m), τ(m))` such that the types of `σ(a)` over `σ(m)`
and of `τ(a)` over `τ(m)` are parallel form a type-definable set. The reason is that parallel types
of this kind are connected by a chain of length two through a third type of this kind. -/
theorem typeDefinable_setOf_parallel (a : γ → 𝕄) (m : ι → 𝕄) [IsModelSet L (range m)] :
    (∅ : Set 𝕄).TypeDefinable L {w : ι ⊕ ι → 𝕄 | ∃ σ τ : 𝕄 ≃[L] 𝕄,
      (∀ i, σ (m i) = w (.inl i)) ∧ (∀ i, τ (m i) = w (.inr i)) ∧
        L.Parallel Cardinal.univ.{l, l + 1} (σ ∘ a, range fun i => w (.inl i))
          (τ ∘ a, range fun i => w (.inr i))} := by
  have h := typeDefinable_setOf_parallelStep (L := L) a m
  convert ((h.preimage_comp (Sum.map Sum.inl id : ι ⊕ ι → (ι ⊕ ι) ⊕ ι)).inter
    (h.preimage_comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) : ι ⊕ ι → (ι ⊕ ι) ⊕ ι))).exists_sumElim
      using 1
  ext w
  constructor
  · rintro ⟨σ, τ, hσ, hτ, hpar⟩
    have h₁ : IsModelSet L (range fun i => w (.inl i)) := isModelSet_range_of_forall_eq hσ
    have h₂ : IsModelSet L (range fun i => w (.inr i)) := isModelSet_range_of_forall_eq hτ
    obtain ⟨ρ, h₃, h₄⟩ := ParallelStep.exists_image_between
      (hpar.transGen Subset.rfl Subset.rfl (ForkIndep.symm (forkIndep_of_subset Subset.rfl _))
        (ForkIndep.symm (forkIndep_of_subset Subset.rfl _)))
    dsimp only at h₃ h₄
    rw [← range_comp] at h₃ h₄
    exact ⟨fun i => ρ (w (.inl i)), ⟨σ, ρ.comp σ, hσ, fun i => congrArg ρ (hσ i), h₃⟩,
      ρ.comp σ, τ, fun i => congrArg ρ (hσ i), hτ, h₄⟩
  · rintro ⟨z, ⟨σ₁, τ₁, hσ₁, hτ₁, h₁⟩, σ₂, τ₂, hσ₂, hτ₂, h₂⟩
    exact ⟨σ₁, τ₂, hσ₁, hτ₂, ((Parallel.of_parallelStep h₁).trans
      (.of_forall_eq hτ₁ hσ₂)).trans (.of_parallelStep h₂)⟩

/-- The canonical base of the type of `a` over a model that is enumerated by `m`: it is represented
by `m`, and the equivalence relation is given by parallelism. -/
theorem exists_isCanonicalBase_range (a : γ → 𝕄) (m : ι → 𝕄) [IsModelSet L (range m)] :
    ∃ e : Hyperimaginary.{u, v, l + 1, l} L 𝕄, IsCanonicalBase e a (range m) := by
  let R (x y : ι → 𝕄) : Prop := ∃ σ τ : 𝕄 ≃[L] 𝕄, (∀ i, σ (m i) = x i) ∧
    (∀ i, τ (m i) = y i) ∧ L.Parallel Cardinal.univ.{l, l + 1} (σ ∘ a, range x) (τ ∘ a, range y)
  let S : HyperSort.{u, v, l + 1, l} L 𝕄 :=
    { Index := ι
      rel :=
        { r := fun x y => x = y ∨ R x y
          iseqv :=
            { refl := fun x => .inl rfl
              symm := by
                rintro x y (rfl | ⟨σ, τ, hσ, hτ, h⟩)
                · exact .inl rfl
                · exact .inr ⟨τ, σ, hτ, hσ, h.symm⟩
              trans := by
                rintro x y z (rfl | ⟨σ, τ, hσ, hτ, h⟩) (rfl | ⟨σ', τ', hσ', hτ', h'⟩)
                · exact .inl rfl
                · exact .inr ⟨σ', τ', hσ', hτ', h'⟩
                · exact .inr ⟨σ, τ, hσ, hτ, h⟩
                · exact .inr ⟨σ, τ', hσ, hτ', (h.trans (.of_forall_eq hτ hσ')).trans h'⟩ } }
      typeDefinable := by
        refine TypeDefinable.union (X := {w | w ∘ Sum.inl = w ∘ Sum.inr}) ?_
          (typeDefinable_setOf_parallel (L := L) a m)
        have h (i : ι) : (∅ : Set 𝕄).TypeDefinable L
            {w : ι ⊕ ι → 𝕄 | w (.inl i) = w (.inr i)} := by
          refine Definable.typeDefinable
            (empty_definable_iff.2 ⟨Term.equal (.var (.inl i)) (.var (.inr i)), ?_⟩)
          ext w
          simp [Formula.realize_equal]
        convert TypeDefinable.iInter h using 1
        ext w
        simp [funext_iff] }
  refine ⟨of S m, fun σ => ?_⟩
  rw [map_of, of_eq_of, ← range_comp]
  constructor
  · rintro (h | ⟨σ₁, σ₂, hσ₁, hσ₂, h⟩)
    · have h₂ : L.Parallel Cardinal.univ.{l, l + 1} (σ ∘ a, range m) (a, range m) :=
        .of_forall_eq (τ := .refl L 𝕄) (congr_fun h) fun _ => rfl
      rwa [show σ ∘ m = m from h]
    · have h₂ : L.Parallel Cardinal.univ.{l, l + 1} (σ ∘ a, range (σ ∘ m))
        (σ₁ ∘ a, range (σ ∘ m)) := .of_forall_eq (fun _ => rfl) hσ₁
      have h₃ : L.Parallel Cardinal.univ.{l, l + 1} (σ₂ ∘ a, range m) (a, range m) :=
        .of_forall_eq (τ := .refl L 𝕄) hσ₂ fun _ => rfl
      exact (h₂.trans h).trans h₃
  · exact fun h => .inr ⟨σ, .refl L 𝕄, fun _ => rfl, fun _ => rfl, h⟩

variable (L) in
/-- **Existence of canonical bases.** In a simple theory, the Lascar strong type of a small tuple
over a small set has a canonical base, and the canonical base is a hyperimaginary. -/
theorem exists_isCanonicalBase (a : γ → 𝕄) (B : Set 𝕄) [SmallerThan Cardinal.univ.{l, l + 1} B] :
    ∃ e : Hyperimaginary.{u, v, l + 1, l} L 𝕄, IsCanonicalBase e a B := by
  -- a model `M ⊇ B` that is independent from `a` over `B`, and an enumeration `m` of `M`
  obtain ⟨M, _, _, hBM, hM⟩ := exists_isModelSet_forkIndep L B (range a)
  have : Small.{l} M := smallerThan_univ_iff.1 inferInstance
  obtain ⟨m, hm⟩ : ∃ m : Shrink.{l} M → 𝕄, range m = M :=
    ⟨((↑) : M → 𝕄) ∘ (equivShrink M).symm, by
      rw [(equivShrink M).symm.surjective.range_comp, Subtype.range_coe]⟩
  have : IsModelSet L (range m) := by rwa [hm]
  obtain ⟨e, he⟩ := exists_isCanonicalBase_range (L := L) a m
  rw [hm] at he
  exact ⟨e, he.of_parallel (Parallel.of_forkIndep hBM (ForkIndep.symm hM)).symm⟩

end Existence

end FirstOrder.Language
