module

public import Formalized.Common.Simple.Regular
public import Formalized.Common.Simple.Supersimple

/-!
# Decomposition into regular types

Let `𝕄` be a monster model of a supersimple theory. Every finite set `A` is, over a suitable small
model `C`, domination equivalent to a finite independent family of finite sets with regular types.

* `FirstOrder.Language.exists_isRegularSet_of_not_dominates`: if a set `B` does not dominate a set
  `A`, then there is a regular type that shows this.
* `FirstOrder.Language.exists_isRegularSet_dominates`: the decomposition.

See F. O. Wagner, *Simple theories*, Kluwer, 2000, Corollary 5.2.19.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C : Set 𝕄}
  {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- Suppose that `B` does not dominate `A` over `C`. Then there is a regular type that shows this:
there are a small set `D ⊇ C`, which is independent from `A` and from `B` over `C`, and a finite set
`E` with a regular type over `D`, such that over `D` the set `E` is independent from `B`, but not
from `A`. -/
theorem exists_isRegularSet_of_not_dominates [IsSupersimpleIn L 𝕄] [SmallerThan κ A]
    [SmallerThan κ B] [SmallerThan κ C] (h : ¬ L.Dominates C B A) :
    ∃ D E : Set 𝕄, SmallerThan κ D ∧ C ⊆ D ∧ E.Finite ∧ L.ForkIndep C A D ∧ L.ForkIndep C B D ∧
      L.ForkIndep D B E ∧ ¬ L.ForkIndep D A E ∧ L.IsRegularSet κ D E := by
  -- we choose `D` and `E` such that the type of `E` over `D` has no forking extension of this kind
  let P : Set {p : Set 𝕄 × Set 𝕄 // p.1.Finite} := {p | SmallerThan κ p.1.2 ∧ C ⊆ p.1.2 ∧
    L.ForkIndep C A p.1.2 ∧ L.ForkIndep C B p.1.2 ∧ L.ForkIndep p.1.2 B p.1.1 ∧
      ¬ L.ForkIndep p.1.2 A p.1.1}
  have hP : P.Nonempty := by
    simp only [Dominates, not_forall] at h
    obtain ⟨E, hE, hE'⟩ := h
    obtain ⟨E₀, hE₀, hfin, hA⟩ : ∃ E₀ ⊆ E, E₀.Finite ∧ ¬ L.ForkIndep C A E₀ := by
      by_contra! h'
      exact hE' (.of_forall_finite_right h')
    exact ⟨⟨(E₀, C), hfin⟩, inferInstance, Subset.rfl, (forkIndep_of_subset Subset.rfl A).symm,
      (forkIndep_of_subset Subset.rfl B).symm, hE.mono_right hE₀, hA⟩
  obtain ⟨⟨⟨E, D⟩, hE⟩, ⟨hD, hCD, hAD, hBD, hBE, hAE⟩, hmin⟩ :=
    (IsSupersimpleIn.wellFounded_forkExt (L := L) (𝕄 := 𝕄)).has_min P hP
  have := hE.to_subtype
  dsimp only at hD hCD hAD hBD hBE hAE hmin this
  refine ⟨D, E, hD, hCD, hE, hAD, hBD, hBE, hAE, fun hs => hAE (hs.of_self (E := A)).symm,
    fun G hG hDG τ hτ h₁ h₂ => ?_⟩
  by_contra h₃
  -- we move `G` and `τ(E)` over `D ∪ E` such that they become independent from `A ∪ B`
  obtain ⟨σ, hσ, h₄⟩ := exists_fixes_forkIndep L (D ∪ E) (G ∪ τ '' E) (A ∪ B)
  have hσD : σ.Fixes D := hσ.mono subset_union_left
  have hσE : σ '' E = E := hσ.image_eq_of_subset subset_union_right
  replace hDG : D ⊆ σ '' G := hσD.image_eq.symm.subset.trans (image_mono hDG)
  replace h₁ : L.ForkIndep D E (σ '' G) := by
    simpa only [hσE] using h₁.image_of_fixes forkSmall_isInvariant hσD
  replace h₂ : ¬ L.ForkIndep D (σ '' (τ '' E)) (σ '' G) := fun h' => h₂ (by
    simpa only [Equiv.symm_image_image] using h'.image_of_fixes forkSmall_isInvariant hσD.symm)
  replace h₃ : ¬ L.ForkIndep (σ '' G) E (σ '' (τ '' E)) := fun h' =>
    h₃ ((IndepOf.image_iff forkSmall_isInvariant σ).1 (by rwa [hσE]))
  rw [image_union] at h₄
  have hG' : SmallerThan κ ↥(σ '' G) := inferInstance
  have hE' : (σ '' (τ '' E)).Finite := (hE.image τ).image σ
  have hστ : ∃ ρ : 𝕄 ≃[L] 𝕄, ρ.Fixes D ∧ σ '' (τ '' E) = ρ '' E :=
    ⟨σ.comp τ, hσD.comp hτ, (Equiv.image_comp σ τ E).symm⟩
  generalize σ '' (τ '' E) = E' at *
  generalize σ '' G = G' at *
  have := hE'.to_subtype
  have hAG : L.ForkIndep C A G' := by indep only [hAD, h₁, h₄, hCD, hDG]
  have hBG : L.ForkIndep C B G' := by indep only [hBD, h₁, h₄, hCD, hDG]
  have hBEE : L.ForkIndep G' B (E ∪ E') := by indep only [hBE, h₁, h₄, hDG]
  have hAE' : ¬ L.ForkIndep G' A E := fun h' => hAE (by indep only [h', h₁, h₄, hDG])
  by_cases h₅ : L.ForkIndep G' A E'
  · -- the pair of `G' ∪ E'` and `E` is smaller
    have h₆ : L.ForkIndep C A (G' ∪ E') := by indep only [hAG, h₅, hCD, hDG]
    have h₇ : L.ForkIndep C B (G' ∪ E') := by indep only [hBG, hBEE, hCD, hDG]
    have h₈ : L.ForkIndep (G' ∪ E') B E := by indep only [hBEE]
    have h₉ : ¬ L.ForkIndep (G' ∪ E') A E := fun h' => hAE' (by indep only [h', h₅])
    exact hmin ⟨(E, G' ∪ E'), hE⟩ ⟨inferInstance, (hCD.trans hDG).trans subset_union_left, h₆, h₇,
      h₈, h₉⟩ ⟨hDG.trans subset_union_left, ⟨.refl L 𝕄, .refl D,
        (Equiv.Fixes.refl E).image_eq.symm⟩, fun h' : L.ForkIndep D E (G' ∪ E') =>
          h₃ (by indep only [h', hDG])⟩
  · -- the pair of `G'` and `E'` is smaller
    exact hmin ⟨(E', G'), hE'⟩ ⟨inferInstance, hCD.trans hDG, hAG, hBG,
      hBEE.mono_right subset_union_right, h₅⟩ ⟨hDG, hστ, h₂⟩

/-- One half of the decomposition: there are a small set `C ⊇ B` that is independent from `A` over
`B`, and a finite independent family of finite sets with regular types over `C` whose union
dominates `A` over `C`. All members of the family depend on `A`. -/
theorem exists_isRegularSet_dominates_left [IsSupersimpleIn L 𝕄] [SmallerThan κ B]
    (hA : A.Finite) :
    ∃ (C : Set 𝕄) (n : ℕ) (b : Fin n → Set 𝕄), SmallerThan κ C ∧ B ⊆ C ∧ L.ForkIndep B A C ∧
      (∀ i, (b i).Finite) ∧ L.IndepFam C b ∧ (∀ i, L.IsRegularSet κ C (b i)) ∧
      (∀ i, ¬ L.ForkIndep C (b i) A) ∧ L.Dominates C (⋃ i, b i) A := by
  have := hA.to_subtype
  -- we choose `C` and `b` such that the type of `A` over `C ∪ ⋃ i, b i` has no forking extension of
  -- this kind
  let P : Set {p : Set 𝕄 × Set 𝕄 // p.1.Finite} := {p | A = p.1.1 ∧
    ∃ (C : Set 𝕄) (n : ℕ) (b : Fin n → Set 𝕄), p.1.2 = C ∪ ⋃ i, b i ∧ SmallerThan κ C ∧ B ⊆ C ∧
      L.ForkIndep B A C ∧ (∀ i, (b i).Finite) ∧ L.IndepFam C b ∧
      (∀ i, L.IsRegularSet κ C (b i)) ∧ ∀ i, ¬ L.ForkIndep C (b i) A}
  have hP : P.Nonempty := by
    refine ⟨⟨(A, B ∪ ⋃ i : Fin 0, ∅), hA⟩, rfl, B, 0, fun _ => ∅, rfl, inferInstance, Subset.rfl,
      (forkIndep_of_subset Subset.rfl A).symm, fun i => i.elim0, fun s t _ => ?_, fun i => i.elim0,
      fun i => i.elim0⟩
    exact forkIndep_of_subset (iUnion₂_subset fun i => i.elim0) _
  obtain ⟨⟨⟨A', X⟩, hA'⟩, ⟨rfl, C, n, b, rfl, hC, hBC, hAC, hb, hind, hreg, hdep⟩, hmin⟩ :=
    (IsSupersimpleIn.wellFounded_forkExt (L := L) (𝕄 := 𝕄)).has_min P hP
  refine ⟨C, n, b, hC, hBC, hAC, hb, hind, hreg, hdep, ?_⟩
  by_contra h
  have (i : Fin n) := (hb i).to_subtype
  obtain ⟨D, c, hD, hCD, hc, hAD, hbD, hbc, hAc, hcreg⟩ := exists_isRegularSet_of_not_dominates h
  have := hc.to_subtype
  have hbi (i : Fin n) : L.ForkIndep C (b i) D := hbD.mono_left (subset_iUnion b i)
  -- the family with `c` as a new member has the same properties
  have h₁ : ∀ o : Option (Fin n), (o.elim c b).Finite := Option.forall.2 ⟨hc, hb⟩
  have h₂ : L.IndepFam D fun o : Option (Fin n) => o.elim c b := by
    refine IndepFam.option ?_ hbc.symm
    simpa only [union_eq_right.2 hCD] using hind.ascend hbD
  have h₃ : ∀ o : Option (Fin n), L.IsRegularSet κ D (o.elim c b) :=
    Option.forall.2 ⟨hcreg, fun i => (hreg i).of_forkIndep hCD (hbi i)⟩
  have h₄ : ∀ o : Option (Fin n), ¬ L.ForkIndep D (o.elim c b) A := by
    refine Option.forall.2 ⟨fun h' : L.ForkIndep D c A => hAc h'.symm,
      fun i (h' : L.ForkIndep D (b i) A) => hdep i ?_⟩
    have := hbi i
    indep only [h', this, hCD]
  have h₅ : ⋃ i, (finSuccEquiv n i).elim c b = c ∪ ⋃ i, b i := by
    rw [(finSuccEquiv n).surjective.iUnion_comp fun o : Option (Fin n) => o.elim c b,
      iUnion_option]
    rfl
  have h₆ : C ∪ ⋃ i, b i ⊆ D ∪ (c ∪ ⋃ i, b i) := union_subset_union hCD subset_union_right
  have h₇ : ¬ L.ForkIndep (C ∪ ⋃ i, b i) A (D ∪ (c ∪ ⋃ i, b i)) := fun h' =>
    hAc (by indep only [h', hbc, hCD])
  rw [← h₅] at h₆ h₇
  exact hmin ⟨(A, D ∪ ⋃ i, (finSuccEquiv n i).elim c b), hA⟩ ⟨rfl, D, n + 1, _, rfl, hD,
    hBC.trans hCD, by indep only [hAC, hAD, hBC, hCD], fun i => h₁ _,
    h₂.comp_injective (finSuccEquiv n).injective, fun i => h₃ _, fun i => h₄ _⟩
    ⟨h₆, ⟨.refl L 𝕄, .refl _, (Equiv.Fixes.refl A).image_eq.symm⟩, h₇⟩

/-- **Decomposition.** For every finite set `A` and every small set `B` there are a small model
`C ⊇ B` that is independent from `A` over `B`, and finitely many finite sets `bᵢ` that are
independent over `C` and have regular types over `C`, such that `A` and the union of the `bᵢ`
dominate each other over `C`. -/
theorem exists_isRegularSet_dominates [IsSupersimpleIn L 𝕄] [SmallerThan κ B] (hA : A.Finite) :
    ∃ (C : Set 𝕄) (n : ℕ) (b : Fin n → Set 𝕄), IsModelSet L C ∧ SmallerThan κ C ∧ B ⊆ C ∧
      L.ForkIndep B A C ∧ (∀ i, (b i).Finite) ∧ L.IndepFam C b ∧
      (∀ i, L.IsRegularSet κ C (b i)) ∧ L.Dominates C A (⋃ i, b i) ∧
      L.Dominates C (⋃ i, b i) A := by
  have := hA.to_subtype
  obtain ⟨D, n, b, hD, hBD, hAD, hb, hind, hreg, hdep, hdom⟩ :=
    exists_isRegularSet_dominates_left (L := L) (κ := κ) (B := B) hA
  have (i : Fin n) := (hb i).to_subtype
  -- `A` dominates the union of the `bᵢ`
  have hdom' : L.Dominates D A (⋃ i, b i) := by
    intro E hE
    refine .of_forall_finite_right fun E₀ hE₀ hfin => ?_
    have := hfin.to_subtype
    replace hE : L.ForkIndep D A E₀ := hE.mono_right hE₀
    -- a copy of the family over `D ∪ A` that is independent from `E₀`
    obtain ⟨σ, hσ, h⟩ := exists_fixes_forkIndep L (D ∪ A) (⋃ i, b i) E₀
    have hσD : σ.Fixes D := hσ.mono subset_union_left
    have h₁ : L.Dominates D (σ '' ⋃ i, b i) A := by
      simpa only [hσ.image_eq_of_subset subset_union_right] using hdom.image hσD
    have h₂ : L.Dominates D (σ '' ⋃ i, b i) (⋃ i, b i) := by
      rw [image_iUnion] at h₁ ⊢
      exact ((hind.image hσD).dominates_of_isRegularSet hind (fun i => (hreg i).image hσD) hreg
        fun i h' => hdep i (h₁ _ h'.symm).symm).1
    exact h₂ _ (by indep only [h, hE])
  -- we pass to a small model
  obtain ⟨C, hC, hC', hDC, hCAb⟩ := exists_isModelSet_forkIndep L D (A ∪ ⋃ i, b i)
  have hAC : L.ForkIndep D A C := by indep only [hCAb]
  have hbC : L.ForkIndep D (⋃ i, b i) C := by indep only [hCAb]
  refine ⟨C, n, b, hC, hC', hBD.trans hDC, by indep only [hAD, hAC, hBD, hDC], hb, ?_,
    fun i => (hreg i).of_forkIndep hDC (hbC.mono_left (subset_iUnion b i)),
    hdom'.mono_base hDC hAC, hdom.mono_base hDC hbC⟩
  simpa only [union_eq_right.2 hDC] using hind.ascend hbC

end FirstOrder.Language
