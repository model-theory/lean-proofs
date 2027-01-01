module

public import Mathlib.GroupTheory.PresentedGroup
public import Formalized.Common.AutomorphismFamily
public import Formalized.Common.Supersimple
public import Formalized.P0079.PresentationStep
import Formalized.P0079.PresentationNotSupersimple
import Formalized.P0079.PresentationSupersimple

/-!
# P0079: families of automorphisms

Let `T = P0079.sympTheory` be the theory of all infinite symplectic spaces over the field with two
elements. This file is about models of `T` with a family of automorphisms `σᵢ`, for `i` in a set
`I`, that satisfy a set `R` of relations (`FirstOrder.Language.Theory.withAuts`). Let `G` be the
group with the generators `I` and the relations `R` (`P0079.RelGroup`). Then the models are the
infinite nondegenerate spaces with an action of `G` by isometries (`P0079.Presentation.family`). So
the general results of `Formalized.P0079.PresentationCompanion`,
`Formalized.P0079.PresentationSimple`, `Formalized.P0079.PresentationSupersimple` and
`Formalized.P0079.PresentationNotSupersimple` can be applied. There are two special cases.

* `P0079.exists_companion_withCommAuts`: the theory of all models of `T` with commuting
  automorphisms `σᵢ`, for `i ∈ I`, has a model companion. It is complete, simple and not stable, and
  it is supersimple if and only if `I` is empty.
* `P0079.exists_companion_withAction`: for every group `Γ` the theory of all models of `T` with an
  action of `Γ` by automorphisms has a model companion. It is complete, simple and not stable. It is
  supersimple if `Γ` is trivial, and it is not supersimple if there is a homomorphism from `Γ` onto
  the group of integers.
-/

@[expose] public noncomputable section

namespace P0079

open FirstOrder Language Structure MonoidAlgebra FormAction Theory

variable {I : Type}

/-- The group with the generators `I` and the relations `R`. A relation is a pair of words. -/
abbrev RelGroup (R : Set (List I × List I)) : Type :=
  PresentedGroup ((fun r => (r.1.map FreeGroup.of).prod * (r.2.map FreeGroup.of).prod⁻¹) '' R)

variable {R : Set (List I × List I)}

namespace RelGroup

/-- The relations are true in the group. -/
theorem prod_map_of {r : List I × List I} (hr : r ∈ R) :
    (r.1.map PresentedGroup.of).prod = ((r.2.map PresentedGroup.of).prod : RelGroup R) := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels :=
    (fun r => (r.1.map FreeGroup.of).prod * (r.2.map FreeGroup.of).prod⁻¹) '' R)
    (Set.mem_image_of_mem _ hr)
  rwa [map_list_prod, map_list_prod, List.map_map, List.map_map] at h

/-- Elements of a group that satisfy the relations give a homomorphism. -/
theorem exists_hom {H : Type*} [Group H] (u : I → H)
    (hu : ∀ r ∈ R, (r.1.map u).prod = (r.2.map u).prod) :
    ∃ φ : RelGroup R →* H, ∀ i, φ (PresentedGroup.of i) = u i := by
  refine ⟨PresentedGroup.toGroup (f := u) ?_, fun i => PresentedGroup.toGroup.of _⟩
  rintro _ ⟨r, hr, rfl⟩
  have key (w : List I) : FreeGroup.lift u (w.map FreeGroup.of).prod = (w.map u).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => FreeGroup.lift_apply_of)
  rw [map_mul, map_inv, key, key, hu r hr, mul_inv_cancel]

end RelGroup

/-! ### Isometries that satisfy the relations -/

section Spaces

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The group of all linear automorphisms that preserve a bilinear form. -/
def isometries (B : V →ₗ[k] V →ₗ[k] k) : Subgroup (V ≃ₗ[k] V) where
  carrier := {u | ∀ v w, B (u v) (u w) = B v w}
  mul_mem' hu hu' v w := (hu _ _).trans (hu' v w)
  one_mem' _ _ := rfl
  inv_mem' {u} hu v w := by simpa using (hu (u.symm v) (u.symm w)).symm

theorem isometries_prod_apply {B : V →ₗ[k] V →ₗ[k] k} (u : I → isometries B) (r : List I) (v : V) :
    ((r.map u).prod : V ≃ₗ[k] V) v = r.foldr (fun i => (u i : V ≃ₗ[k] V)) v := by
  induction r with
  | nil => rfl
  | cons i r ih => exact congrArg (u i : V ≃ₗ[k] V) ih

/-- Isometries `uᵢ` that satisfy the relations give an action of the group with these relations. -/
theorem exists_formAction {B : V →ₗ[k] V →ₗ[k] k} (hB : ∀ v, B v v = 0) (u : I → V ≃ₗ[k] V)
    (hu : ∀ i v w, B (u i v) (u i w) = B v w)
    (hR : ∀ r ∈ R, ∀ v, r.1.foldr (fun i => u i) v = r.2.foldr (fun i => u i) v) :
    ∃ F : FormAction (RelGroup R) V, F.B = B ∧ ∀ i v, F.ρ (PresentedGroup.of i) v = u i v := by
  let u' : I → isometries B := fun i => ⟨u i, hu i⟩
  obtain ⟨φ, hφ⟩ := RelGroup.exists_hom (R := R) u' fun r hr =>
    Subtype.ext <| LinearEquiv.ext fun v => by
      rw [isometries_prod_apply, isometries_prod_apply]
      exact hR r hr v
  refine ⟨⟨B, LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((isometries B).subtype.comp φ), hB, fun g => (φ g).2⟩, rfl, fun i v => ?_⟩
  exact congrArg (fun a : isometries B => (a : V ≃ₗ[k] V) v) (hφ i)

theorem foldr_ρ (F : FormAction (RelGroup R) V) (r : List I) (v : V) :
    r.foldr (fun i => F.ρ (PresentedGroup.of i)) v = F.ρ (r.map PresentedGroup.of).prod v := by
  induction r with
  | nil => simp
  | cons i r ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp]

/-- In a symplectic space with an action of the group with the relations `R`, the generators are
automorphisms of the structure that satisfy the relations. -/
theorem exists_equiv_family [sympLanguage.Structure V] {F : FormAction (RelGroup R) V}
    (hF : P0079.Represents F.B) : ∃ σ : I → (V ≃[sympLanguage] V),
      (∀ i v, σ i v = F.ρ (PresentedGroup.of i) v) ∧
        ∀ r ∈ R, ∀ v, r.1.foldr (fun i => σ i) v = r.2.foldr (fun i => σ i) v := by
  have hF' : (Signature.base Unit).Represents (.ofForm Unit F.B F.alt) :=
    Signature.represents_base_iff.2 hF
  choose σ hσ using fun i : I => hF'.exists_equiv
    (u := .ofBijective _ (F.ρ.apply_bijective (PresentedGroup.of i)))
    ⟨(F.ρ.apply_bijective _).injective, F.isometry _, fun _ _ => rfl⟩
  have hσ' : (fun i => ⇑(σ i)) = fun i => ⇑(F.ρ (PresentedGroup.of i)) := funext₂ hσ
  refine ⟨σ, hσ, fun r hr v => ?_⟩
  rw [hσ', foldr_ρ, foldr_ρ, RelGroup.prod_map_of hr]

end Spaces

/-! ### The signature and the presentation -/

/-- The signature of symplectic spaces with function symbols for the generators of the group with
the relations `R`. -/
def Signature.family (R : Set (List I × List I)) :
    Signature (RelGroup R) (sympLanguage.withAuts I) where
  zero := Sum.inl zeroFunc
  add := Sum.inl addFunc
  one := Sum.inl oneRel
  Gen := I
  aut := autsSymbol
  gen := PresentedGroup.of
  closure_range_gen := PresentedGroup.closure_range_of _
  function_cases := fun {P} h₀ h₁ h₂ => by
    rintro n (f | f)
    · cases f
      exacts [h₀, h₁]
    · cases f
      exact h₂ _
  relation_cases := fun {P} h => by
    rintro n (r | r)
    · cases r
      exact h
    · exact r.elim

theorem Signature.represents_family_iff {V : Type*} [AddCommGroup V] [Module k V]
    [sympLanguage.Structure V] [(sympLanguage.withAuts I).Structure V]
    [(LHom.sumInl : sympLanguage →ᴸ sympLanguage.withAuts I).IsExpansionOn V]
    {F : FormAction (RelGroup R) V} : (Signature.family R).Represents F ↔
      P0079.Represents F.B ∧
        ∀ i, ∀ v : V, autsFun sympLanguage i v = F.ρ (PresentedGroup.of i) v := by
  have hf : ∀ {n} (f : sympLanguage.Functions n) (x : Fin n → V),
      funMap (L := sympLanguage.withAuts I) (Sum.inl f) x = funMap f x := fun f x =>
    LHom.map_onFunction (LHom.sumInl : sympLanguage →ᴸ sympLanguage.withAuts I) f x
  have hr : ∀ {n} (r : sympLanguage.Relations n) (x : Fin n → V),
      RelMap (L := sympLanguage.withAuts I) (Sum.inl r) x ↔ RelMap r x := fun r x =>
    iff_of_eq (LHom.map_onRelation (LHom.sumInl : sympLanguage →ᴸ sympLanguage.withAuts I) r x)
  constructor
  · intro h
    exact ⟨⟨fun x => (hf _ x).symm.trans (h.funMap_zero x),
      fun x => (hf _ x).symm.trans (h.funMap_add x),
      fun x => (hr _ x).symm.trans (h.relMap_one x)⟩, fun i v => h.funMap_aut i ![v]⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun x => (hf _ x).trans (h.funMap_zero x), fun x => (hf _ x).trans (h.funMap_add x),
      fun i x => ?_, fun x => (hr _ x).trans (h.relMap_one x)⟩
    obtain ⟨v, rfl⟩ : ∃ v, x = ![v] := ⟨x 0, List.ofFn_inj.1 rfl⟩
    exact h' i v

/-- **Families of automorphisms.** The models of the theory of all infinite symplectic spaces with
automorphisms `σᵢ` that satisfy the relations in `R` are the infinite nondegenerate spaces with an
action of the group with these relations. -/
def Presentation.family (R : Set (List I × List I)) :
    Presentation (RelGroup R) (sympLanguage.withAuts I) where
  toSignature := .family R
  T := sympTheory.withAuts R
  model_iff := fun {M} _ => by
    let _ : sympLanguage.Structure M :=
      (LHom.sumInl : sympLanguage →ᴸ sympLanguage.withAuts I).reduct M
    rw [Theory.model_withAuts_iff, model_sympTheory_iff]
    constructor
    · rintro ⟨⟨_, _, B, hB, h₀, h₁, h⟩, σ, hσ, hR⟩
      have hB' : (Signature.base Unit).Represents (.ofForm Unit B h₀) :=
        Signature.represents_base_iff.2 hB
      choose u hu hu' using fun i => hB'.exists_linearEquiv (σ i)
      have hσu : (fun i => ⇑(σ i)) = fun i => ⇑(u i) := (funext₂ hu).symm
      obtain ⟨F, rfl, hF⟩ := exists_formAction (R := R) h₀ u (fun i => (hu' i).map_form)
        fun r hr v => by simpa only [hσu] using hR r hr v
      exact ⟨_, _, F, Signature.represents_family_iff.2
        ⟨hB, fun i v => by rw [hσ, ← hu, hF]⟩, h₁, h⟩
    · rintro ⟨_, _, F, hF, h₁, h⟩
      obtain ⟨hB, hF'⟩ := Signature.represents_family_iff.1 hF
      obtain ⟨σ, hσ, hR⟩ := exists_equiv_family hB
      exact ⟨⟨_, _, F.B, hB, F.alt, h₁, h⟩, σ, fun i x => (hF' i x).trans (hσ i x).symm, hR⟩
  exists_represents := fun {V} _ _ F => by
    let _ := sympStructure F.B
    obtain ⟨σ, hσ, -⟩ := exists_equiv_family (represents_sympStructure F.B)
    let _ := withAutsStructure σ
    have := withAutsStructure_isExpansionOn σ
    exact ⟨_, Signature.represents_family_iff.2 ⟨represents_sympStructure F.B, hσ⟩⟩

/-! ### The model companions -/

/-- The group is trivial if all generators are trivial. -/
theorem RelGroup.subsingleton (h : ∀ i, (PresentedGroup.of i : RelGroup R) = 1) :
    Subsingleton (RelGroup R) := by
  have : MonoidHom.id (RelGroup R) = 1 := PresentedGroup.ext h
  exact ⟨fun a b => (DFunLike.congr_fun this a).trans (DFunLike.congr_fun this b).symm⟩

/-- **Families of automorphisms with relations.** Let `R` be any set of relations between symbols
`σᵢ`, for `i ∈ I`. The theory of all infinite symplectic spaces with automorphisms `σᵢ` that satisfy
these relations has a model companion. It is complete, simple and not stable. -/
theorem exists_companion_withAuts (R : Set (List I × List I)) :
    ∃ S : (sympLanguage.withAuts I).Theory, S.IsModelCompanion (sympTheory.withAuts R) ∧
      S.IsComplete ∧ S.IsSimple ∧ ¬ S.IsStable :=
  ⟨(Presentation.family R).companion, (Presentation.family R).isModelCompanion_companion,
    (Presentation.family R).isComplete_companion, (Presentation.family R).isSimple_companion,
    (Presentation.family R).not_isStable_companion⟩

/-- **Commuting automorphisms.** The theory of all infinite symplectic spaces with commuting
automorphisms `σᵢ`, for `i ∈ I`, has a model companion. It is complete, simple and not stable, and
it is supersimple if and only if `I` is empty. -/
theorem exists_companion_withCommAuts (I : Type) :
    ∃ S : (sympLanguage.withAuts I).Theory, S.IsModelCompanion (sympTheory.withCommAuts I) ∧
      S.IsComplete ∧ S.IsSimple ∧ ¬ S.IsStable ∧ (S.IsSupersimple ↔ IsEmpty I) := by
  let 𝒮 := Presentation.family (Set.range fun p : I × I => ([p.1, p.2], [p.2, p.1]))
  refine ⟨𝒮.companion, 𝒮.isModelCompanion_companion, 𝒮.isComplete_companion, 𝒮.isSimple_companion,
    𝒮.not_isStable_companion, fun h => not_nonempty_iff.1 ?_, fun _ => ?_⟩
  · rintro ⟨i⟩
    obtain ⟨χ, hχ⟩ := RelGroup.exists_hom (R := Set.range fun p : I × I => ([p.1, p.2], [p.2, p.1]))
      (fun _ => Multiplicative.ofAdd (1 : ℤ)) (Set.forall_mem_range.2 fun _ => rfl)
    exact 𝒮.not_isSupersimple_companion (hχ i) h
  · have := RelGroup.subsingleton
      (R := Set.range fun p : I × I => ([p.1, p.2], [p.2, p.1])) isEmptyElim
    exact 𝒮.isSupersimple_companion

/-- **Actions of a group.** For every group `Γ` the theory of all infinite symplectic spaces with an
action of `Γ` by automorphisms has a model companion. It is complete, simple and not stable. It is
supersimple if `Γ` is trivial, and it is not supersimple if there is a homomorphism from `Γ` onto
the group of integers. -/
theorem exists_companion_withAction (Γ : Type) [Group Γ] :
    ∃ S : (sympLanguage.withAuts Γ).Theory, S.IsModelCompanion (sympTheory.withAction Γ) ∧
      S.IsComplete ∧ S.IsSimple ∧ ¬ S.IsStable ∧ (Subsingleton Γ → S.IsSupersimple) ∧
      ((∃ χ : Γ →* Multiplicative ℤ, Function.Surjective χ) → ¬ S.IsSupersimple) := by
  let 𝒮 := Presentation.family (Set.range fun p : Γ × Γ => ([p.1, p.2], [p.1 * p.2]))
  refine ⟨𝒮.companion, 𝒮.isModelCompanion_companion, 𝒮.isComplete_companion, 𝒮.isSimple_companion,
    𝒮.not_isStable_companion, fun _ => ?_, fun ⟨χ, hχ⟩ => ?_⟩
  · have := RelGroup.subsingleton
      (R := Set.range fun p : Γ × Γ => ([p.1, p.2], [p.1 * p.2])) fun g => by
        have := RelGroup.prod_map_of
          (R := Set.range fun p : Γ × Γ => ([p.1, p.2], [p.1 * p.2])) ⟨(g, 1), rfl⟩
        rw [Subsingleton.elim g 1] at this ⊢
        simpa using this
    exact 𝒮.isSupersimple_companion
  · obtain ⟨t, ht⟩ := hχ (.ofAdd 1)
    obtain ⟨χ', hχ'⟩ := RelGroup.exists_hom
      (R := Set.range fun p : Γ × Γ => ([p.1, p.2], [p.1 * p.2])) χ
      (Set.forall_mem_range.2 fun p => by simp)
    exact 𝒮.not_isSupersimple_companion ((hχ' t).trans ht)

end P0079
