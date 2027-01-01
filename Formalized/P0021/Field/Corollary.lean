module

public import Formalized.P0021.Field.Defs
public import Formalized.P0021.Field.OneBased
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Formalized.P0021.Field.Induced
import Formalized.P0021.Field.QuotientTransfer
import Formalized.P0021.Field.Residues
import Formalized.P0021.Field.SortIsomorphism
import Formalized.P0021.Field.StronglyMinimalSets

/-!
# Structures that are not 1-based

Let `N` be a structure that is interpretable in an algebraically closed valued field `K`. Suppose
that `N` is not 1-based: in an elementary extension of `N` there is a strongly minimal set, possibly
a quotient, that is not locally modular with its induced structure. Here we prove Corollary 1.3 of
the paper on P0021 (`P0021.exists_field_of_not_oneBased`): an infinite field is interpretable in
`N` that is isomorphic to `K` or to the residue field by an isomorphism that is definable in `K`.

The paper states the corollary for structures of finite Morley rank. This hypothesis is not needed.
It is also not needed that the strongly minimal set carries all of its induced structure
(`P0021.exists_field_of_stronglyMinimal`).

*Proof.* By `P0021.exists_stronglyMinimal_of_extension` we may assume that the strongly minimal set
is definable in the structure `N₂` that is given by the same formulas as `N` in an elementary
extension `K₁` of `K`. With its induced structure it is interpretable in `K₁`. By Theorem 1.2 (ii)
(`P0021.exists_interpRing_of_sort`) the field `K₁` or its residue field is interpretable in this
structure, and hence in `N₂`, by a map that is definable in `K₁`. This is transferred to `N` and `K`
(`P0021.SameDefinition.exists_interpRing`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u v w w₁ u' v' w' u₂ v₂ w₂

namespace P0021

variable {K : Type u} [Field K] [IsAlgClosed K] (V : ValuationSubring K) {L : Language.{u', v'}}
  {N : Type w} [L.Structure N]

/-- **Strongly minimal sets in elementary extensions.** Let `N` be a structure that is interpreted
in the algebraically closed valued field `K`. Suppose that a strongly minimal structure `S` that is
not locally modular is interpreted in an elementary extension `N₁` of `N`. Then an infinite field is
interpretable in `N` that is isomorphic to `K` or to the residue field, by an isomorphism that is
definable in the valued field `K`. -/
theorem exists_field_of_stronglyMinimal (hV : V ≠ ⊤)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L N) {N₁ : Type w₁}
    [L.Structure N₁] (j₁ : N ↪ₑ[L] N₁) {L' : Language.{u₂, v₂}} {S : Type w₂} [L'.Structure S]
    (Q : Trichotomy.InducedReduct L N₁ L' S) (hS : L'.IsStronglyMinimal S)
    (hlm : ¬ Trichotomy.IsLocallyModular L' S) :
    ∃ (F : Type w) (_ : Field F) (_ : Infinite F) (D : Trichotomy.InterpRing L N F),
      (∃ e : F ≃+* K, IsDefinableToField V I D e) ∨
        ∃ e : F ≃+* IsLocalRing.ResidueField V, IsDefinableToResidueField V I D e := by
  let _ : ValuedField K := ⟨V, hV⟩
  obtain ⟨K₁, _, _, _, j, N₂, _, C₁, p₁, S₂, _, Q₂, hadd, hmul, hO, h, hS₂, hlm₂⟩ :=
    exists_stronglyMinimal_of_extension I j₁ Q hS hlm
  have _ : Infinite S₂ := hS₂.1
  -- the set `S₂` as a sort of `K₁`
  let := interpPlotSpace (compReduct h.inducedReduct Q₂)
  have := interp_isSort (compReduct h.inducedReduct Q₂)
  have _ : IsInduced K₁ (definableRel L' S) S₂ :=
    ⟨fun hX => defSet_of_definable (compReduct h.inducedReduct Q₂) hX⟩
  have hlang {α : Type} [Finite α] {X : Set (α → N)}
      (hX : (univ : Set N).Definable (formulaLang L) X) : (univ : Set N).Definable L X :=
    isDefinableSetOver_iff_definable.1
      (isDefinableSetOver_formulaLang_iff.1 (isDefinableSetOver_iff_definable.2 hX))
  obtain ⟨n, emb, D, -, -, hD⟩ | ⟨n, emb, D, -, -, hD⟩ :=
    exists_interpRing_of_sort (K := K₁) hS₂ hlm₂
  · -- the field is isomorphic to `K₁`
    obtain ⟨D₀, hD₀⟩ := h.exists_interpRing Q₂ D hD (f := ringHomOfElementary j hadd hmul)
      j.injective (isCompatible_field j hadd hmul) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)
    obtain ⟨F, _, ⟨e⟩⟩ := exists_ringEquiv_of_interpRing D₀
    have _ : Infinite K := IsAlgClosed.instInfinite
    refine ⟨F, _, .of_injective e.symm e.symm.injective,
      mapRing (changeLanguage hlang D₀) e.symm, .inl ⟨e, ?_⟩⟩
    refine definableOver_iff_definable.1 ((congrArg Def[K] (funext fun z => propext ?_)).mp
      (hD₀.comp (g := fun z : (Fin D₀.n × Fin I.n) ⊕ Fin 1 → K =>
        (fun i l => z (.inl (i, l)), fun _ => z (.inr 0))) (by fun_prop)))
    refine (exists_represents_iff V I (changeLanguage hlang D₀) e (z ∘ .inl)
      fun t => z (.inr 0) = t).symm.trans (exists_congr fun x => and_congr_right fun _ => eq_comm)
  · -- the field is isomorphic to the residue field of `K₁`
    obtain ⟨f, hf⟩ := exists_isCompatible_residue hadd hmul hO
    obtain ⟨D₀, hD₀⟩ := h.exists_interpRing Q₂ D hD (f := f) f.injective hf def_residueRep
      (definableOver_residueRep_eq _) (definableOver_residueRep_add _)
        (definableOver_residueRep_mul _)
    obtain ⟨F, _, ⟨e⟩⟩ := exists_ringEquiv_of_interpRing D₀
    have _ : Infinite (k K) := IsAlgClosed.instInfinite
    refine ⟨F, _, .of_injective e.symm e.symm.injective,
      mapRing (changeLanguage hlang D₀) e.symm, .inr ⟨e, ?_⟩⟩
    refine definableOver_iff_definable.1 ((congrArg Def[K] (funext fun z => propext ?_)).mp
      (hD₀.comp (g := fun z : (Fin D₀.n × Fin I.n) ⊕ Fin 1 → K =>
        (fun i l => z (.inl (i, l)), fun _ => z (.inr 0))) (by fun_prop)))
    exact (exists_represents_iff V I (changeLanguage hlang D₀) e (z ∘ .inl)
      fun t => ResidueRep K t fun _ => z (.inr 0)).symm.trans
        (exists_congr fun x => and_congr_right fun _ => residueRep_iff)

/-- **Corollary 1.3 of the paper.** Let `N` be a structure that is interpreted in the algebraically
closed valued field `K` and that is not 1-based (`P0021.OneBased`). Then an infinite field is
interpretable in `N` that is isomorphic to `K` or to the residue field, by an isomorphism that is
definable in the valued field `K`.

The paper states this for structures of finite Morley rank, because it defines 1-based structures
only for them. This hypothesis is not needed. -/
theorem exists_field_of_not_oneBased (hV : V ≠ ⊤)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L N)
    (hN : ¬ OneBased.{u', v', w, w₁, u₂, v₂, w₂} L N) :
    ∃ (F : Type w) (_ : Field F) (_ : Infinite F) (D : Trichotomy.InterpRing L N F),
      (∃ e : F ≃+* K, IsDefinableToField V I D e) ∨
        ∃ e : F ≃+* IsLocalRing.ResidueField V, IsDefinableToResidueField V I D e := by
  simp only [OneBased, not_forall] at hN
  obtain ⟨N₁, _, ⟨j₁⟩, L', S, _, Q, -, hS, hlm⟩ := hN
  exact exists_field_of_stronglyMinimal V hV I j₁ Q hS hlm

end P0021
