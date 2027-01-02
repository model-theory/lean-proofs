module

public import Formalized.Common.Trichotomy.Defs
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Formalized.P0010.Examples
import Formalized.P0010.General.DefinableField.Descent
import Formalized.P0010.General.DefinableField.Interpretation
import Formalized.P0010.Setup.Extension

/-!
# Algebraically closed fields that are interpretable in an o-minimal field

Let `R` be an o-minimal expansion of an ordered field. We show that every algebraically closed field
that is interpretable in `R` is isomorphic to `R[i]`, by an isomorphism that is definable in `R`
(`P0010.exists_ringEquiv_of_isAlgClosed`). The same is true for an algebraically closed field that
is interpretable in a structure `M` that is interpreted in `R`
(`P0010.exists_ringEquiv_of_isAlgClosed_of_inducedReduct`). This is the second part of
Corollary 1.3(i) of the paper.

This is a special case of a theorem of M. Otero, Y. Peterzil and A. Pillay, *On groups and rings
definable in o-minimal expansions of real closed fields*, Bull. London Math. Soc. 28 (1996), 7–14,
Theorem 1.1: an infinite field that is definable in `R` is definably isomorphic to `R` or to `R[i]`.

An algebraically closed field is strongly minimal as a structure for the language of rings. So it
has an elementary extension as in `P0010.Extension`, and the theorem follows from
`P0010.Extension.exists_ringEquiv`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy

universe u v u' v' w w' w''

namespace P0010

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] [L.IsOMinimal R] {F : Type w''} [Field F] [IsAlgClosed F]

attribute [local instance] Ring.compatibleRingOfRing in
/-- The theorem for an algebraically closed field that is interpreted in `R` as a structure for the
language of rings. -/
private theorem exists_ringEquiv_of_inducedReduct
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (I : InducedReduct L R Language.ring F) :
    ∃ θ : F ≃+* QuadraticAlgebra R (-1) 0, (univ : Set R).Definable L
      {z : Fin I.n ⊕ Fin 2 → R | z ∘ Sum.inl ∈ I.carrier ∧
        θ (I.proj (z ∘ Sum.inl)) = ⟨z (.inr 0), z (.inr 1)⟩} := by
  obtain ⟨X⟩ := exists_extension hlt hadd hmul (isStronglyMinimal_of_isAlgClosed F) I
  have hop (t : Language.ring.Term (Fin 2)) :
      Language.ring.DefinableOver (univ : Set F) fun v : Fin 2 → F => t.realize v := by
    refine .of_graph ?_
    have h := definable_realize_eq (M := F) (L := Language.ring)
      (t.relabel (Sum.inl : Fin 2 → Fin 2 ⊕ Unit)) (.var (.inr ()))
    refine (congrArg (Language.ring.DefinableOver (univ : Set F)) (funext fun p => ?_)).mp
      (DefinableOver.comp (isDefinableSetOver_iff_definable.2 h)
        (g := fun p : (Fin 2 → F) × F => Sum.elim p.1 fun _ => p.2) (by fun_prop))
    simp [Term.realize_relabel]
  obtain ⟨θ, hθ⟩ := X.exists_ringEquiv
    ((congrArg (Language.ring.DefinableOver (univ : Set F)) (funext fun v => by simp)).mp
      (hop (.var 0 + .var 1)))
    ((congrArg (Language.ring.DefinableOver (univ : Set F)) (funext fun v => by simp)).mp
      (hop (.var 0 * .var 1)))
    fun x => (IsAlgClosed.isSquare x).imp fun y hy => hy.symm
  exact ⟨θ, isDefinableSetOver_iff_definable.1 hθ⟩

attribute [local instance] Ring.compatibleRingOfRing in
/-- **Algebraically closed fields in an o-minimal field.** Let `R` be an o-minimal expansion of an
ordered field. Every algebraically closed field `F` that is interpretable in `R` is isomorphic to
`R[i]`, by an isomorphism that is definable in `R`: the set of all pairs of a tuple that represents
an element `x` of `F` and of the pair `(a, b)` such that `x` corresponds to `a + b i` is
definable. -/
theorem exists_ringEquiv_of_isAlgClosed
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2}) (D : InterpRing L R F) :
    ∃ θ : F ≃+* QuadraticAlgebra R (-1) 0, (univ : Set R).Definable L
      {z : Fin D.n ⊕ Fin 2 → R | z ∘ Sum.inl ∈ D.carrier ∧
        θ (D.proj (z ∘ Sum.inl)) = ⟨z (.inr 0), z (.inr 1)⟩} :=
  exists_ringEquiv_of_inducedReduct hlt hadd hmul D.toInducedReduct

attribute [local instance] Ring.compatibleRingOfRing in
/-- **Algebraically closed fields in a structure that is interpreted in an o-minimal field.** Let
`R` be an o-minimal expansion of an ordered field, and let `M` be a structure that is interpreted
in `R`. Every algebraically closed field `F` that is interpretable in `M` is isomorphic to `R[i]`,
by an isomorphism that is definable in `R`: the set of all pairs of a tuple of representatives in
`R` for a tuple in `M` that represents an element `x` of `F`, and of the pair `(a, b)` such that `x`
corresponds to `a + b i`, is definable. -/
theorem exists_ringEquiv_of_isAlgClosed_of_inducedReduct
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] (I : InducedReduct L R L' M)
    (D : InterpRing L' M F) :
    ∃ θ : F ≃+* QuadraticAlgebra R (-1) 0, (univ : Set R).Definable L
      {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        θ (D.proj fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} := by
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_of_inducedReduct hlt hadd hmul (I.trans D.toInducedReduct)
  refine ⟨θ, (congrArg (Definable (univ : Set R) L) (ext fun z => ?_)).mp
    (hθ.preimage_comp (Sum.map finProdFinEquiv.symm id))⟩
  have h (i : Fin D.n) (j : Fin I.n) :
      (z ∘ Sum.map finProdFinEquiv.symm id) (.inl (finProdFinEquiv (i, j))) = z (.inl (i, j)) :=
    congrArg (fun p => z (.inl p)) (finProdFinEquiv.symm_apply_apply (i, j))
  change ((∀ i, (fun j => (z ∘ Sum.map finProdFinEquiv.symm id) (.inl (finProdFinEquiv (i, j)))) ∈
    I.carrier) ∧ (fun i => I.proj fun j => (z ∘ Sum.map finProdFinEquiv.symm id)
      (.inl (finProdFinEquiv (i, j)))) ∈ D.carrier) ∧
        θ (D.proj fun i => I.proj fun j => (z ∘ Sum.map finProdFinEquiv.symm id)
          (.inl (finProdFinEquiv (i, j)))) = ⟨z (.inr 0), z (.inr 1)⟩ ↔ _
  simp only [h, and_assoc]
  rfl

end P0010
