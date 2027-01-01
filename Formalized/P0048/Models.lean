module

public import Formalized.P0048.ElementaryExtension
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Algebra.Field.Basic

/-!
# P0048: models of the elementary diagram of a field

Let `K` be a field. We consider the language of rings with constants for the elements of `K`. The
models of the complete theory of `K` in this language are the elementary extensions of `K` in the
language of rings (`P0048.exists_isFieldStructure`).

A quantifier-free formula that holds for a tuple in an extension field `U` of `K` is preserved by
all homomorphisms over `K` from sufficiently large subalgebras of `U`
(`P0048.exists_finset_realize_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring

universe u

namespace P0048

/-- The structure on the field `M` for the language of rings with constants for the elements of `K`
is given by the operations of the field `M` and the homomorphism `K → M`. -/
class IsFieldStructure (K M : Type u) [Field K] [Field M] [Algebra K M]
    [Language.ring[[K]].Structure M] : Prop where
  funMap_add (x : Fin 2 → M) :
    Structure.funMap (L := Language.ring[[K]]) (Sum.inl addFunc) x = x 0 + x 1
  funMap_mul (x : Fin 2 → M) :
    Structure.funMap (L := Language.ring[[K]]) (Sum.inl mulFunc) x = x 0 * x 1
  funMap_neg (x : Fin 1 → M) :
    Structure.funMap (L := Language.ring[[K]]) (Sum.inl negFunc) x = -x 0
  funMap_zero (x : Fin 0 → M) :
    Structure.funMap (L := Language.ring[[K]]) (Sum.inl zeroFunc) x = 0
  funMap_one (x : Fin 0 → M) :
    Structure.funMap (L := Language.ring[[K]]) (Sum.inl oneFunc) x = 1
  funMap_con (a : K) (x : Fin 0 → M) :
    Structure.funMap (L := Language.ring[[K]]) (n := 0) (Sum.inr a) x = algebraMap K M a

/-- Every model of the complete theory of `K` with constants for its elements is an elementary
extension of the field `K`. -/
theorem exists_isFieldStructure (K : Type u) [Field K] [CompatibleRing K] (M : Type u)
    [Language.ring[[K]].Structure M] [M ⊨ Language.ring[[K]].completeTheory K] :
    ∃ (_ : Field M) (_ : Algebra K M), IsFieldStructure K M ∧ IsElementaryExtension K M := by
  let : Language.ring.Structure M := (lhomWithConstants Language.ring K).reduct M
  have : (lhomWithConstants Language.ring K).IsExpansionOn M := LHom.isExpansionOn_reduct _ M
  let j : K ↪ₑ[Language.ring] M :=
    ElementaryEmbedding.ofModelsElementaryDiagram Language.ring K M
  have : M ⊨ Theory.field := j.theory_model_iff _ |>.1 inferInstance
  let := Field.fieldOfModelField M
  let := Field.compatibleRingOfModelField M
  let i : K →+* M :=
    { toFun := j
      map_one' := by simpa using j.map_fun (oneFunc : Language.ring.Functions 0) default
      map_mul' := fun a b => by simpa using j.map_fun (mulFunc : Language.ring.Functions 2) ![a, b]
      map_zero' := by simpa using j.map_fun (zeroFunc : Language.ring.Functions 0) default
      map_add' := fun a b => by
        simpa using j.map_fun (addFunc : Language.ring.Functions 2) ![a, b] }
  let := i.toAlgebra
  refine ⟨inferInstance, i.toAlgebra, ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun a x => ?_⟩, inferInstance, inferInstance, j, fun _ => rfl⟩
  · exact Eq.trans (withConstants_funMap_sumInl Language.ring) (CompatibleRing.funMap_add x)
  · exact Eq.trans (withConstants_funMap_sumInl Language.ring) (CompatibleRing.funMap_mul x)
  · exact Eq.trans (withConstants_funMap_sumInl Language.ring) (CompatibleRing.funMap_neg x)
  · exact Eq.trans (withConstants_funMap_sumInl Language.ring) (CompatibleRing.funMap_zero x)
  · exact Eq.trans (withConstants_funMap_sumInl Language.ring) (CompatibleRing.funMap_one x)
  · exact congrArg _ (Subsingleton.elim _ _)

/-- Embeddings of structures are homomorphisms of `K`-algebras. -/
theorem exists_algHom_eq_embedding {K M N : Type u} [Field K] [Field M] [Field N] [Algebra K M]
    [Algebra K N] [Language.ring[[K]].Structure M] [Language.ring[[K]].Structure N]
    [IsFieldStructure K M] [IsFieldStructure K N] (f : M ↪[Language.ring[[K]]] N) :
    ∃ g : M →ₐ[K] N, ∀ x, g x = f x := by
  refine ⟨
    { toFun := f
      map_one' := ?_
      map_mul' := fun a b => ?_
      map_zero' := ?_
      map_add' := fun a b => ?_
      commutes' := fun a => ?_ }, fun x => rfl⟩
  · have h := f.map_fun (Sum.inl oneFunc) (default : Fin 0 → M)
    rwa [IsFieldStructure.funMap_one, IsFieldStructure.funMap_one] at h
  · have h := f.map_fun (Sum.inl mulFunc) ![a, b]
    rwa [IsFieldStructure.funMap_mul, IsFieldStructure.funMap_mul] at h
  · have h := f.map_fun (Sum.inl zeroFunc) (default : Fin 0 → M)
    rwa [IsFieldStructure.funMap_zero, IsFieldStructure.funMap_zero] at h
  · have h := f.map_fun (Sum.inl addFunc) ![a, b]
    rwa [IsFieldStructure.funMap_add, IsFieldStructure.funMap_add] at h
  · have h := f.map_fun (n := 0) (Sum.inr a) (default : Fin 0 → M)
    exact ((congrArg f (IsFieldStructure.funMap_con a _)).symm.trans h).trans
      (IsFieldStructure.funMap_con a _)

/-- Terms are polynomials with coefficients in `K`. -/
theorem exists_realize_term_eq {K : Type u} [Field K] {α : Type*}
    (t : Language.ring[[K]].Term α) : ∃ p : MvPolynomial α K, ∀ (M : Type u) [Field M]
      [Algebra K M] [Language.ring[[K]].Structure M] [IsFieldStructure K M] (v : α → M),
      t.realize v = MvPolynomial.aeval v p := by
  induction t with
  | var a => exact ⟨MvPolynomial.X a, fun M _ _ _ _ v => by simp⟩
  | @func l f ts ih =>
    choose p hp using ih
    rcases f with f | c
    · cases f with
      | add =>
        refine ⟨p 0 + p 1, fun M _ _ _ _ v => ?_⟩
        rw [map_add, ← hp, ← hp]
        exact IsFieldStructure.funMap_add (K := K) _
      | mul =>
        refine ⟨p 0 * p 1, fun M _ _ _ _ v => ?_⟩
        rw [map_mul, ← hp, ← hp]
        exact IsFieldStructure.funMap_mul (K := K) _
      | neg =>
        refine ⟨-p 0, fun M _ _ _ _ v => ?_⟩
        rw [map_neg, ← hp]
        exact IsFieldStructure.funMap_neg (K := K) _
      | zero =>
        refine ⟨0, fun M _ _ _ _ v => ?_⟩
        rw [map_zero]
        exact IsFieldStructure.funMap_zero (K := K) _
      | one =>
        refine ⟨1, fun M _ _ _ _ v => ?_⟩
        rw [map_one]
        exact IsFieldStructure.funMap_one (K := K) _
    · match l, c with
      | 0, a =>
        let a' : K := a
        exact ⟨MvPolynomial.C a', fun M _ _ _ _ v =>
          (IsFieldStructure.funMap_con (K := K) (M := M) a' _).trans
            (MvPolynomial.aeval_C v a').symm⟩
      | n + 1, c => exact (isEmptyElim c)

/-- **Homomorphisms and quantifier-free formulas.** Let a tuple in an extension field `U` of `K` be
given. A homomorphism over `K` from a sufficiently large subalgebra of `U` to an extension field of
`K` preserves and reflects a given quantifier-free formula for this tuple. -/
theorem exists_finset_realize_iff {K : Type u} [Field K] {α : Type*} {n : ℕ}
    {ψ : Language.ring[[K]].BoundedFormula α n} (hψ : ψ.IsQF) {U : Type u} [Field U] [Algebra K U]
    [Language.ring[[K]].Structure U] [IsFieldStructure K U] (v : α → U) (xs : Fin n → U) :
    ∃ S : Finset U, ∀ A : Subalgebra K U, (S : Set U) ⊆ A → ∀ (v' : α → A) (xs' : Fin n → A),
      (∀ i, (v' i : U) = v i) → (∀ i, (xs' i : U) = xs i) →
      ∀ (P : Type u) [Field P] [Algebra K P] [Language.ring[[K]].Structure P]
        [IsFieldStructure K P] (f : A →ₐ[K] P),
        ψ.Realize (fun i => f (v' i)) (fun i => f (xs' i)) ↔ ψ.Realize v xs := by
  classical
  induction hψ with
  | falsum => exact ⟨∅, fun A _ v' xs' _ _ P _ _ _ _ f => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨p₁, hp₁⟩ := exists_realize_term_eq t₁
      obtain ⟨p₂, hp₂⟩ := exists_realize_term_eq t₂
      let d : U := MvPolynomial.aeval (Sum.elim v xs) (p₁ - p₂)
      refine ⟨{d⁻¹}, fun A hA v' xs' hv hxs P _ _ _ _ f => ?_⟩
      let d' : A := MvPolynomial.aeval (Sum.elim v' xs') (p₁ - p₂)
      have hd' : (d' : U) = d := by
        change A.val d' = d
        rw [MvPolynomial.comp_aeval_apply]
        refine congrArg (fun w => MvPolynomial.aeval w (p₁ - p₂)) (funext ?_)
        rintro (i | i)
        · exact hv i
        · exact hxs i
      have hfd : f d' = MvPolynomial.aeval (Sum.elim (fun i => f (v' i)) fun i => f (xs' i))
          (p₁ - p₂) := by
        rw [MvPolynomial.comp_aeval_apply]
        refine congrArg (fun w => MvPolynomial.aeval w (p₁ - p₂)) (funext ?_)
        rintro (i | i) <;> rfl
      have h₁ : (t₁.bdEqual t₂).Realize v xs ↔ d = 0 := by
        rw [BoundedFormula.realize_bdEqual, hp₁, hp₂, ← sub_eq_zero, ← map_sub]
      have h₂ : (t₁.bdEqual t₂).Realize (fun i => f (v' i)) (fun i => f (xs' i)) ↔ f d' = 0 := by
        rw [BoundedFormula.realize_bdEqual, hp₁, hp₂, ← sub_eq_zero, ← map_sub, hfd]
      rw [h₁, h₂, ← hd']
      constructor
      · intro h0
        by_contra hne
        have hmem : d⁻¹ ∈ A := hA (by simp)
        have hmul : d' * ⟨d⁻¹, hmem⟩ = 1 := Subtype.ext (by
          change (d' : U) * d⁻¹ = 1
          rw [hd'] at hne ⊢
          exact mul_inv_cancel₀ hne)
        have := congrArg f hmul
        rw [map_mul, h0, zero_mul, map_one] at this
        exact zero_ne_one this
      · intro h0
        rw [show d' = 0 from Subtype.ext h0, map_zero]
    | rel R ts =>
      rcases R with R | R
      · exact isEmptyElim R
      · exact isEmptyElim R
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨S₁, h₁⟩ := ih₁
    obtain ⟨S₂, h₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun A hA v' xs' hv hxs P _ _ _ _ f => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hA
    exact imp_congr (h₁ A hA.1 v' xs' hv hxs P f) (h₂ A hA.2 v' xs' hv hxs P f)

end P0048
