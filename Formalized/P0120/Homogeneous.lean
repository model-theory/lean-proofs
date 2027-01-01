module

public import Formalized.P0120.AtomicTypes
public import Mathlib.ModelTheory.Fraisse
import Formalized.Common.UniversalClass
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-!
# Homogeneous structures have quantifier elimination

Let `M` be an ultrahomogeneous structure in a finite relational language: every isomorphism between
finite substructures extends to an automorphism. Then the theory of `M` has quantifier elimination
(`FirstOrder.Language.IsUltrahomogeneous.hasQuantifierElimination`). This is well known. Tuples with
the same atomic type are conjugate under the automorphisms of `M`, and every finite atomic type is
given by a formula without quantifiers, so every definable set is a finite union of sets that are
defined by such formulas. The set `M` may have any size.
-/

@[expose] public section

universe u v w w' u₁

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]

/-- In an ultrahomogeneous structure finite tuples with the same atomic type are conjugate. -/
theorem IsUltrahomogeneous.exists_equiv (hM : L.IsUltrahomogeneous M) {α : Type u₁} [Finite α]
    {x y : α → M} (h : L.atomicType x = L.atomicType y) : ∃ σ : M ≃[L] M, σ ∘ x = y := by
  have h₁ (i j : α) : x i = x j ↔ y i = y j := iff_of_eq (congrFun₂ (congrArg Prod.fst h) i j)
  have h₂ {n : ℕ} (R : L.Relations n) (f : Fin n → α) :
      Structure.RelMap R (x ∘ f) ↔ Structure.RelMap R (y ∘ f) :=
    iff_of_eq (congrFun₂ (congrArg Prod.snd h) ⟨n, R⟩ f)
  -- the substructure of the entries of `x`, with the embedding that sends `x i` to `y i`
  let S : L.Substructure M := Substructure.closure L (range x)
  have hS (s : S) : ∃ i, x i = s := by
    have := s.2
    rwa [Substructure.mem_closure_iff_of_isRelational] at this
  choose g hg using hS
  let f : S ↪[L] M :=
    { toFun := fun s => y (g s)
      inj' := fun s s' hs => Subtype.ext (by rw [← hg s, ← hg s']; exact (h₁ _ _).2 hs)
      map_fun' := fun F => isEmptyElim F
      map_rel' := fun R t => by
        have h₃ : x ∘ g ∘ t = Subtype.val ∘ t := funext fun i => hg (t i)
        refine (h₂ R (g ∘ t)).symm.trans ?_
        rw [h₃]
        exact Iff.rfl }
  obtain ⟨σ, hσ⟩ := hM S (Substructure.fg_closure (finite_range x)) f
  refine ⟨σ, funext fun i => ?_⟩
  let s : S := ⟨x i, Substructure.subset_closure (mem_range_self i)⟩
  have h₃ : σ (x i) = f s := by rw [hσ]; rfl
  exact h₃.trans ((h₁ _ _).1 (hg s))

/-- **Homogeneous structures have quantifier elimination.** If `M` is an ultrahomogeneous structure
in a finite relational language, then the theory of `M` has quantifier elimination. -/
theorem IsUltrahomogeneous.hasQuantifierElimination [Finite (Σ n, L.Relations n)] [Nonempty M]
    (hM : L.IsUltrahomogeneous M) :
    Theory.HasQuantifierElimination.{w'} (L.completeTheory M) := by
  classical
  refine (Theory.hasQuantifierElimination_iff_finite_isQFEquivalent _).2 fun {α} _ φ => ?_
  -- the formulas `γ d` say that a tuple has the atomic type `d`
  let F : (α × α) ⊕ (Σ R : Σ n, L.Relations n, Fin R.1 → α) → L.Formula α :=
    Sum.elim (fun p => (Term.var p.1).equal (Term.var p.2)) fun R =>
      R.1.2.formula fun i => Term.var (R.2 i)
  have hF (i) : (F i).IsQF := by
    rcases i with p | R
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  have hFx {x y : α → M} (h : ∀ i, (F i).Realize x ↔ (F i).Realize y) :
      L.atomicType x = L.atomicType y := by
    refine Prod.ext (funext₂ fun i j => propext ?_) (funext₂ fun R f => propext ?_)
    · simpa [F, atomicType] using h (.inl (i, j))
    · simpa [F, atomicType, Function.comp_def] using h (.inr ⟨R, f⟩)
  let D := {d // ∃ x : α → M, φ.Realize x ∧ L.atomicType x = d}
  have : Finite D := Subtype.finite
  choose r hr hrd using fun d : D => d.2
  cases nonempty_fintype ((α × α) ⊕ (Σ R : Σ n, L.Relations n, Fin R.1 → α))
  have hF' : ∀ θ ∈ Finset.univ.image F, θ.IsQF := fun θ hθ => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hθ
    exact hF i
  choose γ hγ hγr hγx using fun d : D =>
    Formula.exists_isQF_forall_realize_iff (Finset.univ.image F) hF' (r d)
  have key (x : α → M) : φ.Realize x ↔ (Formula.iSup γ).Realize x := by
    rw [Formula.realize_iSup]
    refine ⟨fun hx => ⟨⟨L.atomicType x, x, hx, rfl⟩, ?_⟩, fun ⟨d, hd⟩ => ?_⟩
    · exact (hγx _).2 fun θ hθ => ((hF' θ hθ).realize_iff_of_atomicType_eq (hrd _)).symm
    · have h : L.atomicType (r d) = L.atomicType x := hFx fun i =>
        ((hγx d).1 hd _ (Finset.mem_image_of_mem F (Finset.mem_univ i))).symm
      obtain ⟨σ, rfl⟩ := hM.exists_equiv h
      exact (StrongHomClass.realize_formula σ φ).2 (hr d)
  refine .of_isQF (BoundedFormula.IsQF.iSup hγ) fun N v xs => ?_
  have h₁ : M ⊨ (φ.iff (Formula.iSup γ)).allClosure :=
    Formula.realize_allClosure.2 fun x => Formula.realize_iff.2 (key x)
  have h₂ := Formula.realize_allClosure.1 ((realize_iff_of_model_completeTheory M N _).2 h₁) v
  rw [Subsingleton.elim xs default]
  exact h₂

end FirstOrder.Language
