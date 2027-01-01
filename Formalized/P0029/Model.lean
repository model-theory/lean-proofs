module

public import Formalized.Common.PeanoMathlib.Extension
public import Formalized.Common.PeanoMathlib.Saturation
public import Formalized.Common.SameType
public import Formalized.P0029.GoodCut
public import Mathlib.SetTheory.Cardinal.Aleph
import Formalized.Common.EndExtension
import Formalized.Common.PeanoMathlib.Elementary
import Formalized.P0029.Chain
import Mathlib.Tactic.FinCases

/-!
# P0029: a recursively saturated model without fast classes

Let `A` be a countable recursively saturated model of Peano arithmetic. We apply the theorem on
chains of length `ω₁` (`Formalized.P0029.Chain`) to `A` and to the elementary map `f` from `A` onto
a good cut (`Formalized.P0029.GoodCut`). The union `N` of the chain is an elementary end extension
of `A` with `ℵ₁` elements. It is recursively saturated, and it has no fast class
(`P0029.exists_model`).

Suppose that `X` is a fast class of `N`. For every `u` in `N` let `G u` be an element with
`⟪u, G u⟫ ∈ X`. One of the copies of `A` in the chain, given by an elementary map `g`, has the
property that `g(f(A))` is closed under `G`. Let `b` be an element of `A` that is larger than all
elements of `f(A)`. The part of `X` below `g(b)` is coded by an element of `N` that is less than
`2 ^ g(b)`, and so it is the image of an element `s` of `A`. But then `s` codes a fast class of
`f(A)`, a contradiction.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal FirstOrder

namespace P0029

attribute [local instance] PA.models_peano

/-! ### Formulas of the two libraries -/

/-- For every formula of Foundation there is a formula of Mathlib with the same meaning. -/
theorem exists_formula {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∃ χ : PA.lang.Formula (Fin n), ∀ (K : Type) [ORingStructure K] (v : Fin n → K),
      χ.Realize v ↔ K ⊧/v φ := by
  refine ⟨(PA.toFormula φ true).toFormula.relabel (Sum.elim Empty.elim Fin.rev), fun K _ v ↦ ?_⟩
  rw [_root_.FirstOrder.Language.Formula.realize_relabel,
    _root_.FirstOrder.Language.BoundedFormula.realize_toFormula, ← PA.realize_toFormula_empty]
  refine iff_of_eq (congrArg₂ _ (funext fun x ↦ x.elim) ?_)
  exact funext fun i ↦ by simp

/-! ### Homogeneity -/

variable {A : Type} [PA.Model A]

/-- In a countable recursively saturated model, tuples that satisfy the same formulas are conjugate
under an automorphism. -/
theorem exists_equiv_of_sameType [Countable A] (hA : RecursivelySaturated ℒₒᵣ A) (n : ℕ)
    (s t : Fin n → A) (h : PA.lang.SameType s t) : ∃ σ : A ≃[PA.lang] A, ∀ i, σ (s i) = t i := by
  obtain ⟨g, hg, hgs⟩ := exists_aut_of_sameTuple hA (s := s) (t := t) fun φ ↦ by
    obtain ⟨χ, hχ⟩ := exists_formula φ
    rw [← hχ, ← hχ]
    exact h χ
  let e := PA.toElementaryEmbedding g fun n φ v ↦ (eval_aut hg φ v).symm
  exact ⟨⟨g, fun F x ↦ e.map_fun F x, fun r x ↦ e.map_rel r x⟩, hgs⟩

/-! ### Recursive saturation -/

open FirstOrder.Language in
/-- If all finite tuples of `N` lie in copies of a recursively saturated model, then `N` is
recursively saturated. -/
theorem isRecursivelySaturated_of_copies (hA : PA.IsRecursivelySaturated A) {N : Type}
    [PA.lang.Structure N]
    (h : ∀ (m : ℕ) (a : Fin m → N), ∃ g : A ↪ₑ[PA.lang] N, ∀ i, a i ∈ Set.range g) :
    PA.IsRecursivelySaturated N := by
  intro m a p hp hfin
  obtain ⟨g, hg⟩ := h m a
  choose a' ha' using hg
  obtain rfl : g ∘ a' = a := funext ha'
  have hx (φ : PA.lang.BoundedFormula (Fin m) 1) (x : A) :
      φ.Realize (g ∘ a') ![g x] ↔ φ.Realize a' ![x] := by
    have h₁ : g ∘ ![x] = ![g x] := funext fun i ↦ by simp
    exact h₁ ▸ g.map_boundedFormula φ a' ![x]
  obtain ⟨x, hxp⟩ := hA m a' p hp fun s hs ↦ by
    -- finitely many formulas are one formula
    obtain ⟨y, hy⟩ := hfin s hs
    let χ : PA.lang.BoundedFormula (Fin m) 0 := (BoundedFormula.iInf fun φ : s ↦ φ.1).ex
    have hχ {K : Type} [PA.lang.Structure K] (v : Fin m → K) :
        χ.Realize v default ↔ ∃ x, ∀ φ ∈ s, φ.Realize v ![x] := by
      have hsnoc (x : K) : (Fin.snoc default x : Fin 1 → K) = ![x] := by
        funext i
        fin_cases i
        rfl
      simp only [χ, BoundedFormula.realize_ex, BoundedFormula.realize_iInf, hsnoc, Subtype.forall]
    refine (hχ a').mp ((g.map_boundedFormula χ a' default).mp ?_)
    rw [Subsingleton.elim (g ∘ default) default]
    exact (hχ _).mpr ⟨y, hy⟩
  exact ⟨g x, fun φ hφ ↦ (hx φ x).mpr (hxp φ hφ)⟩

/-! ### The model -/

/-- **A recursively saturated model without fast classes.** Every countable recursively saturated
model `A` of Peano arithmetic has an elementary end extension `N` with `ℵ₁` elements that is
recursively saturated and has no fast class. -/
theorem exists_model [Countable A] (hA : PA.IsRecursivelySaturated A) :
    ∃ (N : Type) (_ : PA.Model N) (j : A ↪ₑ[PA.lang] N), (∀ x y, y < j x → y ∈ Set.range j) ∧
      (∀ a : N, (Set.Iio a).Countable) ∧ #N = ℵ₁ ∧ PA.IsRecursivelySaturated N ∧
        ∀ X : Set N, ¬IsFastClass X := by
  have hA' := (PA.isRecursivelySaturated_iff A).mp hA
  obtain ⟨f, hf, hinit, ⟨b, hb⟩, hgood⟩ := exists_goodCut hA'
  let f' : A ↪ₑ[PA.lang] A := PA.toElementaryEmbedding f hf
  -- the formula `x < y`
  obtain ⟨θ, hθ⟩ := exists_formula (n := 2) “x y. x < y”
  have hθ' (K : Type) [PA.Model K] (x y : K) : θ.Realize ![x, y] ↔ x < y :=
    (hθ K ![x, y]).trans (by simp)
  have : Nonempty A := ⟨0⟩
  obtain ⟨N, i, j, hj, hN⟩ := exists_omegaOne_chain (exists_equiv_of_sameType hA') f' θ
    fun x y h ↦ hinit y x ((hθ' A _ _).mp h)
  obtain ⟨hNM, rfl⟩ := PA.exists_model_eq j.elementarilyEquivalent
  have hcount (a : N) : (Set.Iio a).Countable := by
    obtain ⟨g, hg, -, hg'⟩ := hN id {a} (Set.countable_singleton a)
    obtain ⟨x, rfl⟩ := hg rfl
    exact (Set.countable_range g).mono fun y hy ↦ hg' y (f' x) ((hθ' N _ _).mpr hy)
  have hunc : Uncountable N := by
    rw [← not_countable_iff]
    intro hc
    obtain ⟨g, hg, -⟩ := hN id Set.univ Set.countable_univ
    obtain ⟨x, hx⟩ := hg (Set.mem_univ (g b))
    exact (hb x).ne (g.injective hx)
  refine ⟨N, hNM, j, fun x y h ↦ hj y x ((hθ' N _ _).mpr h), hcount,
    FirstOrder.Language.EndExtension.mk_eq_aleph_one hcount,
      isRecursivelySaturated_of_copies hA fun m a ↦ ?_, ?_⟩
  · obtain ⟨g, hg, -⟩ := hN id (Set.range a) (Set.countable_range a)
    exact ⟨g, fun i ↦ Set.range_comp_subset_range _ _ (hg ⟨i, rfl⟩)⟩
  · refine not_isFastClass hf hb hgood fun G ↦ ?_
    obtain ⟨g, -, hg, hg'⟩ := hN G ∅ Set.countable_empty
    exact ⟨g, PA.eval_map g, fun x ↦ hg _ ⟨x, rfl⟩, fun x y h ↦ hg' x y ((hθ' N _ _).mpr h)⟩

end P0029
