module

public import Formalized.Common.DefinableRelations
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra

/-!
# The field of real numbers with one more function

For a function `F` of `m` real variables let `(ℝ, ≤, +, ·, F)` be the expansion of the ordered field
of real numbers by `F`. In Lean this is the structure `realFieldWith F` for the language
`realFieldLang m`, which has symbols for the order, the addition, the multiplication and `F`.

A structure on `ℝ` is *polynomially bounded* (`FirstOrder.Language.IsPolynomiallyBounded`) if for
every definable function `g : ℝ → ℝ` there is an `m` such that `|g x| ≤ x ^ m` for all sufficiently
large `x`.

Suppose that `F` is definable in another structure on `ℝ` that expands the ordered field. Then all
sets that are definable in `(ℝ, ≤, +, ·, F)` are definable in that structure
(`definable_of_realFieldWith`). So if that structure is o-minimal or polynomially bounded, then
`(ℝ, ≤, +, ·, F)` has the same property (`isOMinimal_realFieldWith`,
`isPolynomiallyBounded_realFieldWith`).
-/

@[expose] public section

open Set

universe u v

namespace FirstOrder.Language

/-- The function symbols of the language `realFieldLang m`: the addition, the multiplication and a
function of `m` variables. -/
inductive RealFieldFun (m : ℕ) : ℕ → Type
  /-- The addition. -/
  | add : RealFieldFun m 2
  /-- The multiplication. -/
  | mul : RealFieldFun m 2
  /-- The additional function of `m` variables. -/
  | new : RealFieldFun m m

/-- The only relation symbol of the language `realFieldLang m`. -/
inductive RealFieldRel : ℕ → Type
  /-- The order. -/
  | le : RealFieldRel 2

/-- The language with symbols for the order, the addition, the multiplication and a function of `m`
variables. -/
def realFieldLang (m : ℕ) : Language.{0, 0} := ⟨RealFieldFun m, RealFieldRel⟩

instance (m : ℕ) : (realFieldLang m).IsOrdered := ⟨RealFieldRel.le⟩

/-- The structure `(ℝ, ≤, +, ·, F)`. -/
@[reducible] def realFieldWith {m : ℕ} (F : (Fin m → ℝ) → ℝ) : (realFieldLang m).Structure ℝ where
  funMap f := match f with
    | .add => fun v => v 0 + v 1
    | .mul => fun v => v 0 * v 1
    | .new => F
  RelMap r := match r with
    | .le => fun v => v 0 ≤ v 1

/-- A structure on `ℝ` is polynomially bounded if for every definable function `g : ℝ → ℝ` there is
an `m` such that `|g x| ≤ x ^ m` for all sufficiently large `x`. Definable means definable with
parameters. -/
def IsPolynomiallyBounded (L : Language.{u, v}) [L.Structure ℝ] : Prop :=
  ∀ g : ℝ → ℝ, (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 1 = g (v 0)} →
    ∃ m : ℕ, ∀ᶠ x in Filter.atTop, |g x| ≤ x ^ m

/-- The order symbol is interpreted by the usual order. -/
theorem orderedStructure_realFieldWith {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    letI := realFieldWith F
    (realFieldLang m).OrderedStructure ℝ :=
  letI := realFieldWith F
  ⟨fun _ => Iff.rfl⟩

/-- The structure expands the field: the operations are given by function symbols. -/
theorem definableField_realFieldWith {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    letI := realFieldWith F
    (realFieldLang m).DefinableField ℝ :=
  letI := realFieldWith F
  ⟨DefinableFun.fun_symbol (L := realFieldLang m) (RealFieldFun.add : RealFieldFun m 2),
    DefinableFun.fun_symbol (L := realFieldLang m) (RealFieldFun.mul : RealFieldFun m 2)⟩

/-- The function `F` is definable in `(ℝ, ≤, +, ·, F)` without parameters. -/
theorem definableOver_realFieldWith {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    letI := realFieldWith F
    (realFieldLang m).DefinableOver (∅ : Set ℝ) F :=
  letI := realFieldWith F
  definableOver_iff_definableFun.2
    (DefinableFun.fun_symbol (L := realFieldLang m) (RealFieldFun.new : RealFieldFun m m))

section Reduct

variable {L : Language.{u, v}} [L.IsOrdered] [L.Structure ℝ] [L.OrderedStructure ℝ]
  [L.DefinableField ℝ] {m : ℕ} {F : (Fin m → ℝ) → ℝ} {A : Set ℝ}

/-- If `F` is definable over `A` in an expansion of the ordered field of real numbers, then every
set that is definable in `(ℝ, ≤, +, ·, F)` with parameters from `A` is definable over `A` in that
expansion. -/
theorem definable_of_realFieldWith (hF : L.DefinableOver A F) {α : Type} [Finite α]
    {S : Set (α → ℝ)}
    (hS : letI := realFieldWith F; A.Definable (realFieldLang m) S) : A.Definable L S := by
  let := realFieldWith F
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hS
  have h := definableOver_realize (L := L) (L' := realFieldLang m) (A := A) (fun f => by
    cases f with
    | add => exact (by fun_prop : L.DefinableOver A fun v : Fin 2 → ℝ => v 0 + v 1)
    | mul => exact (by fun_prop : L.DefinableOver A fun v : Fin 2 → ℝ => v 0 * v 1)
    | new => exact hF) (fun r => by
    cases r
    exact (by fun_prop : L.DefinableOver A fun v : Fin 2 → ℝ => v 0 ≤ v 1)) φ
  have h' := h.comp (g := fun v : α → ℝ => (Sum.elim (fun a : A => (a : ℝ)) v, default))
    (.prodMk (.sumElim (.const_tuple fun a => (L.dcl ℝ).le_closure A a.2) .id)
      (.pi fun i => i.elim0))
  refine definableOver_iff_definable.1 ?_
  convert h' using 2 with v
  exact iff_of_eq (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _))

/-- If `F` is definable in an o-minimal expansion of the ordered field of real numbers, then
`(ℝ, ≤, +, ·, F)` is o-minimal. -/
theorem isOMinimal_realFieldWith [L.IsOMinimal ℝ] (hF : L.DefinableOver (univ : Set ℝ) F) :
    letI := realFieldWith F
    (realFieldLang m).IsOMinimal ℝ :=
  letI := realFieldWith F
  ⟨fun _ hs => Language.IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁
    (L := L) (definable_of_realFieldWith hF hs)⟩

/-- If `F` is definable in a polynomially bounded expansion of the ordered field of real numbers,
then `(ℝ, ≤, +, ·, F)` is polynomially bounded. -/
theorem isPolynomiallyBounded_realFieldWith (hL : L.IsPolynomiallyBounded)
    (hF : L.DefinableOver (univ : Set ℝ) F) :
    letI := realFieldWith F
    (realFieldLang m).IsPolynomiallyBounded :=
  letI := realFieldWith F
  fun g hg => hL g (definable_of_realFieldWith hF hg)

end Reduct

end FirstOrder.Language
