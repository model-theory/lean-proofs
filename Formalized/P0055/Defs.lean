module

public import Formalized.Common.DefinableGroup
public import Formalized.Common.IndependenceProperty
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Prod

/-!
# P0055: the group `ℚ²` with a linear order and half of a circle

The structure `P0055.V` is the additive group `ℚ²` with two relations. For `v = (r, s)` let
`λ(v) = r + s √2` and `μ(v) = r √2 + s √3`, and let `θ(v)` be the fractional part of `μ(v)`. The
relations are the linear order `λ(v) < λ(w)` and the unary predicate `θ(v) < 1/2`. The predicate
says that the point `μ(v) + ℤ` lies in the first half of the circle `ℝ/ℤ`.

The paper uses the cyclic order `C` that is pulled back from the circle along `v ↦ μ(v) + ℤ` in
place of the predicate. Each of the two is definable from the other one and the group. This is
proved in `Formalized.P0055.Cyclic`. So the structure here and the structure in the paper have the
same definable sets.

The language `P0055.lang` has symbols for the neutral element, the inverse and the operation of a
group, for the order, and for the predicate. In the language the group is written multiplicatively,
because the groups in `Formalized.Common.DefinableGroup` are. For an arbitrary structure `M` in this
language, `P0055.oneM`, `P0055.invM`, `P0055.mulM`, `P0055.LtM` and `P0055.HalfM` are the
interpretations of the symbols. The theory of the structure `V` is `P0055.theory`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0055

/-! ### The language -/

/-- The function symbols of the language `P0055.lang`. -/
inductive Func : ℕ → Type
  /-- The symbol for the neutral element. -/
  | one : Func 0
  /-- The symbol for the inverse. -/
  | inv : Func 1
  /-- The symbol for the group operation. -/
  | mul : Func 2

/-- The relation symbols of the language `P0055.lang`. -/
inductive Rel : ℕ → Type
  /-- The symbol for the linear order. -/
  | lt : Rel 2
  /-- The symbol for the first half of the circle. -/
  | half : Rel 1

/-- The language of groups with symbols for a binary and a unary relation. -/
def lang : Language.{0, 0} := ⟨Func, Rel⟩

/-- The language is countable (it has five symbols). -/
instance : Countable lang.Symbols := by
  have h₁ : Countable (Σ n, lang.Functions n) :=
    Function.Injective.countable (f := fun x : Σ n, Func n => x.1) fun
      | ⟨_, .one⟩, ⟨_, .one⟩, _ => rfl
      | ⟨_, .inv⟩, ⟨_, .inv⟩, _ => rfl
      | ⟨_, .mul⟩, ⟨_, .mul⟩, _ => rfl
  have h₂ : Countable (Σ n, lang.Relations n) :=
    Function.Injective.countable (f := fun x : Σ n, Rel n => x.1) fun
      | ⟨_, .lt⟩, ⟨_, .lt⟩, _ => rfl
      | ⟨_, .half⟩, ⟨_, .half⟩, _ => rfl
  exact inferInstanceAs (Countable ((Σ n, lang.Functions n) ⊕ Σ n, lang.Relations n))

section Interpretation

variable {M : Type*} [lang.Structure M]

variable (M) in
/-- The neutral element, in a structure for the language `P0055.lang`. -/
def oneM : M := funMap (L := lang) Func.one ![]

/-- The inverse, in a structure for the language `P0055.lang`. -/
def invM (x : M) : M := funMap (L := lang) Func.inv ![x]

/-- The group operation, in a structure for the language `P0055.lang`. -/
def mulM (x y : M) : M := funMap (L := lang) Func.mul ![x, y]

/-- The linear order, in a structure for the language `P0055.lang`. -/
def LtM (x y : M) : Prop := RelMap (L := lang) Rel.lt ![x, y]

/-- The unary predicate, in a structure for the language `P0055.lang`. -/
def HalfM (x : M) : Prop := RelMap (L := lang) Rel.half ![x]

variable {α : Type*}

/-- The term `1`. -/
def oneT : lang.Term α := Constants.term (L := lang) Func.one

/-- The term `t⁻¹`. -/
def invT (t : lang.Term α) : lang.Term α := Functions.apply₁ (L := lang) Func.inv t

/-- The term `s * t`. -/
def mulT (s t : lang.Term α) : lang.Term α := Functions.apply₂ (L := lang) Func.mul s t

/-- The formula `s < t`. -/
def ltF (s t : lang.Term α) : lang.Formula α := Relations.formula₂ (L := lang) Rel.lt s t

/-- The formula that says that `t` lies in the first half of the circle. -/
def halfF (t : lang.Term α) : lang.Formula α := Relations.formula₁ (L := lang) Rel.half t

@[simp]
theorem realize_oneT (v : α → M) : (oneT : lang.Term α).realize v = oneM M :=
  (Term.realize_func ..).trans (congrArg _ (Subsingleton.elim _ _))

@[simp]
theorem realize_invT (t : lang.Term α) (v : α → M) :
    (invT t).realize v = invM (t.realize v) :=
  Term.realize_functions_apply₁

@[simp]
theorem realize_mulT (s t : lang.Term α) (v : α → M) :
    (mulT s t).realize v = mulM (s.realize v) (t.realize v) :=
  Term.realize_functions_apply₂

@[simp]
theorem realize_ltF (s t : lang.Term α) (v : α → M) :
    (ltF s t).Realize v ↔ LtM (s.realize v) (t.realize v) :=
  Formula.realize_rel₂

@[simp]
theorem realize_halfF (t : lang.Term α) (v : α → M) : (halfF t).Realize v ↔ HalfM (t.realize v) :=
  Formula.realize_rel₁

end Interpretation

/-! ### The structure -/

/-- The additive group `ℚ²`. -/
abbrev V : Type := ℚ × ℚ

/-- The homomorphism `λ(r, s) = r + s √2` from `ℚ²` to the real line. -/
noncomputable def lam : V →ₗ[ℚ] ℝ :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight (1 : ℝ) + (LinearMap.snd ℚ ℚ ℚ).smulRight √2

/-- The homomorphism `μ(r, s) = r √2 + s √3` from `ℚ²` to the real line. -/
noncomputable def mu : V →ₗ[ℚ] ℝ :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight √2 + (LinearMap.snd ℚ ℚ ℚ).smulRight √3

/-- The fractional part `θ(v)` of `μ(v)`. It gives the position of the point `μ(v) + ℤ` on the
circle `ℝ/ℤ`. -/
noncomputable def th (v : V) : ℝ := Int.fract (mu v)

theorem lam_apply (v : V) : lam v = v.1 + v.2 * √2 := by
  simp [lam, Rat.smul_def]

theorem mu_apply (v : V) : mu v = v.1 * √2 + v.2 * √3 := by
  simp [mu, Rat.smul_def]

/-- The structure on `ℚ²`: the additive group, the order `λ(v) < λ(w)`, and the set of all `v` with
`θ(v) < 1/2`. -/
noncomputable instance : lang.Structure V where
  funMap := fun {_} f => match f with
    | .one => fun _ => 0
    | .inv => fun v => -v 0
    | .mul => fun v => v 0 + v 1
  RelMap := fun {_} R => match R with
    | .lt => fun v => lam (v 0) < lam (v 1)
    | .half => fun v => th (v 0) < 1 / 2

@[simp]
theorem oneM_V : oneM V = 0 := rfl

@[simp]
theorem invM_V (x : V) : invM x = -x := rfl

@[simp]
theorem mulM_V (x y : V) : mulM x y = x + y := rfl

@[simp]
theorem ltM_V {x y : V} : LtM x y ↔ lam x < lam y := Iff.rfl

@[simp]
theorem halfM_V {x : V} : HalfM x ↔ th x < 1 / 2 := Iff.rfl

/-- The complete theory of the structure `P0055.V`. -/
noncomputable def theory : lang.Theory := lang.completeTheory V

instance : V ⊨ theory := Language.model_completeTheory

theorem isComplete_theory : theory.IsComplete := Language.completeTheory.isComplete lang V

end P0055
