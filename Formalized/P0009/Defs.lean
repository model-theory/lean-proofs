module

public import Formalized.P0091.StrictOrder

/-!
# The property SOP₂

The usual definition, for a formula `φ(x; y)` whose variables are divided into the tuples `x` and
`y`. See M. Džamonja and S. Shelah, *On ◁\*-maximality*, Ann. Pure Appl. Logic 125 (2004), 119–158,
Section 2.

* `FirstOrder.Language.Theory.HasSOPTwo`, `FirstOrder.Language.Theory.IsNSOP2`: the property SOP₂ of
  a formula, and theories in which no formula has it. There are tuples `bₛ` in a model for all
  finite sequences `s` of zeros and ones such that the formulas `φ(x; bₜ)` that belong to the
  initial segments `t` of one sequence are consistent, but `φ(x; bₛ)` and `φ(x; bₜ)` are
  inconsistent if none of the sequences `s` and `t` is an initial segment of the other. One gets the
  same property with sequences of natural numbers (`Formalized.P0009.Trees`).

The property SOP₁ is defined in `Formalized.Common.Forking`, and the properties SOPₙ for `n ≥ 3` are
defined in `Formalized.P0091.StrictOrder`. As in these files, the condition that infinitely many
formulas are consistent is replaced by the condition that for any finitely many of them there is a
tuple of the model that satisfies them. By compactness this is the same.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the property **SOP₂** in `M`: there are tuples `bₛ` for all finite
sequences `s` of zeros and ones such that for every `s` some tuple satisfies the formulas `φ(x; bₜ)`
for all initial segments `t` of `s`, but no tuple satisfies both `φ(x; bₛ)` and `φ(x; bₜ)` if `s` is
not an initial segment of `t` and `t` is not an initial segment of `s`. Here `false` stands for zero
and `true` for one. -/
def Formula.HasSOPTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ b : List Bool → β → M,
    (∀ s : List Bool, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, ¬ s <+: t → ¬ t <+: s →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b s)) ∧ φ.Realize (Sum.elim a (b t))

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the property SOP₂ in some model of the theory `T`. -/
def HasSOPTwo (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasSOPTwoIn M

/-- The theory `T` is **NSOP₂**: no formula `φ(x; y)` in finitely many variables has the property
SOP₂. -/
def IsNSOP2 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasSOPTwo φ

end Theory

end FirstOrder.Language
