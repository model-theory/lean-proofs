module

public import Formalized.Common.Forking

/-!
# The strict order property

The usual definition, for a formula `φ(x; y)` whose variables are divided into the tuples `x` and
`y`. See S. Shelah, *Classification theory and the number of nonisomorphic models*, Chapter II, §4.

* `FirstOrder.Language.Theory.HasStrictOrderProperty`, `FirstOrder.Language.Theory.IsNSOP`: the
  strict order property (SOP) of a formula, and theories in which no formula has it. There are
  tuples `b₀, b₁, …` in a model `M` such that the sets `φ(M; b₀) ⊂ φ(M; b₁) ⊂ …` are strictly
  increasing.
* `FirstOrder.Language.Formula.ssubset`: the formula that says that `φ(M; y)` is strictly contained
  in `φ(M; y')`.

Simple theories and NTP₂ theories are defined in `Formalized.Common.Forking`.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Definitions -/

/-- The formula `φ(x; y)` has the **strict order property** in `M`: there are tuples `b₀, b₁, …`
such that the sets `φ(M; b₀) ⊂ φ(M; b₁) ⊂ …` are strictly increasing. -/
def Formula.HasStrictOrderPropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ b : ℕ → β → M, ∀ i j, i < j →
    {a : α → M | φ.Realize (Sum.elim a (b i))} ⊂ {a : α → M | φ.Realize (Sum.elim a (b j))}

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the strict order property in some model of the theory `T`. -/
def HasStrictOrderProperty (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasStrictOrderPropertyIn M

/-- The theory `T` is **NSOP**: no formula `φ(x; y)` in finitely many variables has the strict order
property. -/
def IsNSOP : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasStrictOrderProperty φ

end Theory

/-! ### A formula for the strict inclusion -/

/-- The formula in the variables `y` and `y'` that says that the set `φ(M; y)` is strictly contained
in the set `φ(M; y')`. -/
noncomputable def Formula.ssubset [Finite α] (φ : L.Formula (α ⊕ β)) : L.Formula (β ⊕ β) :=
  let ψ : L.Formula ((β ⊕ β) ⊕ α) := φ.relabel (Sum.elim .inr fun y => .inl (.inl y))
  let ψ' : L.Formula ((β ⊕ β) ⊕ α) := φ.relabel (Sum.elim .inr fun y => .inl (.inr y))
  (ψ.imp ψ').iAlls α ⊓ (ψ' ⊓ ψ.not).iExs α

theorem Formula.realize_ssubset [Finite α] {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {b b' : β → M} : φ.ssubset.Realize (Sum.elim b b') ↔
      {a : α → M | φ.Realize (Sum.elim a b)} ⊂ {a : α → M | φ.Realize (Sum.elim a b')} := by
  have h (a : α → M) : (Sum.elim (Sum.elim b b') a ∘ Sum.elim .inr fun y => .inl (.inl y)) =
      Sum.elim a b := by
    funext x
    cases x <;> rfl
  have h' (a : α → M) : (Sum.elim (Sum.elim b b') a ∘ Sum.elim .inr fun y => .inl (.inr y)) =
      Sum.elim a b' := by
    funext x
    cases x <;> rfl
  simp only [Formula.ssubset, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_not, Formula.realize_relabel, h, h', Set.ssubset_def,
    Set.subset_def, not_forall, exists_prop]
  rfl

end FirstOrder.Language
