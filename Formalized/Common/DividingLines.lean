module

public import Formalized.Common.IndependenceProperty
public import Formalized.Vendor.PaperLib.ModelTheory.Stability

/-!
# The independence property and the finite cover property

The usual definitions for a formula `φ(x; y)`, whose variables are divided into the tuples `x` and
`y`, and a theory `T`, and the fact that a formula with the independence property has the order
property. The independence property is defined in `Formalized.Common.IndependenceProperty`, and the
order property and stable theories in `Formalized.Vendor.PaperLib.ModelTheory.Stability`.

* `FirstOrder.Language.Theory.HasFiniteCoverProperty`: the formula `φ(x; y)` has the finite cover
  property in `T`: for arbitrarily large `n` there are tuples `b₁, …, bₙ` in a model of `T` such
  that the formulas `φ(x; b₁), …, φ(x; bₙ)` are inconsistent, but become consistent if any one of
  them is omitted. See H. J. Keisler, *Ultraproducts which are not saturated*, J. Symb. Log. 32
  (1967), 23–46, and S. Shelah, *Stability, the f.c.p., and superstability*, Ann. Math. Logic 3
  (1971), 271–362, Definition 3.2.
* `FirstOrder.Language.Theory.IsNFCP`: no formula in finitely many variables has the finite cover
  property in `T`.
* `FirstOrder.Language.Theory.IsStable.isNIP`: a stable theory does not have the independence
  property.
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- There are `n` tuples `b₁, …, bₙ` in `M` such that no tuple satisfies all the formulas
`φ(x; b₁), …, φ(x; bₙ)`, but for every index `j` some tuple satisfies all of them with the possible
exception of `φ(x; bⱼ)`. -/
def HasFiniteCoverPropertyAt (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, (¬ ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i))) ∧
    ∀ j, ∃ a : α → M, ∀ i, i ≠ j → φ.Realize (Sum.elim a (b i))

variable {φ M}

/-- The sets of indices that are used for the order property are the sets `{j | i < j}`. -/
theorem HasIndependencePropertyAt.hasOrderPropertyAt {n : ℕ} (h : φ.HasIndependencePropertyAt M n) :
    φ.HasOrderPropertyAt M n := by
  obtain ⟨b, hb⟩ := h
  choose a ha using hb
  exact ⟨fun i => a {j | i < j}, b, fun i j => ha _ j⟩

end Formula

namespace Theory

/-- The formula `φ(x; y)` has the **finite cover property** in the theory `T`: for arbitrarily large
`n` there are a model of `T` and tuples `b₁, …, bₙ` in it such that the formulas
`φ(x; b₁), …, φ(x; bₙ)` are inconsistent, but become consistent if any one of them is omitted. -/
def HasFiniteCoverProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasFiniteCoverPropertyAt M n

/-- The theory `T` does not have the finite cover property: no formula `φ(x; y)` in finitely many
variables has it. -/
def IsNFCP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasFiniteCoverProperty φ

variable {T : L.Theory} {φ : L.Formula (α ⊕ β)}

/-- A formula with the independence property has the order property. -/
theorem HasIndependenceProperty.hasOrderProperty (h : T.HasIndependenceProperty φ) :
    T.HasOrderProperty φ :=
  hasOrderProperty_iff_forall_nat.2 fun n =>
    let ⟨M, h₁, h₂, h₃, h₄⟩ := h n
    ⟨M, h₁, h₂, h₃, h₄.hasOrderPropertyAt⟩

/-- A stable theory does not have the independence property. -/
theorem IsStable.isNIP (h : T.IsStable) : T.IsNIP :=
  fun m n φ hφ => h m n φ hφ.hasOrderProperty

end Theory

end FirstOrder.Language
