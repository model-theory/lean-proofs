module

public import Formalized.Common.Forking
public import Formalized.Vendor.PaperLib.ModelTheory.Stability

/-!
# Stable forking

* `FirstOrder.Language.Theory.HasStableForking`: whenever the type of a finite tuple over `B` forks
  over a subset `C` of `B`, this is witnessed by an instance of a stable formula without parameters.

The definition of forking is in `Formalized.Common.Forking`.
-/

@[expose] public section

universe u v

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} (T : L.Theory)

/-- The theory `T` has **stable forking**: whenever the type of a finite tuple `a` over a set `B`
forks over a subset `C` of `B`, it contains a formula `φ(x; b)` that forks over `C` and for which
`φ(x; y)`, a formula without parameters, is stable. -/
def HasStableForking : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
    (B C : Set M), C ⊆ B → L.TypeForks a B C →
      ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → M),
        T.IsStableFormula φ ∧ (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Forks b C

end FirstOrder.Language.Theory
