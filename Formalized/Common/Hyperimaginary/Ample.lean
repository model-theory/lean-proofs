module

public import Formalized.Common.Hyperimaginary

/-!
# Ampleness

*Ampleness* is a hierarchy of properties of forking. It was introduced by A. Pillay, *A note on
CM-triviality and the geometry of forking*, J. Symb. Log. 65 (2000), 474–480, and modified slightly
by D. Evans, *Ample dividing*, J. Symb. Log. 68 (2003), 1385–1402. A simple theory is 1-based if and
only if it is not 1-ample, and it is CM-trivial if and only if it is not 2-ample. We follow D.
Palacín and F. O. Wagner, *Ample thoughts*, J. Symb. Log. 78 (2013), 489–510, Definition 4.1 and
Remark 4.2.

* `FirstOrder.Language.IsAmple`: a monster model is `n`-ample.
* `FirstOrder.Language.Theory.IsAmple`: a theory is `n`-ample if some monster model of it is.

Hyperimaginaries, the bounded closure `bdd` and nonforking independence of sets of hyperimaginaries
are defined in `Formalized.Common.Hyperimaginary`.
-/

@[expose] public section

universe u v w l

open Cardinal

namespace FirstOrder.Language

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The monster model `M` is **`n`-ample**: there are a small set `A` and small tuples `a₀, …, aₙ`
of hyperimaginaries with the following properties.

* `aₙ` and `a₀` are not independent over `A`.
* For `1 ≤ i < n`, `aₙ` is independent from `a₀, …, aᵢ₋₁` over `A, aᵢ`.
* For `i < n`, the intersection of `bdd (A, a₀, …, aᵢ₋₁, aᵢ)` and `bdd (A, a₀, …, aᵢ₋₁, aᵢ₊₁)` is
  `bdd (A, a₀, …, aᵢ₋₁)`.

Only the set of the members of a tuple matters here. So the tuples `aᵢ` are sets, and only the sets
`aᵢ` with `i ≤ n` are used. This is Pillay's definition. In the variant of Evans the second
condition is stronger, so a theory that is not `n`-ample in the sense of Pillay is not `n`-ample in
the sense of Evans either. -/
def IsAmple (n : ℕ) : Prop :=
  ∃ (A : Set (Hyperimaginary.{u, v, w, l} L M)) (a : ℕ → Set (Hyperimaginary.{u, v, w, l} L M)),
    Small.{l} A ∧ (∀ i, Small.{l} (a i)) ∧
    ¬ Independent (a n) A (a 0) ∧
    (∀ i, 1 ≤ i → i < n → Independent (a n) (A ∪ a i) (⋃ j < i, a j)) ∧
    ∀ i < n, bdd ((A ∪ ⋃ j < i, a j) ∪ a i) ∩ bdd ((A ∪ ⋃ j < i, a j) ∪ a (i + 1)) =
      bdd (A ∪ ⋃ j < i, a j)

variable {L}

/-- The theory `T` is **`n`-ample** if some monster model of it is `n`-ample. So `T` is not
`n`-ample if no monster model of it is. This notion is used for simple theories. -/
def Theory.IsAmple (T : L.Theory) (n : ℕ) : Prop :=
  ∃ 𝕄 : Theory.ModelType.{u, v, max u v + 1} T,
    L.IsMonster univ.{max u v, max u v + 1} 𝕄 ∧
      FirstOrder.Language.IsAmple.{u, v, max u v + 1, max u v} L 𝕄 n

end FirstOrder.Language
