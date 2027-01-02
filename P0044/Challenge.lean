module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Resilience is preserved under reducts

A. Chernikov, *NTP₂ and resilience* (Lean formalization, 2026), proves that a theory is
NTP₂ if and only if it is resilient. I. Ben Yaacov and A. Chernikov proved the implication
from resilience to NTP₂ in *An independence theorem for NTP₂ theories*, Proposition 4.11(iii).
Their Question 4.14(ii) asks whether resilience passes to reducts. The answer is yes.

Here both sequences in the definition of resilience are indexed by ℤ, as in Definition 4.8
of that paper. We test consistency by finite satisfiability in a model. For a complete
theory this agrees with working in a monster model, by compactness. A failure uses only
countably many tuples, so the model size in the definitions suffices by downward
Löwenheim–Skolem. The two languages and the model in the last theorem may have different
universe levels.

A formula with variables in `Fin m ⊕ Fin n` has two tuples of variables of lengths `m` and
`n`. The expression `φ.Realize (Sum.elim x y)` means that `φ(x, y)` holds.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w u₁ u₂ u₃ u' v'

namespace FirstOrder.Language

/-! ### Indiscernible sequences -/

/-- The sequence of the tuples `a i`, for `i` in a linear order `I`, is **indiscernible** over the
set `A` if for `i₁ < … < iₙ` and `j₁ < … < jₙ` the tuples `(a i₁, …, a iₙ)` and `(a j₁, …, a jₙ)`
satisfy the same formulas with parameters from `A`. (Here `L[[A]]` is the language `L` with a new
constant for each element of `A`.) -/
def IsIndiscernibleSeq (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {I : Type u₃} [LinearOrder I] {α : Type u₁} (a : I → α → M) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
    ∀ (ψ : L[[A]].Formula (Fin n × α)),
      ψ.Realize (fun p ↦ a (f p.1) p.2) ↔ ψ.Realize (fun p ↦ a (g p.1) p.2)

/-- The set of all entries of the tuples `a i` for `i ∈ s`. -/
def entries {𝕄 : Type w} {I : Type u₃} {γ : Type u₁} (a : I → γ → 𝕄) (s : Set I) : Set 𝕄 :=
  {x | ∃ i ∈ s, ∃ k, a i k = x}

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### NTP₂ -/

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M` if there are a
number `k` and an array of tuples `b i j` with the following properties. In each row `i`, no
tuple `a` satisfies the formulas `φ(x; b i j)` at `k` distinct indices `j`. For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. Otherwise
the formula `φ(x; y)` is **NTP₂** in `T`. -/
def Theory.HasTreePropertyTwo (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂** if all formulas `φ(x; y)` in finitely many variables are
NTP₂ in `T`. -/
def Theory.IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

end FirstOrder.Language

namespace P0044

variable {L : Language.{u, v}} {T : L.Theory}

/-- The theory `T` is **resilient** (I. Ben Yaacov and A. Chernikov, *An independence theorem for
NTP₂ theories*, J. Symb. Log. 79 (2014), Definition 4.8). Let `(a i)` and `(b j)`, for `i, j ∈ ℤ`,
be indiscernible sequences of tuples in a model of `T` with `a 0 = b 0`, where `(b j)` is
indiscernible over the entries of all `a i` with `i ≠ 0`. If the set of the formulas `φ(x; a i)` is
consistent, then so is the set of the formulas `φ(x; b j)`. Here a set of formulas is consistent if
any finitely many of them have a common solution. -/
def IsResilient (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type (max u v)) [L.Structure M] [Nonempty M]
    [M ⊨ T] (a b : ℤ → Fin n → M), a 0 = b 0 → L.IsIndiscernibleSeq ∅ a →
      L.IsIndiscernibleSeq (entries a {0}ᶜ) b →
      (∀ s : Finset ℤ, ∃ x : Fin m → M, ∀ i ∈ s, φ.Realize (Sum.elim x (a i))) →
        ∀ s : Finset ℤ, ∃ x : Fin m → M, ∀ j ∈ s, φ.Realize (Sum.elim x (b j))

/-- A theory is resilient if and only if it is NTP₂. The implication from NTP₂ to
resilience is due to A. Chernikov. -/
theorem resilient_iff_ntp2 : IsResilient T ↔ T.IsNTP2 := by
  sorry

/-- **Resilience is preserved under reducts** (Question 4.14(ii)). Let `M` be a nonempty
model of a resilient theory `T`. The map `f` sends each symbol of `L₀` to a symbol of `L` of
the same kind and arity. The instance `f.IsExpansionOn M` says that these symbols have
the same interpretation on `M`. Then the complete theory of `M` in `L₀` is resilient. -/
theorem resilient_reduct {L₀ : Language.{u', v'}} (f : L₀ →ᴸ L) (hT : IsResilient T) {M : Type w}
    [Nonempty M] [L₀.Structure M] [L.Structure M] [f.IsExpansionOn M] [M ⊨ T] :
    IsResilient (L₀.completeTheory M) := by
  sorry

end P0044
