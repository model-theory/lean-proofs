module

public import Formalized.P0036

/-!
# A stable theory of finite rank without the canonical base property

The theorems of `P0036.Challenge` with their proofs. The definitions of monster models and of
imaginaries are those of the library (`Formalized/Common/Monster.lean`,
`Formalized/Common/Imaginary.lean`) and of TauCeti, word for word. The definitions from
`P0036.image` to `P0036.HasCanonicalBaseProperty`, except for the theory of the ring, are those of
`Formalized/P0036/Defs.lean`, word for word, too. The other definitions of the statement file are
repeated here, and it is shown that they say the same as the definitions of the library. The
theorems themselves are proved in `Formalized/P0036.lean`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring

universe u v w u₁ u₂

namespace P0036

/-! ## The definitions of `P0036.Challenge` that are not in the library

### Stable and ω-stable theories -/

section Stable

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **order property** in `T`: in some model of `T` there are tuples
`a₀, a₁, a₂, …` and `b₀, b₁, b₂, …` such that `φ(aᵢ; bⱼ)` is true if and only if `i < j`.
(Definition 2.7.) -/
def HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
    (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- The theory `T` is **stable**: no formula `φ(x; y)` in finitely many variables has the order
property in `T`. (Proposition 2.10 and Definition 2.21.) -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ HasOrderProperty T φ

/-- The theory `T` is **ω-stable**: for every countable set `A` in a model `M` of `T` and every `n`,
there are only countably many complete types over `A` in `n` variables. Here `L[[A]]` is the
language `L` with a constant for each element of `A`, and a complete type over `A` is a complete
type of the theory of `M` in this language, in the sense of Mathlib. -/
def IsOmegaStable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M), A.Countable →
    ∀ n : ℕ, Countable ((L[[A]].completeTheory M).CompleteType (Fin n))

end Stable

/-! ### Forking and the rank of tuples in arbitrary models -/

section Rank

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  ∀ φ : L.Formula (α ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : M)) ↔ φ.Realize (Sum.elim b fun c => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type as `b`
over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (Definition 3.6.) -/
def Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, SameTypeOver L (e '' C) (c i) (e ∘ b)) ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`.
(Definition 4.3.) -/
def Forks (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, Divides (ψ l) (d l) (e '' C)) ∧
      ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Definition 4.3 and
Remark 4.4 (3).) -/
def TypeForks (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks φ b C

variable (L) in
/-- The type of the tuple `a` over the set `C` has **SU-rank at least `n`**. This is defined by
recursion on `n`. Every type has rank at least `0`. A type has rank at least `n + 1` if it has a
forking extension of rank at least `n`: in an elementary extension `N` of the model there are a set
`B` that contains `C` and a tuple `a'` with the same type as `a` over `C` such that the type of `a'`
over `B` forks over `C` and has rank at least `n`. (Definition 13.5.) -/
def SURankGE : ℕ → ∀ {M : Type (max u v)} [L.Structure M], (α → M) → Set M → Prop
  | 0, _, _, _, _ => True
  | n + 1, M, _, a, C => ∃ (N : Type (max u v)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a' : α → N)
      (B : Set N), e '' C ⊆ B ∧ SameTypeOver L (e '' C) a' (e ∘ a) ∧ TypeForks L a' B (e '' C) ∧
        SURankGE n a' B

/-- The theory `T` is **of finite SU-rank**: some number bounds the SU-rank of all elements of
models of `T` over the empty set. Then the rank of the `m`-tuples is bounded as well, for every `m`,
by the Lascar inequalities. -/
def HasBoundedSURank (T : L.Theory) : Prop :=
  ∃ n, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : Fin 1 → M),
    ¬ SURankGE L n a ∅

end Rank

/-! ### The ring of dual numbers -/

/-- The theory of the ring `ℂ[ε]` of dual numbers in the language of rings, that is, the set of all
sentences that are true in this ring. The ring consists of the elements `x + yε` with complex
numbers `x` and `y`, and `ε² = 0`; it is the ring `ℂ[x]/(x²)`. The symbols `+`, `·`, `-`, `0`, `1`
have their usual meaning (`compatibleRingOfRing`). -/
noncomputable def theory : Language.ring.Theory :=
  letI := compatibleRingOfRing (DualNumber ℂ)
  Language.ring.completeTheory (DualNumber ℂ)

/-! ### They agree with the definitions of the library -/

theorem isStable_iff {L : Language.{u, v}} {T : L.Theory} : IsStable T ↔ T.IsStable := Iff.rfl

theorem isOmegaStable_iff {L : Language.{u, v}} {T : L.Theory} :
    IsOmegaStable T ↔ T.IsOmegaStable := Iff.rfl

theorem suRankGE_iff {L : Language.{u, v}} {α : Type u₁} {n : ℕ} {M : Type (max u v)}
    [L.Structure M] {a : α → M} {C : Set M} : SURankGE L n a C ↔ L.SURankGE n a C := by
  induction n generalizing M with
  | zero => exact Iff.rfl
  | succ n ih =>
    simp only [SURankGE, Language.SURankGE, ih]
    rfl

theorem hasBoundedSURank_iff {L : Language.{u, v}} {T : L.Theory} :
    HasBoundedSURank T ↔ T.HasBoundedSURank := by
  simp only [HasBoundedSURank, suRankGE_iff]
  rfl

/-! ### The theorems -/

/-- **The ring of dual numbers does not have the canonical base property** (Loesch and Palacín,
Corollary 4.3 and the remark after it). The theory of the ring `ℂ[ε] = ℂ[x]/(x²)` is complete,
stable, ω-stable and categorical in all uncountable cardinals, and it has finite U-rank. It does not
have the canonical base property. -/
theorem theory_not_hasCanonicalBaseProperty :
    theory.IsComplete ∧ IsStable theory ∧ IsOmegaStable theory ∧
      (∀ κ : Cardinal.{0}, ℵ₀ < κ → κ.Categorical theory) ∧ HasBoundedSURank theory ∧
      ¬ HasCanonicalBaseProperty theory := by
  exact ⟨answer.1, isStable_iff.2 answer.2.1, isOmegaStable_iff.2 answer.2.2.1, answer.2.2.2.1,
    hasBoundedSURank_iff.2 answer.2.2.2.2.1, answer.2.2.2.2.2⟩

/-- **Not every stable theory of finite U-rank has the canonical base property** (Hrushovski,
Palacín and Pillay, Theorem 3.6). -/
theorem not_all_stable_hasCanonicalBaseProperty :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → IsStable T → HasBoundedSURank T →
      HasCanonicalBaseProperty T := by
  simp only [isStable_iff, hasBoundedSURank_iff]
  exact not_forall_hasCanonicalBaseProperty

end P0036
