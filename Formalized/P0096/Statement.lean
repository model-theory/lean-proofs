module

public import Formalized.Common.DividingLines
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Basic.Countable.Defs

/-!
# P0096: strictly `n`-dependent fields, the statement

A formula `φ(x; y₁, …, yₙ)` has the `n`-independence property in a theory `T` if in some model of
`T` there are tuples `a l i` for `l < n` and `i ∈ ℕ` such that every set `R` of `n`-tuples of
indices is the set of all `(i₁, …, iₙ)` for which `φ(c; a 1 i₁, …, a n iₙ)` is true, for a
suitable tuple `c`. The theory is `n`-dependent if no formula has this property (S. Shelah,
*Definable groups for dependent and 2-dependent theories*, Sarajevo J. Math. 13 (2017), 3–25,
Definition 2.4). For `n = 1` this is NIP.

The paper on P0096, *Strictly `n`-dependent fields*, proves that for every `n ≥ 2` there is a
countable field of characteristic zero whose theory is `n`-dependent, but not `(n - 1)`-dependent
(Theorem 1.3). This answers a question of A. Chernikov and N. Hempel, *Mekler's construction and
generalized stability*, Israel J. Math. 230 (2019), 745–769, Problem 4.10.

**This file contains only the statement and checks of the definition.** The theorem is not proved
here.

As in `Formalized.Common.IndependenceProperty`, the property is stated with finite arrays: for
every `N` there is a model with an array of side `N`. By compactness this is the same as one array
with the index set `ℕ` in one model.

## Main definitions

* `FirstOrder.Language.Formula.HasIPAt φ M N`: the structure `M` contains an array of side `N`
  that witnesses the `n`-independence property of `φ`.
* `FirstOrder.Language.Theory.HasNIndependenceProperty T φ` and
  `FirstOrder.Language.Theory.IsNDependent T n`.
* `P0096.MainStatement`: Theorem 1.3 of the paper, as a proposition.
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The structure `M` contains tuples `a l i` for `l < n` and `i < N` such that every set `R` of
maps `Fin n → Fin N` is the set of all `i` for which `φ(c; a 0 (i 0), …, a (n-1) (i (n-1)))` is
true, for a suitable tuple `c`. The variables of the `l`-th block of parameters are the pairs
`(l, j)` with `j : β`. -/
def Formula.HasIPAt {n : ℕ} (φ : L.Formula (α ⊕ (Fin n × β))) (M : Type w) [L.Structure M]
    (N : ℕ) : Prop :=
  ∃ a : Fin n → Fin N → β → M, ∀ R : Set (Fin n → Fin N), ∃ c : α → M, ∀ i : Fin n → Fin N,
    φ.Realize (Sum.elim c fun p ↦ a p.1 (i p.1) p.2) ↔ i ∈ R

namespace Theory

/-- The formula `φ(x; y₁, …, yₙ)` has the `n`-independence property in `T`: for every `N` some
model of `T` contains an array of side `N` that witnesses it. -/
def HasNIndependenceProperty {n : ℕ} (T : L.Theory) (φ : L.Formula (α ⊕ (Fin n × β))) : Prop :=
  ∀ N : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIPAt M N

/-- The theory `T` is `n`-dependent: no formula `φ(x; y₁, …, yₙ)` in finitely many variables has
the `n`-independence property in `T`. All tuples `yₗ` have the same length `q`; this is no
restriction, because variables that do not occur can be added. -/
def IsNDependent (T : L.Theory) (n : ℕ) : Prop :=
  ∀ (p q : ℕ) (φ : L.Formula (Fin p ⊕ (Fin n × Fin q))), ¬ T.HasNIndependenceProperty φ

end Theory

/-- For one block of parameters, an array is a sequence as in the independence property. -/
theorem Formula.hasIPAt_one_iff (φ : L.Formula (α ⊕ (Fin 1 × β))) (M : Type w) [L.Structure M]
    (N : ℕ) : φ.HasIPAt M N ↔
      (φ.relabel (Sum.map id Prod.snd) : L.Formula (α ⊕ β)).HasIndependencePropertyAt M N := by
  have key : ∀ (c : α → M) (b : Fin N → β → M) (i : Fin N),
      (φ.relabel (Sum.map id Prod.snd) : L.Formula (α ⊕ β)).Realize (Sum.elim c (b i)) ↔
        φ.Realize (Sum.elim c fun p ↦ b i p.2) := by
    intro c b i
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with x | x <;> rfl
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a 0, fun I ↦ ?_⟩
    obtain ⟨c, hc⟩ := ha {i | i 0 ∈ I}
    refine ⟨c, fun i ↦ ?_⟩
    rw [key]
    have := hc fun _ ↦ i
    have e : (fun p : Fin 1 × β ↦ a p.1 i p.2) = fun p ↦ a 0 i p.2 := by
      funext p
      rw [Subsingleton.elim p.1 0]
    simpa [e] using this
  · rintro ⟨b, hb⟩
    refine ⟨fun _ ↦ b, fun R ↦ ?_⟩
    obtain ⟨c, hc⟩ := hb {i | (fun _ ↦ i) ∈ R}
    refine ⟨c, fun i ↦ ?_⟩
    have := (key c b (i 0)).symm.trans (hc (i 0))
    have e : (fun _ : Fin 1 ↦ i 0) = i := by
      funext l
      rw [Subsingleton.elim l 0]
    have e' : (fun p : Fin 1 × β ↦ b (i p.1) p.2) = fun p ↦ b (i 0) p.2 := by
      funext p
      rw [Subsingleton.elim p.1 0]
    simpa [e, e'] using this

namespace Theory

/-- A theory is `1`-dependent if and only if it does not have the independence property. -/
theorem isNDependent_one_iff (T : L.Theory) : T.IsNDependent 1 ↔ T.IsNIP := by
  constructor
  · intro h m n ψ hψ
    refine h m n (ψ.relabel (Sum.map id fun j ↦ ((0 : Fin 1), j))) fun N ↦ ?_
    obtain ⟨M, _, _, _, hM⟩ := hψ N
    refine ⟨M, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [Formula.hasIPAt_one_iff]
    obtain ⟨b, hb⟩ := hM
    refine ⟨b, fun I ↦ ?_⟩
    obtain ⟨a, ha⟩ := hb I
    refine ⟨a, fun i ↦ ?_⟩
    rw [← ha i, Formula.realize_relabel, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with x | x <;> rfl
  · intro h p q φ hφ
    refine h p q (φ.relabel (Sum.map id Prod.snd)) fun N ↦ ?_
    obtain ⟨M, _, _, _, hM⟩ := hφ N
    exact ⟨M, inferInstance, inferInstance, inferInstance, (Formula.hasIPAt_one_iff φ M N).1 hM⟩

end Theory

end FirstOrder.Language

namespace P0096

open FirstOrder Language

/-- Theorem 1.3 of the paper: for every `n ≥ 2` there is a countable field of characteristic zero
whose theory in the language of rings is `n`-dependent, but not `(n - 1)`-dependent. For `n = 2`
this is a `2`-dependent field with the independence property. -/
def MainStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
    letI := FirstOrder.Ring.compatibleRingOfRing K
    (Language.ring.completeTheory K).IsNDependent n ∧
      ¬ (Language.ring.completeTheory K).IsNDependent (n - 1)

end P0096
