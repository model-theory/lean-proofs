module

public import Formalized.P0102.Standard

/-!
# P0160: stability of the model companion of globally valued fields, the statement

For `e ≥ 0` let `T*_e` be the model companion of the theory of globally valued fields with
Archimedean error at most `e`, in unbounded continuous logic (`P0102.Tstar e`; see
`Formalized.P0102`). The paper on P0160, *Stability of existentially closed globally valued
fields*, proves that `T*_e` is stable: for every formula `φ(x, y)`, every bound `R` and all real
numbers `α < β` there is a number `N` such that no model of `T*_e` contains tuples `a_1, …, a_N`
and `b_1, …, b_N` of elements of height at most `R` with `φ(a_i, b_j) ≤ α` for `i < j` and
`φ(a_i, b_j) ≥ β` for `i > j` (Definition 2.2 and Theorem 1.1 of the paper).

Theorem 1.1 for any model companion is proved in `Formalized.P0160.StableCompanion`.
The formulation with a fixed gap is in `Formalized.P0160.UniformGap`. The separate identification
with the common theory of standard fields is discussed in `Formalized.P0160.StableStandard`.
Corollary 1.2 of the paper says that every formula without quantifiers is stable in the theory of
all globally valued fields. It is proved in `Formalized.P0160.FullSymmetry`; the case where one of
the two tuples of variables is a single variable has a shorter proof in
`Formalized.P0160.OneVariable`.

## Main definitions

* `P0160.HasOrderPattern φ M R α β N`: the structure `M` contains an order pattern of length `N`
  for the formula `φ`, with the bounds `α` and `β`, in the set of the elements of gauge at most `R`.
* `P0160.IsStableFormula Δ T φ` and `P0160.IsStable Δ T`: Definition 2.2 of the paper, for a theory
  `T` of an arbitrary language of unbounded continuous logic.
* `P0160.MainStatement`: Theorem 1.1 formulated using the common theory of the standard fields.

## The definition and the literature

In continuous logic a formula `φ(x, y)` is called stable if for every `ε > 0` there is no infinite
sequence `(a_i, b_i)` with `|φ(a_i, b_j) - φ(a_j, b_i)| ≥ ε` for all `i < j` (I. Ben Yaacov and A.
Usvyatsov, *Continuous first order logic and local stability*, Trans. Amer. Math. Soc. 362 (2010),
Section 7). In unbounded continuous logic the tuples range over a set on which the gauge is
bounded; without this bound the powers of an element of positive height give an order pattern for
a formula without quantifiers (Section 1.2 of the paper). On such a set the values of a formula
are bounded. So by the theorem of Ramsey a sequence as above has a subsequence on which the values
`φ(a_i, b_j)` with `i < j` lie below a number `α` and those with `i > j` above a number `β > α`,
or the other way round, and the second case becomes the first one if the order of the indices is
reversed (`P0160.hasOrderPattern_of_reversed`). The definition here asks for more than the absence
of an infinite pattern in every model: the length `N` is the same for all models of the theory.
For a theory whose class of models is closed under ultraproducts the two are equivalent.
-/

@[expose] public section

open FirstOrder GaugedLogic

namespace P0160

universe u v w

variable {L : Language.{u, v}}

/-- The structure `M` contains an order pattern of length `N` for the formula `φ(x, y)`: tuples
`a_0, …, a_{N-1}` and `b_0, …, b_{N-1}` of elements of gauge at most `R` such that
`φ(a_i, b_j) ≤ α` for `i < j` and `φ(a_i, b_j) ≥ β` for `i > j`. -/
def HasOrderPattern {m n : ℕ} (φ : Formula L (Fin m ⊕ Fin n)) (M : Type w) [Structure L M]
    (R α β : ℝ) (N : ℕ) : Prop :=
  ∃ (a : Fin N → Fin m → M) (b : Fin N → Fin n → M),
    (∀ i k, gauge L (a i k) ≤ R) ∧ (∀ i k, gauge L (b i k) ≤ R) ∧
      ∀ i j, (i < j → φ.value (Sum.elim (a i) (b j)) ≤ α) ∧
        (j < i → β ≤ φ.value (Sum.elim (a i) (b j)))

/-- A pattern with the two inequalities exchanged is an order pattern for the reversed order of the
indices. -/
theorem hasOrderPattern_of_reversed {m n : ℕ} {φ : Formula L (Fin m ⊕ Fin n)} {M : Type w}
    [Structure L M] {R α β : ℝ} {N : ℕ} (a : Fin N → Fin m → M) (b : Fin N → Fin n → M)
    (ha : ∀ i k, gauge L (a i k) ≤ R) (hb : ∀ i k, gauge L (b i k) ≤ R)
    (h : ∀ i j, (i < j → β ≤ φ.value (Sum.elim (a i) (b j))) ∧
      (j < i → φ.value (Sum.elim (a i) (b j)) ≤ α)) :
    HasOrderPattern φ M R α β N :=
  ⟨fun i => a i.rev, fun i => b i.rev, fun _ k => ha _ k, fun _ k => hb _ k, fun i j =>
    ⟨fun hij => (h i.rev j.rev).2 (Fin.rev_lt_rev.2 hij),
      fun hji => (h i.rev j.rev).1 (Fin.rev_lt_rev.2 hji)⟩⟩

/-- An order pattern contains the order patterns of all smaller lengths. -/
theorem HasOrderPattern.mono {m n : ℕ} {φ : Formula L (Fin m ⊕ Fin n)} {M : Type w}
    [Structure L M] {R α β : ℝ} {N N' : ℕ} (h : HasOrderPattern φ M R α β N) (hN : N' ≤ N) :
    HasOrderPattern φ M R α β N' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨fun i => a (Fin.castLE hN i), fun i => b (Fin.castLE hN i), fun _ k => ha _ k,
    fun _ k => hb _ k, fun i j => ⟨fun hij => (hab _ _).1 (by simpa using hij),
      fun hji => (hab _ _).2 (by simpa using hji)⟩⟩

/-- The formula `φ(x, y)` is stable in the theory `T` (Definition 2.2 of the paper): for every bound
`R` on the gauge and all `α < β` there is a number `N` such that no model of `T` contains an order
pattern of length `N`. The models are the structures of the universe `w` that satisfy the bounds
`Δ` of the language. -/
def IsStableFormula (Δ : Moduli L) (T : Theory L) {m n : ℕ} (φ : Formula L (Fin m ⊕ Fin n)) :
    Prop :=
  ∀ R α β : ℝ, α < β → ∃ N : ℕ, ∀ M : Str.{u, v, w} Δ, Models M T →
    ¬ HasOrderPattern φ M R α β N

/-- The theory `T` is stable: every formula is stable in `T`. -/
def IsStable (Δ : Moduli L) (T : Theory L) : Prop :=
  ∀ (m n : ℕ) (φ : Formula L (Fin m ⊕ Fin n)), IsStableFormula.{u, v, w} Δ T φ

/-- A theory all of whose models are models of a stable theory is stable. In particular every
completion of a stable theory is stable, with the same numbers `N`. -/
theorem IsStable.of_models {Δ : Moduli L} {T T' : Theory L} (h : IsStable.{u, v, w} Δ T)
    (hT : ∀ M : Str.{u, v, w} Δ, Models M T' → Models M T) : IsStable.{u, v, w} Δ T' :=
  fun m n φ R α β hαβ => (h m n φ R α β hαβ).imp fun _ hN M hM => hN M (hT M hM)

/-- **Theorem 1.1 of the paper on P0160, as a proposition.** For every `e ≥ 0` the model companion
`T*_e` of the theory of globally valued fields with Archimedean error at most `e` is stable. The
gauge of the language of globally valued fields is the height `ht x = h(x, 1)` of an element.
Here `T*_e` denotes the common theory of the standard fields. -/
def MainStatement : Prop :=
  ∀ e : ℝ, 0 ≤ e → IsStable.{0, 0, w} (P0102.moduli e) (P0102.Tstar e)

end P0160
