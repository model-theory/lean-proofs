module

public import Formalized.P0025.Dichotomy.Syntax

/-!
# P0025: tables of truth values

A *table* is a pair of numbers `a`, `b`. It codes the array `β(0), β(1), …`, where `β(i)` is the
remainder of `a` modulo `(i + 1) b + 1` (Gödel's `β`-function). The entries have the following
meaning.

* `β(4 ⟨e, ⟨y, c⟩⟩)` is `1` if the relation with the number `e` is true for `(y, c)`. The pairing
  function is `⟨x, y⟩ = (x + y)² + x`.
* `β(4 ⟨e, ⟨y, c⟩⟩ + 1)` and `β(4 ⟨e, ⟨y, c⟩⟩ + 2)` are witnesses, if this is the case.
* `β(4 i + 3)` is the *level* `u i`.

The number `c` codes a finite sequence `x₀, x₁, …`, by `c = ⟨x₀, ⟨x₁, …⟩⟩`. The relations with the
numbers `8 ⟨e₁, e₂⟩ + k` for `k = 1, …, 8` are obtained from the relations with the numbers `e₁` and
`e₂` by eight operations: `y = z + 1`, `y = z₁ + z₂` and `y = z₁ z₂` for the values `z`, `z₁`, `z₂`
that `e₁` and `e₂` give for `c`; the values of `e₁` and `e₂` for `c` are equal; the first one is
smaller; `y` is the first member of `c`; the relation `e₁` is true for `y` and the sequence without
its first member; there is some `z` such that `e₁`, but not `e₂`, is true for the sequence
`⟨z, c⟩`.

`P0025.Tab l a b` says that these rules hold for all arguments up to the level `u i`, with witnesses
up to the level `u (i + 1)`, for all `i < l`, and that the levels grow and begin with a number
`u 0 ≥ l`. It is written as a bounded universal formula (`P0025.sg_tabFml`). `P0025.Div l a b` says
that the entries which are used in it exist.
-/

@[expose] public section

universe u

namespace P0025

section Defs

variable {M : Type u} [PAMinus M]

/-- The pairing function `⟨x, y⟩ = (x + y)² + x`. -/
def pr (x y : M) : M := (x + y) * (x + y) + x

/-- The number `⟨e, ⟨y, c⟩⟩`. -/
def cell (e y c : M) : M := pr e (pr y c)

/-- The number `r` is the remainder of `a` modulo `(i + 1) b + 1`. -/
def Lk (a b i r : M) : Prop := r ≤ (i + 1) * b ∧ ∃ q ≤ a, a = q * ((i + 1) * b + 1) + r

/-- The relation with the number `e` is true for `(y, c)`, according to the table. -/
def Tr (a b e y c : M) : Prop := Lk a b (4 * cell e y c) 1

/-- The same as `P0025.Tr`, as a universal statement. -/
def TrU (a b e y c : M) : Prop := ∀ r ≤ a, Lk a b (4 * cell e y c) r → r = 1

/-- The rule for one of the operations. The two forms `HU` and `HE` of the condition on the
witnesses are equivalent if the entries of the table exist. -/
def Rule (a b x' e₁ e₂ y c k : M) (HU HE : M → M → Prop) : Prop :=
  (Tr a b (8 * pr e₁ e₂ + k) y c → ∀ z₁ ≤ a, ∀ z₂ ≤ a,
    Lk a b (4 * cell (8 * pr e₁ e₂ + k) y c + 1) z₁ →
    Lk a b (4 * cell (8 * pr e₁ e₂ + k) y c + 2) z₂ → z₁ ≤ x' ∧ z₂ ≤ x' ∧ HU z₁ z₂) ∧
  ∀ z₁ ≤ x', ∀ z₂ ≤ x', HE z₁ z₂ → TrU a b (8 * pr e₁ e₂ + k) y c

/-- The rules for the eight operations. -/
def Rules (a b x' e₁ e₂ y c : M) : Prop :=
  Rule a b x' e₁ e₂ y c 1 (fun z₁ _ => TrU a b e₁ z₁ c ∧ y = z₁ + 1)
    (fun z₁ _ => Tr a b e₁ z₁ c ∧ y = z₁ + 1) ∧
  Rule a b x' e₁ e₂ y c 2 (fun z₁ z₂ => TrU a b e₁ z₁ c ∧ TrU a b e₂ z₂ c ∧ y = z₁ + z₂)
    (fun z₁ z₂ => Tr a b e₁ z₁ c ∧ Tr a b e₂ z₂ c ∧ y = z₁ + z₂) ∧
  Rule a b x' e₁ e₂ y c 3 (fun z₁ z₂ => TrU a b e₁ z₁ c ∧ TrU a b e₂ z₂ c ∧ y = z₁ * z₂)
    (fun z₁ z₂ => Tr a b e₁ z₁ c ∧ Tr a b e₂ z₂ c ∧ y = z₁ * z₂) ∧
  Rule a b x' e₁ e₂ y c 4 (fun z₁ _ => TrU a b e₁ z₁ c ∧ TrU a b e₂ z₁ c)
    (fun z₁ _ => Tr a b e₁ z₁ c ∧ Tr a b e₂ z₁ c) ∧
  Rule a b x' e₁ e₂ y c 5 (fun z₁ z₂ => TrU a b e₁ z₁ c ∧ TrU a b e₂ z₂ c ∧ z₁ < z₂)
    (fun z₁ z₂ => Tr a b e₁ z₁ c ∧ Tr a b e₂ z₂ c ∧ z₁ < z₂) ∧
  Rule a b x' e₁ e₂ y c 6 (fun z₁ _ => c = pr y z₁) (fun z₁ _ => c = pr y z₁) ∧
  Rule a b x' e₁ e₂ y c 7 (fun z₁ z₂ => c = pr z₁ z₂ ∧ TrU a b e₁ y z₂)
    (fun z₁ z₂ => c = pr z₁ z₂ ∧ Tr a b e₁ y z₂) ∧
  Rule a b x' e₁ e₂ y c 8
    (fun z₁ _ => (TrU a b e₁ 0 (pr z₁ c) ∧ ¬ Tr a b e₂ 0 (pr z₁ c)) ∧
      ∀ z ≤ z₁, z < z₁ → Tr a b e₁ 0 (pr z c) → TrU a b e₂ 0 (pr z c))
    (fun z₁ _ => Tr a b e₁ 0 (pr z₁ c) ∧ ¬ TrU a b e₂ 0 (pr z₁ c))

/-- `a` and `b` are a table of length `l`. -/
def Tab (l a b : M) : Prop :=
  (∀ r ≤ a, Lk a b 3 r → l ≤ r) ∧
  ∀ i ≤ l, i < l → ∀ x ≤ a, ∀ x' ≤ a, Lk a b (4 * i + 3) x → Lk a b (4 * (i + 1) + 3) x' →
    (x + 1) * (x + 1) ≤ x' ∧ ∀ e₁ ≤ x, ∀ e₂ ≤ x, ∀ y ≤ x, ∀ c ≤ x, Rules a b x' e₁ e₂ y c

/-- The entries of the table that are used in `P0025.Tab` exist. -/
def Div (l a b : M) : Prop :=
  (∀ i ≤ l, ∃ r ≤ a, Lk a b (4 * i + 3) r) ∧
  ∀ e ≤ 8 * pr a a + 8, ∀ y ≤ a, ∀ c ≤ pr a a, ∀ s ≤ 2, ∃ r ≤ a, Lk a b (4 * cell e y c + s) r

end Defs

/-! ### The formulas -/

/-- The formula that defines `P0025.Tab`. -/
noncomputable def tabFml : Fml (Fin 3) :=
  (show Defn (Fin 3) fun _ _ v => Tab (v 0) (v 1) (v 2) by
    dsimp only [Tab, Rules, Rule, Tr, TrU, Lk, cell, pr]
    reify).fml

/-- The formula that defines `P0025.Div`. -/
noncomputable def divFml : Fml (Fin 3) :=
  (show Defn (Fin 3) fun _ _ v => Div (v 0) (v 1) (v 2) by
    dsimp only [Div, Lk, cell, pr]
    reify).fml

theorem sg_tabFml : tabFml.sg false := rfl

theorem holds_tabFml {M : Type u} [PAMinus M] (v : Fin 3 → M) :
    tabFml.Holds v ↔ Tab (v 0) (v 1) (v 2) := Iff.rfl

theorem holds_divFml {M : Type u} [PAMinus M] (v : Fin 3 → M) :
    divFml.Holds v ↔ Div (v 0) (v 1) (v 2) := Iff.rfl

end P0025
