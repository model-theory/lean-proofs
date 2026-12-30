module

public import Formalized.Common.GaugedLogic.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Topology.Algebra.Monoid

/-!
# Unbounded continuous logic: connectives, quantifiers and theories

This file contains the notions for the formulas of unbounded continuous logic that are used in
practice; see `Formalized.Common.GaugedLogic.Basic` for the definition of formulas and the source.

## Main definitions

* The connectives: `GaugedLogic.Formula.connective u φ` is the formula `u((φ i)_i)` for a continuous
  function `u` of finitely many variables, with the abbreviations `map`, `map₂`, `const`, `abs`,
  `sum`, `+`, `-`, `*`, `max`, `min`. The values are computed by `simp`.
* `GaugedLogic.Formula.value φ v`: the value of the formula `φ` at the tuple `v`.
* `GaugedLogic.Formula.sup f φ` and `GaugedLogic.Formula.inf f φ`: the quantifiers over a finite
  tuple of variables, with the cut-off `f`. Their values are given by
  `GaugedLogic.Formula.value_sup` and `GaugedLogic.Formula.value_inf`.
* `GaugedLogic.Theory L`: sets of conditions `φ = 0` for sentences `φ`, and
  `GaugedLogic.Models M T`: the conditions of `T` hold in `M` [BDHS, Definition 11.6].
-/

@[expose] public section

open FirstOrder
open scoped CompactlySupported

universe u v w w' w''

namespace GaugedLogic

variable {L : Language.{u, v}} {M : Type w} [Structure L M] {α : Type w'} {β : Type w''}

namespace BoundedFormula

/-! ### Connectives -/

variable {n : ℕ}

/-- A constant, regarded as a formula. -/
def const (c : ℝ) : BoundedFormula L α n := conn (k := 0) ⟨fun _ => c, by fun_prop⟩ Fin.elim0

/-- The formula `u(φ)` for a continuous function `u : ℝ → ℝ`. -/
def map (u : C(ℝ, ℝ)) (φ : BoundedFormula L α n) : BoundedFormula L α n :=
  conn (k := 1) ⟨fun t => u (t 0), by fun_prop⟩ fun _ => φ

/-- The formula `u(φ, ψ)` for a continuous function `u : ℝ × ℝ → ℝ`. -/
def map₂ (u : C(ℝ × ℝ, ℝ)) (φ ψ : BoundedFormula L α n) : BoundedFormula L α n :=
  conn (k := 2) ⟨fun t => u (t 0, t 1), by fun_prop⟩ ![φ, ψ]

/-- The formula `u((φ i)_i)` for a finite family of formulas `φ i` and a continuous function
`u : (ι → ℝ) → ℝ`. -/
noncomputable def connective {ι : Type*} [Finite ι] (u : C(ι → ℝ, ℝ))
    (φ : ι → BoundedFormula L α n) : BoundedFormula L α n :=
  conn ⟨fun t => u fun i => t (Finite.equivFin ι i), by fun_prop⟩
    fun i => φ ((Finite.equivFin ι).symm i)

instance : Zero (BoundedFormula L α n) := ⟨const 0⟩
instance : One (BoundedFormula L α n) := ⟨const 1⟩
instance : Neg (BoundedFormula L α n) := ⟨map ⟨fun t => -t, by fun_prop⟩⟩
instance : Add (BoundedFormula L α n) := ⟨map₂ ⟨fun t => t.1 + t.2, by fun_prop⟩⟩
instance : Sub (BoundedFormula L α n) := ⟨map₂ ⟨fun t => t.1 - t.2, by fun_prop⟩⟩
instance : Mul (BoundedFormula L α n) := ⟨map₂ ⟨fun t => t.1 * t.2, by fun_prop⟩⟩
instance : Max (BoundedFormula L α n) := ⟨map₂ ⟨fun t => max t.1 t.2, by fun_prop⟩⟩
instance : Min (BoundedFormula L α n) := ⟨map₂ ⟨fun t => min t.1 t.2, by fun_prop⟩⟩

/-- The absolute value of a formula. -/
def abs (φ : BoundedFormula L α n) : BoundedFormula L α n := φ.map ⟨fun t => |t|, by fun_prop⟩

/-- The sum of a finite family of formulas. -/
noncomputable def sum {ι : Type*} [Fintype ι] (φ : ι → BoundedFormula L α n) :
    BoundedFormula L α n :=
  connective ⟨fun t => ∑ i, t i, by fun_prop⟩ φ

variable (φ ψ : BoundedFormula L α n) (v : α → M) (x : Fin n → M)

@[simp]
theorem value_const (c : ℝ) : (const c : BoundedFormula L α n).value v x = c := rfl

@[simp]
theorem value_map (u : C(ℝ, ℝ)) : (φ.map u).value v x = u (φ.value v x) := rfl

@[simp]
theorem value_map₂ (u : C(ℝ × ℝ, ℝ)) :
    (map₂ u φ ψ).value v x = u (φ.value v x, ψ.value v x) := rfl

@[simp]
theorem value_connective {ι : Type*} [Finite ι] (u : C(ι → ℝ, ℝ)) (φ : ι → BoundedFormula L α n) :
    (connective u φ).value v x = u fun i => (φ i).value v x := by
  simp [connective, value]

@[simp]
theorem value_zero : (0 : BoundedFormula L α n).value v x = 0 := rfl

@[simp]
theorem value_one : (1 : BoundedFormula L α n).value v x = 1 := rfl

@[simp]
theorem value_neg : (-φ).value v x = -φ.value v x := rfl

@[simp]
theorem value_add : (φ + ψ).value v x = φ.value v x + ψ.value v x := rfl

@[simp]
theorem value_sub : (φ - ψ).value v x = φ.value v x - ψ.value v x := rfl

@[simp]
theorem value_mul : (φ * ψ).value v x = φ.value v x * ψ.value v x := rfl

@[simp]
theorem value_max : (max φ ψ).value v x = max (φ.value v x) (ψ.value v x) := rfl

@[simp]
theorem value_min : (min φ ψ).value v x = min (φ.value v x) (ψ.value v x) := rfl

@[simp]
theorem value_abs : φ.abs.value v x = |φ.value v x| := rfl

@[simp]
theorem value_sum {ι : Type*} [Fintype ι] (φ : ι → BoundedFormula L α n) :
    (sum φ).value v x = ∑ i, (φ i).value v x := by
  simp [sum]

end BoundedFormula

namespace Formula

/-! ### Formulas without variables that are bound outside

From here on we work with `GaugedLogic.Formula`; the more general formulas above are only needed
for inductions. -/

/-- The value of a formula at a tuple. -/
noncomputable def value (φ : Formula L α) (v : α → M) : ℝ := BoundedFormula.value φ v Fin.elim0

theorem value_def (φ : Formula L α) (v : α → M) (x : Fin 0 → M) :
    φ.value v = BoundedFormula.value φ v x := by
  rw [value, Subsingleton.elim x Fin.elim0]

/-- Renaming of the free variables. Several variables may get the same name. -/
def relabel (φ : Formula L α) (g : α → β) : Formula L β := φ.rename (Sum.map g id)

@[simp]
theorem value_relabel (φ : Formula L α) (g : α → β) (v : β → M) :
    (φ.relabel g).value v = φ.value (v ∘ g) := by
  rw [relabel, value, BoundedFormula.value_rename, φ.value_def]
  rfl

/-- A formula with `n` further variables, regarded as a formula with more free variables. -/
def _root_.GaugedLogic.BoundedFormula.toFormula {n : ℕ} (φ : BoundedFormula L α n) :
    Formula L (α ⊕ Fin n) :=
  φ.rename .inl

theorem _root_.GaugedLogic.BoundedFormula.value_toFormula {n : ℕ} (φ : BoundedFormula L α n)
    (v : α ⊕ Fin n → M) : φ.toFormula.value v = φ.value (v ∘ .inl) (v ∘ .inr) := by
  rw [value, BoundedFormula.toFormula, BoundedFormula.value_rename]
  rfl

/-- Every formula contains only finitely many free variables. -/
theorem exists_finset_relabel_eq (φ : Formula L α) :
    ∃ (s : Finset α) (ψ : Formula L s), ψ.relabel (↑) = φ :=
  BoundedFormula.exists_finset_rename_eq φ

theorem relabel_relabel {γ : Type*} (φ : Formula L α) (g : α → β) (h : β → γ) :
    (φ.relabel g).relabel h = φ.relabel (h ∘ g) := by
  rw [relabel, relabel, relabel, BoundedFormula.rename_rename, Sum.map_comp_map]
  rfl

@[simp]
theorem relabel_id (φ : Formula L α) : φ.relabel id = φ := by
  rw [relabel, Sum.map_id_id, BoundedFormula.rename_id]

/-- Every formula contains only finitely many free variables. -/
theorem exists_fin_relabel_eq (φ : Formula L α) :
    ∃ (n : ℕ) (g : Fin n → α) (ψ : Formula L (Fin n)), ψ.relabel g = φ := by
  obtain ⟨s, ψ, h⟩ := φ.exists_finset_relabel_eq
  refine ⟨s.card, fun i => s.equivFin.symm i, ψ.relabel s.equivFin, ?_⟩
  rw [relabel_relabel, ← h]
  congr 1
  funext a
  simp

/-- Every formula in the variables `α ⊕ β` contains only finitely many of the variables in `β`. -/
theorem exists_finset_relabel_sumMap_eq (φ : Formula L (α ⊕ β)) :
    ∃ (s : Finset β) (ψ : Formula L (α ⊕ s)), ψ.relabel (Sum.map id (↑)) = φ := by
  obtain ⟨s, ψ, h⟩ := φ.exists_finset_relabel_eq
  refine ⟨s.toRight, ψ.relabel fun z => match z with
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, hb⟩ => .inr ⟨b, Finset.mem_toRight.2 hb⟩, ?_⟩
  rw [relabel_relabel, ← h]
  congr 1
  funext ⟨z, hz⟩
  rcases z with z | z <;> rfl

/-- Every formula in the variables `α ⊕ β` with a finite type `β` can be obtained by renaming the
variables from a formula whose variables are numbered. -/
theorem exists_fin_relabel_sumMap_eq [Finite β] (φ : Formula L (α ⊕ β)) :
    ∃ (n : ℕ) (g : Fin n → α) (ψ : Formula L (Fin n ⊕ Fin (Nat.card β))),
      ψ.relabel (Sum.map g (Finite.equivFin β).symm) = φ := by
  obtain ⟨s, ψ, h⟩ := (φ.relabel Sum.swap).exists_finset_relabel_sumMap_eq
  refine ⟨s.card, fun i => s.equivFin.symm i,
    ψ.relabel (Sum.elim (.inr ∘ Finite.equivFin β) (.inl ∘ s.equivFin)), ?_⟩
  have h' : φ = (ψ.relabel (Sum.map id (↑))).relabel Sum.swap := by
    rw [h, relabel_relabel, Sum.swap_swap_eq, relabel_id]
  rw [h', relabel_relabel, relabel_relabel]
  congr 1
  funext z
  rcases z with z | z <;> simp

/-- The equation `s = t`, with the value `0` if it is true and the value `1` if it is false. -/
def eq (s t : L.Term α) : Formula L α :=
  BoundedFormula.eq (s.relabel Sum.inl) (t.relabel Sum.inl)

/-- The atomic formula `R(t₁, …, tₖ)`. -/
def rel {k : ℕ} (R : L.Relations k) (t : Fin k → L.Term α) : Formula L α :=
  BoundedFormula.rel R fun i => (t i).relabel Sum.inl

/-- The gauge `ht t` of a term `t`. -/
def ht (t : L.Term α) : Formula L α := BoundedFormula.ht (t.relabel Sum.inl)

@[simp]
theorem value_eq (s t : L.Term α) (v : α → M) :
    (eq s t : Formula L α).value v = eqValue (termValue v s) (termValue v t) := by
  simp only [value, eq, BoundedFormula.value, termValue_relabel, Sum.elim_comp_inl]

@[simp]
theorem value_rel {k : ℕ} (R : L.Relations k) (t : Fin k → L.Term α) (v : α → M) :
    (rel R t : Formula L α).value v = relMap R fun i => termValue v (t i) := by
  simp only [value, rel, BoundedFormula.value, termValue_relabel, Sum.elim_comp_inl]

@[simp]
theorem value_ht (t : L.Term α) (v : α → M) :
    (ht t : Formula L α).value v = gauge L (termValue v t) := by
  simp only [value, ht, BoundedFormula.value, termValue_relabel, Sum.elim_comp_inl]

/-- A constant, regarded as a formula. -/
abbrev const (c : ℝ) : Formula L α := BoundedFormula.const c

/-- The formula `u(φ)` for a continuous function `u : ℝ → ℝ`. -/
abbrev map (u : C(ℝ, ℝ)) (φ : Formula L α) : Formula L α := BoundedFormula.map u φ

/-- The formula `u(φ, ψ)` for a continuous function `u : ℝ × ℝ → ℝ`. -/
abbrev map₂ (u : C(ℝ × ℝ, ℝ)) (φ ψ : Formula L α) : Formula L α := BoundedFormula.map₂ u φ ψ

/-- The formula `u((φ i)_i)` for a finite family of formulas `φ i` and a continuous function
`u : (ι → ℝ) → ℝ`. -/
noncomputable abbrev connective {ι : Type*} [Finite ι] (u : C(ι → ℝ, ℝ)) (φ : ι → Formula L α) :
    Formula L α :=
  BoundedFormula.connective u φ

/-- The absolute value of a formula. -/
abbrev abs (φ : Formula L α) : Formula L α := BoundedFormula.abs φ

/-- The sum of a finite family of formulas. -/
noncomputable abbrev sum {ι : Type*} [Fintype ι] (φ : ι → Formula L α) : Formula L α :=
  BoundedFormula.sum φ

section Connectives

variable (φ ψ : Formula L α) (v : α → M)

@[simp]
theorem value_const (c : ℝ) : (const c : Formula L α).value v = c := rfl

@[simp]
theorem value_map (u : C(ℝ, ℝ)) : (φ.map u).value v = u (φ.value v) := rfl

@[simp]
theorem value_map₂ (u : C(ℝ × ℝ, ℝ)) : (map₂ u φ ψ).value v = u (φ.value v, ψ.value v) := rfl

@[simp]
theorem value_connective {ι : Type*} [Finite ι] (u : C(ι → ℝ, ℝ)) (φ : ι → Formula L α) :
    (connective u φ).value v = u fun i => (φ i).value v :=
  BoundedFormula.value_connective v _ u φ

@[simp]
theorem value_zero : (0 : Formula L α).value v = 0 := rfl

@[simp]
theorem value_one : (1 : Formula L α).value v = 1 := rfl

@[simp]
theorem value_neg : (-φ : Formula L α).value v = -φ.value v := rfl

@[simp]
theorem value_add : (φ + ψ : Formula L α).value v = φ.value v + ψ.value v := rfl

@[simp]
theorem value_sub : (φ - ψ : Formula L α).value v = φ.value v - ψ.value v := rfl

@[simp]
theorem value_mul : (φ * ψ : Formula L α).value v = φ.value v * ψ.value v := rfl

@[simp]
theorem value_max : (max φ ψ : Formula L α).value v = max (φ.value v) (ψ.value v) := rfl

@[simp]
theorem value_min : (min φ ψ : Formula L α).value v = min (φ.value v) (ψ.value v) := rfl

@[simp]
theorem value_abs : φ.abs.value v = |φ.value v| := rfl

@[simp]
theorem value_sum {ι : Type*} [Fintype ι] (φ : ι → Formula L α) :
    (sum φ).value v = ∑ i, (φ i).value v :=
  BoundedFormula.value_sum v _ φ

end Connectives

/-! ### Quantifiers -/

theorem _root_.GaugedLogic.tupleGauge_comp_equiv {ι ι' : Type*} (e : ι ≃ ι') (x : ι' → M) :
    tupleGauge L (x ∘ e) = tupleGauge L x :=
  e.iSup_comp (g := fun i => gauge L (x i))

/-- The formula `sup_y f(ht y) · φ(x, y)`, where `y` is a finite tuple of variables and `f` is a
continuous function with compact support. -/
noncomputable def sup [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula L (α ⊕ β)) : Formula L α :=
  BoundedFormula.sup (m := Nat.card β) f
    (φ.rename (Sum.elim (Sum.map id fun b => Fin.natAdd 0 (Finite.equivFin β b)) Fin.elim0))

/-- The formula `inf_y f(ht y) · φ(x, y)`, where `y` is a finite tuple of variables and `f` is a
continuous function with compact support. -/
noncomputable def inf [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula L (α ⊕ β)) : Formula L α :=
  -sup f (-φ)

/-- The value of a supremum: it is the maximum of `0` and of the supremum of the numbers
`f(ht y) · φ(x, y)`. -/
theorem value_sup [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula L (α ⊕ β)) (v : α → M) :
    (sup f φ).value v = max 0 (⨆ y : β → M, f (tupleGauge L y) * φ.value (Sum.elim v y)) := by
  rw [value, sup, BoundedFormula.value]
  congr 1
  rw [← ((Finite.equivFin β).arrowCongr (Equiv.refl M)).iSup_comp]
  refine iSup_congr fun y => ?_
  rw [BoundedFormula.value_rename, φ.value_def]
  congr 2
  · exact tupleGauge_comp_equiv (Finite.equivFin β).symm y
  · funext z
    rcases z with z | z
    · rfl
    · simp

/-- The value of an infimum: it is the minimum of `0` and of the infimum of the numbers
`f(ht y) · φ(x, y)`. -/
theorem value_inf [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula L (α ⊕ β)) (v : α → M) :
    (inf f φ).value v = min 0 (⨅ y : β → M, f (tupleGauge L y) * φ.value (Sum.elim v y)) := by
  have h (g : (β → M) → ℝ) : ⨆ y, -g y = -⨅ y, g y := by
    rw [iSup, iInf, ← Real.sSup_neg]
    congr 1
    ext t
    simp [neg_eq_iff_eq_neg]
  simp only [inf, value_neg, value_sup, mul_neg, h]
  rw [← neg_zero, max_neg_neg, neg_neg, neg_zero]

/-- The sentence `sup_x f(ht x) · φ(x)`, where `x` is the tuple of all free variables of `φ`. -/
noncomputable def supAll [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula L β) : Sentence L :=
  sup f (φ.relabel Sum.inr)

end Formula

/-! ### Sentences and theories -/

/-- The value of a sentence in a structure. -/
noncomputable def Sentence.valueIn (φ : Sentence L) (M : Type w) [Structure L M] : ℝ :=
  Formula.value φ (Empty.elim : Empty → M)

theorem Sentence.valueIn_def (φ : Sentence L) (v : Empty → M) :
    φ.valueIn M = Formula.value φ v := by
  rw [Sentence.valueIn, Subsingleton.elim v]

theorem Formula.valueIn_supAll [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula L β) :
    (φ.supAll f).valueIn M = max 0 (⨆ x : β → M, f (tupleGauge L x) * φ.value x) := by
  rw [Sentence.valueIn, supAll, value_sup]
  simp only [value_relabel, Sum.elim_comp_inr]

/-- A theory is a set of sentences `φ`, regarded as the set of the conditions `φ = 0`. -/
abbrev Theory (L : Language.{u, v}) := Set (Sentence L)

/-- The structure `M` satisfies the conditions `φ = 0` for all elements `φ` of `T`. -/
def Models (M : Type w) [Structure L M] (T : Theory L) : Prop := ∀ φ ∈ T, φ.valueIn M = 0

theorem Models.mono {T T' : Theory L} (h : Models M T') (hT : T ⊆ T') : Models M T :=
  fun φ hφ => h φ (hT hφ)

@[simp]
theorem models_empty : Models M (∅ : Theory L) := fun _ h => h.elim

theorem models_union {T T' : Theory L} : Models M (T ∪ T') ↔ Models M T ∧ Models M T' := by
  simp only [Models, Set.mem_union, or_imp, forall_and]

theorem models_iUnion {ι : Sort*} {T : ι → Theory L} :
    Models M (⋃ i, T i) ↔ ∀ i, Models M (T i) := by
  simp only [Models, Set.mem_iUnion, forall_exists_index]
  exact forall_comm

end GaugedLogic
