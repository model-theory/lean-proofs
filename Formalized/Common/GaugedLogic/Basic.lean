module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Unbounded continuous logic: structures and formulas

In continuous logic the predicates of a structure take real values. In *unbounded* (or *gauged*)
continuous logic these values need not be bounded. Instead, every structure has a *gauge*, a
function with values in `[0, ∞)`, and the symbols of the language are bounded on the sets on which
the gauge is bounded; the bounds are part of the language. The quantifiers contain a cut-off, a
continuous function of the gauge with compact support, so that the values of all formulas are
finite and the compactness theorem holds.

The logic is due to I. Ben Yaacov, *Continuous first order logic for unbounded metric structures*.
We follow Section 11 of I. Ben Yaacov, P. Destic, E. Hrushovski and M. Szachniewicz, *Globally
valued fields: foundations*, arXiv 2409.04570 (cited as [BDHS]), where the logic is described for
structures without a metric, that is, with the equality as a predicate.

## Main definitions

* `GaugedLogic.Structure L M`: the interpretation of the symbols of the language `L` in the set `M`,
  together with a gauge. The predicate symbols are interpreted by real functions.
* `GaugedLogic.Moduli L`: gauge moduli for the symbols of `L`. A language in the sense of [BDHS,
  Definition 11.1] is a pair of a language `L` and of moduli `Δ : Moduli L`.
* `GaugedLogic.IsGauged Δ M`: the structure `M` satisfies the bounds that are given by the moduli
  [BDHS, Definition 11.3].
* `GaugedLogic.Str Δ`: the type of all structures that satisfy the bounds. These are the structures
  in the sense of [BDHS].
* `GaugedLogic.BoundedFormula L α n` and `GaugedLogic.BoundedFormula.value`: formulas and their
  values [BDHS, Definition 11.5]. The formulas in the usual sense, `GaugedLogic.Formula L α`, with
  the quantifiers over finite tuples of variables, and theories are treated in
  `Formalized.Common.GaugedLogic.Formula`.

## Differences from the source

All of them are inessential.

* A modulus is an arbitrary function. In [BDHS] it is moreover increasing, continuous from the right
  and positive. The bounds `ht x < r → ht (f x) ≤ Δ r` for all `r > 0` do not change if `Δ r` is
  replaced by the infimum of the numbers `Δ s` with `s > r`, and this gives an increasing function
  that is continuous from the right. Constants are function symbols of arity `0`.
* The cut-offs are defined on `ℝ` and not only on `[0, ∞)`. Only their values on `[0, ∞)` matter,
  and every function `g` on `[0, ∞)` extends to the function `g ∘ |·|` on `ℝ`.
* The formulas contain only suprema. Infima are defined by `inf f φ = - sup f (- φ)`, and
  `GaugedLogic.Formula.value_inf` shows that this has the value that [BDHS] prescribes.

A structure may be empty if the language has no constant symbols. Most theorems on structures assume
that there is a constant symbol, `[Nonempty (L.Functions 0)]`; then every structure contains an
element whose gauge is bounded in terms of the moduli.
-/

@[expose] public section

open FirstOrder
open scoped CompactlySupported

universe u v w w' w''

namespace GaugedLogic

/-! ### Structures -/

/-- The data of a structure of unbounded continuous logic: the function symbols of `L` are
interpreted by functions, the predicate symbols by real functions, and there is a *gauge*. The
conditions on these data are stated in `GaugedLogic.IsGauged`. -/
@[ext]
class Structure (L : Language.{u, v}) (M : Type w) where
  /-- The interpretation of the function symbols. -/
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M
  /-- The interpretation of the predicate symbols. -/
  relMap : ∀ {n : ℕ}, L.Relations n → (Fin n → M) → ℝ
  /-- The gauge, which is called the height in [BDHS]. -/
  gauge (L) : M → ℝ

export Structure (funMap relMap gauge)

/-- The gauge of a finite tuple is the maximum of the gauges of its entries (and `0` for the empty
tuple). -/
noncomputable def tupleGauge (L : Language.{u, v}) {M : Type w} [Structure L M] {ι : Type*}
    (x : ι → M) : ℝ :=
  ⨆ i, gauge L (x i)

/-- Gauge moduli for the symbols of a language: the function `Δ.func f` bounds the gauge of the
values of the function symbol `f`, and `Δ.rel R` bounds the absolute values of the predicate symbol
`R`, in terms of a bound for the gauge of the arguments. -/
structure Moduli (L : Language.{u, v}) where
  /-- The gauge modulus of a function symbol. -/
  func : ∀ {n : ℕ}, L.Functions n → ℝ → ℝ
  /-- The gauge modulus of a predicate symbol. -/
  rel : ∀ {n : ℕ}, L.Relations n → ℝ → ℝ

/-- The conditions on a structure [BDHS, Definition 11.3]: the gauge is not negative, and for every
`r > 0`, on tuples of gauge less than `r` the gauge of the value of a function symbol `f` is at most
`Δ.func f r`, and the absolute value of a predicate symbol `R` is at most `Δ.rel R r`. -/
structure IsGauged {L : Language.{u, v}} (Δ : Moduli L) (M : Type w) [Structure L M] : Prop where
  gauge_nonneg : ∀ x : M, 0 ≤ gauge L x
  gauge_funMap_le : ∀ {n : ℕ} (f : L.Functions n) (r : ℝ), 0 < r → ∀ x : Fin n → M,
    (∀ i, gauge L (x i) < r) → gauge L (funMap f x) ≤ Δ.func f r
  abs_relMap_le : ∀ {n : ℕ} (R : L.Relations n) (r : ℝ), 0 < r → ∀ x : Fin n → M,
    (∀ i, gauge L (x i) < r) → |relMap R x| ≤ Δ.rel R r

/-- The type of all structures for the language `L` with the gauge moduli `Δ`, in the sense of
[BDHS, Definition 11.3]: a set with an interpretation of the symbols and a gauge, such that the
bounds given by `Δ` hold. -/
structure Str {L : Language.{u, v}} (Δ : Moduli L) where
  /-- The underlying set. -/
  carrier : Type w
  /-- The interpretation of the symbols, and the gauge. -/
  [str : Structure L carrier]
  isGauged : IsGauged Δ carrier

instance {L : Language.{u, v}} {Δ : Moduli L} : CoeSort (Str.{u, v, w} Δ) (Type w) :=
  ⟨Str.carrier⟩

attribute [instance] Str.str

/-- If the language has a constant symbol, then all structures are nonempty. -/
instance {L : Language.{u, v}} {Δ : Moduli L} [h : Nonempty (L.Functions 0)] (M : Str.{u, v, w} Δ) :
    Nonempty M :=
  h.elim fun c => ⟨funMap c Fin.elim0⟩

variable {L : Language.{u, v}} {M : Type w} [Structure L M] {α : Type w'} {β : Type w''}

/-! ### Terms -/

/-- The value of a term at a tuple. -/
def termValue (v : α → M) : L.Term α → M
  | .var i => v i
  | .func f t => funMap f fun i => termValue v (t i)

@[simp]
theorem termValue_var (v : α → M) (i : α) : termValue v (.var i : L.Term α) = v i := rfl

@[simp]
theorem termValue_func (v : α → M) {n : ℕ} (f : L.Functions n) (t : Fin n → L.Term α) :
    termValue v (.func f t) = funMap f fun i => termValue v (t i) := rfl

theorem termValue_relabel (t : L.Term α) (g : α → β) (v : β → M) :
    termValue v (t.relabel g) = termValue (v ∘ g) t := by
  induction t with
  | var i => rfl
  | func f t ih => simp only [Language.Term.relabel, termValue_func, ih]

/-- The value of an equation `x = y`: it is `0` if the equation is true, and `1` if it is false. -/
noncomputable def eqValue (x y : M) : ℝ :=
  open Classical in if x = y then 0 else 1

@[simp]
theorem eqValue_self (x : M) : eqValue x x = 0 := by simp [eqValue]

theorem eqValue_of_ne {x y : M} (h : x ≠ y) : eqValue x y = 1 := by simp [eqValue, h]

@[simp]
theorem eqValue_eq_zero_iff {x y : M} : eqValue x y = 0 ↔ x = y := by
  by_cases h : x = y <;> simp [eqValue, h]

theorem eqValue_eq_zero_or_one (x y : M) : eqValue x y = 0 ∨ eqValue x y = 1 := by
  by_cases h : x = y <;> simp [eqValue, h]

theorem eqValue_nonneg (x y : M) : 0 ≤ eqValue x y := by
  rcases eqValue_eq_zero_or_one x y with h | h <;> simp [h]

theorem eqValue_le_one (x y : M) : eqValue x y ≤ 1 := by
  rcases eqValue_eq_zero_or_one x y with h | h <;> simp [h]

theorem eq_of_eqValue_lt_one {x y : M} (h : eqValue x y < 1) : x = y := by
  by_contra hxy
  exact h.ne (eqValue_of_ne hxy)

/-! ### Formulas -/

/-- Formulas with free variables in `α` and with `n` further variables, which are bound by the
quantifiers around the formula. (Here a quantifier over `m` variables binds the last `m` of `n + m`
variables.) Formulas in the usual sense are the elements of `GaugedLogic.Formula L α`, where
`n = 0`. -/
inductive BoundedFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type (max u v w)
  /-- The equation `s = t`. -/
  | eq {n : ℕ} (s t : L.Term (α ⊕ Fin n)) : BoundedFormula L α n
  /-- The atomic formula `R(t₁, …, tₖ)` for a predicate symbol `R`. -/
  | rel {n k : ℕ} (R : L.Relations k) (t : Fin k → L.Term (α ⊕ Fin n)) : BoundedFormula L α n
  /-- The gauge `ht t` of a term `t`. -/
  | ht {n : ℕ} (t : L.Term (α ⊕ Fin n)) : BoundedFormula L α n
  /-- The formula `u(φ₁, …, φₖ)` for a continuous function `u : ℝᵏ → ℝ`. -/
  | conn {n k : ℕ} (u : C(Fin k → ℝ, ℝ)) (φ : Fin k → BoundedFormula L α n) : BoundedFormula L α n
  /-- The formula `sup_y f(ht y) · φ(x, y)`, where `y` is a tuple of `m` variables and `f` is a
  continuous function with compact support. -/
  | sup {n m : ℕ} (f : C_c(ℝ, ℝ)) (φ : BoundedFormula L α (n + m)) : BoundedFormula L α n

/-- The formulas of unbounded continuous logic with free variables in `α`. -/
abbrev Formula (L : Language.{u, v}) (α : Type w) := BoundedFormula L α 0

/-- Sentences are formulas without free variables. -/
abbrev Sentence (L : Language.{u, v}) := Formula L Empty

namespace BoundedFormula

/-- The value of a formula at a tuple [BDHS, Definition 11.5]. An equation has the value `0` if it
is true and the value `1` if it is false. A supremum is replaced by `0` if it is negative. -/
noncomputable def value : ∀ {n : ℕ}, BoundedFormula L α n → (α → M) → (Fin n → M) → ℝ
  | _, eq s t, v, x => eqValue (termValue (Sum.elim v x) s) (termValue (Sum.elim v x) t)
  | _, rel R t, v, x => relMap R fun i => termValue (Sum.elim v x) (t i)
  | _, ht t, v, x => gauge L (termValue (Sum.elim v x) t)
  | _, conn u φ, v, x => u fun i => (φ i).value v x
  | _, sup (m := m) f φ, v, x =>
      max 0 (⨆ y : Fin m → M, f (tupleGauge L y) * φ.value v (Fin.append x y))

/-- The extension of a map between variables to `m` new bound variables. -/
def liftVar {n k : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k) (m : ℕ) : α ⊕ Fin (n + m) → β ⊕ Fin (k + m)
  | .inl a => Sum.map id (Fin.castAdd m) (g (.inl a))
  | .inr i => Fin.addCases (fun j => Sum.map id (Fin.castAdd m) (g (.inr j)))
      (fun j => .inr (Fin.natAdd k j)) i

/-- Renaming of the variables that are not bound in the formula. Free variables may become bound
variables, and several variables may get the same name. -/
def rename : ∀ {n k : ℕ}, BoundedFormula L α n → (α ⊕ Fin n → β ⊕ Fin k) → BoundedFormula L β k
  | _, _, eq s t, g => eq (s.relabel g) (t.relabel g)
  | _, _, rel R t, g => rel R fun i => (t i).relabel g
  | _, _, ht t, g => ht (t.relabel g)
  | _, _, conn u φ, g => conn u fun i => (φ i).rename g
  | _, _, sup f φ, g => sup f (φ.rename (liftVar g _))

theorem termValue_relabel_sumElim {n k : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k) (t : L.Term (α ⊕ Fin n))
    (v : β → M) (x : Fin k → M) :
    termValue (Sum.elim v x) (t.relabel g) = termValue
      (Sum.elim (fun a => Sum.elim v x (g (.inl a))) fun i => Sum.elim v x (g (.inr i))) t := by
  rw [termValue_relabel]
  congr 1
  funext i
  rcases i with i | i <;> rfl

theorem value_rename {n : ℕ} (φ : BoundedFormula L α n) {k : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k)
    (v : β → M) (x : Fin k → M) :
    (φ.rename g).value v x =
      φ.value (fun a => Sum.elim v x (g (.inl a))) fun i => Sum.elim v x (g (.inr i)) := by
  induction φ generalizing k with
  | eq s t => simp only [rename, value, termValue_relabel_sumElim]
  | rel R t => simp only [rename, value, termValue_relabel_sumElim]
  | ht t => simp only [rename, value, termValue_relabel_sumElim]
  | conn u φ ih => simp only [rename, value, ih]
  | @sup n m f φ ih =>
    simp only [rename, value, ih]
    have h (y : Fin m → M) (z : β ⊕ Fin k) :
        Sum.elim v (Fin.append x y) (Sum.map id (Fin.castAdd m) z) = Sum.elim v x z := by
      rcases z with z | z <;> simp
    congr 2
    funext y
    congr 2
    · funext a
      exact h y _
    · funext i
      induction i using Fin.addCases with
      | left i => simp only [liftVar, Fin.addCases_left, Fin.append_left, h]
      | right i => simp only [liftVar, Fin.addCases_right, Fin.append_right, Sum.elim_inr]

theorem liftVar_inl {n k : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k) (m : ℕ) (a : α) :
    liftVar g m (.inl a) = Sum.map id (Fin.castAdd m) (g (.inl a)) := rfl

theorem liftVar_castAdd {n k : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k) (m : ℕ) (i : Fin n) :
    liftVar g m (.inr (Fin.castAdd m i)) = Sum.map id (Fin.castAdd m) (g (.inr i)) := by
  simp only [liftVar, Fin.addCases_left]

theorem liftVar_natAdd {n k : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k) (m : ℕ) (j : Fin m) :
    liftVar g m (.inr (Fin.natAdd n j)) = .inr (Fin.natAdd k j) := by
  simp only [liftVar, Fin.addCases_right]

variable {γ : Type*}

theorem liftVar_comp_liftVar {n k l : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k) (h : β ⊕ Fin k → γ ⊕ Fin l)
    (m : ℕ) : liftVar h m ∘ liftVar g m = liftVar (h ∘ g) m := by
  have key (z : β ⊕ Fin k) :
      liftVar h m (Sum.map id (Fin.castAdd m) z) = Sum.map id (Fin.castAdd m) (h z) := by
    rcases z with z | z
    · exact liftVar_inl h m z
    · exact liftVar_castAdd h m z
  funext z
  rcases z with z | z
  · exact key _
  · induction z using Fin.addCases with
    | left i => rw [Function.comp_apply, liftVar_castAdd, key, liftVar_castAdd]; rfl
    | right i => rw [Function.comp_apply, liftVar_natAdd, liftVar_natAdd, liftVar_natAdd]

theorem rename_rename {n : ℕ} (φ : BoundedFormula L α n) {k l : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k)
    (h : β ⊕ Fin k → γ ⊕ Fin l) : (φ.rename g).rename h = φ.rename (h ∘ g) := by
  induction φ generalizing k l with
  | eq s t => simp only [rename, Language.Term.relabel_relabel]
  | rel R t => simp only [rename, Language.Term.relabel_relabel]
  | ht t => simp only [rename, Language.Term.relabel_relabel]
  | conn u φ ih => simp only [rename, ih]
  | sup f φ ih => simp only [rename, ih, liftVar_comp_liftVar]

theorem liftVar_map {n : ℕ} (g : α → β) (m : ℕ) :
    liftVar (Sum.map g (id : Fin n → Fin n)) m = Sum.map g id := by
  funext z
  rcases z with z | z
  · rfl
  · induction z using Fin.addCases with
    | left i => rw [liftVar_castAdd]; rfl
    | right i => rw [liftVar_natAdd]; rfl

@[simp]
theorem rename_id {n : ℕ} (φ : BoundedFormula L α n) : φ.rename id = φ := by
  have h (n m : ℕ) : liftVar (id : α ⊕ Fin n → α ⊕ Fin n) m = id := by
    rw [← Sum.map_id_id, liftVar_map, Sum.map_id_id]
  induction φ with
  | eq s t => simp only [rename, Language.Term.relabel_id]
  | rel R t => simp only [rename, Language.Term.relabel_id]
  | ht t => simp only [rename, Language.Term.relabel_id]
  | conn u φ ih => simp only [rename, ih]
  | sup f φ ih => simp only [rename, h, ih]

/-- Every formula contains only finitely many free variables. -/
theorem exists_finset_rename_eq {n : ℕ} (φ : BoundedFormula L α n) :
    ∃ (s : Finset α) (ψ : BoundedFormula L s n), ψ.rename (Sum.map (↑) id) = φ := by
  classical
  have term {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
      ∃ (s : Finset α) (t' : L.Term (s ⊕ Fin n)), t'.relabel (Sum.map (↑) id) = t := by
    induction t with
    | var i =>
      rcases i with a | i
      · exact ⟨{a}, .var (.inl ⟨a, by simp⟩), rfl⟩
      · exact ⟨∅, .var (.inr i), rfl⟩
    | func f t ih =>
      choose s t' h using ih
      refine ⟨Finset.univ.biUnion s, .func f fun i =>
        (t' i).relabel (Sum.map (Set.inclusion fun a ha =>
          Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩) id), ?_⟩
      simp only [Language.Term.relabel, Language.Term.relabel_relabel, Sum.map_comp_map]
      congr 1
      funext i
      exact h i
  -- the case of finitely many terms
  have terms {n k : ℕ} (t : Fin k → L.Term (α ⊕ Fin n)) : ∃ (s : Finset α)
      (t' : Fin k → L.Term (s ⊕ Fin n)), ∀ i, (t' i).relabel (Sum.map (↑) id) = t i := by
    choose s t' h using fun i => term (t i)
    refine ⟨Finset.univ.biUnion s, fun i => (t' i).relabel (Sum.map (Set.inclusion fun a ha =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩) id), fun i => ?_⟩
    rw [Language.Term.relabel_relabel, Sum.map_comp_map]
    exact h i
  induction φ with
  | eq t t' =>
    obtain ⟨s, u, hu⟩ := terms ![t, t']
    exact ⟨s, .eq (u 0) (u 1), congrArg₂ _ (hu 0) (hu 1)⟩
  | rel R t =>
    obtain ⟨s, u, hu⟩ := terms t
    exact ⟨s, .rel R u, congrArg _ (funext hu)⟩
  | ht t =>
    obtain ⟨s, u, hu⟩ := term t
    exact ⟨s, .ht u, congrArg _ hu⟩
  | conn u φ ih =>
    choose s ψ h using ih
    refine ⟨Finset.univ.biUnion s, .conn u fun i =>
      (ψ i).rename (Sum.map (Set.inclusion fun a ha =>
        Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩) id), ?_⟩
    simp only [rename, rename_rename, Sum.map_comp_map]
    congr 1
    funext i
    exact h i
  | sup f φ ih =>
    obtain ⟨s, ψ, h⟩ := ih
    refine ⟨s, .sup f ψ, ?_⟩
    rw [rename, liftVar_map, h]
end BoundedFormula

end GaugedLogic
