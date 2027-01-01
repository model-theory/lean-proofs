module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Formulas of continuous logic

In continuous logic the predicates of a structure take real values instead of truth values. This
file contains the basic definitions.

* `ContinuousLogic.Structure L N`: the set `N` is a structure for the language `L`. The function
  symbols are interpreted by functions on `N`, and the relation symbols by *bounded* real functions.
* `ContinuousLogic.Formula L α`: formulas whose free variables are the elements of the type `α`.
  They are built from atomic formulas by continuous functions `ℝⁿ → ℝ` and by suprema over finite
  tuples of variables.
* `ContinuousLogic.Formula.realize φ v`: the value of `φ` at the tuple `v : α → N`.
* `ContinuousLogic.IsElementary L j`: the map `j` between two structures preserves the values of all
  formulas.

These definitions differ in three inessential points from those in the literature, for example in
I. Ben Yaacov, A. Berenstein, C. W. Henson and A. Usvyatsov, *Model theory for metric structures*.

* We do not single out a metric. A metric structure is a structure in our sense, if its metric is
  regarded as one of the relations. The completeness of the metric and the uniform continuity of
  the symbols are not mentioned, since they are never used.
* All continuous real functions are admitted as connectives, whereas formulas of metric structures
  usually have values in `[0, 1]`. By induction, every formula in our sense is of the form
  `r * φ + s`, where `φ` is a formula with values in `[0, 1]`, and `r` and `s` are real numbers.
* A quantifier binds a finite tuple of variables. Infima are obtained from suprema by the connective
  `t ↦ -t`.

A structure of classical logic is a structure in our sense whose relations, among them the equality
relation, take the values `0` and `1` only, where `1` stands for truth.

All structures have only one sort. Structures with several sorts are not considered here.
-/

@[expose] public section

open FirstOrder Set Filter Topology

universe u v w w' w''

namespace ContinuousLogic

/-- A structure of continuous logic: the function symbols of `L` are interpreted by functions, and
the relation symbols by bounded real functions. -/
class Structure (L : Language.{u, v}) (N : Type w) where
  /-- The interpretation of the function symbols. -/
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → N) → N
  /-- The interpretation of the relation symbols. -/
  relMap : ∀ {n : ℕ}, L.Relations n → (Fin n → N) → ℝ
  /-- Every relation is bounded. -/
  bounded : ∀ {n : ℕ} (R : L.Relations n), ∃ C : ℝ, ∀ v, |relMap R v| ≤ C

/-- The formulas of continuous logic with free variables in `α`. -/
inductive Formula (L : Language.{u, v}) : Type w → Type (max u v (w + 1))
  /-- Atomic formulas. -/
  | rel {α : Type w} {n : ℕ} (R : L.Relations n) (t : Fin n → L.Term α) : Formula L α
  /-- Continuous combinations of formulas. -/
  | conn {α : Type w} {ι : Type} [Fintype ι] (u : C(ι → ℝ, ℝ)) (φ : ι → Formula L α) : Formula L α
  /-- The supremum over a finite tuple of variables. -/
  | sup {α : Type w} {β : Type} [Finite β] (φ : Formula L (α ⊕ β)) : Formula L α

variable {L : Language.{u, v}} {N : Type w} [Structure L N] {α : Type w'} {β : Type}

/-- The value of a term. -/
def termRealize (a : α → N) : L.Term α → N
  | .var i => a i
  | .func f t => Structure.funMap f fun i => termRealize a (t i)

theorem termRealize_relabel {γ : Type w''} (t : L.Term α) (g : α → γ) (a : γ → N) :
    termRealize a (t.relabel g) = termRealize (a ∘ g) t := by
  induction t with
  | var i => rfl
  | func f t ih => simp [termRealize, Language.Term.relabel, ih]

namespace Formula

/-- The value of a formula at a tuple. -/
noncomputable def realize : ∀ {α : Type w'}, Formula L α → (α → N) → ℝ
  | _, rel R t, a => Structure.relMap R fun i => termRealize a (t i)
  | _, conn u φ, a => u fun i => (φ i).realize a
  | _, sup (β := β) φ, a => ⨆ b : β → N, φ.realize (Sum.elim a b)

/-- Renaming of the free variables, where several variables may get the same name. -/
def relabel : ∀ {α : Type w'}, Formula L α → ∀ {γ : Type w''}, (α → γ) → Formula L γ
  | _, rel R t, _, g => rel R fun i => (t i).relabel g
  | _, conn u φ, _, g => conn u fun i => (φ i).relabel g
  | _, sup φ, _, g => sup (φ.relabel (Sum.map g id))

@[simp]
theorem realize_conn {ι : Type} [Fintype ι] (u : C(ι → ℝ, ℝ)) (φ : ι → Formula L α) (a : α → N) :
    (conn u φ).realize a = u fun i => (φ i).realize a := rfl

theorem realize_sup [Finite β] (φ : Formula L (α ⊕ β)) (a : α → N) :
    (sup φ).realize a = ⨆ b : β → N, φ.realize (Sum.elim a b) := rfl

@[simp]
theorem realize_relabel (φ : Formula L α) {γ : Type w''} (g : α → γ) (a : γ → N) :
    (φ.relabel g).realize a = φ.realize (a ∘ g) := by
  induction φ generalizing γ with
  | rel R t => simp only [relabel, realize, termRealize_relabel]
  | conn u φ ih => simp only [relabel, realize, ih]
  | sup φ ih =>
    simp only [relabel, realize, ih]
    refine iSup_congr fun b => congrArg _ ?_
    ext (i | i) <;> rfl

theorem relabel_relabel (φ : Formula L α) {γ : Type w''} {δ : Type w} (g : α → γ) (h : γ → δ) :
    (φ.relabel g).relabel h = φ.relabel (h ∘ g) := by
  induction φ generalizing γ δ with
  | rel R t => simp only [relabel, Language.Term.relabel_relabel]
  | conn u φ ih => simp only [relabel, ih]
  | sup φ ih => simp only [relabel, ih, Sum.map_comp_map, Function.comp_id]

@[simp]
theorem relabel_id (φ : Formula L α) : φ.relabel id = φ := by
  induction φ with
  | rel R t => simp only [relabel, Language.Term.relabel_id]
  | conn u φ ih => simp only [relabel, ih]
  | sup φ ih => simp only [relabel, Sum.map_id_id, ih]

/-- Every formula is bounded. -/
theorem exists_abs_realize_le [Nonempty N] (φ : Formula L α) :
    ∃ C : ℝ, ∀ a : α → N, |φ.realize a| ≤ C := by
  induction φ with
  | rel R t =>
    obtain ⟨C, hC⟩ := Structure.bounded (N := N) R
    exact ⟨C, fun a => hC _⟩
  | conn u φ ih =>
    choose C hC using ih
    have hK : IsCompact (univ.pi fun i => Icc (-C i) (C i)) :=
      isCompact_univ_pi fun i => isCompact_Icc
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn u.continuous.continuousOn
    exact ⟨D, fun a => hD _ fun i _ => abs_le.1 (hC i a)⟩
  | sup φ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, fun a => abs_le.2 ⟨?_, ciSup_le fun b => (abs_le.1 (hC _)).2⟩⟩
    obtain ⟨b⟩ : Nonempty (_ → N) := inferInstance
    exact (abs_le.1 (hC (Sum.elim a b))).1.trans
      (le_ciSup (f := fun b => φ.realize (Sum.elim a b))
        ⟨C, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hC _)).2⟩ b)

theorem le_realize_sup [Nonempty N] [Finite β] (φ : Formula L (α ⊕ β)) (a : α → N) (b : β → N) :
    φ.realize (Sum.elim a b) ≤ (sup φ).realize a := by
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := N)
  exact le_ciSup (f := fun b => φ.realize (Sum.elim a b))
    ⟨C, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hC _)).2⟩ b

theorem realize_sup_le [Nonempty N] [Finite β] {φ : Formula L (α ⊕ β)} {a : α → N} {c : ℝ}
    (h : ∀ b : β → N, φ.realize (Sum.elim a b) ≤ c) : (sup φ).realize a ≤ c :=
  ciSup_le h

/-! ### Some connectives -/

/-- A constant, regarded as a formula. -/
def const (c : ℝ) : Formula L α := conn (ι := Empty) ⟨fun _ => c, by fun_prop⟩ Empty.elim

instance : Add (Formula L α) :=
  ⟨fun φ ψ => conn ⟨fun t : Bool → ℝ => t true + t false, by fun_prop⟩ fun b => bif b then φ else ψ⟩

instance : Sub (Formula L α) :=
  ⟨fun φ ψ => conn ⟨fun t : Bool → ℝ => t true - t false, by fun_prop⟩ fun b => bif b then φ else ψ⟩

instance : Mul (Formula L α) :=
  ⟨fun φ ψ => conn ⟨fun t : Bool → ℝ => t true * t false, by fun_prop⟩ fun b => bif b then φ else ψ⟩

/-- The absolute value of a formula. -/
def abs (φ : Formula L α) : Formula L α :=
  conn (ι := Unit) ⟨fun t => |t ()|, by fun_prop⟩ fun _ => φ

/-- The sum of a finite family of formulas. -/
def sum {ι : Type} [Fintype ι] (φ : ι → Formula L α) : Formula L α :=
  conn ⟨fun t : ι → ℝ => ∑ i, t i, by fun_prop⟩ φ

/-- The infimum over a finite tuple of variables. -/
def inf [Finite β] (φ : Formula L (α ⊕ β)) : Formula L α := const 0 - sup (const 0 - φ)

@[simp]
theorem realize_const (c : ℝ) (a : α → N) : (const c : Formula L α).realize a = c := rfl

@[simp]
theorem realize_add (φ ψ : Formula L α) (a : α → N) :
    (φ + ψ).realize a = φ.realize a + ψ.realize a := rfl

@[simp]
theorem realize_sub (φ ψ : Formula L α) (a : α → N) :
    (φ - ψ).realize a = φ.realize a - ψ.realize a := rfl

@[simp]
theorem realize_mul (φ ψ : Formula L α) (a : α → N) :
    (φ * ψ).realize a = φ.realize a * ψ.realize a := rfl

@[simp]
theorem realize_abs (φ : Formula L α) (a : α → N) : φ.abs.realize a = |φ.realize a| := rfl

@[simp]
theorem realize_sum {ι : Type} [Fintype ι] (φ : ι → Formula L α) (a : α → N) :
    (sum φ).realize a = ∑ i, (φ i).realize a := rfl

theorem realize_inf_le [Nonempty N] [Finite β] (φ : Formula L (α ⊕ β)) (a : α → N) (b : β → N) :
    (inf φ).realize a ≤ φ.realize (Sum.elim a b) := by
  have := le_realize_sup (const 0 - φ) a b
  simp only [inf, realize_sub, realize_const] at this ⊢
  linarith

theorem exists_realize_lt_of_inf [Nonempty N] [Finite β] {φ : Formula L (α ⊕ β)} {a : α → N}
    {c : ℝ} (h : (inf φ).realize a < c) : ∃ b : β → N, φ.realize (Sum.elim a b) < c := by
  by_contra! hc
  have := realize_sup_le (φ := const 0 - φ) (a := a) (c := -c) fun b => by simpa using hc b
  simp only [inf, realize_sub, realize_const] at h
  linarith

/-! ### Every formula has only finitely many free variables -/

theorem _root_.ContinuousLogic.exists_finite_relabel_term (t : L.Term α) :
    ∃ (β : Type) (_ : Finite β) (t' : L.Term β) (g : β → α), t'.relabel g = t := by
  induction t with
  | var i => exact ⟨Unit, inferInstance, .var (), fun _ => i, rfl⟩
  | func f t ih =>
    choose β hβ t' g h using ih
    refine ⟨Σ i, β i, inferInstance, .func f fun i => (t' i).relabel (Sigma.mk i),
      fun b => g b.1 b.2, ?_⟩
    simp only [Language.Term.relabel, Language.Term.relabel_relabel]
    exact congrArg _ (funext h)

/-- Every formula arises by renaming from a formula with finitely many free variables. -/
theorem exists_finite_relabel (φ : Formula L α) :
    ∃ (β : Type) (_ : Finite β) (φ' : Formula L β) (g : β → α), φ'.relabel g = φ := by
  induction φ with
  | rel R t =>
    choose β hβ t' g h using fun i => exists_finite_relabel_term (t i)
    refine ⟨Σ i, β i, inferInstance, .rel R fun i => (t' i).relabel (Sigma.mk i),
      fun b => g b.1 b.2, ?_⟩
    simp only [relabel, Language.Term.relabel_relabel]
    exact congrArg _ (funext h)
  | conn u φ ih =>
    choose β hβ φ' g h using ih
    refine ⟨Σ i, β i, inferInstance, .conn u fun i => (φ' i).relabel (Sigma.mk i),
      fun b => g b.1 b.2, ?_⟩
    simp only [relabel, relabel_relabel]
    exact congrArg _ (funext h)
  | @sup α γ _ φ ih =>
    obtain ⟨β, hβ, φ', g, rfl⟩ := ih
    let h : β → {b : β // (g b).isLeft} ⊕ γ := fun b =>
      if hb : (g b).isLeft then .inl ⟨b, hb⟩ else .inr ((g b).getRight (by simpa using hb))
    refine ⟨{b : β // (g b).isLeft}, inferInstance, .sup (φ'.relabel h),
      fun b => (g b.1).getLeft b.2, ?_⟩
    simp only [relabel, relabel_relabel]
    congr 2
    funext b
    by_cases hb : (g b).isLeft
    · simp [h, hb]
    · simp [h, hb]

end Formula

/-! ### Elementary maps -/

variable {K : Type w'} [Structure L K]

variable (L) in
/-- A map between two structures is elementary if it preserves the values of all formulas. -/
def IsElementary (j : K → N) : Prop :=
  ∀ (n : ℕ) (φ : Formula L (Fin n)) (a : Fin n → K), φ.realize (j ∘ a) = φ.realize a

theorem IsElementary.realize {j : K → N} (hj : IsElementary L j) {α : Type w''} (φ : Formula L α)
    (a : α → K) : φ.realize (j ∘ a) = φ.realize a := by
  obtain ⟨β, hβ, φ', g, rfl⟩ := φ.exists_finite_relabel
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have := hj n (φ'.relabel e) (a ∘ g ∘ e.symm)
  simpa [Function.comp_def] using this

/-- If a condition with parameters from `K` has a solution in an elementary extension, then it has
a solution in `K`. -/
theorem IsElementary.exists_realize_lt [Nonempty K] [Nonempty N] [Finite β] {j : K → N}
    (hj : IsElementary L j) (φ : Formula L (β ⊕ K)) {b : β → N} {c : ℝ}
    (h : φ.realize (Sum.elim b j) < c) : ∃ a : β → K, φ.realize (Sum.elim a id) < c := by
  let ψ : Formula L (K ⊕ β) := φ.relabel Sum.swap
  have h1 : (Formula.inf ψ).realize j < c := by
    refine (Formula.realize_inf_le ψ j b).trans_lt ?_
    rwa [Formula.realize_relabel, Sum.elim_swap]
  have h2 : (Formula.inf ψ).realize (id : K → K) < c := by
    rwa [← hj.realize, Function.comp_id]
  obtain ⟨a, ha⟩ := Formula.exists_realize_lt_of_inf h2
  exact ⟨a, by rwa [Formula.realize_relabel, Sum.elim_swap] at ha⟩

/-- For every tuple from an elementary extension of `K` there is a tuple from `K` at which finitely
many formulas with parameters from `K` have almost the same values. -/
theorem IsElementary.exists_approx [Nonempty K] [Nonempty N] [Finite β] {j : K → N}
    (hj : IsElementary L j) {ι : Type} [Finite ι] (φ : ι → Formula L (β ⊕ K)) (b : β → N) {ε : ℝ}
    (hε : 0 < ε) : ∃ a : β → K, ∀ i,
      |(φ i).realize (Sum.elim a id) - (φ i).realize (Sum.elim b j)| < ε := by
  have := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := hj.exists_realize_lt (b := b) (c := ε)
    (.sum fun i => (φ i - .const ((φ i).realize (Sum.elim b j))).abs) (by simpa using hε)
  refine ⟨a, fun i => lt_of_le_of_lt ?_ ha⟩
  exact Finset.single_le_sum
    (f := fun i => |(φ i).realize (Sum.elim a id) - (φ i).realize (Sum.elim b j)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

end ContinuousLogic
