module

public import Formalized.Common.GaugedLogic.Bound

/-!
# Unbounded continuous logic: embeddings, elementary embeddings and quantifier-free formulas

See `Formalized.Common.GaugedLogic.Basic` for the logic and for the source [BDHS].

## Main definitions

* `GaugedLogic.Emb L M N`: the type of embeddings, that is, of injective maps that commute with the
  function symbols and that preserve the values of the predicate symbols and the gauge. The
  extensions `M ⊆ N` of structures of [BDHS] are the embeddings `M → N`.
* `GaugedLogic.Emb.IsElementary f`: the embedding `f` preserves the values of all formulas.
* `GaugedLogic.BoundedFormula.IsQF φ`, `GaugedLogic.BoundedFormula.IsAtomic φ`: the formula `φ` is
  quantifier-free, or atomic.

## Main results

* `GaugedLogic.Formula.IsQF.value_comp`: embeddings preserve the values of quantifier-free formulas.
* `GaugedLogic.Emb.ofIsAtomic`: a map that preserves the values of atomic formulas is an embedding.
* `GaugedLogic.Formula.IsQF.value_eq`: a quantifier-free formula is a continuous function of
  finitely many atomic formulas.
-/

@[expose] public section

open FirstOrder
open scoped CompactlySupported

universe u v w w' w'' w₁ w₂

namespace GaugedLogic

/-- Embeddings of structures: injective maps that commute with the function symbols and preserve the
values of the predicate symbols and the gauge. -/
structure Emb (L : Language.{u, v}) (M : Type w) (N : Type w') [Structure L M] [Structure L N] where
  /-- The underlying map. -/
  toFun : M → N
  injective' : Function.Injective toFun
  map_funMap' : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M),
    toFun (funMap f x) = funMap f fun i => toFun (x i)
  relMap_map' : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → M),
    relMap R (fun i => toFun (x i)) = relMap R x
  gauge_map' : ∀ x : M, gauge L (toFun x) = gauge L x

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''} [Structure L M]
  [Structure L N] [Structure L P] {α : Type w₁} {β : Type w₂}

namespace Emb

instance : FunLike (Emb L M N) M N where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {f g : Emb L M N} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem injective (f : Emb L M N) : Function.Injective f := f.injective'

theorem map_funMap (f : Emb L M N) {n : ℕ} (F : L.Functions n) (x : Fin n → M) :
    f (funMap F x) = funMap F (f ∘ x) := f.map_funMap' F x

@[simp]
theorem relMap_comp (f : Emb L M N) {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    relMap R (f ∘ x) = relMap R x := f.relMap_map' R x

@[simp]
theorem gauge_apply (f : Emb L M N) (x : M) : gauge L (f x) = gauge L x := f.gauge_map' x

@[simp]
theorem tupleGauge_comp (f : Emb L M N) {ι : Type*} (x : ι → M) :
    tupleGauge L (f ∘ x) = tupleGauge L x := by
  simp only [tupleGauge, Function.comp_apply, gauge_apply]

theorem termValue_comp (f : Emb L M N) (t : L.Term α) (v : α → M) :
    termValue (f ∘ v) t = f (termValue v t) := by
  induction t with
  | var a => rfl
  | func F t ih =>
    simp only [termValue_func, ih, map_funMap]
    rfl

@[simp]
theorem eqValue_apply (f : Emb L M N) (x y : M) : eqValue (f x) (f y) = eqValue x y := by
  by_cases h : x = y
  · simp [h]
  · rw [eqValue_of_ne h, eqValue_of_ne (f.injective.ne h)]

/-- The identity. -/
def refl (L : Language.{u, v}) (M : Type w) [Structure L M] : Emb L M M where
  toFun := id
  injective' := Function.injective_id
  map_funMap' _ _ := rfl
  relMap_map' _ _ := rfl
  gauge_map' _ := rfl

@[simp]
theorem refl_apply (x : M) : refl L M x = x := rfl

@[simp]
theorem coe_refl : ⇑(refl L M) = id := rfl

/-- The composition of embeddings. -/
def comp (g : Emb L N P) (f : Emb L M N) : Emb L M P where
  toFun := g ∘ f
  injective' := g.injective.comp f.injective
  map_funMap' F x := by
    rw [Function.comp_apply, map_funMap, map_funMap]
    rfl
  relMap_map' R x := (g.relMap_comp R (f ∘ x)).trans (f.relMap_comp R x)
  gauge_map' x := by rw [Function.comp_apply, gauge_apply, gauge_apply]

@[simp]
theorem comp_apply (g : Emb L N P) (f : Emb L M N) (x : M) : g.comp f x = g (f x) := rfl

@[simp]
theorem coe_comp (g : Emb L N P) (f : Emb L M N) : ⇑(g.comp f) = g ∘ f := rfl

theorem isGauged {Δ : Moduli L} (f : Emb L M N) (hN : IsGauged Δ N) : IsGauged Δ M where
  gauge_nonneg x := by
    rw [← f.gauge_apply]
    exact hN.gauge_nonneg _
  gauge_funMap_le F r hr x hx := by
    rw [← f.gauge_apply, map_funMap]
    exact hN.gauge_funMap_le F r hr _ fun i => by simpa using hx i
  abs_relMap_le R r hr x hx := by
    rw [← f.relMap_comp]
    exact hN.abs_relMap_le R r hr _ fun i => by simpa using hx i

/-- An embedding is elementary if it preserves the values of all formulas. -/
def IsElementary (f : Emb L M N) : Prop :=
  ∀ (n : ℕ) (φ : Formula L (Fin n)) (a : Fin n → M), φ.value (f ∘ a) = φ.value a

theorem IsElementary.value_comp {f : Emb L M N} (hf : f.IsElementary) (φ : Formula L α)
    (v : α → M) : φ.value (f ∘ v) = φ.value v := by
  obtain ⟨n, g, ψ, rfl⟩ := φ.exists_fin_relabel_eq
  rw [Formula.value_relabel, Formula.value_relabel]
  exact hf n ψ (v ∘ g)

theorem IsElementary.boundedFormula_value_comp {f : Emb L M N} (hf : f.IsElementary) {n : ℕ}
    (φ : BoundedFormula L α n) (v : α → M) (x : Fin n → M) :
    φ.value (f ∘ v) (f ∘ x) = φ.value v x := by
  have h := hf.value_comp φ.toFormula (Sum.elim v x)
  rwa [φ.value_toFormula, φ.value_toFormula] at h

theorem isElementary_refl : (refl L M).IsElementary := fun _ _ _ => rfl

theorem IsElementary.comp {g : Emb L N P} {f : Emb L M N} (hg : g.IsElementary)
    (hf : f.IsElementary) : (g.comp f).IsElementary := fun n φ a =>
  (hg n φ (f ∘ a)).trans (hf n φ a)

/-- If `g ∘ f` and `g` are elementary, then `f` is elementary. -/
theorem IsElementary.of_comp {g : Emb L N P} {f : Emb L M N} (hg : g.IsElementary)
    (h : (g.comp f).IsElementary) : f.IsElementary := fun n φ a =>
  (hg n φ (f ∘ a)).symm.trans (h n φ a)

theorem IsElementary.valueIn_eq {f : Emb L M N} (hf : f.IsElementary) (φ : Sentence L) :
    φ.valueIn N = φ.valueIn M := by
  rw [φ.valueIn_def (f ∘ Empty.elim), hf.value_comp, ← φ.valueIn_def]

theorem IsElementary.models_iff {f : Emb L M N} (hf : f.IsElementary) {T : Theory L} :
    Models N T ↔ Models M T := by
  simp only [Models, hf.valueIn_eq]

end Emb

/-! ### Quantifier-free formulas -/

namespace BoundedFormula

/-- A formula is quantifier-free if it does not contain quantifiers. -/
def IsQF : ∀ {n : ℕ}, BoundedFormula L α n → Prop
  | _, eq _ _ => True
  | _, rel _ _ => True
  | _, ht _ => True
  | _, conn _ φ => ∀ i, (φ i).IsQF
  | _, sup _ _ => False

/-- The atomic formulas are the equations, the formulas `R(t₁, …, tₖ)` for a predicate symbol `R`
and terms `tᵢ`, and the gauges of terms. -/
def IsAtomic : ∀ {n : ℕ}, BoundedFormula L α n → Prop
  | _, eq _ _ => True
  | _, rel _ _ => True
  | _, ht _ => True
  | _, conn _ _ => False
  | _, sup _ _ => False

variable {n : ℕ}

theorem IsAtomic.isQF {φ : BoundedFormula L α n} (h : φ.IsAtomic) : φ.IsQF := by
  cases φ with
  | eq s t => trivial
  | rel R t => trivial
  | ht t => trivial
  | conn u φ => exact h.elim
  | sup f φ => exact h.elim

theorem IsQF.rename {φ : BoundedFormula L α n} (h : φ.IsQF) {k : ℕ} (g : α ⊕ Fin n → β ⊕ Fin k) :
    (φ.rename g).IsQF := by
  induction φ generalizing k with
  | eq s t => trivial
  | rel R t => trivial
  | ht t => trivial
  | conn u φ ih => exact fun i => ih i (h i) g
  | sup f φ => exact h.elim

theorem isQF_rename_iff {φ : BoundedFormula L α n} {k : ℕ} {g : α ⊕ Fin n → β ⊕ Fin k} :
    (φ.rename g).IsQF ↔ φ.IsQF := by
  refine ⟨fun h => ?_, fun h => h.rename g⟩
  induction φ generalizing k with
  | eq s t => trivial
  | rel R t => trivial
  | ht t => trivial
  | conn u φ ih => exact fun i => ih i (h i)
  | sup f φ => exact h.elim

theorem IsAtomic.rename {φ : BoundedFormula L α n} (h : φ.IsAtomic) {k : ℕ}
    (g : α ⊕ Fin n → β ⊕ Fin k) : (φ.rename g).IsAtomic := by
  cases φ with
  | eq s t => trivial
  | rel R t => trivial
  | ht t => trivial
  | conn u φ => exact h.elim
  | sup f φ => exact h.elim

theorem isQF_const (c : ℝ) : (const c : BoundedFormula L α n).IsQF := fun i => i.elim0

theorem IsQF.map {φ : BoundedFormula L α n} (h : φ.IsQF) (u : C(ℝ, ℝ)) : (φ.map u).IsQF :=
  fun _ => h

theorem IsQF.map₂ {φ ψ : BoundedFormula L α n} (hφ : φ.IsQF) (hψ : ψ.IsQF) (u : C(ℝ × ℝ, ℝ)) :
    (map₂ u φ ψ).IsQF := fun i => by
  fin_cases i
  · exact hφ
  · exact hψ

theorem IsQF.connective {ι : Type*} [Finite ι] {φ : ι → BoundedFormula L α n} (h : ∀ i, (φ i).IsQF)
    (u : C(ι → ℝ, ℝ)) : (connective u φ).IsQF := fun _ => h _

theorem IsQF.abs {φ : BoundedFormula L α n} (h : φ.IsQF) : φ.abs.IsQF := h.map _

theorem IsQF.neg {φ : BoundedFormula L α n} (h : φ.IsQF) : (-φ).IsQF := h.map _

theorem IsQF.add {φ ψ : BoundedFormula L α n} (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ + ψ).IsQF :=
  hφ.map₂ hψ _

theorem IsQF.sub {φ ψ : BoundedFormula L α n} (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ - ψ).IsQF :=
  hφ.map₂ hψ _

theorem IsQF.mul {φ ψ : BoundedFormula L α n} (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ * ψ).IsQF :=
  hφ.map₂ hψ _

theorem IsQF.max {φ ψ : BoundedFormula L α n} (hφ : φ.IsQF) (hψ : ψ.IsQF) : (max φ ψ).IsQF :=
  hφ.map₂ hψ _

theorem IsQF.min {φ ψ : BoundedFormula L α n} (hφ : φ.IsQF) (hψ : ψ.IsQF) : (min φ ψ).IsQF :=
  hφ.map₂ hψ _

theorem IsQF.sum {ι : Type*} [Fintype ι] {φ : ι → BoundedFormula L α n} (h : ∀ i, (φ i).IsQF) :
    (sum φ).IsQF := IsQF.connective h _

theorem IsQF.value_comp {φ : BoundedFormula L α n} (h : φ.IsQF) (f : Emb L M N) (v : α → M)
    (x : Fin n → M) : φ.value (f ∘ v) (f ∘ x) = φ.value v x := by
  induction φ with
  | eq s t => simp only [value, ← Sum.comp_elim, f.termValue_comp, f.eqValue_apply]
  | rel R t =>
    simp only [value, ← Sum.comp_elim, f.termValue_comp]
    exact f.relMap_comp R _
  | ht t => simp only [value, ← Sum.comp_elim, f.termValue_comp, f.gauge_apply]
  | conn u φ ih => simp only [value, fun i => ih i (h i)]
  | sup f φ => exact h.elim

/-! #### The atomic formulas in a quantifier-free formula -/

/-- The index set for the atomic formulas in a quantifier-free formula. -/
def AtomIndex : ∀ {n : ℕ}, BoundedFormula L α n → Type
  | _, eq _ _ => Unit
  | _, rel _ _ => Unit
  | _, ht _ => Unit
  | _, conn _ φ => Σ i, (φ i).AtomIndex
  | _, sup _ _ => Empty

instance instFiniteAtomIndex : ∀ {n : ℕ} (φ : BoundedFormula L α n), Finite φ.AtomIndex
  | _, eq _ _ => inferInstanceAs (Finite Unit)
  | _, rel _ _ => inferInstanceAs (Finite Unit)
  | _, ht _ => inferInstanceAs (Finite Unit)
  | _, conn _ φ =>
    have := fun i => instFiniteAtomIndex (φ i)
    inferInstanceAs (Finite (Σ i, (φ i).AtomIndex))
  | _, sup _ _ => inferInstanceAs (Finite Empty)

/-- The atomic formulas in a quantifier-free formula. -/
def atom : ∀ {n : ℕ} (φ : BoundedFormula L α n), φ.AtomIndex → BoundedFormula L α n
  | _, eq s t, _ => eq s t
  | _, rel R t, _ => rel R t
  | _, ht t, _ => ht t
  | _, conn _ φ, i => (φ i.1).atom i.2
  | _, sup _ _, i => Empty.elim i

/-- The continuous function that yields the values of a quantifier-free formula from the values of
the atomic formulas in it. -/
def atomFun : ∀ {n : ℕ} (φ : BoundedFormula L α n), C(φ.AtomIndex → ℝ, ℝ)
  | _, eq _ _ => ⟨fun t => t (), continuous_apply ()⟩
  | _, rel _ _ => ⟨fun t => t (), continuous_apply ()⟩
  | _, ht _ => ⟨fun t => t (), continuous_apply ()⟩
  | _, conn u φ => ⟨fun t => u fun i => (φ i).atomFun fun j => t ⟨i, j⟩, by
      refine u.continuous.comp (continuous_pi fun i => ?_)
      exact (φ i).atomFun.continuous.comp (continuous_pi fun j => continuous_apply _)⟩
  | _, sup _ _ => ⟨fun _ => 0, continuous_const⟩

theorem IsQF.isAtomic_atom {φ : BoundedFormula L α n} (h : φ.IsQF) (i : φ.AtomIndex) :
    (φ.atom i).IsAtomic := by
  induction φ with
  | eq s t => trivial
  | rel R t => trivial
  | ht t => trivial
  | conn u φ ih => exact ih i.1 (h i.1) i.2
  | sup f φ => exact h.elim

/-- A quantifier-free formula is a continuous function of finitely many atomic formulas. -/
theorem IsQF.value_eq {φ : BoundedFormula L α n} (h : φ.IsQF) (v : α → M) (x : Fin n → M) :
    φ.value v x = φ.atomFun fun i => (φ.atom i).value v x := by
  induction φ with
  | eq s t => rfl
  | rel R t => rfl
  | ht t => rfl
  | conn u φ ih => exact congrArg u (funext fun i => ih i (h i) x)
  | sup f φ => exact h.elim

end BoundedFormula

namespace Formula

/-- A formula is quantifier-free if it does not contain quantifiers. -/
abbrev IsQF (φ : Formula L α) : Prop := BoundedFormula.IsQF φ

/-- The atomic formulas are the equations, the formulas `R(t₁, …, tₖ)` for a predicate symbol `R`
and terms `tᵢ`, and the gauges of terms. -/
abbrev IsAtomic (φ : Formula L α) : Prop := BoundedFormula.IsAtomic φ

theorem IsAtomic.isQF {φ : Formula L α} (h : φ.IsAtomic) : φ.IsQF := BoundedFormula.IsAtomic.isQF h

theorem IsQF.relabel {φ : Formula L α} (h : φ.IsQF) (g : α → β) : (φ.relabel g).IsQF :=
  BoundedFormula.IsQF.rename h _

theorem isQF_relabel_iff {φ : Formula L α} {g : α → β} : (φ.relabel g).IsQF ↔ φ.IsQF :=
  BoundedFormula.isQF_rename_iff

theorem IsAtomic.relabel {φ : Formula L α} (h : φ.IsAtomic) (g : α → β) : (φ.relabel g).IsAtomic :=
  BoundedFormula.IsAtomic.rename h _

theorem isAtomic_eq (s t : L.Term α) : (eq s t).IsAtomic := trivial

theorem isAtomic_rel {k : ℕ} (R : L.Relations k) (t : Fin k → L.Term α) : (rel R t).IsAtomic :=
  trivial

theorem isAtomic_ht (t : L.Term α) : (ht t).IsAtomic := trivial

theorem IsAtomic.exists_eq {φ : Formula L α} (h : φ.IsAtomic) :
    (∃ s t, φ = eq s t) ∨ (∃ (k : ℕ) (R : L.Relations k) (t : Fin k → L.Term α), φ = rel R t) ∨
      ∃ t, φ = ht t := by
  let g : α ⊕ Fin 0 → α := Sum.elim id Fin.elim0
  have hg (t : L.Term (α ⊕ Fin 0)) : (t.relabel g).relabel Sum.inl = t := by
    have h : Sum.inl ∘ g = id := funext fun z => by
      rcases z with z | z
      exacts [rfl, z.elim0]
    rw [Language.Term.relabel_relabel, h, Language.Term.relabel_id]
  cases φ with
  | eq s t => exact .inl ⟨s.relabel g, t.relabel g, by rw [eq, hg, hg]⟩
  | rel R t => exact .inr (.inl ⟨_, R, fun i => (t i).relabel g, by simp only [rel, hg]⟩)
  | ht t => exact .inr (.inr ⟨t.relabel g, by rw [ht, hg]⟩)
  | conn u φ => exact h.elim
  | sup f φ => exact h.elim

theorem isQF_const (c : ℝ) : (const c : Formula L α).IsQF := BoundedFormula.isQF_const c

/-- Embeddings preserve the values of quantifier-free formulas. -/
theorem IsQF.value_comp {φ : Formula L α} (h : φ.IsQF) (f : Emb L M N) (v : α → M) :
    φ.value (f ∘ v) = φ.value v := by
  rw [φ.value_def (f ∘ v) (f ∘ Fin.elim0)]
  exact BoundedFormula.IsQF.value_comp h f v _

/-- A quantifier-free formula is a continuous function of the finitely many atomic formulas in
it. -/
theorem IsQF.value_eq {φ : Formula L α} (h : φ.IsQF) (v : α → M) :
    φ.value v = φ.atomFun fun i => Formula.value (φ.atom i) v :=
  BoundedFormula.IsQF.value_eq h v _

end Formula

/-- A map that preserves the values of all atomic formulas is an embedding. (The formula `φ` has the
elements of `M` as variables; the tuple `id` assigns every element to itself.) -/
def Emb.ofIsAtomic (g : M → N)
    (h : ∀ φ : Formula L M, φ.IsAtomic → φ.value g = φ.value (id : M → M)) : Emb L M N where
  toFun := g
  injective' x y hxy := by
    have := h (.eq (.var x) (.var y)) trivial
    rw [Formula.value_eq, Formula.value_eq, termValue_var, termValue_var, termValue_var,
      termValue_var, hxy, eqValue_self] at this
    exact eqValue_eq_zero_iff.1 this.symm
  map_funMap' f x := by
    have := h (.eq (.var (funMap f x)) (.func f fun i => .var (x i))) trivial
    rw [Formula.value_eq, Formula.value_eq] at this
    simp only [termValue_var, termValue_func, id, eqValue_self] at this
    exact eqValue_eq_zero_iff.1 this
  relMap_map' R x := by
    have := h (.rel R fun i => .var (x i)) trivial
    rwa [Formula.value_rel, Formula.value_rel] at this
  gauge_map' x := by
    have := h (.ht (.var x)) trivial
    rwa [Formula.value_ht, Formula.value_ht] at this

@[simp]
theorem Emb.coe_ofIsAtomic (g : M → N)
    (h : ∀ φ : Formula L M, φ.IsAtomic → φ.value g = φ.value (id : M → M)) :
    ⇑(Emb.ofIsAtomic g h) = g := rfl

/-- A map that preserves the values of all formulas is an elementary embedding. -/
theorem Emb.isElementary_of_forall_value_eq {f : Emb L M N}
    (h : ∀ φ : Formula L M, φ.value f = φ.value (id : M → M)) : f.IsElementary := fun n φ a => by
  simpa only [Formula.value_relabel, Function.id_comp] using h (φ.relabel a)

end GaugedLogic
