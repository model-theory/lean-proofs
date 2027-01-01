module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.ModelTheory.QuantifierElimination.Embeddings
public import Formalized.Common.DividingLines
public import Formalized.P0079.Field
public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness

/-!
# P0079: the theory of infinite symplectic spaces over the field with two elements

A symplectic space over the field `k` with two elements is a vector space over `k` with a
nondegenerate alternating bilinear form `B`. This file defines the theory `T = P0079.sympTheory` of
all infinite symplectic spaces over `k` and proves its basic properties.

The language `P0079.sympLanguage` has a constant `0`, a binary function symbol `+` and a binary
relation symbol `one`; `one x y` means that `B x y = 1`. Scalars need no symbols, because `0` and
`1` are the only ones. The axioms are written down explicitly (`P0079.SympAxiom.toSentence`).

* `P0079.model_sympTheory_iff`: the models of `T` are exactly the infinite symplectic spaces.
* `P0079.hasQuantifierElimination_sympTheory`: `T` has quantifier elimination. The proof is the
  usual one: if two tuples `v` and `w` in models of `T` satisfy the same linear equations and have
  the same values of the form (`P0079.SameType`), then for every vector `b` in the first model there
  is a vector `c` in the second one such that this is true for `(v, b)` and `(w, c)`
  (`P0079.SameType.exists_extend`).
* `P0079.isComplete_sympTheory`, `P0079.isModelComplete_sympTheory`: `T` is complete and model
  complete.
* `P0079.hasIndependenceProperty_oneFormula`, `P0079.hasFiniteCoverProperty_oneFormula`: the formula
  `B x y = 1` has the independence property and the finite cover property in `T`.
* `P0079.not_isStable_sympTheory`: `T` is not stable.
-/

@[expose] public noncomputable section

universe w

namespace P0079

open FirstOrder Language Structure

/-! ### The language and the axioms -/

/-- The function symbols `0` and `+`. -/
inductive SympFunc : ℕ → Type
  | zero : SympFunc 0
  | add : SympFunc 2

/-- The relation symbol `one`. -/
inductive SympRel : ℕ → Type
  | one : SympRel 2

/-- The language `{0, +, one}` of vector spaces over the field with two elements with a bilinear
form `B`. The relation symbol `one` stands for the set of all pairs `(x, y)` with `B x y = 1`. -/
def sympLanguage : Language.{0, 0} := ⟨SympFunc, SympRel⟩

/-- The constant symbol `0`. -/
abbrev zeroFunc : sympLanguage.Functions 0 := SympFunc.zero

/-- The function symbol `+`. -/
abbrev addFunc : sympLanguage.Functions 2 := SympFunc.add

/-- The relation symbol `one`. -/
abbrev oneRel : sympLanguage.Relations 2 := SympRel.one

instance (α : Type*) : Zero (sympLanguage.Term α) := ⟨Constants.term zeroFunc⟩

instance (α : Type*) : Add (sympLanguage.Term α) := ⟨addFunc.apply₂⟩

/-- The formula `one s t` for two terms `s` and `t`. -/
def one {α : Type*} {n : ℕ} (s t : sympLanguage.Term (α ⊕ Fin n)) :
    sympLanguage.BoundedFormula α n :=
  oneRel.boundedFormula₂ s t

/-- The names of the axioms of `P0079.sympTheory`, except for those that say that a model is
infinite. -/
inductive SympAxiom : Type
  | addAssoc
  | addComm
  | addZero
  | addSelf
  | oneAdd
  | oneSymm
  | oneSelf
  | nondegenerate

/-- The axioms for a vector space over the field with two elements with a nondegenerate alternating
bilinear form. The axiom `oneAdd` says that the form is additive in the first argument:
`B (x + y) z = 1` if and only if exactly one of `B x z` and `B y z` is `1`. -/
def SympAxiom.toSentence : SympAxiom → sympLanguage.Sentence
  | addAssoc => ∀' ∀' ∀' (((&0 + &1) + &2) =' (&0 + (&1 + &2)))
  | addComm => ∀' ∀' ((&0 + &1) =' (&1 + &0))
  | addZero => ∀' ((&0 + 0) =' &0)
  | addSelf => ∀' ((&0 + &0) =' 0)
  | oneAdd => ∀' ∀' ∀' (one (&0 + &1) &2 ⇔ ∼(one &0 &2 ⇔ one &1 &2))
  | oneSymm => ∀' ∀' (one &0 &1 ⟹ one &1 &0)
  | oneSelf => ∀' ∼(one &0 &0)
  | nondegenerate => ∀' (∼(&0 =' 0) ⟹ ∃' (one &0 &1))

/-- The theory of all infinite vector spaces over the field with two elements with a nondegenerate
alternating bilinear form. See `P0079.model_sympTheory_iff` for its models. -/
def sympTheory : sympLanguage.Theory :=
  Set.range SympAxiom.toSentence ∪ sympLanguage.infiniteTheory

/-! ### The field with two elements -/

theorem k_eq_zero_or_one (a : k) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem k_eq_iff {a b : k} : a = b ↔ (a = 1 ↔ b = 1) := by
  revert a b; decide

theorem k_add_eq_one_iff (a b : k) : a + b = 1 ↔ ¬ (a = 1 ↔ b = 1) := by
  revert a b; decide

/-! ### Models of the theory and spaces with a form -/

section Spaces

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The structure on the vector space `V` is the one that belongs to the bilinear form `B`: the
symbols `0` and `+` have their usual meaning, and `one x y` holds if and only if `B x y = 1`. -/
structure Represents [sympLanguage.Structure V] (B : V →ₗ[k] V →ₗ[k] k) : Prop where
  funMap_zero : ∀ x : Fin 0 → V, funMap zeroFunc x = 0
  funMap_add : ∀ x : Fin 2 → V, funMap addFunc x = x 0 + x 1
  relMap_one : ∀ x : Fin 2 → V, RelMap oneRel x ↔ B (x 0) (x 1) = 1

/-- The structure that belongs to a bilinear form. -/
@[instance_reducible]
def sympStructure (B : V →ₗ[k] V →ₗ[k] k) : sympLanguage.Structure V where
  funMap := fun f => match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
  RelMap := fun r => match r with
    | .one => fun x => B (x 0) (x 1) = 1

theorem represents_sympStructure (B : V →ₗ[k] V →ₗ[k] k) :
    letI := sympStructure B
    Represents B :=
  letI := sympStructure B
  ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

/-- An alternating form over the field with two elements is symmetric. -/
theorem form_symm {B : V →ₗ[k] V →ₗ[k] k} (hB : ∀ v, B v v = 0) (v w : V) : B v w = B w v := by
  have h := hB (v + w)
  simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h
  generalize B v w = a at *
  generalize B w v = b at *
  revert a b; decide

/-- A biadditive map with values in `k` is bilinear. -/
def bilin (f : V → V → k) (h₁ : ∀ x y z, f (x + y) z = f x z + f y z)
    (h₂ : ∀ x y z, f x (y + z) = f x y + f x z) : V →ₗ[k] V →ₗ[k] k :=
  LinearMap.mk₂ k f h₁
    (fun c x y => ZMod.map_smul (AddMonoidHom.mk' (fun x => f x y) fun x x' => h₁ x x' y) c x) h₂
    (fun c x y => ZMod.map_smul (AddMonoidHom.mk' (f x) (h₂ x)) c y)

@[simp]
theorem bilin_apply (f : V → V → k) (h₁ h₂) (x y : V) : bilin f h₁ h₂ x y = f x y := rfl

end Spaces

section Models

variable {M : Type*} [sympLanguage.Structure M]

variable (M) in
/-- The value of the symbol `0`. -/
private def zeroM : M := funMap zeroFunc ![]

/-- The value of the symbol `+`. -/
private def addM (x y : M) : M := funMap addFunc ![x, y]

/-- The interpretation of the symbol `one`. -/
private def oneM (x y : M) : Prop := RelMap oneRel ![x, y]

private theorem realize_zero {α : Type*} (v : α → M) :
    (0 : sympLanguage.Term α).realize v = zeroM M :=
  Term.realize_constants

private theorem realize_add {α : Type*} (s t : sympLanguage.Term α) (v : α → M) :
    (s + t).realize v = addM (s.realize v) (t.realize v) :=
  Term.realize_functions_apply₂

private theorem realize_one {α : Type*} {n : ℕ} (s t : sympLanguage.Term (α ⊕ Fin n)) (v : α → M)
    (xs : Fin n → M) :
    (one s t).Realize v xs ↔ oneM (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂

/-- What the axioms say. -/
private theorem model_sympTheory_iff_aux : M ⊨ sympTheory ↔
    ((∀ x y z : M, addM (addM x y) z = addM x (addM y z)) ∧
      (∀ x y : M, addM x y = addM y x) ∧
      (∀ x : M, addM x (zeroM M) = x) ∧
      (∀ x : M, addM x x = zeroM M) ∧
      (∀ x y z : M, oneM (addM x y) z ↔ ¬ (oneM x z ↔ oneM y z)) ∧
      (∀ x y : M, oneM x y → oneM y x) ∧
      (∀ x : M, ¬ oneM x x) ∧
      ∀ x : M, x ≠ zeroM M → ∃ y, oneM x y) ∧ Infinite M := by
  have h : M ⊨ Set.range SympAxiom.toSentence ↔ ∀ ax : SympAxiom, M ⊨ ax.toSentence := by
    simp [Theory.model_iff]
  have key : ∀ ax : SympAxiom, M ⊨ ax.toSentence ↔ match ax with
      | .addAssoc => ∀ x y z : M, addM (addM x y) z = addM x (addM y z)
      | .addComm => ∀ x y : M, addM x y = addM y x
      | .addZero => ∀ x : M, addM x (zeroM M) = x
      | .addSelf => ∀ x : M, addM x x = zeroM M
      | .oneAdd => ∀ x y z : M, oneM (addM x y) z ↔ ¬ (oneM x z ↔ oneM y z)
      | .oneSymm => ∀ x y : M, oneM x y → oneM y x
      | .oneSelf => ∀ x : M, ¬ oneM x x
      | .nondegenerate => ∀ x : M, x ≠ zeroM M → ∃ y, oneM x y := fun ax => by
    cases ax <;> simp [SympAxiom.toSentence, Sentence.Realize, Formula.Realize, Fin.snoc,
      realize_zero, realize_add, realize_one]
  rw [sympTheory, Theory.model_union_iff, model_infiniteTheory_iff, h]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ax => ?_⟩
  · exact ⟨(key .addAssoc).1 (h _), (key .addComm).1 (h _), (key .addZero).1 (h _),
      (key .addSelf).1 (h _), (key .oneAdd).1 (h _), (key .oneSymm).1 (h _),
      (key .oneSelf).1 (h _), (key .nondegenerate).1 (h _)⟩
  · rw [key]
    cases ax <;> assumption

/-- **The models of `P0079.sympTheory`** are the infinite vector spaces over the field with two
elements with a nondegenerate alternating bilinear form. -/
theorem model_sympTheory_iff : M ⊨ sympTheory ↔
    ∃ (_ : AddCommGroup M) (_ : Module k M) (B : M →ₗ[k] M →ₗ[k] k), Represents B ∧
      (∀ v, B v v = 0) ∧ (∀ v, v ≠ 0 → ∃ w, B v w = 1) ∧ Infinite M := by
  classical
  rw [model_sympTheory_iff_aux]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
    let _ : Add M := ⟨addM⟩
    let _ : Zero M := ⟨zeroM M⟩
    let _ : Neg M := ⟨id⟩
    let _ : AddCommGroup M :=
      { AddGroup.ofLeftAxioms (G := M) h1 (fun x => (h2 _ _).trans (h3 x)) (fun x => h4 x) with
        add_comm := h2 }
    let _ : Module k M := AddCommGroup.zmodModule fun x => (two_nsmul x).trans (h4 x)
    have h6' : ∀ x y : M, oneM x y ↔ oneM y x := fun x y => ⟨h6 x y, h6 y x⟩
    let f : M → M → k := fun x y => if oneM x y then 1 else 0
    have hf : ∀ x y, f x y = 1 ↔ oneM x y := fun x y => by simp [f]
    have hf₁ : ∀ x y z, f (x + y) z = f x z + f y z := fun x y z => by
      rw [k_eq_iff, k_add_eq_one_iff, hf, hf, hf]
      exact h5 x y z
    have hf₂ : ∀ x y z, f x (y + z) = f x y + f x z := fun x y z => by
      rw [k_eq_iff, k_add_eq_one_iff, hf, hf, hf, h6' x, h6' x, h6' x]
      exact h5 y z x
    have eta : ∀ x : Fin 2 → M, x = ![x 0, x 1] := fun x =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine ⟨inferInstance, inferInstance, bilin f hf₁ hf₂, ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩,
      fun x => ?_, fun x hx => ?_, h9⟩
    · rw [Subsingleton.elim x ![] ]
      rfl
    · rw [eta x]
      rfl
    · rw [eta x]
      exact (hf (x 0) (x 1)).symm
    · simp [f, h7 x]
    · obtain ⟨y, hy⟩ := h8 x hx
      exact ⟨y, (hf x y).2 hy⟩
  · rintro ⟨_, _, B, h, h3, h4, h5⟩
    have h0 : zeroM M = 0 := h.funMap_zero _
    have h1 : ∀ x y : M, addM x y = x + y := fun x y => h.funMap_add _
    have h2 : ∀ x y : M, oneM x y ↔ B x y = 1 := fun x y => h.relMap_one _
    simp only [h0, h1, h2]
    refine ⟨⟨add_assoc, add_comm, add_zero, ZModModule.add_self, fun x y z => ?_, fun x y => ?_,
      fun x => ?_, h4⟩, h5⟩
    · rw [map_add, LinearMap.add_apply, k_add_eq_one_iff]
    · rw [form_symm h3 x y]
      exact id
    · rw [h3]
      exact zero_ne_one

/-- Every infinite symplectic space over the field with two elements is a model of the theory. -/
theorem model_sympStructure {V : Type*} [AddCommGroup V] [Module k V] [Infinite V]
    {B : V →ₗ[k] V →ₗ[k] k} (hB : ∀ v, B v v = 0) (hB' : ∀ v, v ≠ 0 → ∃ w, B v w = 1) :
    letI := sympStructure B
    V ⊨ sympTheory :=
  letI := sympStructure B
  model_sympTheory_iff.2 ⟨inferInstance, inferInstance, B, represents_sympStructure B, hB, hB',
    inferInstance⟩

end Models

/-! ### Tuples of the same type and the one-step extension -/

section Tuples

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (B : V →ₗ[k] V →ₗ[k] k) (C : W →ₗ[k] W →ₗ[k] k) {ι : Type*} [Fintype ι]

/-- The tuples `v` and `w` satisfy the same linear equations, and the forms have the same values at
their entries. -/
structure SameType (v : ι → V) (w : ι → W) : Prop where
  lin : ∀ c : ι → k, ∑ i, c i • v i = 0 ↔ ∑ i, c i • w i = 0
  form : ∀ i j, B (v i) (v j) = C (w i) (w j)

variable {B C}

theorem SameType.form_sum {v : ι → V} {w : ι → W} (h : SameType B C v w) (c d : ι → k) :
    B (∑ i, c i • v i) (∑ i, d i • v i) = C (∑ i, c i • w i) (∑ i, d i • w i) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h.form]

/-- **Prescribed values of the form.** Let `w` be a finite tuple in an infinite symplectic space,
and let `e` be a tuple in `k` that satisfies all linear equations that hold for `w`; if the entries
of `w` are linearly independent, then this is no condition on `e`. Then there are infinitely many
vectors `x` with `C (w i) x = e i` for all `i`. -/
theorem exists_form_eq [Infinite W] (hC : ∀ w, w ≠ 0 → ∃ x, C w x = 1) (w : ι → W)
    (e : ι → k) (h : ∀ c : ι → k, ∑ i, c i • w i = 0 → ∑ i, c i * e i = 0) :
    {x : W | ∀ i, C (w i) x = e i}.Infinite := by
  classical
  let Φ : W →ₗ[k] (ι → k) := LinearMap.pi fun i => C (w i)
  -- Otherwise some linear map `f` vanishes on the image of `Φ`, but not at `e`. Its coefficients
  -- `c` give a vector `∑ i, c i • w i` that is orthogonal to all vectors.
  have he : e ∈ LinearMap.range Φ := by
    by_contra hne
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hne
    let c : ι → k := fun i => f (Pi.single i 1)
    have hfc : ∀ y : ι → k, f y = ∑ i, c i * y i := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Pi.single i (y i) = y i • (Pi.single i 1 : ι → k) by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    refine hf ((hfc e).trans (h c ?_))
    by_contra hw
    obtain ⟨x, hx⟩ := hC _ hw
    have h0 : f (Φ x) = 0 := hf' ⟨x, rfl⟩
    rw [hfc] at h0
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hx
    exact zero_ne_one (h0.symm.trans hx)
  obtain ⟨x₀, hx₀⟩ := he
  -- All fibres of `Φ` are translates of its kernel, and one of them is infinite.
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber Φ
  have hy' : (Φ ⁻¹' {y}).Infinite := Set.infinite_coe_iff.1 hy
  obtain ⟨x₁, hx₁⟩ := hy'.nonempty
  refine Set.infinite_of_injective_forall_mem (α := Φ ⁻¹' {y}) (f := fun x => (x : W) - x₁ + x₀)
    (fun x x' hxx' => Subtype.ext ?_) fun x i => ?_
  · simpa using hxx'
  · have h1 : Φ ((x : W) - x₁ + x₀) = e := by
      rw [map_add, map_sub, show Φ x = y from x.2, show Φ x₁ = y from hx₁, sub_self, zero_add, hx₀]
    exact congrFun h1 i

/-- The characteristic is two. -/
theorem add_eq_zero_iff_eq (v w : V) : v + w = 0 ↔ w = v := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero, eq_comm]

/-- A linear combination of a tuple and one more vector. -/
theorem sum_elim_smul (c : ι ⊕ Fin 1 → k) (v : ι → V) (b : V) :
    ∑ i, c i • (Sum.elim v fun _ : Fin 1 => b) i =
      ∑ i, c (Sum.inl i) • v i + c (Sum.inr 0) • b := by
  simp

/-- **The one-step extension.** Suppose that the tuples `v` and `w` satisfy the same linear
equations and have the same values of the form. Then for every vector `b` there is a vector `c` such
that the same holds for the longer tuples `(v, b)` and `(w, c)`. -/
theorem SameType.exists_extend [Infinite W] (hB : ∀ v, B v v = 0) (hC : ∀ w, C w w = 0)
    (hC' : ∀ w, w ≠ 0 → ∃ x, C w x = 1) {v : ι → V} {w : ι → W} (h : SameType B C v w) (b : V) :
    ∃ c : W, SameType B C (Sum.elim v fun _ : Fin 1 => b) (Sum.elim w fun _ : Fin 1 => c) := by
  classical
  -- It is enough to have the right values of the form and the right equations that involve `b`.
  suffices H : ∃ c : W, (∀ i, C (w i) c = B (v i) b) ∧
      ∀ d : ι → k, b = ∑ i, d i • v i ↔ c = ∑ i, d i • w i by
    obtain ⟨c, hc, hc'⟩ := H
    refine ⟨c, ⟨fun d => ?_, ?_⟩⟩
    · rw [sum_elim_smul, sum_elim_smul]
      rcases k_eq_zero_or_one (d (Sum.inr 0)) with h0 | h0
      · simpa [h0] using h.lin fun i => d (Sum.inl i)
      · rw [h0, one_smul, one_smul, add_eq_zero_iff_eq, add_eq_zero_iff_eq]
        exact hc' _
    · rintro (i | i) (j | j)
      · exact h.form i j
      · exact (hc i).symm
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [form_symm hB, form_symm hC]
        exact (hc j).symm
      · exact (hB b).trans (hC c).symm
  by_cases hb : ∃ d : ι → k, b = ∑ i, d i • v i
  · -- If `b` is a linear combination of `v`, take the same linear combination of `w`.
    obtain ⟨d, rfl⟩ := hb
    refine ⟨∑ i, d i • w i, fun i => ?_, fun c => ?_⟩
    · simp only [map_sum, map_smul, h.form]
    · have := h.lin (d - c)
      simpa [sub_smul, sub_eq_zero] using this
  · -- Otherwise, take a vector with the right values that is no linear combination of `w`.
    have hinf := exists_form_eq hC' w (fun i => B (v i) b) fun c hc => by
      have h0 : B (∑ i, c i • v i) b = 0 := by
        rw [(h.lin c).2 hc, map_zero, LinearMap.zero_apply]
      simpa [map_sum, LinearMap.sum_apply] using h0
    have hfin : (Set.range fun d : ι → k => ∑ i, d i • w i).Finite := Set.finite_range _
    obtain ⟨c, hc, hc'⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨c, hc, fun d => ⟨fun hd => (hb ⟨d, hd⟩).elim, fun hd => (hc' ⟨d, hd.symm⟩).elim⟩⟩

end Tuples

/-! ### Terms and quantifier-free formulas -/

section QF

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [sympLanguage.Structure V] [sympLanguage.Structure W]
  {B : V →ₗ[k] V →ₗ[k] k} {C : W →ₗ[k] W →ₗ[k] k} {ι : Type*} [Fintype ι]

open Classical in
/-- The coefficients of a term `t`: its value at the tuple `v` is `∑ i, coeff t i • v i`. -/
def coeff : sympLanguage.Term ι → ι → k
  | .var i => Pi.single i 1
  | .func SympFunc.zero _ => 0
  | .func SympFunc.add ts => coeff (ts 0) + coeff (ts 1)

theorem Represents.realize_term (h : Represents B) (t : sympLanguage.Term ι) (v : ι → V) :
    t.realize v = ∑ i, coeff t i • v i := by
  classical
  induction t with
  | var i => simp [coeff, Pi.single_apply]
  | func f ts ih =>
    match f, ts, ih with
    | .zero, ts, ih => exact (h.funMap_zero _).trans (by simp [coeff])
    | .add, ts, ih =>
      refine (h.funMap_add _).trans ?_
      rw [ih, ih]
      simp [coeff, add_smul, Finset.sum_add_distrib]

/-- Every linear combination is the value of a term. -/
theorem coeff_surjective : Function.Surjective (coeff (ι := ι)) := by
  classical
  intro c
  rw [← Finset.univ_sum_single c]
  refine Finset.sum_induction _ (fun c => ∃ t, coeff t = c) ?_ ⟨0, rfl⟩ fun i _ => ?_
  · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, rfl⟩
  · rcases k_eq_zero_or_one (c i) with h | h
    · exact ⟨0, by rw [h, Pi.single_zero]; rfl⟩
    · exact ⟨.var i, by rw [h, coeff]⟩

private theorem SameType.realize_boundedFormula_iff (hB : Represents B) (hC : Represents C) {n : ℕ}
    {φ : sympLanguage.BoundedFormula ι n} (hφ : φ.IsQF) {v : ι → V} {w : ι → W} {xs : Fin n → V}
    {ys : Fin n → W} (h : SameType B C (Sum.elim v xs) (Sum.elim w ys)) :
    φ.Realize v xs ↔ φ.Realize w ys := by
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic hφ =>
    cases hφ with
    | equal s t =>
      have := h.lin (coeff s - coeff t)
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at this
      rwa [← hB.realize_term, ← hB.realize_term, ← hC.realize_term, ← hC.realize_term] at this
    | rel r ts =>
      match r, ts with
      | .one, ts =>
        refine (hB.relMap_one _).trans (Iff.trans ?_ (hC.relMap_one _).symm)
        simp only [hB.realize_term, hC.realize_term, h.form_sum]
  | imp _ _ h₁ h₂ => exact imp_congr h₁ h₂

/-- If two tuples satisfy the same linear equations and have the same values of the form, then they
satisfy the same quantifier-free formulas. -/
theorem SameType.realize_iff (hB : Represents B) (hC : Represents C)
    {φ : sympLanguage.Formula ι} (hφ : φ.IsQF) {v : ι → V} {w : ι → W} (h : SameType B C v w) :
    φ.Realize v ↔ φ.Realize w := by
  refine SameType.realize_boundedFormula_iff hB hC hφ ⟨fun c => ?_, ?_⟩
  · simpa using h.lin fun i => c (Sum.inl i)
  · rintro (i | i) (j | j)
    · exact h.form i j
    all_goals exact Fin.elim0 (by assumption)

/-- The images of a tuple of a common substructure satisfy the same linear equations and have the
same values of the form. -/
theorem SameType.of_embeddings (hB : Represents B) (hC : Represents C) {A : Type*}
    [sympLanguage.Structure A] (f : A ↪[sympLanguage] V) (g : A ↪[sympLanguage] W) (a : ι → A) :
    SameType B C (f ∘ a) (g ∘ a) where
  lin c := by
    obtain ⟨t, rfl⟩ := coeff_surjective c
    have hf : (0 : V) = f (funMap zeroFunc ![]) :=
      (hB.funMap_zero _).symm.trans (f.map_fun zeroFunc ![]).symm
    have hg : (0 : W) = g (funMap zeroFunc ![]) :=
      (hC.funMap_zero _).symm.trans (g.map_fun zeroFunc ![]).symm
    rw [← hB.realize_term, ← hC.realize_term, HomClass.realize_term, HomClass.realize_term, hf, hg,
      f.injective.eq_iff, g.injective.eq_iff]
  form i j := k_eq_iff.2 <|
    ((hB.relMap_one (f ∘ ![a i, a j])).symm.trans (f.map_rel oneRel _)).trans
      ((g.map_rel oneRel _).symm.trans (hC.relMap_one (g ∘ ![a i, a j])))

end QF

/-! ### Quantifier elimination, completeness and model completeness -/

section Complete

open Theory

/-- The theory of infinite symplectic spaces over the field with two elements has **quantifier
elimination**. -/
theorem hasQuantifierElimination_sympTheory : HasQuantifierElimination.{w} sympTheory := by
  refine hasQuantifierElimination_of_exists_realize_of_embeddings
    fun {α} _ φ hφ {M N A} _ _ _ hM hN _ _ f g a ⟨b, hb⟩ => ?_
  obtain ⟨_, _, B, hB, hB₀, -, -⟩ := model_sympTheory_iff.1 hM
  obtain ⟨_, _, C, hC, hC₀, hC₁, _⟩ := model_sympTheory_iff.1 hN
  have := Fintype.ofFinite α
  obtain ⟨c, hc⟩ := (SameType.of_embeddings hB hC f g a).exists_extend hB₀ hC₀ hC₁ b
  have hs : ∀ {X : Type} (x : X), (Fin.snoc default x : Fin 1 → X) = fun _ => x := fun x =>
    funext fun i => by rw [show i = Fin.last 0 from Fin.ext (by omega), Fin.snoc_last]
  rw [hs] at hb
  exact ⟨c, by rw [hs]; exact (hc.realize_iff hB hC hφ).1 hb⟩

/-- The form on the space `V × V*`, where `V*` is the dual space of `V`, with the values
`B (v, f) (v', f') = f v' + f' v`. -/
def hyperbolicForm (V : Type*) [AddCommGroup V] [Module k V] :
    (V × Module.Dual k V) →ₗ[k] (V × Module.Dual k V) →ₗ[k] k :=
  bilin (fun x y => x.2 y.1 + y.2 x.1)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
    fun x y z => by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring

/-- An infinite symplectic space: `V × V*` for a space `V` of countable dimension, with the form
`P0079.hyperbolicForm`. -/
abbrev StdSpace : Type := (ℕ →₀ k) × Module.Dual k (ℕ →₀ k)

instance : sympLanguage.Structure StdSpace := sympStructure (hyperbolicForm (ℕ →₀ k))

theorem represents_stdSpace : Represents (hyperbolicForm (ℕ →₀ k)) :=
  represents_sympStructure _

instance : StdSpace ⊨ sympTheory := by
  refine model_sympStructure (fun v => ZModModule.add_self _) fun v hv => ?_
  by_cases h : v.1 = 0
  · obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 fun h2 : v.2 = 0 => hv (Prod.ext h h2)
    have := (k_eq_zero_or_one (v.2 x)).resolve_left hx
    exact ⟨(x, 0), by simp [hyperbolicForm, this]⟩
  · obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k v.1).1 h)
    have := (k_eq_zero_or_one (f v.1)).resolve_left hf
    exact ⟨(0, f), by simp [hyperbolicForm, this]⟩

/-- The theory of infinite symplectic spaces over the field with two elements is **complete**; in
particular, it is satisfiable. The zero space embeds into every model. -/
theorem isComplete_sympTheory : sympTheory.IsComplete := by
  let _ : sympLanguage.Structure Unit := sympStructure 0
  refine hasQuantifierElimination_sympTheory.{0}.isComplete_of_embedding
    (Model.isSatisfiable StdSpace) Unit fun M _ hM _ => ?_
  obtain ⟨_, _, B, hB, hB₀, -⟩ := model_sympTheory_iff.1 hM
  refine ⟨⟨⟨fun _ => 0, fun _ _ _ => rfl⟩, fun {n} f x => ?_, fun {n} r x => ?_⟩⟩
  · match n, f, x with
    | _, .zero, x => exact (hB.funMap_zero _).symm
    | _, .add, x => exact ((hB.funMap_add _).trans (add_zero 0)).symm
  · match n, r, x with
    | _, .one, x =>
      refine (hB.relMap_one _).trans (iff_of_false ?_ zero_ne_one)
      exact fun h => zero_ne_one ((hB₀ 0).symm.trans h)

/-- The theory of infinite symplectic spaces over the field with two elements is
**model complete**. -/
theorem isModelComplete_sympTheory : sympTheory.IsModelComplete :=
  hasQuantifierElimination_sympTheory.{0}.isModelComplete

end Complete

/-! ### The independence property and the finite cover property -/

section Unstable

/-- The formula `one x y`, which says that `B x y = 1`. -/
def oneFormula : sympLanguage.Formula (Fin 1 ⊕ Fin 1) :=
  oneRel.formula fun i => .var (![Sum.inl 0, Sum.inr 0] i)

theorem realize_oneFormula {V : Type*} [AddCommGroup V] [Module k V] [sympLanguage.Structure V]
    {B : V →ₗ[k] V →ₗ[k] k} (h : Represents B) (x y : Fin 1 → V) :
    oneFormula.Realize (Sum.elim x y) ↔ B (x 0) (y 0) = 1 :=
  Formula.realize_rel.trans (h.relMap_one _)

/-- In `V × V*` the value of the form at a linear map on `V` and a vector of `V` is the value of the
linear map at the vector. Here the linear map is given by its values `c i` at the basis of `V`. -/
theorem hyperbolicForm_linearCombination (c : ℕ → k) (x : ℕ →₀ k) :
    hyperbolicForm (ℕ →₀ k) (0, Finsupp.linearCombination k c) (x, 0) =
      Finsupp.linearCombination k c x := by
  simp [hyperbolicForm]

/-- The formula `B x y = 1` has the **independence property**: the values of a linear map at
linearly independent vectors can be prescribed. -/
theorem hasIndependenceProperty_oneFormula : sympTheory.HasIndependenceProperty oneFormula := by
  classical
  refine fun n => ⟨StdSpace, inferInstance, inferInstance, inferInstance,
    fun i _ => (Finsupp.single i 1, 0), fun I => ?_⟩
  refine ⟨fun _ => (0, Finsupp.linearCombination k fun j => if ∃ i ∈ I, (i : ℕ) = j then 1 else 0),
    fun i => ?_⟩
  rw [realize_oneFormula represents_stdSpace, hyperbolicForm_linearCombination,
    Finsupp.linearCombination_single]
  simp [Fin.val_inj]

/-- The formula `B x y = 1` has the **finite cover property**. If `e₁, …, e₂ₘ` are linearly
independent and `e₀` is their sum, then the conditions `B x e₀ = 1, …, B x e₂ₘ = 1` are
inconsistent, because the sum of the last `2m` values is `0`. But any `2m` of the conditions are
consistent. -/
theorem hasFiniteCoverProperty_oneFormula : sympTheory.HasFiniteCoverProperty oneFormula := by
  classical
  intro m
  let b : Fin (2 * m + 1) → (ℕ →₀ k) :=
    Fin.snoc (fun i : Fin (2 * m) => Finsupp.single (i : ℕ) 1)
      (∑ i : Fin (2 * m), Finsupp.single (i : ℕ) 1)
  have hb : ∀ i : Fin (2 * m), b i.castSucc = Finsupp.single (i : ℕ) 1 :=
    fun i => Fin.snoc_castSucc ..
  have hb' : b (Fin.last _) = ∑ i : Fin (2 * m), Finsupp.single (i : ℕ) 1 := Fin.snoc_last ..
  have two : ((2 * m : ℕ) : k) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_right 2 m)
  refine ⟨2 * m + 1, by omega, StdSpace, inferInstance, inferInstance, inferInstance,
    fun i _ => (b i, 0), ?_, fun j => ?_⟩
  · rintro ⟨a, ha⟩
    have h : ∀ i, hyperbolicForm (ℕ →₀ k) (a 0) (b i, 0) = 1 := fun i =>
      (realize_oneFormula represents_stdSpace _ _).1 (ha i)
    have hsum : ((b (Fin.last _), 0) : StdSpace) = ∑ i : Fin (2 * m), (b i.castSucc, 0) := by
      refine Prod.ext ?_ ?_
      · simp [hb, hb', Prod.fst_sum]
      · simp [Prod.snd_sum]
    have := h (Fin.last _)
    rw [hsum, map_sum, Finset.sum_congr rfl fun i _ => h i.castSucc] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      two] at this
    exact zero_ne_one this
  · suffices H : ∃ c : ℕ → k, ∀ i, i ≠ j → Finsupp.linearCombination k c (b i) = 1 by
      obtain ⟨c, hc⟩ := H
      refine ⟨fun _ => (0, Finsupp.linearCombination k c), fun i hi => ?_⟩
      rw [realize_oneFormula represents_stdSpace, hyperbolicForm_linearCombination]
      exact hc i hi
    induction j using Fin.lastCases with
    | last =>
      refine ⟨fun _ => 1, fun i hi => ?_⟩
      induction i using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast i => rw [hb, Finsupp.linearCombination_single, one_smul]
    | cast j =>
      refine ⟨fun i => 1 + if i = j then 1 else 0, fun i hi => ?_⟩
      induction i using Fin.lastCases with
      | last =>
        rw [hb', map_sum]
        simp [Finset.sum_add_distrib, Fin.val_inj, two]
      | cast i =>
        have hij : (i : ℕ) ≠ j := fun h => hi (by rw [Fin.ext h])
        simp [hb, Finsupp.linearCombination_single, hij]

/-- The theory of infinite symplectic spaces over the field with two elements has the independence
property. -/
theorem not_isNIP_sympTheory : ¬ sympTheory.IsNIP := fun h =>
  h 1 1 oneFormula hasIndependenceProperty_oneFormula

/-- The theory of infinite symplectic spaces over the field with two elements has the finite cover
property. -/
theorem not_isNFCP_sympTheory : ¬ sympTheory.IsNFCP := fun h =>
  h 1 1 oneFormula hasFiniteCoverProperty_oneFormula

/-- The theory of infinite symplectic spaces over the field with two elements is **not stable**,
because the formula `B x y = 1` has the independence property and hence the order property. -/
theorem not_isStable_sympTheory : ¬ sympTheory.IsStable := fun h =>
  not_isNIP_sympTheory h.isNIP

end Unstable

end P0079
