module

public import Formalized.P0028.Basic
public import Formalized.P0028.Defs

/-!
# P0028: the language of arithmetic with Skolem functions

The library Foundation has its own languages and structures, and the general part of the proof uses
those of Mathlib. This file is the bridge. The language `P0028.skolemLang` of Mathlib has a relation
symbol for every formula of the language `ℒₒᵣ` of arithmetic and a function symbol for its Skolem
function: the value is the least element that satisfies the formula, and `0` if there is none. Every
model of Peano arithmetic is a structure for this language (`P0028.skolemStructure`).

Every formula of `ℒₒᵣ` is a relation symbol of `skolemLang`. Conversely, every formula of
`skolemLang` is equivalent to a formula of `ℒₒᵣ`, and one formula does this in all models of Peano
arithmetic (`P0028.exists_semisentence`). Let `M₀` be a model of Peano arithmetic. The models of its
complete theory in the language `skolemLang` are exactly the models of Peano arithmetic that satisfy
the same sentences as `M₀` (`P0028.models_skolemTheory` and `P0028.exists_oRingStructure`).

An elementary embedding of models of Peano arithmetic is also elementary for `skolemLang`
(`P0028.IsElementary.exists_elementaryEmbedding`), and every substructure for `skolemLang` is an
elementary submodel (`P0028.exists_oRingStructure_substructure`). So every element of a simple
elementary extension is the value of a term at elements of the smaller model and at one fixed
element (`P0028.IsSimpleExtension.exists_forall_exists_term`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0028

/-- The language with a relation symbol for every formula of the language `ℒₒᵣ`, and with a function
symbol for the least element that satisfies a formula. The first variable of the formula stands for
this element, the other ones for the arguments. -/
def skolemLang : _root_.FirstOrder.Language.{0, 0} where
  Functions n := ArithmeticSemisentence (n + 1)
  Relations n := ArithmeticSemisentence n

/-- The symbol for the order is the formula `x ≤ y`. -/
instance : skolemLang.IsOrdered := ⟨(“x y. x ≤ y” : ArithmeticSemisentence 2)⟩

/-- The element `y` is the least one with `φ(y,v)`. -/
def IsLeastWitness {M : Type} [ORingStructure M] {n : ℕ} (φ : ArithmeticSemisentence (n + 1))
    (v : Fin n → M) (y : M) : Prop :=
  M ⊧/(y :> v) φ ∧ ∀ z < y, ¬ M ⊧/(z :> v) φ

open Classical in
/-- The **Skolem function** of the formula `φ`: the least `y` with `φ(y,v)`, and `0` if there is no
such `y`. -/
noncomputable def skolem {M : Type} [ORingStructure M] {n : ℕ} (φ : ArithmeticSemisentence (n + 1))
    (v : Fin n → M) : M :=
  if h : ∃ y, IsLeastWitness φ v y then h.choose else 0

/-- Every structure for the language of arithmetic is a structure for the language with all formulas
and Skolem functions. -/
@[instance_reducible]
noncomputable def skolemStructure (M : Type) [ORingStructure M] : skolemLang.Structure M where
  funMap φ v := skolem φ v
  RelMap φ v := M ⊧/v φ

/-- The complete theory of a model `M₀` in the language with Skolem functions. -/
noncomputable def skolemTheory (M₀ : Type) [ORingStructure M₀] : skolemLang.Theory :=
  let _ := skolemStructure M₀
  skolemLang.completeTheory M₀

/-! ### Skolem functions in models of Peano arithmetic -/

section

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The order of a model of arithmetic is the order of the structure with Skolem functions. -/
theorem orderedStructure_skolemStructure :
    @_root_.FirstOrder.Language.OrderedStructure skolemLang M _ _ (skolemStructure M) := by
  let _ := skolemStructure M
  refine ⟨fun x => ?_⟩
  change M ⊧/x (“x y. x ≤ y” : ArithmeticSemisentence 2) ↔ _
  simp

/-- In a model of Peano arithmetic, every nonempty set that is defined by a formula has a least
element. -/
theorem exists_isLeastWitness {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (v : Fin n → M)
    (h : ∃ y, M ⊧/(y :> v) φ) : ∃ y, IsLeastWitness φ v y := by
  obtain ⟨x, hx⟩ := h
  -- We write the arguments `v` as parameters, that is, as free variables.
  let ψ : ArithmeticSemiformula (Fin n) 1 := (Rew.bind (L := ℒₒᵣ) (ξ₁ := Empty)
    (#0 :> fun i => &i) Empty.elim) ▹ φ
  have hψ : ∀ z, ψ.Eval ![z] v ↔ M ⊧/(z :> v) φ := fun z => by
    rw [Semiformula.eval_rew, iff_iff_eq]
    congr 1
    congr 1
    · funext i
      cases i using Fin.cases <;> simp
    · exact Subsingleton.elim _ _
  obtain ⟨s, hs⟩ := Bounding.Hierarchy.exists_level ℬ[<, ℒₒᵣ] ψ
  obtain ⟨y, hy, hy'⟩ := InductionOnHierarchy.least_number 𝚺 s
    (Bounding.definablePred_of_hierarchy (hs 𝚺) v) ((hψ x).2 hx)
  exact ⟨y, (hψ y).1 hy, fun z hz h => hy' z hz ((hψ z).2 h)⟩

/-- In a model of Peano arithmetic, the Skolem function gives the least witness, if there is a
witness. -/
theorem isLeastWitness_skolem {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (v : Fin n → M)
    (h : ∃ y, M ⊧/(y :> v) φ) : IsLeastWitness φ v (skolem φ v) := by
  have := exists_isLeastWitness φ v h
  rw [skolem, dite_eq_left this]
  exact this.choose_spec

/-- The least witness is unique. -/
theorem IsLeastWitness.unique {n : ℕ} {φ : ArithmeticSemisentence (n + 1)} {v : Fin n → M}
    {y z : M} (hy : IsLeastWitness φ v y) (hz : IsLeastWitness φ v z) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · exact absurd hy.1 (hz.2 y h)
  · exact h
  · exact absurd hz.1 (hy.2 z h)

/-- If the formula `φ` defines one element, then the Skolem function of `φ` gives this element. -/
theorem skolem_eq_of_forall_iff {n : ℕ} {φ : ArithmeticSemisentence (n + 1)} {v : Fin n → M} {y : M}
    (h : ∀ z, M ⊧/(z :> v) φ ↔ z = y) : skolem φ v = y :=
  (h _).1 (isLeastWitness_skolem φ v ⟨y, (h y).2 rfl⟩).1

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- If there is no witness, then the value of the Skolem function is `0`. -/
theorem skolem_eq_zero {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (v : Fin n → M)
    (h : ¬ ∃ y, M ⊧/(y :> v) φ) : skolem φ v = 0 :=
  dite_eq_right fun ⟨y, hy⟩ => h ⟨y, hy.1⟩

/-- The formula `y = f(v)`, where `f` is the Skolem function of `φ`. -/
def skolemGraph {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) : ArithmeticSemisentence (n + 1) :=
  (φ ⋏ (∀¹ (“#0 < #1” 🡒 ∼(φ ⇜ (#0 :> (#·.succ.succ)))))) ⋎
    ((∀¹ ∼(φ ⇜ (#0 :> (#·.succ.succ)))) ⋏ “#0 = 0”)

/-- The formula `skolemGraph φ` defines the graph of the Skolem function of `φ`. -/
theorem eval_skolemGraph {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (v : Fin n → M) (y : M) :
    M ⊧/(y :> v) (skolemGraph φ) ↔ y = skolem φ v := by
  have : M ⊧/(y :> v) (skolemGraph φ) ↔
      IsLeastWitness φ v y ∨ (∀ z, ¬ M ⊧/(z :> v) φ) ∧ y = 0 := by
    simp [skolemGraph, IsLeastWitness, Semiformula.eval_insert1, -Semiformula.eval_substs]
  rw [this]
  by_cases h : ∃ y, M ⊧/(y :> v) φ
  · have h' := isLeastWitness_skolem φ v h
    constructor
    · rintro (hy | hy)
      · exact hy.unique h'
      · exact absurd h.choose_spec (hy.1 _)
    · rintro rfl
      exact Or.inl h'
  · rw [skolem_eq_zero φ v h]
    constructor
    · rintro (hy | hy)
      · exact absurd ⟨y, hy.1⟩ h
      · exact hy.2
    · rintro rfl
      exact Or.inr ⟨not_exists.1 h, rfl⟩

/-! ### Standard elements -/

/-- The standard elements are the numerals. -/
theorem isStandard_iff {x : M} : IsStandard x ↔ ∃ n : ℕ, x = n := by
  constructor
  · intro h
    by_contra! hx
    refine Set.infinite_univ (α := ℕ) (Set.Finite.of_finite_image (f := (Nat.cast : ℕ → M))
      (h.subset ?_) fun a _ b _ hab => by simpa using hab)
    rintro _ ⟨n, -, rfl⟩
    rcases lt_trichotomy (n : M) x with h' | h' | h'
    · exact h'
    · exact absurd h'.symm (hx n)
    · obtain ⟨m, hm⟩ := eq_nat_of_lt_nat h'
      exact absurd hm (hx m)
  · rintro ⟨n, rfl⟩
    refine ((Set.finite_lt_nat n).image (Nat.cast : ℕ → M)).subset fun x hx => ?_
    obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hx
    exact ⟨m, by simpa using hx, rfl⟩

/-- Below the numeral `n` there are `n` elements. -/
theorem ncard_Iio_natCast (n : ℕ) : (Set.Iio (n : M)).ncard = n := by
  have : Set.Iio (n : M) = (Nat.cast : ℕ → M) '' Set.Iio n := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hx
      exact ⟨m, by simpa using hx, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      simpa using hm
  rw [this, Set.ncard_image_of_injective _ fun a b h => by simpa using h, ← Finset.coe_Iio,
    Set.ncard_coe_finset, Nat.card_Iio]

end

/-! ### Formulas with Skolem functions as formulas of arithmetic -/

/-- Composition: suppose that for every `i` one formula of arithmetic means `y = F i v` in all
models of Peano arithmetic. Then one formula means `χ(F 0 v, F 1 v, …)` in all models. -/
theorem exists_semisentence_comp {l m : ℕ} (χ : ArithmeticSemisentence l)
    (F : Fin l → ∀ (M : Type) [ORingStructure M], (Fin m → M) → M)
    (hF : ∀ i, ∃ ψ : ArithmeticSemisentence (m + 1), ∀ (M : Type) [ORingStructure M]
      [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (v : Fin m → M) (y : M), M ⊧/(y :> v) ψ ↔ y = F i M v) :
    ∃ ψ : ArithmeticSemisentence m, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (v : Fin m → M), M ⊧/v ψ ↔ M ⊧/(fun i => F i M v) χ := by
  choose ψ hψ using hF
  refine ⟨∃¹^[l] ((Matrix.conj fun i => ψ i ⇜ (#(i.addCast m) :> fun j => #(j.addNat l))) ⋏
    (χ ⇜ fun i => #(i.addCast m))), fun M _ _ v => ?_⟩
  have h₁ : ∀ (e : Fin l → M) (i : Fin l), M ⊧/(Matrix.appendr e v)
      (ψ i ⇜ (#(i.addCast m) :> fun j => #(j.addNat l))) ↔ e i = F i M v := fun e i => by
    rw [← hψ i M v (e i), Semiformula.eval_substs, iff_iff_eq]
    congr 2
    funext j
    cases j using Fin.cases <;> simp
  have h₂ : ∀ e : Fin l → M, M ⊧/(Matrix.appendr e v) (χ ⇜ fun i => #(i.addCast m)) ↔
      M ⊧/e χ := fun e => by
    rw [Semiformula.eval_substs, iff_iff_eq]
    congr 2
    funext j
    simp
  rw [Semiformula.eval_exsItr]
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, h₁, h₂,
    Matrix.conj_hom_prop]
  constructor
  · rintro ⟨e, he, h⟩
    exact (funext he : e = fun i => F i M v) ▸ h
  · intro h
    exact ⟨fun i => F i M v, fun i => rfl, h⟩

/-- For every term `t(v)` of the language with Skolem functions, one formula of arithmetic means
`y = t(v)` in all models of Peano arithmetic. -/
theorem exists_semisentence_term {m : ℕ} (t : skolemLang.Term (Fin m)) :
    ∃ ψ : ArithmeticSemisentence (m + 1), ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (v : Fin m → M) (y : M), M ⊧/(y :> v) ψ ↔
        y = @_root_.FirstOrder.Language.Term.realize skolemLang M (skolemStructure M) _ v t := by
  induction t with
  | var i =>
    refine ⟨“#0 = #i.succ”, fun M _ _ v y => ?_⟩
    simp
  | @func l f ts ih =>
    -- The formula says `y = f(ts v)`, a relation between `y` and the values of the terms `ts i`.
    obtain ⟨ψ, hψ⟩ := exists_semisentence_comp (skolemGraph f)
      (Fin.cases (fun M _ w => w 0) fun i M _ w =>
        @_root_.FirstOrder.Language.Term.realize skolemLang M (skolemStructure M) _
          (fun j => w j.succ) (ts i)) (fun i => by
        cases i using Fin.cases with
        | zero => exact ⟨“#0 = #1”, fun M _ _ v y => by simp⟩
        | succ i =>
          obtain ⟨χ, hχ⟩ := ih i
          refine ⟨χ ⇜ (#0 :> (#·.succ.succ)), fun M _ _ v y => ?_⟩
          have h := Semiformula.eval_insert1 (s := standardModel M) (f := Empty.elim) χ y (v 0)
            (v ∘ Fin.succ)
          rw [Matrix.eq_vecCons v] at h
          exact h.trans (hχ M _ y))
    refine ⟨ψ, fun M _ _ v y => (hψ M _).trans (Iff.trans (iff_of_eq ?_)
      (@eval_skolemGraph M _ _ l f (fun i =>
        @_root_.FirstOrder.Language.Term.realize skolemLang M (skolemStructure M) _ v (ts i)) y))⟩
    congr 2
    funext i
    cases i using Fin.cases <;> rfl

/-- Every formula of the language with Skolem functions is equivalent to a formula of the language
of arithmetic, in all models of Peano arithmetic. The maps `a` and `b` say which variables of the
new formula stand for the free and for the bound variables of the old one. -/
theorem exists_semisentence_boundedFormula {α : Type} {k : ℕ}
    (φ : skolemLang.BoundedFormula α k) : ∀ {m : ℕ} (a : α → Fin m) (b : Fin k → Fin m),
    ∃ ψ : ArithmeticSemisentence m, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (v : Fin m → M), M ⊧/v ψ ↔ @_root_.FirstOrder.Language.BoundedFormula.Realize skolemLang M
        (skolemStructure M) _ _ φ (v ∘ a) (v ∘ b) := by
  induction φ with
  | falsum => exact fun a b => ⟨⊥, fun M _ _ v => Iff.rfl⟩
  | equal t₁ t₂ =>
    intro m a b
    obtain ⟨ψ₁, h₁⟩ := exists_semisentence_term (t₁.relabel (Sum.elim a b))
    obtain ⟨ψ₂, h₂⟩ := exists_semisentence_term (t₂.relabel (Sum.elim a b))
    refine ⟨∃¹ (ψ₁ ⋏ ψ₂), fun M _ _ v => ?_⟩
    let _ := skolemStructure M
    simp only [Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, h₁, h₂, _root_.FirstOrder.Language.Term.realize_relabel,
      Sum.comp_elim, exists_eq_left]
    exact Iff.rfl
  | rel R ts =>
    intro m a b
    obtain ⟨ψ, hψ⟩ := exists_semisentence_comp R (fun i M _ v =>
      @_root_.FirstOrder.Language.Term.realize skolemLang M (skolemStructure M) _ v
        ((ts i).relabel (Sum.elim a b))) fun i => exists_semisentence_term _
    refine ⟨ψ, fun M _ _ v => (hψ M v).trans ?_⟩
    let _ := skolemStructure M
    simp only [_root_.FirstOrder.Language.Term.realize_relabel, Sum.comp_elim]
    exact Iff.rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro m a b
    obtain ⟨ψ₁, h₁⟩ := ih₁ a b
    obtain ⟨ψ₂, h₂⟩ := ih₂ a b
    refine ⟨ψ₁ 🡒 ψ₂, fun M _ _ v => ?_⟩
    simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq, h₁, h₂]
    exact Iff.rfl
  | all φ ih =>
    intro m a b
    obtain ⟨ψ, hψ⟩ := ih (Fin.succ ∘ a) (Fin.snoc (Fin.succ ∘ b) 0)
    refine ⟨∀¹ ψ, fun M _ _ v => ?_⟩
    simp only [Semiformula.eval_all, hψ]
    refine forall_congr' fun x => iff_of_eq ?_
    congr 1
    funext i
    cases i using Fin.lastCases <;> simp

/-- Every formula of the language with Skolem functions is equivalent to a formula of the language
of arithmetic, in all models of Peano arithmetic. -/
theorem exists_semisentence {n : ℕ} (φ : skolemLang.Formula (Fin n)) :
    ∃ ψ : ArithmeticSemisentence n, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (v : Fin n → M), @_root_.FirstOrder.Language.Formula.Realize skolemLang M (skolemStructure M)
        _ φ v ↔ M ⊧/v ψ := by
  obtain ⟨ψ, hψ⟩ := exists_semisentence_boundedFormula φ id Fin.elim0
  refine ⟨ψ, fun M _ _ v => Iff.trans (iff_of_eq ?_) (hψ M v).symm⟩
  exact congrArg (@_root_.FirstOrder.Language.BoundedFormula.Realize skolemLang M
    (skolemStructure M) _ _ φ v) (Subsingleton.elim _ _)

/-- Every sentence of the language with Skolem functions is equivalent to a sentence of the language
of arithmetic, in all models of Peano arithmetic. -/
theorem exists_arithmeticSentence (φ : skolemLang.Sentence) :
    ∃ σ : ArithmeticSentence, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      @_root_.FirstOrder.Language.Sentence.Realize skolemLang M (skolemStructure M) φ ↔
        M↓[ℒₒᵣ] ⊧ σ := by
  obtain ⟨σ, hσ⟩ := exists_semisentence_boundedFormula φ (m := 0) Empty.elim Fin.elim0
  refine ⟨σ, fun M _ _ => Iff.trans (iff_of_eq ?_) ((hσ M ![]).symm.trans models_iff.symm)⟩
  exact congrArg₂ (@_root_.FirstOrder.Language.BoundedFormula.Realize skolemLang M
    (skolemStructure M) _ _ φ) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- A model of Peano arithmetic is a model of the theory `skolemTheory M₀` if it satisfies the same
sentences of arithmetic as `M₀`. -/
theorem models_skolemTheory {M₀ M : Type} [ORingStructure M₀] [M₀↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ M₀↓[ℒₒᵣ] ⊧ σ) :
    @_root_.FirstOrder.Language.Theory.Model skolemLang M (skolemStructure M)
      (skolemTheory M₀) := by
  let _ := skolemStructure M
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_arithmeticSentence φ
  exact (hσ M).2 ((h σ).2 ((hσ M₀).1 hφ))

/-! ### Formulas of arithmetic as formulas with Skolem functions

Every structure for `skolemLang` has operations `0`, `1`, `+`, `·` and a relation `<`: the symbols
for the formulas `x = 0`, `z = x + y` and so on define them. With these symbols every formula `φ`
of `ℒₒᵣ` can be written as a formula of `skolemLang`. In a model `M₀` of Peano arithmetic this new
formula is equivalent to the relation symbol `φ`. The complete theory of `M₀` says so, and therefore
the same is true in every model of this theory. -/

namespace SkolemLang

open _root_.FirstOrder.Language (Structure)

/-- The symbol for the constant `0`. -/
def zeroSymb : skolemLang.Functions 0 := (“x. x = 0” : ArithmeticSemisentence 1)

/-- The symbol for the constant `1`. -/
def oneSymb : skolemLang.Functions 0 := (“x. x = 1” : ArithmeticSemisentence 1)

/-- The symbol for the addition. -/
def addSymb : skolemLang.Functions 2 := (“z x y. z = x + y” : ArithmeticSemisentence 3)

/-- The symbol for the multiplication. -/
def mulSymb : skolemLang.Functions 2 := (“z x y. z = x * y” : ArithmeticSemisentence 3)

/-- The symbol for the strict order. -/
def ltSymb : skolemLang.Relations 2 := (“x y. x < y” : ArithmeticSemisentence 2)

/-- The operations and the order of `M` are given by the symbols of the language with Skolem
functions. -/
structure IsCompatible (M : Type) [ORingStructure M] [skolemLang.Structure M] : Prop where
  zero : (0 : M) = Structure.funMap zeroSymb ![]
  one : (1 : M) = Structure.funMap oneSymb ![]
  add (x y : M) : x + y = Structure.funMap addSymb ![x, y]
  mul (x y : M) : x * y = Structure.funMap mulSymb ![x, y]
  lt (x y : M) : x < y ↔ Structure.RelMap ltSymb ![x, y]

/-- In every structure for the language with Skolem functions, the symbols define operations and a
relation `<`. -/
@[instance_reducible]
def oRingStructureOfSkolem (M : Type) [skolemLang.Structure M] : ORingStructure M where
  zero := Structure.funMap zeroSymb ![]
  one := Structure.funMap oneSymb ![]
  add x y := Structure.funMap addSymb ![x, y]
  mul x y := Structure.funMap mulSymb ![x, y]
  lt x y := Structure.RelMap ltSymb ![x, y]

/-- The operations and the order that the symbols define are given by the symbols. -/
theorem isCompatible_oRingStructureOfSkolem (M : Type) [skolemLang.Structure M] :
    @IsCompatible M (oRingStructureOfSkolem M) _ :=
  let _ := oRingStructureOfSkolem M
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- In a model of Peano arithmetic, the symbols give the operations and the order of the model. -/
theorem isCompatible_skolemStructure (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    @IsCompatible M _ (skolemStructure M) :=
  let _ := skolemStructure M
  { zero := (skolem_eq_of_forall_iff fun z => by simp [zeroSymb]).symm
    one := (skolem_eq_of_forall_iff fun z => by simp [oneSymb]).symm
    add := fun x y => (skolem_eq_of_forall_iff fun z => by simp [addSymb]).symm
    mul := fun x y => (skolem_eq_of_forall_iff fun z => by simp [mulSymb]).symm
    lt := fun x y => by
      change _ ↔ M ⊧/![x, y] (“x y. x < y” : ArithmeticSemisentence 2)
      simp }

/-- Every term of the language of arithmetic is a term of the language with Skolem functions. -/
theorem exists_term_realize_eq {n : ℕ} (t : ArithmeticSemiterm Empty n) :
    ∃ τ : skolemLang.Term (Fin n), ∀ (M : Type) [ORingStructure M] [skolemLang.Structure M],
      IsCompatible M → ∀ v : Fin n → M, τ.realize v = t.valb v := by
  induction t with
  | bvar x => exact ⟨.var x, fun M _ _ _ v => rfl⟩
  | fvar x => exact x.elim
  | func f ts ih =>
    choose τ hτ using ih
    cases f with
    | zero =>
      exact ⟨.func zeroSymb ![], fun M _ _ h v =>
        (congrArg (Structure.funMap zeroSymb) (Subsingleton.elim _ _)).trans h.zero.symm⟩
    | one =>
      exact ⟨.func oneSymb ![], fun M _ _ h v =>
        (congrArg (Structure.funMap oneSymb) (Subsingleton.elim _ _)).trans h.one.symm⟩
    | add =>
      exact ⟨.func addSymb ![τ 0, τ 1], fun M _ _ h v =>
        (congrArg (Structure.funMap addSymb) (funext (Fin.forall_fin_two.2
          ⟨hτ 0 M h v, hτ 1 M h v⟩))).trans (h.add ((ts 0).valb v) ((ts 1).valb v)).symm⟩
    | mul =>
      exact ⟨.func mulSymb ![τ 0, τ 1], fun M _ _ h v =>
        (congrArg (Structure.funMap mulSymb) (funext (Fin.forall_fin_two.2
          ⟨hτ 0 M h v, hτ 1 M h v⟩))).trans (h.mul ((ts 0).valb v) ((ts 1).valb v)).symm⟩

/-- Every formula of the language of arithmetic is equivalent to a formula of the language with
Skolem functions that uses only the symbols for the operations and the order. -/
theorem exists_formula_realize_iff {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∃ τ : skolemLang.Formula (Fin n), ∀ (M : Type) [ORingStructure M] [skolemLang.Structure M],
      IsCompatible M → ∀ v : Fin n → M, τ.Realize v ↔ M ⊧/v φ := by
  induction φ using Semiformula.rec' with
  | hverum => exact ⟨⊤, fun M _ _ _ v => by simp⟩
  | hfalsum => exact ⟨⊥, fun M _ _ _ v => by simp⟩
  | hrel r ts =>
    choose τ hτ using fun i => exists_term_realize_eq (ts i)
    cases r with
    | eq => exact ⟨(τ 0).equal (τ 1), fun M _ _ h v => by simp [hτ _ M h]⟩
    | lt => exact ⟨ltSymb.formula₂ (τ 0) (τ 1), fun M _ _ h v => by simp [hτ _ M h, h.lt]⟩
  | hnrel r ts =>
    choose τ hτ using fun i => exists_term_realize_eq (ts i)
    cases r with
    | eq => exact ⟨((τ 0).equal (τ 1)).not, fun M _ _ h v => by simp [hτ _ M h]⟩
    | lt => exact ⟨(ltSymb.formula₂ (τ 0) (τ 1)).not, fun M _ _ h v => by simp [hτ _ M h, h.lt]⟩
  | hand φ ψ hφ hψ =>
    obtain ⟨τ₁, h₁⟩ := hφ
    obtain ⟨τ₂, h₂⟩ := hψ
    exact ⟨τ₁ ⊓ τ₂, fun M _ _ h v => by simp [h₁ M h, h₂ M h]⟩
  | hor φ ψ hφ hψ =>
    obtain ⟨τ₁, h₁⟩ := hφ
    obtain ⟨τ₂, h₂⟩ := hψ
    exact ⟨τ₁ ⊔ τ₂, fun M _ _ h v => by simp [h₁ M h, h₂ M h]⟩
  | hall φ ih =>
    obtain ⟨τ, hτ⟩ := ih
    refine ⟨(τ.relabel (Fin.cases (Sum.inr ()) Sum.inl)).iAlls Unit, fun M _ _ h v => ?_⟩
    simp only [_root_.FirstOrder.Language.Formula.realize_iAlls,
      _root_.FirstOrder.Language.Formula.realize_relabel, Semiformula.eval_all, hτ M h]
    refine ((Equiv.funUnique Unit M).forall_congr fun x => iff_of_eq ?_)
    congr 2
    funext i
    cases i using Fin.cases <;> rfl
  | hexs φ ih =>
    obtain ⟨τ, hτ⟩ := ih
    refine ⟨(τ.relabel (Fin.cases (Sum.inr ()) Sum.inl)).iExs Unit, fun M _ _ h v => ?_⟩
    simp only [_root_.FirstOrder.Language.Formula.realize_iExs,
      _root_.FirstOrder.Language.Formula.realize_relabel, Semiformula.eval_ex, hτ M h]
    refine ((Equiv.funUnique Unit M).exists_congr fun x => iff_of_eq ?_)
    congr 2
    funext i
    cases i using Fin.cases <;> rfl

end SkolemLang

open SkolemLang

/-- If a formula holds for all tuples of `M₀`, then it holds for all tuples of every model of the
complete theory of `M₀`. -/
theorem realize_of_model_skolemTheory {M₀ : Type} [ORingStructure M₀] {M : Type}
    [skolemLang.Structure M] (h : _root_.FirstOrder.Language.Theory.Model M (skolemTheory M₀))
    {n : ℕ} (φ : skolemLang.Formula (Fin n)) (hφ : ∀ v : Fin n → M₀,
      @_root_.FirstOrder.Language.Formula.Realize skolemLang M₀ (skolemStructure M₀) _ φ v)
    (v : Fin n → M) : φ.Realize v := by
  have h' : ((φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iAlls (Fin n) : skolemLang.Sentence) ∈
      skolemTheory M₀ := by
    let _ := skolemStructure M₀
    refine _root_.FirstOrder.Language.Formula.realize_iAlls.2 fun w => ?_
    exact _root_.FirstOrder.Language.Formula.realize_relabel.2 (hφ w)
  have := _root_.FirstOrder.Language.Formula.realize_iAlls.1 (h.realize_of_mem _ h') v
  exact (_root_.FirstOrder.Language.Formula.realize_relabel (g := Sum.inr)).1 this

/-- Every model of the theory `skolemTheory M₀` comes from a model of Peano arithmetic that
satisfies the same sentences of arithmetic as `M₀`. -/
theorem exists_oRingStructure {M₀ : Type} [ORingStructure M₀] [M₀↓[ℒₒᵣ] ⊧* 𝗣𝗔] {M : Type}
    [s : skolemLang.Structure M] [Nonempty M]
    (h : _root_.FirstOrder.Language.Theory.Model M (skolemTheory M₀)) :
    ∃ _ : ORingStructure M, M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ skolemStructure M = s ∧
      ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ M₀↓[ℒₒᵣ] ⊧ σ := by
  let _ := oRingStructureOfSkolem M
  have hM := isCompatible_oRingStructureOfSkolem M
  have hM₀ := isCompatible_skolemStructure M₀
  -- Every relation symbol has the intended meaning.
  have key : ∀ {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → M),
      M ⊧/v φ ↔ s.RelMap φ v := by
    intro n φ v
    obtain ⟨τ, hτ⟩ := exists_formula_realize_iff φ
    let R : skolemLang.Relations n := φ
    have := realize_of_model_skolemTheory h (τ.iff (R.formula fun i => .var i)) (fun w => by
      let _ := skolemStructure M₀
      simp only [_root_.FirstOrder.Language.Formula.realize_iff,
        _root_.FirstOrder.Language.Formula.realize_rel, hτ M₀ hM₀]
      exact Iff.rfl) v
    simp only [_root_.FirstOrder.Language.Formula.realize_iff,
        _root_.FirstOrder.Language.Formula.realize_rel, hτ M hM] at this
    exact this
  have hσ : ∀ σ : ArithmeticSentence, M₀↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ := by
    intro σ hσ
    obtain ⟨τ, hτ⟩ := exists_formula_realize_iff σ
    refine models_iff.2 ((hτ M hM ![]).1 (realize_of_model_skolemTheory h τ (fun w => ?_) ![]))
    rw [Subsingleton.elim w ![]]
    let _ := skolemStructure M₀
    exact (hτ M₀ hM₀ ![]).2 (models_iff.1 hσ)
  have hσ' : ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ M₀↓[ℒₒᵣ] ⊧ σ := fun σ =>
    ⟨fun h₁ => by
      by_contra h₂
      have := hσ (∼σ) (by simpa using h₂)
      simp_all, hσ σ⟩
  have hPA : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
    models_theory_iff.2 fun σ h₀ => hσ σ (Theory.models M₀ 𝗣𝗔 h₀)
  refine ⟨_, hPA, ?_, hσ'⟩
  ext n φ v
  · -- The formula `skolemGraph φ` holds for the value of the function symbol.
    let R : skolemLang.Relations (n + 1) := skolemGraph φ
    let ts : Fin (n + 1) → skolemLang.Term (Fin n) := Fin.cons (.func φ fun i => .var i) .var
    have hts : ∀ (N : Type) [r : skolemLang.Structure N] (w : Fin n → N),
        (fun i => (ts i).realize w) = (r.funMap φ w :> w) :=
      fun N _ w => funext fun i => by cases i using Fin.cases <;> rfl
    have := realize_of_model_skolemTheory h (R.formula ts) (fun w => by
      let _ := skolemStructure M₀
      rw [_root_.FirstOrder.Language.Formula.realize_rel, hts]
      exact (eval_skolemGraph φ w _).2 rfl) v
    rw [_root_.FirstOrder.Language.Formula.realize_rel, hts] at this
    exact ((eval_skolemGraph φ v _).1 ((key (skolemGraph φ) _).2 this)).symm
  · exact key φ v

/-! ### Elementary embeddings and simple extensions -/

section

variable {M N : Type} [ORingStructure M] [ORingStructure N]

/-- An elementary embedding preserves the truth of sentences. -/
theorem IsElementary.models_iff {j : M → N} (hj : IsElementary j) (σ : ArithmeticSentence) :
    M↓[ℒₒᵣ] ⊧ σ ↔ N↓[ℒₒᵣ] ⊧ σ := by
  have h := hj 0 σ ![]
  rw [Subsingleton.elim (j ∘ ![]) ![]] at h
  simpa only [FirstOrder.models_iff] using h

/-- An elementary extension of a model of Peano arithmetic is a model of Peano arithmetic. -/
theorem IsElementary.models_peano [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {j : M → N} (hj : IsElementary j) :
    N↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
  models_theory_iff.2 fun σ hσ => (hj.models_iff σ).1 (Theory.models M 𝗣𝗔 hσ)

end

section

variable {M N : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- An elementary embedding of models of Peano arithmetic is an elementary embedding for the
language with Skolem functions. -/
theorem IsElementary.exists_elementaryEmbedding {j : M → N} (hj : IsElementary j) :
    let _ := skolemStructure M
    let _ := skolemStructure N
    ∃ J : _root_.FirstOrder.Language.ElementaryEmbedding skolemLang M N, ⇑J = j := by
  intro _ _
  refine ⟨⟨j, fun n φ v => ?_⟩, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_semisentence φ
  exact (hψ N _).trans ((hj n ψ v).symm.trans (hψ M v).symm)

/-- Every substructure for the language with Skolem functions is an elementary substructure. -/
theorem isElementary_substructure :
    let _ := skolemStructure N
    ∀ S : skolemLang.Substructure N, S.IsElementary := by
  intro _ S
  refine S.isElementary_of_exists fun n φ v a ha => ?_
  -- The Skolem function of an equivalent formula of arithmetic gives a witness in `S`.
  obtain ⟨ψ, hψ⟩ := exists_semisentence_boundedFormula φ (m := n + 1) Empty.elim
    (Fin.snoc Fin.succ 0)
  have h : ∀ y : N, N ⊧/(y :> (↑) ∘ v) ψ ↔
      φ.Realize default (Fin.snoc ((↑) ∘ v) y : Fin (n + 1) → N) := fun y => by
    refine (hψ N _).trans (iff_of_eq (congrArg₂ (_root_.FirstOrder.Language.BoundedFormula.Realize
      (L := skolemLang) (M := N) φ) (Subsingleton.elim _ _) (funext fun i => ?_)))
    cases i using Fin.lastCases <;> simp
  exact ⟨⟨skolem ψ ((↑) ∘ v), S.fun_mem (n := n) ψ (Subtype.val ∘ v) fun i => (v i).2⟩,
    (h _).1 (isLeastWitness_skolem ψ _ ⟨a, (h a).2 ha⟩).1⟩

/-- A subset that is closed under the Skolem functions is, with the operations and the order of
`N`, an elementary submodel. -/
theorem exists_oRingStructure_substructure :
    let _ := skolemStructure N
    ∀ S : skolemLang.Substructure N, ∃ _ : ORingStructure S, S↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧
      IsElementary (Subtype.val : S → N) := by
  intro _ S
  have hS := isElementary_substructure S
  let E : skolemLang.ElementarySubstructure N := ⟨S, hS⟩
  have h : _root_.FirstOrder.Language.Theory.Model S (skolemTheory N) :=
    (E.theory_model_iff (skolemTheory N)).2 _root_.FirstOrder.Language.model_completeTheory
  have : Nonempty S := ⟨⟨_, S.constants_mem zeroSymb⟩⟩
  obtain ⟨r, hr, hs, -⟩ := exists_oRingStructure h
  refine ⟨r, hr, fun n φ v => ?_⟩
  exact iff_of_eq (congrArg (fun s : skolemLang.Structure S => s.RelMap (n := n) φ v) hs)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- A simple elementary extension is generated by one element, with the help of the Skolem
functions. -/
theorem IsSimpleExtension.exists_forall_exists_term {j : M → N} (hj : IsSimpleExtension j) :
    let _ := skolemStructure N
    ∃ w : N, ∀ x : N, ∃ t : skolemLang.Term (M ⊕ Unit),
      t.realize (Sum.elim j fun _ => w) = x := by
  intro _
  obtain ⟨w, hw⟩ := hj.2
  refine ⟨w, fun x => ?_⟩
  let S := _root_.FirstOrder.Language.Substructure.closure skolemLang
    (Set.range (Sum.elim j fun _ : Unit => w))
  have hS : ∀ y : M ⊕ Unit, Sum.elim j (fun _ => w) y ∈ S := fun y =>
    _root_.FirstOrder.Language.Substructure.subset_closure (Set.mem_range_self y)
  obtain ⟨r, -, hr⟩ := exists_oRingStructure_substructure S
  obtain ⟨⟨_, hx⟩, rfl⟩ := hw S _ hr (by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨j y, hS (.inl y)⟩, rfl⟩) ⟨⟨w, hS (.inr ())⟩, rfl⟩ x
  obtain ⟨t, rfl⟩ := _root_.FirstOrder.Language.Substructure.mem_closure_iff_exists_term.1 hx
  refine ⟨t.relabel fun y => y.2.choose, ?_⟩
  rw [_root_.FirstOrder.Language.Term.realize_relabel]
  exact congrArg (fun v => t.realize v) (funext fun y => y.2.choose_spec)

end

end P0028
