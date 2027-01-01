module

public import Formalized.P0087
public import Formalized.P0087.BooleanCombinations
public import Formalized.P0087.Elimination.Formulas
public import Formalized.P0087.QuantifierElimination
public import Mathlib.RingTheory.HahnSeries.Valuation
import Formalized.P0087.Elimination
import Formalized.P0087.Elimination.Two
import Formalized.P0087.Roots

/-!
# Elimination down to additive formulas in Hahn fields over finite fields

The theorems of `P0087.Challenge` with their proofs. The sets of formulas, the additive conditions,
the function `r` and the languages with the relation symbols `S_n` are those of the library. The
other definitions of `P0087.Challenge` are repeated here word for word. The library uses the
structures of the library TauCeti for valued fields, where the relation symbol stands for
"`y = a x` for some `a` in the valuation ring". This file shows that this is the same as
`v(x) ≤ v(y)`, and it brings the theorems into the form of the statement file.
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti HahnField
open scoped HahnSeries

universe u

namespace P0087

/-! ### The definitions of `P0087.Challenge` that the library does not have -/

/-- The **set that the formula `φ` defines** in the structure `S` on `M`: the set of all tuples in
`M` for which `φ` is true. The entries of a tuple `x` are the elements `x i` with `i` in `α`. -/
def definedSet {L : Language} {M : Type*} (S : L.Structure M) {α : Type*} (φ : L.Formula α) :
    Set (α → M) :=
  letI := S
  {x | φ.Realize x}

/-- The field `K` as a structure for the language of rings. The symbols have their usual meaning. -/
@[instance_reducible]
def fieldStructure (K : Type*) [Field K] : Language.ring.Structure K :=
  (compatibleRingOfRing K).toStructure

/-- The relation symbol `≼`, with 2 places. -/
inductive ValRel : ℕ → Type
  | le : ValRel 2

/-- The **language of valued fields**: the union (`sum`) of the language of rings with the language
that has the relation symbol `≼` and no function symbols. -/
abbrev valuedFieldLang : Language := Language.ring.sum ⟨fun _ => Empty, ValRel⟩

/-- The valued field `F((t^ℚ))` as a structure for the language of valued fields. The symbols of the
language of rings have their usual meaning, and `x ≼ y` means that `v(x) ≤ v(y)`, where `v` is the
natural valuation. In Lean, the two arguments are the entries `x 0` and `x 1` of a pair `x`. The
valuation ring is definable, because `z` belongs to it if and only if `1 ≼ z`. -/
@[instance_reducible]
noncomputable def hahnStructure (F : Type*) [Field F] : valuedFieldLang.Structure F⟦ℚ⟧ :=
  letI := compatibleRingOfRing F⟦ℚ⟧
  letI : Language.Structure ⟨fun _ => Empty, ValRel⟩ F⟦ℚ⟧ :=
    { funMap := fun f => f.elim
      RelMap := fun | .le, x => HahnSeries.addVal ℚ F (x 0) ≤ HahnSeries.addVal ℚ F (x 1) }
  Language.sumStructure _ _ F⟦ℚ⟧

/-- The field `F((t^ℚ))` **admits elimination down to `S`**, where `S n` is a set of formulas
`ψ(x₁, …, xₙ)` of the language of rings for every `n`: every formula `φ(x₁, …, xₙ)` of the language
of valued fields is equivalent in `F((t^ℚ))` to a formula in `S n`. Two formulas are equivalent in
`F((t^ℚ))` if they define the same set. -/
def AdmitsElimination (F : Type*) [Field F] (S : ∀ n : ℕ, Set (Language.ring.Formula (Fin n))) :
    Prop :=
  ∀ (n : ℕ) (φ : valuedFieldLang.Formula (Fin n)),
    ∃ ψ ∈ S n, definedSet (hahnStructure F) φ = definedSet (fieldStructure F⟦ℚ⟧) ψ

/-- The structure `S` on `M` has **quantifier elimination**: every formula `φ(x₁, …, xₙ)` of its
language is equivalent in `M` to a formula without quantifiers. -/
def HasQuantifierElimination {L : Language} {M : Type*} (S : L.Structure M) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)),
    ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ definedSet S φ = definedSet S ψ

/-! ### The language of valued fields of the statement file and that of the library -/

/-- The language `valuedFieldLang` as a copy of the language of valued fields in TauCeti. -/
def toValLang : valuedFieldLang →ᴸ valLang where
  onFunction := fun
    | _, .inl f => .inl f
  onRelation := fun
    | _, .inr .le => .inr .dvd

/-- The language of valued fields in TauCeti as a copy of the language `valuedFieldLang`. -/
def ofValLang : valLang →ᴸ valuedFieldLang where
  onFunction := fun
    | _, .inl f => .inl f
  onRelation := fun
    | _, .inr .dvd => .inr .le

/-- In the structure of the library the relation symbol compares the values. -/
theorem relMap_valDvd_iff_addVal (F : Type*) [Field F] (x : Fin 2 → F⟦ℚ⟧) :
    @Structure.RelMap valLang F⟦ℚ⟧ (valuedFieldStructure F) 2 valDvd x ↔
      HahnSeries.addVal ℚ F (x 0) ≤ HahnSeries.addVal ℚ F (x 1) := by
  have h : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  exact relMap_valDvd_iff (x 0) (x 1)

theorem isExpansionOn_toValLang (F : Type*) [Field F] :
    letI := hahnStructure F
    letI := valuedFieldStructure F
    toValLang.IsExpansionOn F⟦ℚ⟧ := by
  let := hahnStructure F
  let := valuedFieldStructure F
  refine ⟨?_, ?_⟩
  · rintro n (f | f) x
    · exact congrFun ((HahnSeries.valuation ℚ F).valuationSubring.valStructure_funMap f) x
    · exact f.elim
  · rintro n (r | r) x
    · exact r.elim
    · cases r
      exact propext (relMap_valDvd_iff_addVal F x)

theorem isExpansionOn_ofValLang (F : Type*) [Field F] :
    letI := hahnStructure F
    letI := valuedFieldStructure F
    ofValLang.IsExpansionOn F⟦ℚ⟧ := by
  let := hahnStructure F
  let := valuedFieldStructure F
  refine ⟨?_, ?_⟩
  · rintro n (f | f) x
    · exact (congrFun ((HahnSeries.valuation ℚ F).valuationSubring.valStructure_funMap f) x).symm
    · exact f.elim
  · rintro n (r | r) x
    · exact r.elim
    · cases r
      exact (propext (relMap_valDvd_iff_addVal F x)).symm

/-- A formula in the language of the statement file and its copy in the language of the library
define the same set. -/
theorem definedSet_hahnStructure (F : Type*) [Field F] {α : Type*} (φ : valuedFieldLang.Formula α) :
    definedSet (hahnStructure F) φ =
      definedSet (valuedFieldStructure F) (toValLang.onFormula φ) := by
  let := hahnStructure F
  let := valuedFieldStructure F
  have := isExpansionOn_toValLang F
  exact Set.ext fun x => (LHom.realize_onFormula toValLang φ).symm

/-- The statement file speaks about sets that are defined in `F((t^ℚ))`, and the library about
equivalence modulo the theory of this valued field. This is the same. -/
theorem admitsElimination_iff_eliminatesTo (F : Type*) [Field F]
    (S : ∀ n : ℕ, Set (Language.ring.Formula (Fin n))) :
    AdmitsElimination F S ↔ EliminatesTo F S := by
  let := compatibleRingOfRing F⟦ℚ⟧
  let := valuedFieldStructure F
  have := (HahnSeries.valuation ℚ F).valuationSubring.valStructure_isExpansionOn
  constructor
  · intro h n φ
    obtain ⟨ψ, hψ, h⟩ := h n (ofValLang.onFormula φ)
    refine ⟨ψ, hψ, iff_completeTheory_of_forall_realize_iff fun x => ?_⟩
    refine Iff.trans ?_ ((Set.ext_iff.1 h x).trans (LHom.realize_onFormula _ ψ).symm)
    let := hahnStructure F
    have := isExpansionOn_ofValLang F
    exact (LHom.realize_onFormula ofValLang φ).symm
  · intro h n φ
    obtain ⟨ψ, hψ, h⟩ := h n (toValLang.onFormula φ)
    refine ⟨ψ, hψ, (definedSet_hahnStructure F φ).trans (Set.ext fun x => ?_)⟩
    exact (Theory.Iff.realize_iff (M := F⟦ℚ⟧) h).trans (LHom.realize_onFormula _ ψ)

/-! ### Additive conditions in several variables -/

/-- Let `x` and `y` be the tuples with the entry `t` or `a t` at the place `i` and the entry `0` at
all other places. They satisfy the same additive conditions. -/
theorem holds_update_single_iff {F : Type u} [Field F] [Finite F] {a : F} (ha : a ≠ 0) {α : Type*}
    [DecidableEq α] (i : α) (c : AdditiveCondition F α) :
    c.Holds (Function.update 0 i (HahnSeries.single 1 1)) ↔
      c.Holds (Function.update 0 i (HahnSeries.single 1 a)) := by
  -- substitute `0` for all variables except `x i`
  let e : MvPolynomial α F →+* F[X] :=
    (MvPolynomial.aeval (Function.update 0 i X : α → F[X])).toRingHom
  have he (x : F⟦ℚ⟧) : (aeval x : F[X] →ₐ[F] F⟦ℚ⟧).toRingHom.comp e =
      polyEval (Function.update 0 i x) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun j => ?_
    · simp [e, polyEval, HahnSeries.C_eq_algebraMap]
    · rcases eq_or_ne j i with rfl | hj
      · simp [e, polyEval]
      · simp [e, polyEval, hj]
  have hval (x w : F⟦ℚ⟧) (Q : F[X][X]) :
      aevalAeval x w Q = Q.eval₂ (aeval x : F[X] →ₐ[F] F⟦ℚ⟧).toRingHom w := by
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, eval₂_add, hP, hQ]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, eval₂_mul,
        eval₂_X_pow, eval₂_C]
      rfl
  have key (x : F⟦ℚ⟧) : c.Holds (Function.update 0 i x) ↔
      ∃ w : F⟦ℚ⟧, aevalAeval x w (c.poly.map e) = aeval x (e c.rhs) := by
    refine exists_congr fun w => ?_
    rw [hval, eval₂_map, he, ← he]
    rfl
  rw [key, key]
  exact same_additive_conditions ha (c.isAdditive.map e) _

/-! ### The theorems -/

theorem not_admitsElimination_additiveFragment (F : Type u) [Field F] [Finite F] (p : ℕ)
    [CharP F p] : ¬ AdmitsElimination F fun _ => {ψ | AdditiveFragment p ψ} :=
  fun h => (answer F p).1 ((admitsElimination_iff_eliminatesTo F _).1 h)

theorem zero_mem_definedSet (p : ℕ) (K : Type u) [Field K] [CharP K p] {α : Type}
    {ψ : Language.ring.Formula α} (hψ : AdditiveFragment p ψ) :
    ((definedSet (fieldStructure K) ψ).Nonempty → (fun _ => 0) ∈ definedSet (fieldStructure K) ψ) ∧
      ∀ i : α, definedSet (fieldStructure K) ψ ≠ {x | x i ≠ 0} := by
  let := compatibleRingOfRing K
  exact ⟨fun ⟨x, hx⟩ => hψ.realize_zero x hx, fun i h =>
    not_equiv_of_additiveFragment i hψ fun x => (Set.ext_iff.1 h x).symm⟩

theorem admitsElimination_terms_iff (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    AdmitsElimination F (fun _ => {ψ | PositiveFragmentTerms p ψ}) ↔ Nat.card F = 2 :=
  (admitsElimination_iff_eliminatesTo F _).trans (answer F p).2.1

theorem holds_single_iff (F : Type u) [Field F] [Finite F] {a : F} (ha : a ≠ 0)
    (c : AdditiveCondition F (Fin 1)) :
    c.Holds (fun _ => HahnSeries.single 1 1) ↔ c.Holds fun _ => HahnSeries.single 1 a := by
  have h (x : F⟦ℚ⟧) : (fun _ : Fin 1 => x) = Function.update (0 : Fin 1 → F⟦ℚ⟧) 0 x :=
    funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
  rw [h, h]
  exact holds_update_single_iff ha 0 c

theorem powers_not_booleanCombination (F : Type u) [Field F] [Finite F] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ℓ ∣ Nat.card F - 1) :
    ((∀ a : F, (∃ w : F⟦ℚ⟧, w ^ ℓ = HahnSeries.single 1 a) ↔ ∃ b : F, b ^ ℓ = a) ∧
      ∃ a : F, a ≠ 0 ∧ ∀ b : F, b ^ ℓ ≠ a) ∧
    ∀ (n : ℕ) (i : Fin n), {x : Fin n → F⟦ℚ⟧ | ∃ w, w ^ ℓ = x i} ∉
      BooleanSubalgebra.closure
        (Set.range fun c : AdditiveCondition F (Fin n) => {x | c.Holds x}) := by
  have hpow (a : F) := exists_pow_eq_single_iff (F := F) hℓ.ne_zero a
  obtain ⟨a, ha, hne⟩ := exists_forall_pow_ne (F := F) hℓ h
  refine ⟨⟨hpow, a, ha, hne⟩, fun n i hmem => ?_⟩
  -- the tuples with the entries `t` and `a t` belong to the same Boolean combinations
  have key : ∀ S ∈ BooleanSubalgebra.closure
      (Set.range fun c : AdditiveCondition F (Fin n) => {x | c.Holds x}),
      (Function.update (0 : Fin n → F⟦ℚ⟧) i (HahnSeries.single 1 1) ∈ S ↔
        Function.update (0 : Fin n → F⟦ℚ⟧) i (HahnSeries.single 1 a) ∈ S) := by
    intro S hS
    induction hS using BooleanSubalgebra.closure_bot_sup_induction with
    | mem S hS =>
      obtain ⟨c, rfl⟩ := hS
      exact holds_update_single_iff ha i c
    | bot => exact Iff.rfl
    | sup S _ S' _ h h' => exact or_congr h h'
    | compl S _ h => exact not_congr h
  have h1 := (key _ hmem).1 (by
    simpa only [Set.mem_ofPred_eq, Function.update_self] using (hpow 1).2 ⟨1, one_pow ℓ⟩)
  simp only [Set.mem_ofPred_eq, Function.update_self] at h1
  obtain ⟨b, hb⟩ := (hpow a).1 h1
  exact hne b hb

theorem definedSet_eq_additiveConditions (F : Type u) [Field F] (hF : Nat.card F = 2) {n : ℕ}
    (φ : valuedFieldLang.Formula (Fin n)) :
    ∃ S : Finset (Finset (AdditiveCondition F (Fin n))),
      definedSet (hahnStructure F) φ = {x | ∃ T ∈ S, ∀ c ∈ T, c.Holds x} := by
  obtain ⟨S, hS⟩ := exists_additiveConditions_of_natCard_eq_two F hF (toValLang.onFormula φ)
  exact ⟨S, (definedSet_hahnStructure F φ).trans (Set.ext hS)⟩

theorem admitsElimination_additiveFragmentBool_iff (F : Type u) [Field F] [Finite F] (p : ℕ)
    [CharP F p] :
    AdmitsElimination F (fun _ => {ψ | AdditiveFragmentBool p ψ}) ↔ Nat.card F = 2 :=
  (admitsElimination_iff_eliminatesTo F _).trans (eliminatesTo_additiveFragmentBool_iff F p)

theorem eq_root_iff (F : Type u) [Field F] [Finite F] :
    (∀ a b : F⟦ℚ⟧, a ≠ 0 →
      (b = root a ↔
        b.leadingCoeff = 1 ∧ a = HahnSeries.C a.leadingCoeff * b ^ (Nat.card F - 1))) ∧
    root (0 : F⟦ℚ⟧) = 0 ∧ (Nat.card F = 2 → ∀ a : F⟦ℚ⟧, root a = a) := by
  refine ⟨fun a b ha => ⟨?_, fun h => (root_unique ha h.1 h.2).symm⟩, root_zero, root_eq_self⟩
  rintro rfl
  exact root_spec ha

theorem definedSet_eq_rConditions (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] {n : ℕ}
    (φ : valuedFieldLang.Formula (Fin n)) :
    ∃ S : Finset (Finset (RCondition F (Fin n))),
      definedSet (hahnStructure F) φ = {x | ∃ T ∈ S, ∀ c ∈ T, c.Holds p x} := by
  obtain ⟨S, hS⟩ := exists_rConditions F p (toValLang.onFormula φ)
  exact ⟨S, (definedSet_hahnStructure F φ).trans (Set.ext hS)⟩

/-- Quantifier elimination for the theory of a structure gives quantifier elimination for the
structure in the sense of the statement file. -/
theorem HasQuantifierElimination.of_completeTheory {L : Language} {M : Type*} [Nonempty M]
    (S : L.Structure M) (h : Theory.HasQuantifierElimination.{0} (L.completeTheory M)) :
    HasQuantifierElimination S := by
  intro n φ
  obtain ⟨ψ, hψ, h⟩ := (h.isQFEquivalent φ).exists_representative
  exact ⟨ψ, hψ, Set.ext fun x => Theory.Iff.realize_iff (M := M) h⟩

theorem hasQuantifierElimination_root (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    HasQuantifierElimination (solvStructure p F⟦ℚ⟧ (rootFuncMap F)) :=
  .of_completeTheory _ (hasQuantifierElimination_rootLang F p)

theorem hasQuantifierElimination_two (F : Type u) [Field F] (hF : Nat.card F = 2) :
    HasQuantifierElimination (solvStructure 2 F⟦ℚ⟧ (noFuncMap F⟦ℚ⟧)) :=
  .of_completeTheory _ (hasQuantifierElimination_solvLang_of_natCard_eq_two F hF)

end P0087
