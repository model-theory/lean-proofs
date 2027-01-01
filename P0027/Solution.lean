module

public import Formalized.Common.DefinableRelations
public import Formalized.Common.PeanoMathlib.Extension
public import Formalized.Common.PeanoMathlib.ExtensionDefs
public import Formalized.P0027
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# An uncountable model of Peano arithmetic without minimal cofinal extensions

The statements are explained in `P0027/Challenge.lean`. The proof is in the files of
`Formalized/P0027`, and it begins with a description in `Formalized/P0027.lean`. There the theorems
are about the notions of the library Foundation. The files in `Formalized/Common/PeanoMathlib` show
that they agree with the notions of `P0027/Challenge.lean`, and they contain the definitions of the
language, of the models and of the extensions.

The last two theorems, on families of sets of natural numbers, are proved in
`Formalized/P0027/Family.lean`. There the formulas are those of the language of arithmetic of
PaperLib, which has the symbol `≤` in the place of `<`. This file repeats the definitions of
arithmetically closed families of `P0027/Challenge.lean` and shows that they agree with those of the
library (`P0027.definableFrom_iff`). The notions of ultrafilters are the same in both, word for
word; they are defined in `Formalized/P0027/Defs.lean`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace PA

/-! ### Arithmetically closed families of sets -/

/-- The relation symbols of `setLang S`: a symbol with 1 argument for every member `A` of `S`. -/
inductive SetRel (S : Set (Set ℕ)) : ℕ → Type
  | mem (A : S) : SetRel S 1

/-- The language that has a predicate for every member of the family `S`, and no other symbols. -/
abbrev setLang (S : Set (Set ℕ)) : Language := ⟨fun _ => Empty, SetRel S⟩

/-- In `ℕ` the predicate of `A` is true for the elements of `A`. Here `x 0` is the only entry of
`x`. As an `instance`, this structure is meant whenever formulas with these predicates are used. -/
instance instStructureSetLang (S : Set (Set ℕ)) : (setLang S).Structure ℕ where
  funMap f _ := f.elim
  RelMap
    | .mem A, x => x 0 ∈ (A : Set ℕ)

/-- The set `B` of natural numbers is **definable from members of** `S`: it is defined in the
standard model `ℕ` by a formula of arithmetic in which the members of `S` may occur as predicates.
(A formula contains only finitely many of them.) -/
def DefinableFrom (S : Set (Set ℕ)) (B : Set ℕ) : Prop :=
  (Set.univ : Set ℕ).Definable₁ (lang.sum (setLang S)) B

/-- The family `S` is **arithmetically closed**: it contains every set of natural numbers that is
definable from members of `S`. (S. Shelah, Definition 0.3 (1) in arXiv:0901.1499v3.) -/
def ArithmeticallyClosed (S : Set (Set ℕ)) : Prop :=
  ∀ B : Set ℕ, DefinableFrom S B → B ∈ S

end PA

namespace P0027

/-! ### The definitions of arithmetically closed families agree -/

section

open Set

variable {L L' : Language.{0, 0}} [L.Structure ℕ] [L'.Structure ℕ]

/-- The functions that are named by the symbols of a language are definable. -/
theorem definableOver_funMap {n : ℕ} (f : L.Functions n) :
    L.DefinableOver (univ : Set ℕ) fun v : Fin n → ℕ => Structure.funMap f v :=
  fun _ _ _ _ _ hp => DefinableFun.comp hp (DefinableFun.fun_symbol f).of_empty

/-- The relations that are named by the symbols of a language are definable. -/
theorem definableOver_relMap {n : ℕ} (r : L.Relations n) :
    L.DefinableOver (univ : Set ℕ) fun v : Fin n → ℕ => Structure.RelMap r v :=
  definableOver_iff_definable.2 ((empty_definable_iff.2 ⟨r.formula Term.var, by
    ext v; simp [Formula.realize_rel]⟩).mono (empty_subset _))

/-- Suppose that the functions and relations that are named by the symbols of `L'` are definable in
`L`. Then every set that is definable in `L'` is definable in `L`. -/
theorem definable₁_of_symbols
    (hfun : ∀ {n : ℕ} (f : L'.Functions n),
      L.DefinableOver (univ : Set ℕ) fun v : Fin n → ℕ => Structure.funMap f v)
    (hrel : ∀ {n : ℕ} (r : L'.Relations n),
      L.DefinableOver (univ : Set ℕ) fun v : Fin n → ℕ => Structure.RelMap r v)
    {B : Set ℕ} (h : (univ : Set ℕ).Definable₁ L' B) : (univ : Set ℕ).Definable₁ L B := by
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 h
  let g (x : ℕ) : ↥(univ : Set ℕ) ⊕ Fin 1 → ℕ := Sum.elim Subtype.val fun _ => x
  have hg : L.DefinableOver (univ : Set ℕ) g :=
    .sumElim (.const_tuple fun a => (L.dcl ℕ).le_closure _ a.2) (by fun_prop)
  have h₁ := (definableOver_realize hfun hrel φ).comp (g := fun x => (g x, fun i => i.elim0))
    (.prodMk hg (.const_tuple fun i => i.elim0))
  refine (isDefinableSetOver_iff_definable₁ (S := B)).1 ?_
  refine (congrArg (L.DefinableOver (univ : Set ℕ)) (funext fun x => ?_)).mp h₁
  have h₂ : x ∈ B ↔ φ.Realize (g x) := Set.ext_iff.1 hφ fun _ => x
  exact propext (h₂.trans (Iff.of_eq (congrArg (BoundedFormula.Realize φ (g x))
    (Subsingleton.elim _ _)))).symm

/-- **The two definitions agree.** The sets that are definable from members of `S` in the sense of
`P0027/Challenge.lean` are the members of the arithmetic closure of `S` in the library. -/
theorem definableFrom_iff {S : Set (Set ℕ)} {B : Set ℕ} :
    PA.DefinableFrom S B ↔ B ∈ arithClosure S := by
  constructor
  · refine definable₁_of_symbols (fun {n} f => ?_) fun {n} r => ?_
    · rcases f with f | f
      · cases f with
        | zero => exact definableOver_funMap (L := Lₐ.sum (setLang S)) (.inl (.inl .zero))
        | one => exact definableOver_funMap (L := Lₐ.sum (setLang S)) (.inl (.inl .one))
        | add => exact definableOver_funMap (L := Lₐ.sum (setLang S)) (.inl (.inl .add))
        | mul => exact definableOver_funMap (L := Lₐ.sum (setLang S)) (.inl (.inl .mul))
      · exact f.elim
    · rcases r with r | r
      · cases r with
        | lt =>
          have h := (definableOver_relMap (L := Lₐ.sum (setLang S)) (.inl (.inr .le))).comp
            (g := fun v : Fin 2 → ℕ => ![v 1, v 0]) (by fun_prop)
          exact (congrArg _ (funext fun v => propext Nat.not_le)).mp h.not
      · cases r with
        | mem A => exact definableOver_relMap (L := Lₐ.sum (setLang S)) (.inr ⟨A, rfl⟩)
  · refine definable₁_of_symbols (fun {n} f => ?_) fun {n} r => ?_
    · rcases f with (f | f) | f
      · cases f with
        | zero => exact definableOver_funMap (L := PA.lang.sum (PA.setLang S)) (.inl .zero)
        | one => exact definableOver_funMap (L := PA.lang.sum (PA.setLang S)) (.inl .one)
        | add => exact definableOver_funMap (L := PA.lang.sum (PA.setLang S)) (.inl .add)
        | mul => exact definableOver_funMap (L := PA.lang.sum (PA.setLang S)) (.inl .mul)
      · exact f.elim
      · exact f.elim
    · rcases r with (r | r) | r
      · exact r.elim
      · cases r with
        | le =>
          have h := (definableOver_relMap (L := PA.lang.sum (PA.setLang S)) (.inl .lt)).comp
            (g := fun v : Fin 2 → ℕ => ![v 1, v 0]) (by fun_prop)
          exact (congrArg _ (funext fun v => propext Nat.not_lt)).mp h.not
      · obtain ⟨A, rfl⟩ := r
        exact definableOver_relMap (L := PA.lang.sum (PA.setLang S)) (.inr (.mem A))

/-- A family that is arithmetically closed in the library is arithmetically closed in the sense of
`P0027/Challenge.lean`, and conversely. -/
theorem arithmeticallyClosed_iff {S : Set (Set ℕ)} :
    PA.ArithmeticallyClosed S ↔ ArithClosed S :=
  forall_congr' fun _ => imp_congr_left definableFrom_iff

end

/-! ### The theorems -/

open Cardinal

universe u

/-- An extension that is minimal in the sense of the statements is minimal in the sense of the
library, where the models between `M` and `N` are given by elementary maps. -/
theorem isMinimalExtension {M : Type} {N : Type u} [PA.Model M] [PA.Model N]
    (j : M ↪ₑ[PA.lang] N) (hj : PA.IsMinimalExtension j) : IsMinimalExtension j where
  isElementary := PA.eval_map j
  not_surjective := hj.1
  eq_or_eq A _ i hi h := by
    have e : (PA.elementaryRange i hi : Set N) = Set.range i := PA.coe_elementaryRange i hi
    have h₁ := hj.2 (PA.elementaryRange i hi) (h.trans e.ge)
    exact h₁.imp e.symm.trans fun h₂ => Set.range_eq_univ.mp (e.symm.trans h₂)

/-- **The main theorem.** Every countable nonstandard model `K` of Peano arithmetic has a cofinal
elementary extension `M` of cardinality `ℵ₁` that has no minimal cofinal extension: if an elementary
extension `N` of `M` is minimal, then it is not cofinal. -/
theorem exists_cofinal_extension (K : Type) [PA.Model K] [Countable K] (hK : PA.IsNonstandard K) :
    ∃ (M : Type) (_ : PA.Model M) (i : K ↪ₑ[PA.lang] M), PA.IsCofinalExtension i ∧ #M = ℵ₁ ∧
      ∀ (N : Type u) [PA.Model N] (j : M ↪ₑ[PA.lang] N),
        PA.IsMinimalExtension j → ¬ PA.IsCofinalExtension j := by
  have := PA.models_peano K
  obtain ⟨e, he⟩ := hK
  obtain ⟨M, _, _, i, hi, hcof, hM, h⟩ := main.{u} ⟨e, (PA.isNonstandardElement_iff e).mpr he⟩
  let := PA.modelOfPeano M
  refine ⟨M, inferInstance, PA.toElementaryEmbedding i hi, hcof, hM, fun N _ j hj => ?_⟩
  exact h N j (isMinimalExtension j hj)

/-- **Every completion of Peano arithmetic has such a model.** For every model `K` of Peano
arithmetic there is an uncountable model `M` that satisfies the same sentences and has no minimal
cofinal extension. -/
theorem exists_uncountable_of_completion (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Uncountable M ∧ (K ≅[PA.lang] M) ∧
      ∀ (N : Type u) [PA.Model N] (j : M ↪ₑ[PA.lang] N),
        PA.IsMinimalExtension j → ¬ PA.IsCofinalExtension j := by
  obtain ⟨T, _, _, -, hT⟩ := PA.exists_theory K
  obtain ⟨K', _, _, hK', hc, e, he⟩ := exists_countable_nonstandard T
  let := PA.modelOfPeano K'
  obtain ⟨M, m, i, -, hM, h⟩ := exists_cofinal_extension.{u} K'
    ⟨e, (PA.isNonstandardElement_iff e).mp he⟩
  refine ⟨M, m, ?_, (hT K' hK').trans i.elementarilyEquivalent, h⟩
  rw [← Cardinal.aleph0_lt_mk_iff, hM]
  exact Cardinal.aleph0_lt_aleph_one

/-- **The answer to the question of Kossak and Schmerl is no.** There is an uncountable model `M` of
Peano arithmetic that has no minimal cofinal extension. -/
theorem exists_uncountable_model :
    ∃ (M : Type) (_ : PA.Model M), Uncountable M ∧
      ¬ ∃ (N : Type u) (_ : PA.Model N) (j : M ↪ₑ[PA.lang] N),
        PA.IsMinimalExtension j ∧ PA.IsCofinalExtension j := by
  have : PA.Model ℕ := PA.modelOfPeano ℕ
  obtain ⟨M, m, hM, -, h⟩ := exists_uncountable_of_completion.{u} ℕ
  exact ⟨M, m, hM, fun ⟨N, _, j, hj, hc⟩ => h N j hj hc⟩

/-- **Shelah's theorem**, for families of sets. Let `C` be a countable family of sets of natural
numbers, and let `r` be a set that is not definable from members of `C`. Then there is an
arithmetically closed family `S` of cardinality `ℵ₁` that contains `C` and not `r`, such that there
is no rapid ultrafilter, no Q-point and no minimal ultrafilter on `S`. -/
theorem exists_arithmeticallyClosed (C : Set (Set ℕ)) (hC : C.Countable) (r : Set ℕ)
    (hr : ¬ PA.DefinableFrom C r) :
    ∃ S : Set (Set ℕ), C ⊆ S ∧ r ∉ S ∧ PA.ArithmeticallyClosed S ∧ #S = ℵ₁ ∧
      (∀ U, ¬ IsRapidOn S U) ∧ (∀ U, ¬ IsQPointOn S U) ∧ ∀ U, ¬ IsMinimalOn S U := by
  simpa only [arithmeticallyClosed_iff] using
    exists_arithClosed_notMem hC fun h => hr (definableFrom_iff.2 h)

/-- **The answer to the question of Enayat is yes.** There is an arithmetically closed family of
sets of natural numbers on which there is no minimal ultrafilter. -/
theorem exists_arithmeticallyClosed_forall_not_isMinimalOn :
    ∃ S : Set (Set ℕ), PA.ArithmeticallyClosed S ∧ ∀ U, ¬ IsMinimalOn S U := by
  obtain ⟨S, -, hS, -, -, h⟩ := exists_arithClosed ∅ Set.countable_empty
  exact ⟨S, arithmeticallyClosed_iff.2 hS, h⟩

end P0027
