module

public import Formalized.Common.DefinableRelations
public import Formalized.Common.PeanoMathlib.Defs
public import Formalized.P0027.Defs

/-!
# Arithmetically closed families of sets, with Mathlib alone

Let `S` be a family of sets of natural numbers. This file defines the expansion of the standard
model `ℕ` of Peano arithmetic by predicates for all members of `S`. The family is *arithmetically
closed* if it contains every set that is definable in this expansion.

* `PA.setLang S` is the language with one predicate for every member of `S`.
* `PA.DefinableFrom S B` says that the set `B` is definable in the expansion of `ℕ` by `S`.
* `PA.ArithmeticallyClosed S` says that the family `S` is arithmetically closed.
* `PA.arithmeticallyClosed_iff`: this agrees with the definition in `Formalized.P0027.Defs`, for
  which our theorems on such families are proved.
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
this file are the members of the arithmetic closure of `S` in the sense of `Formalized.P0027.Defs`,
where the language of arithmetic has the symbol `≤` in the place of `<`. -/
theorem definableFrom_iff {S : Set (Set ℕ)} {B : Set ℕ} :
    DefinableFrom S B ↔ B ∈ P0027.arithClosure S := by
  constructor
  · refine definable₁_of_symbols (fun {n} f => ?_) fun {n} r => ?_
    · rcases f with f | f
      · cases f with
        | zero =>
          exact definableOver_funMap (L := P0027.Lₐ.sum (P0027.setLang S)) (.inl (.inl .zero))
        | one => exact definableOver_funMap (L := P0027.Lₐ.sum (P0027.setLang S)) (.inl (.inl .one))
        | add => exact definableOver_funMap (L := P0027.Lₐ.sum (P0027.setLang S)) (.inl (.inl .add))
        | mul => exact definableOver_funMap (L := P0027.Lₐ.sum (P0027.setLang S)) (.inl (.inl .mul))
      · exact f.elim
    · rcases r with r | r
      · cases r with
        | lt =>
          have h := (definableOver_relMap (L := P0027.Lₐ.sum (P0027.setLang S))
            (.inl (.inr .le))).comp (g := fun v : Fin 2 → ℕ => ![v 1, v 0]) (by fun_prop)
          exact (congrArg _ (funext fun v => propext Nat.not_le)).mp h.not
      · cases r with
        | mem A => exact definableOver_relMap (L := P0027.Lₐ.sum (P0027.setLang S)) (.inr ⟨A, rfl⟩)
  · refine definable₁_of_symbols (fun {n} f => ?_) fun {n} r => ?_
    · rcases f with (f | f) | f
      · cases f with
        | zero => exact definableOver_funMap (L := lang.sum (setLang S)) (.inl .zero)
        | one => exact definableOver_funMap (L := lang.sum (setLang S)) (.inl .one)
        | add => exact definableOver_funMap (L := lang.sum (setLang S)) (.inl .add)
        | mul => exact definableOver_funMap (L := lang.sum (setLang S)) (.inl .mul)
      · exact f.elim
      · exact f.elim
    · rcases r with (r | r) | r
      · exact r.elim
      · cases r with
        | le =>
          have h := (definableOver_relMap (L := lang.sum (setLang S)) (.inl .lt)).comp
            (g := fun v : Fin 2 → ℕ => ![v 1, v 0]) (by fun_prop)
          exact (congrArg _ (funext fun v => propext Nat.not_lt)).mp h.not
      · obtain ⟨A, rfl⟩ := r
        exact definableOver_relMap (L := lang.sum (setLang S)) (.inr (.mem A))

/-- A family is arithmetically closed in the sense of this file if and only if it is arithmetically
closed in the sense of `Formalized.P0027.Defs`. -/
theorem arithmeticallyClosed_iff {S : Set (Set ℕ)} :
    ArithmeticallyClosed S ↔ P0027.ArithClosed S :=
  forall_congr' fun _ => imp_congr_left definableFrom_iff

end

end PA
