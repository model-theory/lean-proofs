module

public import Formalized.P0096.Main
public import Formalized.P0096.GeneralType.Curves
public import Formalized.P0096.GeneralType.Descend
public import Formalized.P0096.GeneralType.Family
public import Formalized.P0096.GeneralType.Line
public import Formalized.P0096.GeneralType.Product

/-!
# P0096: the main theorem from four theorems of algebraic geometry

The paper on P0096 uses facts on fields of general type, which are collected in the structure
`P0096.GeneralTypeFacts`. Here the property is `P0096.IsGeneralType`, which is defined with
pluricanonical forms, prime divisors and Jacobian determinants in function fields. For this
property the following facts are proved.

* General type is invariant under isomorphisms (`P0096.isGeneralType_map`), and points are of
  general type (`P0096.IsGeneralType.of_isAlgebraic`).
* A subvariety of a variety of general type that passes through a generic point is of general type
  (`P0096.IsGeneralType.mono`). This is a form of the easy addition formula.
* General type does not depend on the base field (`P0096.IsGeneralType.descend`).
* Two curves of genus 2 and 4 are of general type (`P0096.isGeneralType_curve₅` and
  `P0096.isGeneralType_curve₁₀`), and the line is not (`P0096.admFor_line`).
* An extension of general type inside the function field of a power of the curve `y² = z¹⁰ - 1`
  depends only on few of the factors (`P0096.support_isGeneralType`, Lemma 3.4 of the paper).
* The criterion for admissible extensions [CFT, Proposition 5.11]
  (`P0096.GeneralTypeCore.criterion`), from the theorem on fibered powers.
* The admissible varieties in a family form a constructible set [CFT, Lemma 4.5]
  (`P0096.exists_family`), from the uniform theorem on pluricanonical forms.

The structure `P0096.DeepFacts` collects four geometric statements. In the final proof,
`P0096.RatioCriterion.geometricLang` gives openness via `P0096.GeometricLang.isOpen`.
`P0096.ArcCover.additivity` supplies the tower property. `P0096.AbcBridge` supplies the uniform
pluricanonical bound and the fibered power theorem. See `P0096.geometricFacts`.

The numbers refer to G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye,
*A new stable field*, arXiv:2612.31953v1, cited as [CFT].

## Main definitions

* `P0096.DeepFacts`: the four theorems.

## Main statements

* `P0096.main_of_deepFacts`: Theorem 1.3 of the paper from the four theorems.
-/

@[expose] public section

namespace P0096

/-- The four geometric properties used by the construction of strictly `n`-dependent fields. -/
structure DeepFacts : Prop where
  /-- [CFT, Corollary 3.2(2)]: if the base and the generic fibre of a dominant rational map are of
  general type, then its source is of general type. This is the additivity of the Kodaira dimension
  over a base of general type, a theorem of E. Viehweg. -/
  fibre : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (k : Subfield Ω) [IsAlgClosed k] {E E' : Subfield Ω},
    IsGeneralType k E → IsGeneralType E E' → IsGeneralType k E'
  /-- [CFT, Theorem 3.4 and Corollary 3.6]: this is the geometric Lang conjecture. If the locus of
  a tuple `a` over an algebraically closed field `k` is of general type, then `a` satisfies a
  quantifier-free condition over `k` such that the locus over `k` of every solution, in every
  extension field of `k`, is of general type. -/
  isOpen : ∀ {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω] {m : ℕ}
    (a : Fin m → Ω), IsGeneralType (algebraMap k Ω).fieldRange
      ((algebraMap k Ω).fieldRange ⊔ Subfield.closure (Set.range a)) →
    ∃ c : Finset (MvPolynomial (Fin m) k) × MvPolynomial (Fin m) k, Holds c a ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (a' : Fin m → Ω'), Holds c a' →
        IsGeneralType (algebraMap k Ω').fieldRange
          ((algebraMap k Ω').fieldRange ⊔ Subfield.closure (Set.range a'))
  /-- [CFT, Theorem 2.4]: the uniform theorem on pluricanonical forms of C. Hacon and J. McKernan,
  S. Takayama and H. Tsuji. -/
  uniform : UniformForms
  /-- [CFT, Lemma 5.9] for function fields: the theorem on fibered powers. This rests on the
  fibered power theorem of D. Abramovich and on the finiteness of the group of birational
  automorphisms of a variety of general type. -/
  fiberedPower : FiberedPowerFor IsGeneralType

/-- The facts of `P0096.GeneralTypeCore` for the property `P0096.IsGeneralType`. -/
noncomputable def generalTypeCore (h : DeepFacts) : GeneralTypeCore where
  GT := IsGeneralType
  fg hG := hG.1
  map j F E := isGeneralType_map j F E
  alg F S hS := IsGeneralType.of_isAlgebraic F S hS
  mono hL hG := hG.mono hL
  descend hL hE hdisj hG := hG.descend hL hE hdisj
  fibre k _ := h.fibre k
  curve₅ F x y hxy := isGeneralType_curve₅ F x y hxy
  curve₁₀ F u y huy := isGeneralType_curve₁₀ F u y huy
  line F t ht := admFor_line F t ht
  isOpen a := h.isOpen a
  support k _ _ z y hz hy E hE hG T hT := support_isGeneralType k z y hz hy E hE hG T hT

/-- The facts of `P0096.GeneralTypeCrit` for the property `P0096.IsGeneralType`. -/
noncomputable def generalTypeCrit (h : DeepFacts) : GeneralTypeCrit where
  toGeneralTypeCore := generalTypeCore h
  criterion _ _ _ _ hA hF hL hadm hdesc := ⟨hdesc.linDisj hadm.1,
    GeneralTypeCore.criterion (G := generalTypeCore h) h.fiberedPower hA hF hL hadm hdesc⟩

/-- The facts on general type that are used in the paper, for the property
`P0096.IsGeneralType`. -/
noncomputable def generalTypeFacts (h : DeepFacts) : GeneralTypeFacts where
  toGeneralTypeCrit := generalTypeCrit h
  family α κ := exists_family (generalTypeCrit h) h.uniform (fun _ _ ↦ Iff.rfl) α κ

/-- Theorem 1.3 of the paper from four theorems of algebraic geometry: for every `n ≥ 2` there is a
countable field of characteristic zero whose theory in the language of rings is `n`-dependent, but
not `(n - 1)`-dependent. -/
theorem main_of_deepFacts (h : DeepFacts) : MainStatement := main_of_facts (generalTypeFacts h)

end P0096
