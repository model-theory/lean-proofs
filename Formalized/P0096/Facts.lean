module

public import Formalized.P0096.Interface

/-!
# P0096: the facts on varieties of general type, for finitely generated field extensions

The paper on P0096 uses varieties of general type only through facts on finitely generated
extensions of fields (Section 2 and Lemma 3.4). This file states these facts as a structure
`P0096.GeneralTypeFacts`: a property `GT F E` of two subfields `F ≤ E` of a field `Ω`, to be read
as "`E` is finitely generated over `F`, and the varieties over `F` with the function field `E` are
of general type". No scheme occurs. For this reading every field of the structure is a theorem of
the literature, and the docstrings name it. The theorem of the paper is proved from these facts in
`Formalized.P0096.Main`.

The structure is smaller than `P0096.GeneralTypeClass` (`Formalized.P0096.Interface`), which has
the facts in the form in which the paper lists them. The differences are these.

* A tuple is replaced by the field that it generates, so that no fact says that only this field
  matters.
* The statement on tuples that are jointly of general type is replaced by its two ingredients,
  `mono` and `fibre`.
* The statement on families speaks only of hypersurfaces. Every variety is birational to one.
* The statement that admissible extensions are preserved under linearly disjoint extensions of the
  base field is not a field of the structure, because it follows from the others
  (`P0096.GeneralTypeCore.Adm.sup`).

All fields have characteristic zero and live in `Type`. The numbers refer to G. Conant,
J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*,
arXiv:2612.31953v1, cited as [CFT].

## Main definitions

* `P0096.AdmFor GT F M`: every extension of `F` inside `M` that has the property `GT` over `F` is
  equal to `F`. For general type this is the relation `F ⪯ₐ M` of [CFT], by [CFT, Lemma 4.4].
* `P0096.SolutionsDescend N L A F`.
* `P0096.hyp α κ e t w`: the value at `(t, w)` of a polynomial that is monic in `w`.
* `P0096.GeneralTypeFacts`.
-/

@[expose] public section

namespace P0096

open MvPolynomial

/-- Every extension of `F` inside `M` that has the property `GT` over `F` is equal to `F`. -/
def AdmFor (GT : ∀ {Ω : Type} [Field Ω], Subfield Ω → Subfield Ω → Prop) {Ω : Type} [Field Ω]
    (F M : Subfield Ω) : Prop :=
  F ≤ M ∧ ∀ E : Subfield Ω, E ≤ M → GT F E → E ≤ F

/-- Solutions descend from `(N, L)` to `(A, F)`: if a finite system of polynomial equations with
coefficients in `A` has a solution `(u, z)` with `u` in `L` and `z` in `N`, then it has a solution
with `u` in `F` and `z` in `A`. The coefficients are polynomials over `ℤ` in the entries of a
tuple `a` in `A`. An inequation `p ≠ 0` can be written as the equation `p * z = 1` with a new
variable `z`, so this is the same as the condition (E) of [CFT, Proposition 5.11], which speaks of
all quantifier-free formulas over `A`. -/
def SolutionsDescend {Ω : Type} [Field Ω] (N L A F : Subfield Ω) : Prop :=
  ∀ (r s q : ℕ) (P : Finset (MvPolynomial (Fin r ⊕ (Fin s ⊕ Fin q)) ℤ)) (a : Fin r → Ω)
    (u : Fin s → Ω) (z : Fin q → Ω), (∀ i, a i ∈ A) → (∀ i, u i ∈ L) → (∀ i, z i ∈ N) →
    (∀ p ∈ P, aeval (Sum.elim a (Sum.elim u z)) p = 0) →
    ∃ (u' : Fin s → Ω) (z' : Fin q → Ω), (∀ i, u' i ∈ F) ∧ (∀ i, z' i ∈ A) ∧
      ∀ p ∈ P, aeval (Sum.elim a (Sum.elim u' z')) p = 0

/-- The value at the point `(t, w)` of the polynomial `W ^ d + ∑ j, e j * T ^ (α j) * W ^ (κ j)`
in the variables `T = (T 0, …, T (r-1))` and `W`. It is monic of degree `d` in `W`. -/
def hyp {A : Type} [CommRing A] {r d s : ℕ} (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d)
    (e : Fin s → A) (t : Fin r → A) (w : A) : A :=
  w ^ d + ∑ j, e j * (∏ i, t i ^ α j i) * w ^ (κ j : ℕ)

/-- A property `GT F E` of extensions `F ≤ E` of fields of characteristic zero that has the
properties of "`E` is the function field of a variety of general type over `F`" which the paper on
P0096 uses. Here a variety over `F` is of general type if the components of its base change to the
algebraic closure of `F` are of general type. Two more facts are in `P0096.GeneralTypeCrit` and
`P0096.GeneralTypeFacts`. -/
structure GeneralTypeCore where
  /-- The extension `E` of `F` is finitely generated, and a variety over `F` with the function
  field `E` is of general type. -/
  GT : ∀ {Ω : Type} [Field Ω], Subfield Ω → Subfield Ω → Prop
  /-- Function fields are finitely generated. -/
  fg : ∀ {Ω : Type} [Field Ω] [CharZero Ω] {F E : Subfield Ω}, GT F E →
    ∃ S : Finset Ω, E = F ⊔ Subfield.closure S
  /-- The property depends only on the isomorphism type of the extension. -/
  map : ∀ {Ω Ω' : Type} [Field Ω] [Field Ω'] [CharZero Ω] (j : Ω →+* Ω') (F E : Subfield Ω),
    GT (F.map j) (E.map j) ↔ GT F E
  /-- Points are of general type. -/
  alg : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (F : Subfield Ω) (S : Finset Ω),
    (∀ x ∈ S, IsAlgebraic F x) → GT F (F ⊔ Subfield.closure S)
  /-- [CFT, Lemma 3.3 and Lemma 4.3 for one tuple]. This rests on the easy addition formula for
  the Kodaira dimension. -/
  mono : ∀ {Ω : Type} [Field Ω] [CharZero Ω] {F L E : Subfield Ω}, F ≤ L → GT F E →
    GT L (L ⊔ E)
  /-- General type does not depend on the algebraically closed base field. -/
  descend : ∀ {Ω : Type} [Field Ω] [CharZero Ω] {F L E : Subfield Ω}, F ≤ L → F ≤ E →
    LinDisj F E L → GT L (L ⊔ E) → GT F E
  /-- [CFT, Corollary 3.2(2)]: additivity of the Kodaira dimension over a base of general type
  (E. Viehweg). -/
  fibre : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (k : Subfield Ω) [IsAlgClosed k] {E E' : Subfield Ω},
    GT k E → GT E E' → GT k E'
  /-- The curve `y² = x⁵ - 1` has genus 2. -/
  curve₅ : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (F : Subfield Ω) (x y : Ω),
    y ^ 2 = x ^ 5 - 1 → GT F (F ⊔ Subfield.closure {x, y})
  /-- The curve `y² = u¹⁰ - 1` has genus 4. -/
  curve₁₀ : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (F : Subfield Ω) (u y : Ω),
    y ^ 2 = u ^ 10 - 1 → GT F (F ⊔ Subfield.closure {u, y})
  /-- The line is not of general type, and by Lüroth's theorem every field between `F` and `F(t)`
  is `F` or the function field of a line. -/
  line : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (F : Subfield Ω) (t : Ω), Transcendental F t →
    AdmFor GT F (F ⊔ Subfield.closure {t})
  /-- [CFT, Corollary 3.6]: this is the geometric Lang conjecture. If the locus of a tuple `a` over
  an algebraically closed field `k` is of general type, then `a` satisfies a quantifier-free
  condition over `k` such that the locus of every solution, in every extension field of `k`, is of
  general type. -/
  isOpen : ∀ {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω] {m : ℕ}
    (a : Fin m → Ω), GT (algebraMap k Ω).fieldRange
      ((algebraMap k Ω).fieldRange ⊔ Subfield.closure (Set.range a)) →
    ∃ c : Finset (MvPolynomial (Fin m) k) × MvPolynomial (Fin m) k, Holds c a ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (a' : Fin m → Ω'), Holds c a' →
        GT (algebraMap k Ω').fieldRange
          ((algebraMap k Ω').fieldRange ⊔ Subfield.closure (Set.range a'))
  /-- Lemma 3.4 of the paper: let `E` be an extension of general type of an algebraically closed
  field `k` inside the function field of a power of the curve `y² = z¹⁰ - 1`. If `E` is algebraic
  over the field that is generated by finitely many elements over `k`, then `E` lies in the
  function field of the product of at most as many of the factors. -/
  support : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (k : Subfield Ω) [IsAlgClosed k] {N : ℕ}
    (z y : Fin N → Ω), AlgebraicIndependent k z → (∀ j, y j ^ 2 = z j ^ 10 - 1) →
    ∀ E : Subfield Ω, E ≤ k ⊔ Subfield.closure (Set.range z ∪ Set.range y) → GT k E →
      ∀ T : Finset Ω, (∀ x ∈ E, IsAlgebraic ↥(k ⊔ Subfield.closure (T : Set Ω)) x) →
        ∃ Δ : Finset (Fin N), Δ.card ≤ T.card ∧ E ≤ k ⊔ Subfield.closure (z '' Δ ∪ y '' Δ)

/-- The facts of `P0096.GeneralTypeCore` together with a criterion for admissible extensions. -/
structure GeneralTypeCrit extends GeneralTypeCore where
  /-- [CFT, Proposition 5.11]. This rests on the fibered power theorem of D. Abramovich and on the
  finiteness of the group of birational automorphisms of a variety of general type. -/
  criterion : ∀ {Ω : Type} [Field Ω] [CharZero Ω] (N L A F : Subfield Ω), A ≤ N → F ≤ A → F ≤ L →
    AdmFor GT L N → SolutionsDescend N L A F → LinDisj F A L ∧ AdmFor GT (A ⊔ L) N

/-- The facts of `P0096.GeneralTypeCrit` together with a fact on families of varieties. -/
structure GeneralTypeFacts extends GeneralTypeCrit where
  /-- [CFT, Lemma 4.5] for hypersurfaces: the admissible varieties in a family form a constructible
  set. This rests on the theorem of C. Hacon and J. McKernan, S. Takayama and H. Tsuji on
  pluricanonical maps. The family consists of the hypersurfaces `H e` with the equation
  `W ^ d + ∑ j, e j * T ^ (α j) * W ^ (κ j) = 0`, and its parameter is the tuple `e` of
  coefficients. Let `(t, w)` be a point of `H e` such that `t` is algebraically independent over a
  field `F` that contains `e`. That the powers of `w` with exponents smaller than `d` are linearly
  independent over `F(t)` means that the polynomial is irreducible over `F`, so that `(t, w)` is a
  generic point of the variety `H e` over `F`. The second condition on the right-hand side means
  that this variety is admissible. Then it is geometrically integral, too. -/
  family : ∀ {r d s : ℕ} (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d),
    ∃ θ : Finset (Finset (MvPolynomial (Fin s) ℤ) × MvPolynomial (Fin s) ℤ),
      ∀ {Ω : Type} [Field Ω] [CharZero Ω] (F : Subfield Ω) (e : Fin s → Ω), (∀ j, e j ∈ F) →
        ∀ (t : Fin r → Ω) (w : Ω), AlgebraicIndependent F t → hyp α κ e t w = 0 →
          ((∃ c ∈ θ, Holds c e) ↔
            LinearIndependent ↥(F ⊔ Subfield.closure (Set.range t)) (fun i : Fin d ↦ w ^ (i : ℕ)) ∧
              AdmFor GT F (F ⊔ Subfield.closure (insert w (Set.range t))))

namespace GeneralTypeCore

variable (G : GeneralTypeCore)

/-- The relation `F ⪯ₐ M` of the paper: every extension of `F` inside `M` that is of general type
over `F` is equal to `F`. -/
def Adm {Ω : Type} [Field Ω] (F M : Subfield Ω) : Prop := AdmFor G.GT F M

end GeneralTypeCore

end P0096
