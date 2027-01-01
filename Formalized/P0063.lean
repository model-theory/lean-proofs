module

public import Formalized.Common.Monster
public import Formalized.P0063.Defs
import Formalized.P0063.Existence
import Formalized.P0063.Sequences

/-!
# P0063: Existence for Kim-forking in NSOP₁ theories

The question is: *Is it true in every NSOP₁ theory that no complete type over a set `A` Kim-forks
over `A`?*

In simple theories Kim-forking is the same as forking, and no type over a set forks over this set.
For NSOP₁ theories the question about ordinary forking is in J. Dobrowolski, B. Kim and N. Ramsey,
*Independence over arbitrary sets in NSOP₁ theories*, Ann. Pure Appl. Logic 173 (2022). It is called
the existence axiom, and S. Mutchnik, *An NSOP₁ theory without the existence axiom*,
arXiv:2407.13082, gives an NSOP₁ theory in which it is false. For Kim-forking the answer is yes.
This is Theorem 3.2 of

B. Kim, J. Kim and H. Lee, *Existence in NSOP₁ theories*, J. Symb. Log. (2025),
<https://doi.org/10.1017/jsl.2025.10154>, arXiv:2405.13741v2.

The theorem also says that every complete type over `A` contains a Morley sequence over `A` in the
sense of Kim-forking. Both parts of the theorem are proved here.

## The notions in Lean

* As in the article, everything takes place in a monster model `𝕄` of the theory `T`, that is, in a
  `κ`-saturated and strongly `κ`-homogeneous model (`FirstOrder.Language.IsMonster`), for an
  uncountable cardinal `κ` that is larger than the language. The set `A` has fewer than `κ`
  elements. Every model of `T` has an elementary extension of this kind for every `κ`
  (`FirstOrder.Language.exists_isMonster`).
* `T.IsNSOP1` means that no formula has the property SOP₁ in `T`. Dividing and forking are defined
  in the same file, `Formalized.Common.Forking`.
* A sequence `c₀, c₁, …` of tuples is a Morley sequence over `A`
  (`FirstOrder.Language.IsMorleySequenceOver`) if it is indiscernible over `A` and if the type of
  `cᵢ` over `A` and all `cⱼ` with `j < i` does not fork over `A`, for each `i`.
* The formula `φ(x; b)` Kim-divides over `A` (`FirstOrder.Language.Formula.KimDividesOver`) if there
  is a Morley sequence `c₀, c₁, …` over `A` with `c₀ = b` such that no tuple satisfies all formulas
  `φ(x; cᵢ)`. It Kim-forks over `A` (`FirstOrder.Language.Formula.KimForksOver`) if it implies a
  disjunction of finitely many formulas that Kim-divide over `A`.
* A type over a set of fewer than `κ` elements is given by a tuple `a` that realizes it. The type of
  `a` over `B` Kim-forks over `A` (`FirstOrder.Language.TypeKimForksOver`) if it contains a formula
  that Kim-forks over `A`. By compactness this is the case if and only if the type implies a
  disjunction of finitely many formulas that Kim-divide over `A`
  (`FirstOrder.Language.typeKimForksOver_iff`).
* Morley sequences in the sense of Kim-forking (`FirstOrder.Language.IsKimMorleySequenceOver`) are
  defined like the Morley sequences above, with Kim-forking instead of forking.

These are Definitions 1.1 and 1.4 of the article. The tuples may be infinite.

## Main results

* `P0063.answer`: no complete type over `A` Kim-forks over `A`.
* `P0063.exists_isKimMorleySequenceOver`: every tuple `a` is the first member of a Morley sequence
  over `A` in the sense of Kim-forking.

## The proof

The article constructs trees of parameters that are indiscernible in the sense of trees. The proof
here is another one. It uses only sequences of rows, where each row is indiscernible over the later
ones, and it takes the properties of Kim-independence over models from `Formalized.Common.NSOP1`.

Suppose that the type of `a` over `A` implies `φ₁(x; b₁) ∨ … ∨ φᵣ(x; bᵣ)` and that each `φₗ(x; bₗ)`
Kim-divides over `A`, by a Morley sequence `Iₗ` that starts with `bₗ`. We may assume that `A` is
contained in a small model `M` and that there are small well-ordered sets that are longer than the
number of types over `M`. By transfinite recursion along such a set we find rows `c_α` with the
following properties. The row `c_α` is a copy over `A` of one of the sequences `Iₗ`, and `φₗ(a; y)`
is true for its first member `y`. The type of every other member over `M`, the earlier rows and the
earlier members of the same row does not fork over `A`. And the row is indiscernible over `A` and
all later rows. The type of `(b₁, …, bᵣ)` over `A` may fork over `A`; for this reason nothing is
said about the independence of the first members of the rows.

By the pigeonhole principle there are infinitely many rows that belong to the same `l` and whose
members, except the first ones, have the same type over `M`. Each of these rows shows that
`φₗ(x; d)` Kim-divides over `M` if `d` has this type. The element `a` shows that the formulas
`φₗ(x; y)` for the first members `y` of the rows have a common solution. In an NSOP₁ theory it
follows that arbitrarily many of the formulas `φₗ(x; d)`, where `d` is the second member of a row,
have a common solution. But these tuples `d` have the same type over `M` and are independent over
`M`. This contradicts Kim's lemma over `M`.

* `Formalized.P0063.Extension`, `Formalized.P0063.Row`, `Formalized.P0063.Array`: the rows.
* `Formalized.P0063.Core`: the last two paragraphs, in a large monster model.
* `Formalized.P0063.Transfer`, `Formalized.P0063.Existence`: the theorem for all monster models.
* `Formalized.P0063.Independence`, `Formalized.P0063.Sequences`: Morley sequences in the sense of
  Kim-forking.
-/

@[expose] public section

universe u v w u₁

open Cardinal FirstOrder FirstOrder.Language

namespace P0063

variable {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄]
  [Nonempty 𝕄] [𝕄 ⊨ T]

/-- **Existence for Kim-forking in NSOP₁ theories.** Let `T` be an NSOP₁ theory, and let `𝕄` be a
`κ`-monster model of `T` for an uncountable cardinal `κ` that is larger than the language. Let `A`
be a set of fewer than `κ` elements. Then no complete type over `A` Kim-forks over `A`. The type is
the type of a tuple `a` of any length. (B. Kim, J. Kim and H. Lee, *Existence in NSOP₁ theories*,
Theorem 3.2.) -/
theorem answer (hT : T.IsNSOP1) (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ)
    (h𝕄 : L.IsMonster κ 𝕄) {A : Set 𝕄} (hA : #A < κ) {γ : Type u₁} (a : γ → 𝕄) :
    ¬ L.TypeKimForksOver a A A := by
  obtain ⟨κ', -, _, _, _⟩ := h𝕄.exists_bigMonster hκ hL hA
  have : IsNSOP1In L 𝕄 := hT.isNSOP1In
  exact not_typeKimForksOver a

/-- **Morley sequences in the sense of Kim-forking.** Let `T`, `𝕄`, `κ` and `A` be as in
`P0063.answer`. Then every complete type over `A` contains a Morley sequence over `A` in the sense
of Kim-forking: each tuple `a` with fewer than `κ` entries is the first member of such a sequence.
(B. Kim, J. Kim and H. Lee, *Existence in NSOP₁ theories*, Theorem 3.2.) -/
theorem exists_isKimMorleySequenceOver (hT : T.IsNSOP1) (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (h𝕄 : L.IsMonster κ 𝕄) {A : Set 𝕄} (hA : #A < κ)
    {γ : Type u₁} (hγ : lift.{w} #γ < lift.{u₁} κ) (a : γ → 𝕄) :
    ∃ c : ℕ → γ → 𝕄, L.IsKimMorleySequenceOver A c ∧ c 0 = a := by
  obtain ⟨κ', _, _, _, _⟩ := exists_bigMonster_of_lt h𝕄 hκ hL hA hγ
  have : IsNSOP1In L 𝕄 := hT.isNSOP1In
  exact exists_isKimMorleySequenceOver_of_bigMonster A a

end P0063
