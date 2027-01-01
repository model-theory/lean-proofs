module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A tame valued field is NTP₂ if and only if its residue field is

The class of NTP₂ theories was introduced by S. Shelah. It contains all simple and all NIP theories.
One would like to know which henselian valued fields are NTP₂, in terms of the residue field and the
value group. If the residue field has characteristic `0`, then the valued field is NTP₂ if and only
if the residue field is; this follows from a theorem of A. Chernikov, *Theories without the tree
property of the second kind*, arXiv:1204.0832v3, Theorem 7.6. For positive characteristic there is a
conjecture of S. Anscombe and B. Boissonneau, *Elimination results for tame fields with finite
residue fields*, arXiv:2604.26129v1, Conjecture 5.4:

*A henselian valued field of characteristic `p > 0` is NTP₂ if and only if it is tame and its
residue field is NTP₂.*

They asked in particular whether the field `𝔽_q((t^ℚ))` of Hahn series over a finite field is NTP₂
(Question 5.1). A related question is due to E. Hrushovski; see A. Chernikov, I. Kaplan and P.
Simon, *Groups and fields with NTP₂*, arXiv:1212.6213v2, Problem 5.4: must the residue field of an
NTP₂ (henselian) valued field of positive characteristic be infinite?

The theorems say that one direction of the conjecture is true and that the other one is false, even
for perfect fields with a finite residue field. They answer the first question positively and the
second one negatively.

* `P0086.isNTP2_valuedField_iff_residueField`: a tame valued field of any characteristic is NTP₂ if
  and only if its residue field is NTP₂.
* `P0086.tfae_isNTP2_hahnSeries`: for a power `q` of a prime `p` and an ordered abelian group `Γ`,
  the field `𝔽_q((t^Γ))` is NTP₂ if and only if every element of `Γ` is divisible by `p`. The same
  is true for this field with its valuation.
* `P0086.tfae_isNTP2_isBounded`: a perfect henselian valued field of characteristic `p > 0` with a
  finite residue field and a nonzero divisible archimedean value group is NTP₂ if and only if it has
  only finitely many extensions of each degree.
* `P0086.exists_isNTP2_not_isTame`: for every prime `p` there is such a field with the residue field
  `𝔽_p` and the value group `ℚ` that is NTP₂ and not tame.

## Conventions

* `Γ` is an ordered abelian group: this is the meaning of the words
  `[AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]`. `WithTop Γ` is the group `Γ` with a
  largest element `∞`. An element `v` of `AddValuation K (WithTop Γ)` is a valuation of the field
  `K` with values in `Γ` and with `v 0 = ∞`. So `v (x * y) = v x + v y`, and `v (x + y)` is at least
  the minimum of `v x` and `v y`. The value group of `v` is the set of the values of the elements
  `x ≠ 0`. It can be smaller than `Γ`.
* `n • γ` is the sum of `n` copies of `γ`.
* The elements of `ValuationSubring K` are the valuation rings of `K`. The residue field of a
  valuation ring `𝒪` is `IsLocalRing.ResidueField 𝒪`, and `HenselianLocalRing 𝒪` says that `𝒪`
  satisfies Hensel's lemma.
* `CharP K p` says that the field `K` has the characteristic `p`, `CharZero K` that it has the
  characteristic `0`, and `PerfectField K` that it is perfect. `[Algebra K L]` says that the field
  `L` is an extension of `K`, and `algebraMap K L` is the inclusion. `Algebra.IsAlgebraic K L` and
  `FiniteDimensional K L` say that the extension is algebraic or finite.
* `IntermediateField K (AlgebraicClosure K)` is the set of the extensions of `K` in its algebraic
  closure. `Module.finrank K E` is the degree of `E` over `K`, if it is finite, and `0` otherwise.
  `IsGalois K E` says that `E` is a Galois extension of `K`.
* `F⟦Γ⟧` is the field `F((t^Γ))` of Hahn series: the formal sums `∑ a_γ t^γ` with exponents `γ` in
  `Γ` and coefficients `a_γ` in `F` whose support `{γ | a_γ ≠ 0}` is well-ordered. Its natural
  valuation is `HahnSeries.addVal Γ F`. The value of a series `s ≠ 0` is the least element of its
  support.
* A theory is a set of sentences, and `M ⊨ T` says that `M` is a model of `T`. `L.Structure M` is
  the set of the structures on `M` for the language `L`, and `L.completeTheory M` is the set of all
  sentences of `L` that are true in `M`.
* `φ(x; y)` is a formula whose free variables are divided into two tuples `x` and `y`. In Lean it is
  a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is that of `y`.
  For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`.
* `J : Finset ℕ` is a finite set of natural numbers, and `J.card` is the number of its elements.
  `S.Finite` says that the set `S` is finite. `S.ncard` is the number of the elements of `S`, if `S`
  is finite, and `0` otherwise.
* `List.TFAE [A, B, C]` says that the statements `A`, `B`, `C` are equivalent.
* The textbooks define NTP₂ in a monster model of a complete theory `T`. Here the tuples lie in some
  model of `T`, and the condition that infinitely many formulas are consistent is replaced by the
  condition that any finitely many of them have a common solution. By compactness, this gives the
  same property of complete theories.
* `letI := S` says that the structure `S` is used in the next lines. `@[instance_reducible]` is a
  technical remark for Lean and does not change the meaning of the definition below it.
* The letters `u`, `v`, `w` in `Type u` are bounds of Lean for the size of sets. By the theorem of
  Löwenheim and Skolem they are no restriction for the definition of NTP₂. An algebraic extension of
  a field `K` is not larger than `K` or `ℕ`, so they are no restriction for the definition of the
  algebraically maximal fields either.
-/

@[expose] public noncomputable section

universe u v w u₁ u₂

namespace FirstOrder.Language

/-! ### NTP₂ -/

section

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. (S. Anscombe and B. Boissonneau, Definition 5.2.)

If `M` is not empty, then the two properties imply `k ≥ 2`. -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. -/
def Theory.HasTreePropertyTwo (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. -/
def Theory.IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

end

end FirstOrder.Language

namespace P0086

open FirstOrder FirstOrder.Language
open scoped HahnSeries

/-! ### Fields and valued fields as structures -/

/-- The theory of the field `K` in the language of rings: the set of all sentences that are true in
`K`. The symbols `+`, `·`, `-`, `0`, `1` have their usual meaning (`compatibleRingOfRing`). -/
def fieldTheory (K : Type u) [Field K] : Language.ring.Theory :=
  letI := Ring.compatibleRingOfRing K
  Language.ring.completeTheory K

/-- The relation symbol `≼`, with 2 arguments. -/
inductive ValRel : ℕ → Type
  | le : ValRel 2

/-- The **language of valued fields**: the union (`sum`) of the language of rings with the language
that has the relation symbol `≼` and no function symbols. -/
abbrev valuedFieldLang : Language := Language.ring.sum ⟨fun _ => Empty, ValRel⟩

/-- The field `K` with the valuation `v` as a structure: the symbols of the language of rings have
their usual meaning, and `x ≼ y` means that `v x ≤ v y`. In Lean, the two arguments are the entries
`x 0` and `x 1` of a pair `x`. The valuation ring is definable, because an element `z` belongs to it
if and only if `1 ≼ z`. (F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*,
arXiv:1304.0194v2, page 2. There the two arguments have the other order, and there is one more
symbol, for the inverse.) -/
@[instance_reducible]
def valuedFieldStructure {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) : valuedFieldLang.Structure K :=
  letI := Ring.compatibleRingOfRing K
  letI : Language.Structure ⟨fun _ => Empty, ValRel⟩ K :=
    { funMap := fun f => f.elim
      RelMap := fun | .le, x => v (x 0) ≤ v (x 1) }
  Language.sumStructure _ _ K

/-- The theory of the valued field `(K, v)`: all sentences that are true in the structure above. -/
def valuedFieldTheory {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) : valuedFieldLang.Theory :=
  letI := valuedFieldStructure v
  valuedFieldLang.completeTheory K

/-! ### Tame valued fields -/

section

variable {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- The **valuation ring** of `v`: the ring of the elements `x` of `K` with `v x ≥ 0`. -/
def valuationRing (v : AddValuation K (WithTop Γ)) : ValuationSubring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' := fun {x y} (hx : 0 ≤ v x) (hy : 0 ≤ v y) =>
    (add_nonneg hx hy).trans_eq (v.map_mul x y).symm
  one_mem' := v.map_one.ge
  add_mem' := fun hx hy => v.map_le_add hx hy
  zero_mem' := le_top.trans_eq v.map_zero.symm
  neg_mem' := fun {x} (hx : 0 ≤ v x) => hx.trans_eq (v.map_neg x).symm
  mem_or_inv_mem' := fun x => by
    rcases le_total 0 (v x) with h | h
    · exact Or.inl h
    · right
      have hx : x ≠ 0 := by
        rintro rfl
        rw [v.map_zero] at h
        exact WithTop.coe_ne_top (top_le_iff.1 h)
      calc 0 = v x + v x⁻¹ := by rw [← v.map_mul, mul_inv_cancel₀ hx, v.map_one]
        _ ≤ 0 + v x⁻¹ := add_le_add h le_rfl
        _ = v x⁻¹ := zero_add _

/-- The **residue field** of `v`. -/
abbrev ResidueField (v : AddValuation K (WithTop Γ)) : Type u :=
  IsLocalRing.ResidueField (valuationRing v)

/-- Let `L` be an extension of the field `K`, and let `v` and `w` be valuations of `K` and `L`. The
valued field `(L, w)` is an **immediate extension** of `(K, v)` if `w` extends `v` and the value
group and the residue field remain the same. (Since the value group remains the same, one can take
the values of `w` in the group `Γ`.) -/
structure IsImmediateExtension {L : Type u₁} [Field L] [Algebra K L]
    (v : AddValuation K (WithTop Γ)) (w : AddValuation L (WithTop Γ)) : Prop where
  /-- The valuation `w` extends `v`. -/
  map_algebraMap : ∀ x : K, w (algebraMap K L x) = v x
  /-- Every value of an element of `L` is the value of an element of `K`. -/
  exists_eq : ∀ y : L, ∃ x : K, v x = w y
  /-- Every element of the valuation ring of `w` has the same residue as some element of `K`. -/
  exists_sub_pos : ∀ y : L, 0 ≤ w y → ∃ x : K, 0 < w (y - algebraMap K L x)

/-- The valued field `(K, v)` is **algebraically maximal**: if an algebraic extension of `K`, with
some valuation, is an immediate extension of `(K, v)`, then it is equal to `K`. -/
def IsAlgebraicallyMaximal (v : AddValuation K (WithTop Γ)) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (w : AddValuation L (WithTop Γ)),
    IsImmediateExtension v w → Function.Surjective (algebraMap K L)

/-- The valued field `(K, v)` is **tame**. If its residue field has the characteristic `0`, this
means that it is henselian. If its residue field has the characteristic `p > 0`, it means that the
valued field is algebraically maximal, that the value group is `p`-divisible, that is, every value
is the sum of `p` copies of a value, and that the residue field is perfect. (F.-V. Kuhlmann, *The
algebra and model theory of tame valued fields*, arXiv:1304.0194v2. The definition there, on page 2,
uses the finite extensions of `K`. By Theorem 3.2 there both are equivalent.) -/
def IsTameValuedField (v : AddValuation K (WithTop Γ)) : Prop :=
  (CharZero (ResidueField v) → HenselianLocalRing (valuationRing v)) ∧
    ∀ p : ℕ, p.Prime → CharP (ResidueField v) p →
      IsAlgebraicallyMaximal v ∧ (∀ x : K, ∃ y : K, v x = p • v y) ∧ PerfectField (ResidueField v)

end

/-! ### Extensions of a field -/

section

variable (K : Type u) [Field K]

/-- The **Artin–Schreier extensions** of a field `K` of characteristic `p`, in its algebraic
closure: the Galois extensions of degree `p`. -/
def artinSchreierExtensions (p : ℕ) : Set (IntermediateField K (AlgebraicClosure K)) :=
  {E | IsGalois K E ∧ Module.finrank K E = p}

/-- The field `K` is **bounded**: for every `n ≥ 1` it has only finitely many extensions of degree
`n` in its algebraic closure. -/
def IsBounded : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    {E : IntermediateField K (AlgebraicClosure K) | Module.finrank K E = n}.Finite

end

/-! ### The theorems -/

/-- **Tame valued fields.** Let `(K, v)` be a tame valued field. The theory of the valued field
`(K, v)` is NTP₂ if and only if the theory of its residue field, in the language of rings, is
NTP₂. -/
theorem isNTP2_valuedField_iff_residueField {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))
    (hv : IsTameValuedField v) :
    (valuedFieldTheory v).IsNTP2 ↔ (fieldTheory (ResidueField v)).IsNTP2 := by
  sorry

/-- **Fields of Hahn series over finite fields.** Let `F` be a finite field of characteristic `p`,
and let `Γ` be an ordered abelian group. The following statements are equivalent: the theory of the
field `F((t^Γ))` is NTP₂; the theory of this field with its valuation is NTP₂; every element `γ` of
`Γ` has the form `p δ` with `δ` in `Γ`. -/
theorem tfae_isNTP2_hahnSeries (Γ : Type w) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    List.TFAE [
      (fieldTheory F⟦Γ⟧).IsNTP2,
      (valuedFieldTheory (HahnSeries.addVal Γ F)).IsNTP2,
      ∀ γ : Γ, ∃ δ : Γ, p • δ = γ] := by
  sorry

/-- **Fields with finite residue fields.** Let `(K, v)` be a perfect henselian valued field of
characteristic `p > 0` with a finite residue field and the value group `Γ`, where `Γ` is a nonzero
divisible archimedean ordered abelian group. The following statements are equivalent: the theory of
the valued field `(K, v)` is NTP₂; the theory of the field `K` is NTP₂; every finite extension of
`K` has only finitely many Artin–Schreier extensions; the field `K` is bounded. -/
theorem tfae_isNTP2_isBounded {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectField K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] [Archimedean Γ] (hΓ : ∀ n : ℕ, n ≠ 0 → ∀ γ : Γ, ∃ δ : Γ, n • δ = γ)
    (v : AddValuation K (WithTop Γ)) (hv : ∀ γ : Γ, ∃ x : K, v x = γ)
    [HenselianLocalRing (valuationRing v)] [Finite (ResidueField v)] :
    List.TFAE [
      (valuedFieldTheory v).IsNTP2,
      (fieldTheory K).IsNTP2,
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        (artinSchreierExtensions L p).Finite,
      IsBounded K] := by
  sorry

/-- **An NTP₂ field that is not tame.** For every prime `p` there is a perfect henselian valued
field `(K, v)` of characteristic `p` with the residue field `𝔽_p` and the value group `ℚ` whose
theory is NTP₂ and which has exactly `p` immediate Artin–Schreier extensions. So it is not tame. -/
theorem exists_isNTP2_not_isTame (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (v : AddValuation K (WithTop ℚ)), CharP K p ∧ PerfectField K ∧
      HenselianLocalRing (valuationRing v) ∧ Nonempty (ResidueField v ≃+* ZMod p) ∧
      (∀ γ : ℚ, ∃ x : K, v x = γ) ∧ (valuedFieldTheory v).IsNTP2 ∧
      {E ∈ artinSchreierExtensions K p |
        ∃ w : AddValuation E (WithTop ℚ), IsImmediateExtension v w}.ncard = p ∧
      ¬ IsTameValuedField v := by
  sorry

end P0086
