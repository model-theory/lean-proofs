module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.ModelTheory.Syntax

/-!
# Randomly generically stable Keisler measures are generically stable

Let `U` be a monster model of a complete theory `T`, and let `M` be a small elementary submodel. A
global Keisler measure `μ` is a regular Borel probability measure on the space of the types over `U`
in a finite tuple `x` of variables. It is a *frequency interpretation measure* (fim) over `M` if it
is definable over `M` and long random samples approximate it uniformly. The *randomization* `Tᴿ` is
a theory of continuous logic whose models consist of random elements of models of `T`. For every
formula `φ` of `T` it has a formula `𝔼[φ]`, the expected value of `φ`. Let `𝒞` be a monster model of
`Tᴿ`. A type over `𝒞` *extends* `μ` if the value of `𝔼[φ(x, b)]` at this type is always
`μ(φ(x, b))`. The measure `μ` is *randomly generically stable* (rgs) over `M` if some type over `𝒞`
extends `μ` and is generically stable over the set `M^Ω` of the random elements of `M`. This notion
is due to K. Khanaki [K, Definition 3.1]. G. Conant, K. Gannon and J. E. Hanson ask, after Khanaki
[GS, page 18]:

> Question 6.5. Suppose `μ ∈ 𝔐ₓ(U)` is rgs over `M ≺ U`. Is `μ` generically stable over `M`?

Here a Borel-definable measure is called *generically stable* if it has one of three equivalent
properties [GS, Theorem 1.1 and Definition 1.2]. The first one is fim. The second one, which Khanaki
calls irgs, says that `μ` is definable and that its *canonical* extension is generically stable over
`M^Ω`. In Khanaki's words the question is: "Does there exist an rgs measure which is not irgs?" [K,
Question 3.9]. It was known that rgs measures are finitely approximable, and that rgs types are
generically stable [K, Corollary 3.7 and Proposition 3.5]. Conant, Gannon and Hanson mention a
proposed proof of a positive answer, which they had not fully checked and do not present [GS,
Section 6.3]; they left the question open. As far as we know, this proof has not been published.

The question is of interest because fim is what corresponds to generic stability of types. If the
answer is yes, these measures can be recognized in the randomization by any of their extensions, and
not only by the canonical one. The answer is yes, in classical and in continuous logic.

* `P0140.rgs_implies_fim`: every global Keisler measure that is randomly generically stable over `M`
  is definable over `M` and a frequency interpretation measure over `M`.

With Theorem 1.1 of [GS] it follows that there is no measure as in Khanaki's question.

## Conventions

* The sources: [K] K. Khanaki, *Keisler measures and generically stable random types*,
  arXiv:2605.15870v5. [GS] G. Conant, K. Gannon and J. E. Hanson, *Generically stable Keisler
  measures*, arXiv:2608.24605v2. [RN] The same authors, *Generic stability, randomizations and NIP
  formulas*, arXiv:2308.01801v3. [BU] I. Ben Yaacov and A. Usvyatsov, *Continuous first order logic
  and local stability*, arXiv:0801.4303v1.
* *Continuous logic* is that of [BU], with these differences. The values of formulas are real
  numbers that need not lie in `[0, 1]`, but every relation is bounded. All continuous functions are
  connectives. A supremum is taken over a finite tuple of variables, and an infimum is `-sup -φ`.
  There is only one sort. A metric, if there is one, is one of the relations; the theorem does not
  need that it is complete, or that the symbols are uniformly continuous.
* *Classical logic* is contained in this: the relations and the equality of a classical structure
  are regarded as functions with the values `0` and `1`, where `1` stands for truth.
* The theory `T` is the theory of `U`. The *small* sets are those with fewer than `κ` elements.
* The free variables of a formula are the elements of a set `α`. A formula with parameters from a
  set `A` has the variables `α ⊕ A`, the disjoint union, and the elements of `A` stand for
  themselves: `Sum.elim a (↑)`, or `Sum.elim a id` if `A` is the whole structure, gives the values
  `a` to the variables in `α`.
* `Fin n` is the set `{0, …, n - 1}`, `#A` is the cardinality of `A`, and `j '' A` is its image
  under `j`. `C(ι → ℝ, ℝ)` consists of the continuous real functions in finitely many real variables
  `ι`. `⨆ b, f b` is the supremum of the values of `f`, and `sInf S` is the infimum of `S`.
  `∫ ω, f ω ∂P` is the integral with respect to the measure `P`. `Tendsto f atTop (𝓝 r)` says that
  the sequence `f` converges to `r`. `Fin.cons a c` is the sequence `c` with the new first entry
  `a`.
* `Type w` and the like are bounds of Lean for the size of the structures. They are arbitrary.
-/

@[expose] public section

open FirstOrder Set Filter Topology MeasureTheory Cardinal

universe u v w w' w'' w₁ w₂

namespace ContinuousLogic

/-! ### Structures and formulas of continuous logic -/

/-- A **structure** of continuous logic: the function symbols of `L` are interpreted by functions,
and the relation symbols by bounded real functions. [BU, Definition 2.4] -/
class Structure (L : Language.{u, v}) (N : Type w) where
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → N) → N
  relMap : ∀ {n : ℕ}, L.Relations n → (Fin n → N) → ℝ
  bounded : ∀ {n : ℕ} (R : L.Relations n), ∃ C : ℝ, ∀ v, |relMap R v| ≤ C

/-- The **formulas** of continuous logic with free variables in `α`: atomic formulas, continuous
combinations of formulas, and suprema over a finite tuple of variables. [BU, Section 1] -/
inductive Formula (L : Language.{u, v}) : Type w → Type (max u v (w + 1))
  | rel {α : Type w} {n : ℕ} (R : L.Relations n) (t : Fin n → L.Term α) : Formula L α
  | conn {α : Type w} {ι : Type} [Fintype ι] (u : C(ι → ℝ, ℝ)) (φ : ι → Formula L α) : Formula L α
  | sup {α : Type w} {β : Type} [Finite β] (φ : Formula L (α ⊕ β)) : Formula L α

variable {L : Language.{u, v}} {N : Type w} [Structure L N] {α : Type w'}

/-- The value of a term. -/
def termRealize (a : α → N) : L.Term α → N
  | .var i => a i
  | .func f t => Structure.funMap f fun i => termRealize a (t i)

/-- The **value** of a formula at a tuple `a`. [BU, Definition 2.6] -/
noncomputable def Formula.realize : ∀ {α : Type w'}, Formula L α → (α → N) → ℝ
  | _, rel R t, a => Structure.relMap R fun i => termRealize a (t i)
  | _, conn u φ, a => u fun i => (φ i).realize a
  | _, sup (β := β) φ, a => ⨆ b : β → N, φ.realize (Sum.elim a b)

/-- The formula that arises from `φ` if every free variable `i` is replaced by `g i`. -/
def Formula.relabel : ∀ {α : Type w'}, Formula L α → ∀ {γ : Type w''}, (α → γ) → Formula L γ
  | _, rel R t, _, g => rel R fun i => (t i).relabel g
  | _, conn u φ, _, g => conn u fun i => (φ i).relabel g
  | _, sup φ, _, g => sup (φ.relabel (Sum.map g id))

/-- Every formula is bounded. This is needed for the definition of the randomization. -/
public theorem Formula.exists_abs_realize_le [Nonempty N] (φ : Formula L α) :
    ∃ C : ℝ, ∀ a : α → N, |φ.realize a| ≤ C := by
  induction φ with
  | rel R t => obtain ⟨C, hC⟩ := Structure.bounded (N := N) R; exact ⟨C, fun a => hC _⟩
  | conn u φ ih =>
    choose C hC using ih
    have hK : IsCompact (univ.pi fun i => Icc (-C i) (C i)) :=
      isCompact_univ_pi fun i => isCompact_Icc
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn u.continuous.continuousOn
    exact ⟨D, fun a => hD _ fun i _ => abs_le.1 (hC i a)⟩
  | sup φ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, fun a => abs_le.2 ⟨?_, ciSup_le fun b => (abs_le.1 (hC _)).2⟩⟩
    obtain ⟨b⟩ : Nonempty (_ → N) := inferInstance
    exact (abs_le.1 (hC (Sum.elim a b))).1.trans
      (le_ciSup (f := fun b => φ.realize (Sum.elim a b))
        ⟨C, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hC _)).2⟩ b)

/-! ### Elementary maps and monster models -/

variable (L) {K : Type w'} [Structure L K]

/-- The map `j` is **elementary**: it preserves the values of all formulas. [BU, Definition 2.9] -/
def IsElementary (j : K → N) : Prop :=
  ∀ (n : ℕ) (φ : Formula L (Fin n)) (a : Fin n → K), φ.realize (j ∘ a) = φ.realize a

/-- The tuples `a` and `b` have the **same type** over the set `A`. -/
def SameType (A : Set N) {α : Type} (a b : α → N) : Prop :=
  ∀ φ : Formula L (α ⊕ A), φ.realize (Sum.elim a (↑)) = φ.realize (Sum.elim b (↑))

/-- The structure `N` is **`κ`-saturated**: every type in finitely many variables over a set `A` of
fewer than `κ` parameters is realized. The type is given by the values `q φ` of the formulas over
`A`; any finitely many of these values can be approximated in `N`. -/
def IsSaturated (κ : Cardinal.{w}) (N : Type w) [Structure L N] : Prop :=
  ∀ A : Set N, #A < κ → ∀ (n : ℕ) (q : Formula L (Fin n ⊕ A) → ℝ),
    (∀ (s : Finset (Formula L (Fin n ⊕ A))) (ε : ℝ), 0 < ε →
      ∃ a : Fin n → N, ∀ φ ∈ s, |φ.realize (Sum.elim a (↑)) - q φ| < ε) →
    ∃ a : Fin n → N, ∀ φ, φ.realize (Sum.elim a (↑)) = q φ

/-- The permutation `g` of `N` is an **automorphism**. -/
structure IsAutomorphism (g : Equiv.Perm N) : Prop where
  map_fun : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → N),
    g (Structure.funMap f a) = Structure.funMap f (g ∘ a)
  map_rel : ∀ {n : ℕ} (R : L.Relations n) (a : Fin n → N),
    Structure.relMap R (g ∘ a) = Structure.relMap R a

/-- The structure `N` is **strongly `κ`-homogeneous**: finite tuples with the same type over a set
`A` of fewer than `κ` elements are conjugate under an automorphism that fixes `A` pointwise. -/
def IsStronglyHomogeneous (κ : Cardinal.{w}) (N : Type w) [Structure L N] : Prop :=
  ∀ A : Set N, #A < κ → ∀ (n : ℕ) (b b' : Fin n → N), SameType L A b b' →
    ∃ g : Equiv.Perm N, IsAutomorphism L g ∧ (∀ a ∈ A, g a = a) ∧ g ∘ b = b'

/-- A **monster model** is a `κ`-saturated and strongly `κ`-homogeneous structure. [BU, Section 4.2;
there `κ` is also larger than all other sets that are considered] -/
structure IsMonster (κ : Cardinal.{w}) (N : Type w) [Structure L N] : Prop where
  isSaturated : IsSaturated L κ N
  isStronglyHomogeneous : IsStronglyHomogeneous L κ N

/-! ### Generically stable types -/

/-- A **global type** in the variables `x`: a complete type over the structure `N`, given by the
values of the formulas over `N`. Any finitely many of these values can be approximated in `N`. -/
structure GlobalType (L : Language.{u, v}) (N : Type w) [Structure L N] (x : Type) where
  val : Formula L (x ⊕ N) → ℝ
  finSat : ∀ (s : Finset (Formula L (x ⊕ N))) (ε : ℝ), 0 < ε →
    ∃ a : x → N, ∀ φ ∈ s, |φ.realize (Sum.elim a id) - val φ| < ε

variable {L} {x : Type}

namespace GlobalType

/-- The value of the formula `φ(x, c)` at the global type `p`. -/
def eval (p : GlobalType L N x) {η : Type w'} (φ : Formula L (x ⊕ η)) (c : η → N) : ℝ :=
  p.val (φ.relabel (Sum.map id c))

/-- The tuple `b` realizes the restriction of `p` to the set `B`. -/
def Realizes (p : GlobalType L N x) (B : Set N) (b : x → N) : Prop :=
  ∀ φ : Formula L (x ⊕ B), φ.realize (Sum.elim b (↑)) = p.eval φ (↑)

/-- The type `p` is **invariant** over `A`: for formulas `φ(x, y)` over `A`, the value of `φ(x, c)`
at `p` depends only on the type of `c` over `A`. -/
def IsInvariant (p : GlobalType L N x) (A : Set N) : Prop :=
  ∀ (n : ℕ) (φ : Formula L (x ⊕ (Fin n ⊕ A))) (c c' : Fin n → N), SameType L A c c' →
    p.eval φ (Sum.elim c (↑)) = p.eval φ (Sum.elim c' (↑))

/-- The sequence `a` is a **Morley sequence** in `p` over `A`: every `a i` realizes the restriction
of `p` to the set that consists of `A` and the entries of `a l` for all `l < i`. -/
def IsMorley (p : GlobalType L N x) (A : Set N) (a : ℕ → x → N) : Prop :=
  ∀ i, p.Realizes (A ∪ ⋃ l < i, range (a l)) (a i)

/-- The type `p` is **generically stable** over `A`: it is invariant over `A`, and the types of the
members of every Morley sequence in `p` over `A` converge to `p`. [GS, Definition 3.1] -/
def IsGenericallyStable (p : GlobalType L N x) (A : Set N) : Prop :=
  p.IsInvariant A ∧ ∀ a, p.IsMorley A a → ∀ φ : Formula L (x ⊕ N),
    Tendsto (fun i => φ.realize (Sum.elim (a i) id)) atTop (𝓝 (p.val φ))

/-- The topology on the space of the global types is the coarsest one for which the value of every
formula is a continuous function. -/
instance : TopologicalSpace (GlobalType L N x) := .induced val inferInstance

/-- The measurable sets of global types are the Borel sets. -/
instance : MeasurableSpace (GlobalType L N x) := borel _

end GlobalType

/-! ### Keisler measures -/

variable (L N x) in
/-- A **global Keisler measure**: a regular Borel probability measure on the space of the global
types. [RN, Definition 3.2] -/
structure KeislerMeasure where
  toMeasure : Measure (GlobalType L N x)
  isProbabilityMeasure : IsProbabilityMeasure toMeasure
  regular : toMeasure.Regular

namespace KeislerMeasure

variable (μ : KeislerMeasure L N x) {M : Set N}

/-- The number `μ(φ(x, c))`: the integral of the formula `φ(x, c)` with respect to `μ`. -/
noncomputable def eval {η : Type w'} (φ : Formula L (x ⊕ η)) (c : η → N) : ℝ :=
  ∫ p, p.eval φ c ∂μ.toMeasure

/-- The measure `μ` is **definable** over `M`: for every formula `φ(x, y)`, the function
`b ↦ μ(φ(x, b))` is a uniform limit of formulas over `M`. In a monster model, for small `M`, this
says that it is a continuous function of the type of `b` over `M`. [RN, Definition 1.4 (3)] -/
def IsDefinable (M : Set N) : Prop :=
  ∀ (m : ℕ) (φ : Formula L (x ⊕ Fin m)) (ε : ℝ), 0 < ε →
    ∃ θ : Formula L (Fin m ⊕ M), ∀ b : Fin m → N, |μ.eval φ b - θ.realize (Sum.elim b (↑))| ≤ ε

/-- The integral of a function `F` on the `x`-tuples from `N`: the infimum of the numbers `μ(ψ)` for
the formulas `ψ` over `N` with `F ≤ ψ`. In `IsFim` it is only used for uniform limits of formulas.
Then it is the usual integral of the continuous function on the space of types that `F` defines. -/
noncomputable def integral (F : (x → N) → ℝ) : ℝ :=
  sInf {r | ∃ ψ : Formula L (x ⊕ N), (∀ a, F a ≤ ψ.realize (Sum.elim a id)) ∧ r = μ.eval ψ id}

/-- The **Morley power** `μ⁽ⁿ⁾(x₁, …, xₙ)`, as a function on the functions `F(x₁, …, xₙ)`. The value
of `μ⁽ⁿ⁺¹⁾` at `F` is the value of `μ⁽ⁿ⁾` at the function that maps `(c₂, …, cₙ₊₁)` to the integral
of `F(x₁, c₂, …, cₙ₊₁)` with respect to `μ(x₁)`. [RN, Definition 1.7] -/
noncomputable def morleyPow : ∀ n : ℕ, ((Fin n → x → N) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n + 1, F => morleyPow n fun c => μ.integral fun a => F (Fin.cons a c)

/-- The error of the sample `a 0, …, a (n - 1)`: the supremum, over all tuples `b` from `N`, of the
distance between `μ(φ(x, b))` and the average of the values `φ(a i, b)`. [RN, Definition 3.5] -/
noncomputable def sampleError {m : ℕ} (φ : Formula L (x ⊕ Fin m)) (n : ℕ) (a : Fin n → x → N) : ℝ :=
  ⨆ b : Fin m → N, |(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b|

/-- The measure `μ` is a **frequency interpretation measure** over `M`: it is definable over `M`,
and for every formula the expected error of a sample of length `n` with respect to `μ⁽ⁿ⁾` tends to
zero. [RN, Lemma 3.6. By this lemma the usual definition, RN, Definition 3.3, is equivalent. It is
due to E. Hrushovski, A. Pillay and P. Simon, arXiv:1002.4763v1, Definition 2.7.] -/
structure IsFim (M : Set N) : Prop where
  isDefinable : μ.IsDefinable M
  tendsto : ∀ (m : ℕ) (φ : Formula L (x ⊕ Fin m)),
    Tendsto (fun n => μ.morleyPow n (μ.sampleError φ n)) atTop (𝓝 0)

end KeislerMeasure

/-! ### The randomization -/

/-- The language of the **randomization**. Its relation symbols are the formulas `φ` of `L` in the
variables `0, …, n - 1`. The formula `φ`, as a relation symbol, stands for `𝔼[φ]`. -/
def randomization (L : Language.{u, v}) : Language.{0, max u v 1} :=
  ⟨fun _ => Empty, fun n => Formula L (Fin n)⟩

/-- The set `U^Ω` of the **random elements** of `U`: the measurable maps with finitely many values
from the probability space `Ω` to `U`. -/
def RandomElement {Ω : Type w₁} [MeasurableSpace Ω] (_P : Measure Ω) (U : Type w) :
    Type (max w₁ w) :=
  SimpleFunc Ω U

variable {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω} {U : Type w} [Structure L U]

namespace RandomElement

/-- A random element is a function on `Ω`. -/
instance : FunLike (RandomElement P U) Ω U := inferInstanceAs (FunLike (SimpleFunc Ω U) Ω U)

variable (P) in
/-- The element `a` of `U`, regarded as a random element. -/
def const (a : U) : RandomElement P U := SimpleFunc.const Ω a

/-- The random elements of `U` form a structure, in which the value of `𝔼[φ]` at a tuple `c` is the
expected value of `φ(c(ω))`. [GS, Section 2. There the structure is completed, and it has a second
sort. This makes no difference here; see `formalization.yaml`] -/
noncomputable instance [Nonempty U] [IsProbabilityMeasure P] :
    Structure (randomization L) (RandomElement P U) where
  funMap f _ := f.elim
  relMap φ c := ∫ ω, Formula.realize φ (fun i => c i ω) ∂P
  bounded φ := by
    obtain ⟨C, hC⟩ := Formula.exists_abs_realize_le (N := U) φ
    refine ⟨C, fun c => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => Formula.realize (N := U) φ fun i => c i ω)
      (Filter.Eventually.of_forall fun ω => hC fun i => c i ω)
    simpa using this

end RandomElement

variable {β : Type*} [Finite β]

/-- The formula `𝔼[φ]` of the randomization, for a formula `φ` with finitely many variables. -/
noncomputable def Formula.expect (φ : Formula L β) : Formula (randomization L) β :=
  .rel (φ.relabel (Finite.equivFin β) : Formula L (Fin (Nat.card β)))
    fun i => .var ((Finite.equivFin β).symm i)

end ContinuousLogic

/-! ### Randomly generically stable measures -/

open ContinuousLogic

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] {x : Type}

/-- The probability space has **no atoms**: every event of positive probability contains an event
with a smaller positive probability. -/
def IsAtomless {Ω : Type w₁} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ A, MeasurableSet A → 0 < P A → ∃ B ⊆ A, MeasurableSet B ∧ 0 < P B ∧ P B < P A

/-- The set `M^Ω` of the random elements with values in `M`. -/
def randomElements {Ω : Type w₁} [MeasurableSpace Ω] (P : Measure Ω) (M : Set U) :
    Set (RandomElement P U) :=
  {f | ∀ ω, f ω ∈ M}

variable [Nonempty U]

/-- Let `j` be the embedding of `U^Ω` into an elementary extension `𝒞`. The type `p` over `𝒞`
**extends** the measure `μ`: for all formulas `φ(x, y)` and all tuples `b` from `U`, the value of
`𝔼[φ(x, b)]` at `p` is `μ(φ(x, b))`. [GS, Definition 2.3] -/
def Extends {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒞 : Type w₂} [Structure (randomization L) 𝒞] [Finite x] (j : RandomElement P U → 𝒞)
    (p : GlobalType (randomization L) 𝒞 x) (μ : KeislerMeasure L U x) : Prop :=
  ∀ (m : ℕ) (φ : Formula L (x ⊕ Fin m)) (b : Fin m → U),
    p.eval φ.expect (fun i => j (.const P (b i))) = μ.eval φ b

/-- The measure `μ` is **randomly generically stable** over `M`: there are an atomless probability
space `Ω`, a monster model `𝒞` of the randomization, which is an elementary extension of `U^Ω`, and
a global type over `𝒞` that extends `μ` and is generically stable over the small set `M^Ω`. [GS,
Definition 6.4. In K, Definition 3.1, `μ` is also assumed to be definable over `M`] -/
def IsRandomlyGenericallyStable [Finite x] (μ : KeislerMeasure L U x) (M : Set U) : Prop :=
  ∃ (Ω : Type w₁) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝒞 : Type w₂) (_ : Structure (randomization L) 𝒞) (_ : Nonempty 𝒞) (κ : Cardinal.{w₂})
    (j : RandomElement P U → 𝒞) (p : GlobalType (randomization L) 𝒞 x),
    IsAtomless P ∧ ℵ₀ ≤ κ ∧ IsMonster (randomization L) κ 𝒞 ∧ IsElementary (randomization L) j ∧
      #(j '' randomElements P M) < κ ∧ Extends j p μ ∧
        p.IsGenericallyStable (j '' randomElements P M)

/-- **Randomly generically stable measures are generically stable.** Let `U` be a monster model, and
let `M` be a small subset of `U`. If a global Keisler measure `μ` in finitely many variables is
randomly generically stable over `M`, then `μ` is definable over `M`, and it is a frequency
interpretation measure over `M`. -/
theorem rgs_implies_fim [Finite x] {κ : Cardinal.{w}} {M : Set U} {μ : KeislerMeasure L U x}
    (hU : IsMonster L κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (hμ : IsRandomlyGenericallyStable.{u, v, w, w₁, w₂} μ M) : μ.IsFim M := by
  sorry

end P0140
