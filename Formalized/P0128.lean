module

public import Formalized.Common.SimpleNSOP
public import Formalized.P0128.Forking
public import Formalized.P0128.TwoForms

/-!
# P0128: a finitely axiomatizable countably categorical simple theory

A complete theory in a countable language is *countably categorical* if it has an infinite model and
if all its countably infinite models are isomorphic. It is *finitely axiomatizable* if it consists
of the consequences of finitely many sentences, or equivalently of one sentence. D. Lippel wrote in
2005 that the answer to the following question was not known (*Finitely axiomatizable ω-categorical
theories and the Mazoyer hypothesis*, J. Symb. Log. 70 (2005), 460–472, abstract):

*Is there a finitely axiomatizable, countably categorical, complete theory that is simple?*

A positive answer refutes the following conjecture of D. Macpherson (*Finite axiomatizability and
theories with trivial algebraic closure*, Notre Dame J. Form. Log. 32 (1991), 188–192, Conjecture
1.1; see also *A survey of homogeneous structures*, Discrete Math. 311 (2011), 1599–1634, Conjecture
6.4.4), because simple theories do not have the strict order property:

*Every finitely axiomatizable, countably categorical theory has the strict order property.*

The answer to the question is yes (`P0128.main`), and so the conjecture is false
(`P0128.not_conjecture`). Let `p` be a prime and let `n ≥ 2`. The models of the example are the
vector spaces `V ≠ 0` over the field with `p` elements with `n` alternating bilinear forms
`B₁, …, Bₙ` that satisfy one more axiom:

(S) for all vectors `a₁, …, aₙ`, not all zero, there is a vector `x` with
`B₁(x, a₁) + ⋯ + Bₙ(x, aₙ) ≠ 0`.

For `p = n = 2` the theory is axiomatized by the twelve short sentences `P0128.twelveAxioms`.

The paper on P0128 is *Finitely axiomatizable ω-categorical supersimple theories from alternating
forms*, anonymath:JMVPDMB1VR2Bv1, https://anonymath.ai/papers/JMVPDMB1VR2B. All numbers of
statements, here and in the other files on P0128, are those of this version. The main theorem of the
paper, 1.4, is about vector spaces over an arbitrary finite field with `n` alternating forms and `m`
linear functionals. This file has the case `m = 0`, `n ≥ 2`, for the fields with a prime number of
elements.

## The notions in Lean

* Languages, structures, formulas and theories are those of Mathlib. `M ⊨ φ` means that the sentence
  `φ` is true in the structure `M`. The theory that is axiomatized by `φ` is the set `{φ}`.
* A formula `χ(x; y)`, whose variables are divided into the tuples `x` and `y`, is a formula with
  the variables `Fin m ⊕ Fin n`. It is true for the tuples `a` and `b` if
  `χ.Realize (Sum.elim a b)` holds.
* The theorem `P0128.main` uses no definitions from this library. A theory is *complete* if every
  sentence or its negation follows from it. It is *simple* if no formula `χ(x; y)` has the tree
  property. The *tree property* means that there are a number `k` and tuples `bₛ` in a model, for
  all finite sequences `s` of natural numbers, such that no tuple satisfies `k` of the formulas
  `χ(x; bₛᵢ)`, where `si` runs through the successors of one sequence `s`, but for every `s` some
  tuple satisfies `χ(x; bₜ)` for all nonempty initial segments `t` of `s`. (Here `s ++ [i]` is the
  sequence `si`, and `t <+: s` means that `t` is an initial segment of `s`.) A theory has the
  *strict order property* if there is a partial order with an infinite chain on the set of all
  `r`-tuples of a model, for some `r`, that is definable, possibly with parameters. The models in
  the theorem lie in the universe `Type`. By the Löwenheim–Skolem theorem this is no restriction.
* The other theorems use the names of the library for these notions, `Theory.IsSimple`,
  `Theory.IsSupersimple`, `Theory.IsNSOP`, `Theory.IsNIP`, `Theory.IsStable`, `TypeForks` and
  `SURankGE`. The definitions are in `Formalized.Common.Forking`, `Formalized.Common.Supersimple`,
  `Formalized.Common.StrictOrder`, `Formalized.Common.IndependenceProperty` and
  `Formalized.Vendor.PaperLib.ModelTheory.Stability`. Tuples and sets of parameters lie in an
  arbitrary model, and new tuples may be taken from an elementary extension.

## Main results

* `P0128.main`: the answer to the question of Lippel. The example does not have the strict order
  property, and it has quantifier elimination.
* `P0128.not_conjecture`: the conjecture of Macpherson is false.
* `P0128.realize_axiomSentence_iff_forms`: the models of the axiom for `p` and `n`.
  `P0128.model_twelveAxioms_iff`: for `p = n = 2` the twelve sentences are equivalent to this axiom.
* `P0128.properties_theory`: Theorem 1.4 of the paper for `m = 0`, all `n ≥ 2` and the fields with a
  prime number `p` of elements, with Proposition 3.2 and Corollary 3.3. The theory is complete and
  countably categorical, all its models are infinite, and it has quantifier elimination. It is
  supersimple of SU-rank one and one-based. It has the independence property, and so it is not
  stable.
* `P0128.typeForks_iff`: forking is linear dependence (Proposition 4.3 of the paper).

## The proof

By linear duality, (S) implies that the values of the forms between a new vector `x` and the vectors
of a finite subspace can be prescribed arbitrarily, however large the dimension of the subspace is.
It also implies that the space is infinite, because otherwise the space of all families
`(a₁, …, aₙ)` would have a larger dimension than the dual space of `V`, into which it embeds. So one
axiom is equivalent to infinitely many extension axioms. Everything else follows from these.

* `Formalized.P0128.Forms`: spaces with forms, and the consequences of (S). That one axiom is
  equivalent to infinitely many is `P0128.Forms.separates_tfae` (Lemma 2.1 of the paper).
* `Formalized.P0128.Existence`: every space with forms is a subspace of a space with (S).
* `Formalized.P0128.Copies`: the linear algebra for the proof that the theory is simple.
* `Formalized.P0128.Language`, `Formalized.P0128.TwoForms`: the language, the axioms, their models,
  and the twelve sentences for `p = n = 2`.
* `Formalized.P0128.Theory`: the existence of models, quantifier elimination, completeness,
  categoricity, and the independence property.
* `Formalized.P0128.Simple`: no formula has the tree property.
* `Formalized.P0128.Forking`: the algebraic closure, forking, the SU-rank, and one-basedness.
* `Formalized.Common.SimpleNSOP`: simple theories do not have the strict order property.

The proof differs from the paper in the following points.

* The paper writes down one space with (S), with an explicit basis (Lemma 3.1). Here the same
  construction starts with an arbitrary space with forms, and so every such space is a subspace of a
  space with (S).
* The paper shows with a back-and-forth argument that countable models are isomorphic (Proposition
  3.2). Here the argument shows that isometric tuples have the same type. So there are only finitely
  many types of `k`-tuples for every `k`, and the isomorphism is given by the theorem of Engeler,
  Ryll-Nardzewski and Svenonius.
* The paper shows that linear independence has a list of properties. By a theorem of Kim and Pillay
  it follows that the theory is simple, and that independence in the sense of forking is linear
  independence (Fact 4.1 and Proposition 4.3). Here this theorem is not used. A counting argument
  that is not in the paper (`P0128.exists_retraction`) shows directly that no formula has the tree
  property, in any model, and a second use of it describes forking.
* The SU-rank is determined for all finite tuples: it is the dimension (`P0128.suRankGE_iff`).
* The paper defines one-based theories with the algebraic closures in `M^eq`. It proves a criterion
  for them, by which any two sets `X` and `Y` of elements of `M` have to be independent over some
  subset of `acl X ∩ acl Y` (Section 4.1). Here only this condition is formulated and proved, for
  the set `acl X ∩ acl Y` itself.
* The paper cites the theorem that simple theories do not have the strict order property, and here
  it is proved.

The other theorems of the paper are proved in files that are not imported here.

* `Formalized.P0128.Graph`: Theorem 1.2, on a graph on the finite sets.
* `Formalized.P0128.GroupsTheory`, `Formalized.P0128.GroupsForking`: Theorem 1.3, on central
  products of groups of order `p³`.
* `Formalized.P0128.Pseudofinite`: Theorem 1.4 for all finite fields, all `n` and all `m`.
* `Formalized.P0128.Baudisch`, `Formalized.P0128.BaudischConstants`: Corollary 1.5, on the nilpotent
  groups of Baudisch, without and with names for the constants.
* `Formalized.P0128.LimitsTwoSorts`: Theorem 7.1, on forms in more variables.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal

universe u v

namespace P0128

/-! ### The question of Lippel and the conjecture of Macpherson -/

/-- **Theorem.** There are a finite language `L` and a sentence `φ` with the following properties.

1. The sentence `φ` has a model, and all its models are infinite.
2. Any two countable models of `φ` are isomorphic.
3. The theory that is axiomatized by `φ` is complete.
4. It is simple: no formula `χ(x; y)` has the tree property in a model of `φ`.
5. It does not have the strict order property: in a model of `φ`, a partial order on the set of all
   `r`-tuples that is definable, possibly with parameters, has only finite chains.
6. It has quantifier elimination.

So the answer to the question of Lippel is yes. The example is the theory of all vector spaces
`V ≠ 0` over the field with two elements with two alternating bilinear forms `B₁` and `B₂` such that
for all `(a, b) ≠ (0, 0)` there is an `x` with `B₁(x, a) ≠ B₂(x, b)`. -/
theorem main : ∃ (L : Language.{0, 0}) (φ : L.Sentence), Finite L.Symbols ∧
    -- 1.
    (∃ (M : Type) (_ : L.Structure M), M ⊨ φ) ∧
    (∀ (M : Type) [L.Structure M], M ⊨ φ → Infinite M) ∧
    -- 2.
    (∀ (M N : Type) [L.Structure M] [L.Structure N] [Countable M] [Countable N],
      M ⊨ φ → N ⊨ φ → Nonempty (M ≃[L] N)) ∧
    -- 3.
    (∀ ψ : L.Sentence, (∀ (M : Type) [L.Structure M], M ⊨ φ → M ⊨ ψ) ∨
      ∀ (M : Type) [L.Structure M], M ⊨ φ → ¬ M ⊨ ψ) ∧
    -- 4.
    (∀ (M : Type) [L.Structure M], M ⊨ φ → ∀ (m n : ℕ) (χ : L.Formula (Fin m ⊕ Fin n)),
      ¬ ∃ (k : ℕ) (b : List ℕ → Fin n → M),
        (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
          ¬ ∃ a : Fin m → M, ∀ i ∈ I, χ.Realize (Sum.elim a (b (s ++ [i])))) ∧
        ∀ s : List ℕ, ∃ a : Fin m → M, ∀ t, t <+: s → t ≠ [] → χ.Realize (Sum.elim a (b t))) ∧
    -- 5.
    (∀ (M : Type) [L.Structure M], M ⊨ φ → ∀ (r : ℕ) (R : (Fin r → M) → (Fin r → M) → Prop),
      (∀ x, R x x) → (∀ x y z, R x y → R y z → R x z) → (∀ x y, R x y → R y x → x = y) →
      (Set.univ : Set M).Definable L {x : Fin r ⊕ Fin r → M | R (x ∘ Sum.inl) (x ∘ Sum.inr)} →
      ∀ C : Set (Fin r → M), IsChain R C → C.Finite) ∧
    -- 6.
    ∀ (m : ℕ) (χ : L.Formula (Fin m)), ∃ χ' : L.Formula (Fin m), χ'.IsQF ∧
      ∀ (M : Type) [L.Structure M], M ⊨ φ → ∀ a : Fin m → M, χ.Realize a ↔ χ'.Realize a := by
  have h2 : 2 ≤ 2 := le_rfl
  have hT {M : Type} [(lang 2).Structure M] : M ⊨ axiomSentence 2 2 → M ⊨ theory 2 2 :=
    Theory.model_singleton_iff.2
  refine ⟨lang 2, axiomSentence 2 2, inferInstance, ?_, fun M _ hM => infinite_of_model h2 (hT hM),
    fun M N _ _ _ _ hM hN => nonempty_equiv h2 (hT hM) (hT hN), fun ψ => ?_,
    fun M _ hM m n χ => not_hasTreePropertyIn h2 (hT hM) χ,
    fun M _ hM r R h₁ h₂ h₃ hR C hC => ?_, fun m χ => ?_⟩
  · obtain ⟨M, _, _, _, hM⟩ := exists_model 2 2
    exact ⟨M, inferInstance, Theory.model_singleton_iff.1 hM⟩
  · refine ((isComplete_theory (p := 2) h2).2 ψ).imp (fun h M _ hM => ?_) fun h M _ hM => ?_
    · have := hT hM
      have := infinite_of_model h2 (hT hM)
      exact h.realize_sentence M
    · have := hT hM
      have := infinite_of_model h2 (hT hM)
      exact (Sentence.realize_not M).1 (h.realize_sentence M)
  · have := hT hM
    have := infinite_of_model h2 (hT hM)
    exact (isSimple_theory (p := 2) h2).finite_of_isChain h₁ h₂ h₃ hR hC
  · obtain ⟨χ', hχ', h⟩ :=
      ((hasQuantifierElimination_theory.{0} (p := 2) h2).isQFEquivalent χ).exists_representative
    refine ⟨χ', hχ', fun M _ hM a => ?_⟩
    have := hT hM
    have := infinite_of_model h2 (hT hM)
    exact h.realize_iff

/-- **The question of Lippel** in the notions of the library: there is a theory with finitely many
axioms in a countable language that has an infinite model and is complete, countably categorical and
simple. -/
theorem question : ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.Finite ∧
    T.IsComplete ∧ (∃ M : Theory.ModelType.{0, 0, 0} T, Infinite M) ∧
    Cardinal.aleph0.{0}.Categorical T ∧ T.IsSimple := by
  obtain ⟨M, _, _, _, hM⟩ := exists_model 2 2
  exact ⟨lang 2, theory 2 2, Finite.to_countable, Set.finite_singleton _,
    isComplete_theory le_rfl, ⟨.of (theory 2 2) M, infinite_of_model le_rfl hM⟩,
    categorical_theory le_rfl, isSimple_theory le_rfl⟩

/-- **The conjecture of Macpherson is false**: it is not true that every complete, countably
categorical theory with finitely many axioms in a countable language has the strict order property.
Here a theory has the strict order property if there is a definable partial order with an infinite
chain on the set of all `r`-tuples of a model, for some `r`. The order may be definable with
parameters. -/
theorem not_conjecture : ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols →
    T.Finite → T.IsComplete → (∃ M : Theory.ModelType.{0, 0, 0} T, Infinite M) →
    Cardinal.aleph0.{0}.Categorical T →
    ∃ (M : Type) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (r : ℕ)
      (R : (Fin r → M) → (Fin r → M) → Prop),
      (∀ x, R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y → R y x → x = y) ∧
      (Set.univ : Set M).Definable L {x : Fin r ⊕ Fin r → M | R (x ∘ Sum.inl) (x ∘ Sum.inr)} ∧
      ∃ C : Set (Fin r → M), IsChain R C ∧ C.Infinite := by
  intro h
  obtain ⟨L, T, h₁, h₂, h₃, h₄, h₅, hT⟩ := question
  obtain ⟨M, _, _, _, r, R, hR₁, hR₂, hR₃, hR, C, hC, hC'⟩ := h L T h₁ h₂ h₃ h₄ h₅
  exact hC' (hT.finite_of_isChain hR₁ hR₂ hR₃ hR hC)

/-! ### The theorem for all primes and all numbers of forms -/

/-- **The models of the axiom.** A structure `M` with the symbols `0`, `+`, `R₁, …, Rₙ` satisfies
the sentence `P0128.axiomSentence p n` if and only if it is a vector space over the field with `p`
elements with alternating bilinear forms `B₁, …, Bₙ` such that `Rᵢ(x, y)` means `Bᵢ(x, y) = 1`, the
space is not zero, and it satisfies (S). -/
theorem realize_axiomSentence_iff_forms {p n : ℕ} [Fact p.Prime] {M : Type u}
    [(lang n).Structure M] : M ⊨ axiomSentence p n ↔
      ∃ (_ : AddCommGroup M) (_ : Module (ZMod p) M) (B : Fin n → LinearMap.BilinForm (ZMod p) M),
        Structure.funMap (zeroSymb (n := n)) ![] = (0 : M) ∧
        (∀ x y : M, Structure.funMap (addSymb (n := n)) ![x, y] = x + y) ∧
        (∀ i (x y : M), Structure.RelMap (formSymb i) ![x, y] ↔ B i x y = 1) ∧
        (∃ x : M, x ≠ 0) ∧ (∀ i, (B i).IsAlt) ∧
        ∀ a : Fin n → M, a ≠ 0 → ∃ x, ∑ i, B i x (a i) ≠ 0 := by
  rw [realize_axiomSentence_iff]
  constructor
  · rintro ⟨_, _, F, hF, _, hS⟩
    exact ⟨_, _, F.B, hF.funMap_zero _, fun x y => hF.funMap_add _, fun i x y => hF.relMap_form i _,
      exists_ne 0, F.alt, hS⟩
  · rintro ⟨_, _, B, h₀, h₁, h₂, ⟨x, hx⟩, hB, hS⟩
    have eta : ∀ y : Fin 2 → M, y = ![y 0, y 1] := fun y =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine ⟨_, _, ⟨B, hB⟩, ⟨fun y => ?_, fun y => ?_, fun i y => ?_⟩, ⟨x, 0, hx⟩, hS⟩
    · rw [Subsingleton.elim y ![], h₀]
    · rw [eta y]
      exact h₁ _ _
    · rw [eta y]
      exact h₂ i _ _

/-- **The main theorem of the paper for `m = 0` and `n ≥ 2`**, over the fields with a prime number
of elements (Theorem 1.4, with Proposition 3.2 and Corollary 3.3). Let `p` be a prime and let
`n ≥ 2`. The theory of all vector spaces `V ≠ 0` over the field with `p` elements with `n`
alternating bilinear forms that satisfy (S) has one axiom in a finite language, and it has the
following properties.

1. It is complete and countably categorical, it has a model, all its models are infinite, and it has
   quantifier elimination.
2. It is supersimple. The type of a single element `a` over a set `C` has SU-rank at most `1`, and
   it has SU-rank `0` if and only if `a` is algebraic over `C`. The theory is one-based: for all
   sets `A` and `B` in a model, the type of a finite tuple from `acl A` over `acl B` does not fork
   over `acl A ∩ acl B`.
3. It has the independence property, and it is not stable. -/
theorem properties_theory (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    Finite (lang n).Symbols ∧ theory p n = {axiomSentence p n} ∧
    -- 1.
    (theory p n).IsComplete ∧ Cardinal.aleph0.{0}.Categorical (theory p n) ∧
    (∃ (M : Type) (_ : (lang n).Structure M), M ⊨ theory p n) ∧
    (∀ (M : Type u) [(lang n).Structure M], M ⊨ theory p n → Infinite M) ∧
    Theory.HasQuantifierElimination.{v} (theory p n) ∧
    -- 2.
    (theory p n).IsSupersimple ∧
    (∀ (M : Type) [(lang n).Structure M], M ⊨ theory p n → ∀ (a : M) (C : Set M),
      ¬ (lang n).SURankGE 2 (fun _ : Fin 1 => a) C ∧
        ((lang n).SURankGE 1 (fun _ : Fin 1 => a) C ↔ a ∉ (lang n).acl M C)) ∧
    (∀ (M : Type u) [(lang n).Structure M], M ⊨ theory p n → ∀ (A B : Set M) (m : ℕ)
      (a : Fin m → M), (∀ i, a i ∈ (lang n).acl M A) →
        ¬ (lang n).TypeForks a ((lang n).acl M B) ((lang n).acl M A ∩ (lang n).acl M B)) ∧
    -- 3.
    ¬ (theory p n).IsNIP ∧ ¬ (theory p n).IsStable := by
  refine ⟨inferInstance, rfl, isComplete_theory hn, categorical_theory hn, ?_,
    fun M _ => infinite_of_model hn, hasQuantifierElimination_theory hn, isSupersimple_theory hn,
    fun M _ hM a C => ⟨not_suRankGE hn hM _ C, suRankGE_one_iff hn hM a C⟩,
    fun M _ hM A B m a ha => not_typeForks_inter hn hM A B a ha, not_isNIP_theory hn,
    not_isStable_theory hn⟩
  obtain ⟨M, h, -, -, hM⟩ := exists_model p n
  exact ⟨M, h, hM⟩

/-- For all primes `p` and all `n ≥ 2` the theory does not have the strict order property. -/
theorem isNSOP_theory (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) : (theory p n).IsNSOP :=
  (isSimple_theory hn).isNSOP

end P0128
