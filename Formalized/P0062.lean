module

public import Formalized.Common.MorleySequence
public import Formalized.P0062.Root
import Formalized.Common.Monster.Construction
import Formalized.Common.Monster.Saturated
import Formalized.Common.NSOP1Reduct
import Formalized.P0062.NSOPOne
import Mathlib.Tactic.FinCases

/-!
# P0062: an NSOP₁ theory without the existence axiom

A theory satisfies the *existence axiom* if no complete type over a set `A` forks over `A`. All
simple theories satisfy it. J. Dobrowolski, B. Kim and N. Ramsey, *Independence over arbitrary sets
in NSOP₁ theories*, Ann. Pure Appl. Logic 173 (2022), 103058 (arXiv:1909.08368), study
Kim-independence over arbitrary sets in the NSOP₁ theories that satisfy this axiom, and ask in
Question 6.6:

*Does every NSOP₁ theory satisfy the existence axiom?*

The answer is no. This is a theorem of S. Mutchnik, *An NSOP₁ theory without the existence axiom*,
2024, arXiv:2407.13082 (https://arxiv.org/abs/2407.13082), Theorem 1.5.

## The notions in Lean

* A formula `φ(x; y)`, whose variables are divided into the tuples `x` and `y`, is a formula with
  the variables `α ⊕ β`. It is true for the tuples `a` and `b` if `φ.Realize (Sum.elim a b)` holds.
* `T.IsNSOP1`: no formula `φ(x; y)` has the property SOP₁ in a model of `T`.
* `L.TypeForks a B C`: the type of the tuple `a` over the set `B` forks over the set `C`. This means
  that it contains a formula which implies a disjunction of finitely many formulas each of which
  divides over `C`. The parameters of these formulas may lie in an elementary extension.
* `T.HasExistence`: the existence axiom. For every model `M` of `T`, every subset `A` of `M` and
  every finite tuple `a` from `M`, the type of `a` over `A` does not fork over `A`.

The definitions are in `Formalized.Common.Forking` and `Formalized.Common.MorleySequence`.

## Main results

* `P0062.answer`: it is not true that every complete NSOP₁ theory satisfies the existence axiom.
* `P0062.exists_isNSOP1_not_hasExistence`: there is a complete NSOP₁ theory in a countable language
  that does not satisfy it.
* `P0062.exists_isNSOP1_forall_typeForks`: in all models of the example, the type of every nonempty
  tuple over the empty set forks over the empty set.

## The example

Let `up : M → M` be a function. It gives a graph on `M`, whose edges are the pairs `{v, up v}` with
`up v ≠ v`. For every element `p` of `M` let an orientation of this graph be given in which at most
two edges leave a vertex. The ends of the edges that leave `v` in the orientation of `p` are
`out false p v` and `out true p v`. (An edge may also leave both of its ends, and values of `out`
that do not belong to edges play no role.) The class of these structures has a model completion,
`P0062.theory`. The example is the theory of the two functions `out` in the models of this theory,
`P0062.outTheory`. The function `up` is not a part of it.

*The types over the empty set fork.* Let `{v, w}` be an edge. In the orientation of `x` it leaves
`v` or `w`. So every `x` satisfies `θ(x; v, w) ∨ θ(x; w, v)`, where `θ(x; v, w)` says that the edge
leaves `v`, that is, `w = out i x v` for some `i`. Let `w` be a *root*, that is, `up w = w`. There
are infinitely many vertices `vᵢ` with `up vᵢ = w` such that all pairs `(w, vᵢ)` have the same type.
Since only two edges leave `w` in the orientation of `x`, the formula `θ(x; w, vᵢ)` divides over the
empty set. The other formula `θ(x; vᵢ, w)` divides as well, because `(vᵢ, w)` has the same type as
`(w, vᵢ)` in the language without `up`: if we put `up vᵢ = vᵢ` and `up w = vᵢ`, then `vᵢ` becomes
the root instead of `w`, but the graph and the orientations remain the same, and the new structure
is again a model of `P0062.theory`.

*The theory is NSOP₁.* This is true for `P0062.theory`, and NSOP₁ passes to reducts. The orientation
in which the edge `{v, up v}` leaves `v` for every `v` uses only one of the two edges that may leave
a vertex. So if the orientation of `p` is not prescribed at `v`, then it can be given by `up`. For
this reason the structures can be glued freely over common substructures.

## Relation to the source

The example is a variant of the one in the source. There the theory has two sorts: the vertices of a
graph without cycles whose edges have two colours, and points that stand for colourings of the
vertices with two colours. Around each vertex, at most one neighbour along an edge of the first
colour has the first colour, and at most two neighbours along edges of the second colour have the
second colour. The type of such a point over the empty set implies a disjunction of two formulas of
which one 2-divides and the other one 3-divides. Here the points choose orientations instead of
colourings, both formulas 3-divide, and there is only one sort. The source describes the types by
closed sets and proves NSOP₁ by a theorem of I. Kaplan and N. Ramsey on abstract independence
relations. Here the auxiliary function `up` gives quantifier elimination, and NSOP₁ is proved
directly from the definition.

* `Formalized.P0062.Structure`: graphs with an orientation for every point, and their language.
* `Formalized.P0062.Extension`: the model completion.
* `Formalized.P0062.NSOPOne`: gluing and NSOP₁.
* `Formalized.P0062.Root`: how to move a root.
* `Formalized.Common.PartialEmbedding`: model completions in finite languages by finite partial
  embeddings.
* `Formalized.Common.NSOP1Reduct`: NSOP₁ passes to reducts.
-/

@[expose] public noncomputable section

universe w w'

open Cardinal FirstOrder Language Structure Set

namespace P0062

/-! ### Two small graphs -/

/-- The graph with one edge, whose ends are `false` and `true`. The vertex `false` is the root. In
the orientation of `p` the edge leads to `p`. -/
def edge : Orientations Bool where
  up _ := false
  out _ p _ := p
  oriented := by decide

/-- The star with infinitely many edges, from the vertices `some i` to the vertex `none`, which is
the root. In the orientation of `p` every edge that contains `p` leads to `p`, and the other edges
lead to `none`. -/
def star : Orientations (Option ℕ) where
  up _ := none
  out _ p x := if x = none ∨ p = none ∨ p = x then p else none
  oriented p x := by
    rcases x with _ | i
    · exact .inl rfl
    · by_cases hp : p = some i
      · exact .inr (.inr ⟨false, by simp [hp]⟩)
      · exact .inr (.inl ⟨false, by rcases p with _ | j <;> simp_all⟩)

/-- The embedding of the single edge into the star. -/
def ray (i : ℕ) : Bool → Option ℕ := fun b => if b then some i else none

theorem partialOn_ray (i : ℕ) : edge.PartialOn star (ray i) univ where
  injOn := by
    rintro (_ | _) - (_ | _) - h <;> simp_all [ray]
  up v _ _ := rfl
  out b p _ v _ _ := by cases p <;> cases v <;> simp [edge, star, ray]

/-! ### The theory of the orientations -/

/-- The function symbols: two binary symbols. -/
inductive OutFunc : ℕ → Type
  | out (i : Bool) : OutFunc 2

/-- The language with two binary function symbols `out`. -/
def outLang : Language.{0, 0} := ⟨OutFunc, fun _ => Empty⟩

/-- The two function symbols. -/
abbrev outFunc (i : Bool) : outLang.Functions 2 := OutFunc.out i

instance : Countable outLang.Symbols := by
  have : Countable (Σ n, outLang.Functions n) :=
    Function.Surjective.countable (f := fun i : Bool => ⟨2, outFunc i⟩)
      (by rintro ⟨_, ⟨i⟩⟩; exact ⟨i, rfl⟩)
  have (n : ℕ) : IsEmpty (outLang.Relations n) := inferInstanceAs (IsEmpty Empty)
  exact inferInstanceAs (Countable ((Σ n, outLang.Functions n) ⊕ Σ n, outLang.Relations n))

/-- The language with the symbols `out` is a part of the language of the graphs with orientations.
-/
def outHom : outLang →ᴸ lang where
  onFunction := fun n f => match n, f with
    | _, .out i => Func.out i
  onRelation := fun _ r => r.elim

/-- **The example**: the theory of the functions `out` in the generic graphs with orientations. It
consists of all sentences about these two functions that follow from `P0062.theory`. -/
def outTheory : outLang.Theory := {σ | theory ⊨ᵇ outHom.onSentence σ}

namespace Orientations

variable {M α : Type} (F : Orientations M)

/-- The structure that consists of the two functions `out`. -/
@[instance_reducible]
def outStructure : outLang.Structure M where
  funMap := fun f => match f with
    | .out i => fun x => F.out i (x 0) (x 1)
  RelMap := fun r => r.elim

theorem isExpansionOn : letI := F.outStructure; letI := F.toStructure; outHom.IsExpansionOn M :=
  letI := F.outStructure
  letI := F.toStructure
  ⟨fun {n} f x => match n, f, x with | _, .out _, _ => rfl, fun r => r.elim⟩

/-- A formula about the functions `out` is true in the structure for `out` if and only if it is true
in the graph with orientations. -/
theorem realize_onFormula (φ : outLang.Formula α) (v : α → M) :
    F.Realize (outHom.onFormula φ) v ↔ letI := F.outStructure; φ.Realize v :=
  letI := F.outStructure
  letI := F.toStructure
  have := F.isExpansionOn
  outHom.realize_onFormula φ

end Orientations

theorem isComplete_theory : theory.IsComplete :=
  isModelCompletionOf_theory.isComplete_of_isEmpty
    ⟨Bool, edge.toStructure, inferInstance, edge.isOriented_toStructure⟩

/-- The example is the complete theory of the two functions `out` in any generic graph with
orientations. -/
theorem Orientations.IsGeneric.completeTheory_eq {M : Type} [Nonempty M] {F : Orientations M}
    (hF : F.IsGeneric) : (letI := F.outStructure; outLang.completeTheory M) = outTheory := by
  let _ := F.outStructure
  let _ := F.toStructure
  have := F.isExpansionOn
  have : M ⊨ theory := hF
  ext σ
  exact (outHom.realize_onSentence M σ).symm.trans (isComplete_theory.realize_sentence_iff _ M)

/-- **The example is NSOP₁**, because NSOP₁ passes to reducts. -/
theorem isNSOP1_outTheory : outTheory.IsNSOP1 := by
  obtain ⟨M, F, f, hF, -⟩ := edge.exists_isGeneric
  have : Nonempty M := ⟨f true⟩
  rw [← hF.completeTheory_eq]
  let _ := F.outStructure
  let _ := F.toStructure
  have := F.isExpansionOn
  have : M ⊨ theory := hF
  exact isNSOP1_theory.completeTheory_of_isExpansionOn outHom M

/-- The example is a complete theory. -/
theorem isComplete_outTheory : outTheory.IsComplete := by
  obtain ⟨M, F, f, hF, -⟩ := edge.exists_isGeneric
  have : Nonempty M := ⟨f true⟩
  rw [← hF.completeTheory_eq]
  let _ := F.outStructure
  exact completeTheory.isComplete outLang M

/-! ### The edges of a star -/

/-- **The two ends of an edge at a root have the same type**, as far as the functions `out` are
concerned: the edge can be reversed, because the root can be moved to its other end. -/
theorem realize_iff_comp_not {M : Type} [Nonempty M] {F : Orientations M} (hF : F.IsGeneric)
    {f : Bool → M} (hf : edge.PartialOn F f univ) (φ : outLang.Formula Bool) :
    letI := F.outStructure
    φ.Realize (f ∘ not) ↔ φ.Realize f := by
  have hv : F.up (f true) = f false := (hf.up true trivial trivial).symm
  have hw : F.up (f false) = f false := (hf.up false trivial trivial).symm
  have hf' : edge.PartialOn (F.moveRoot hv hw) (f ∘ not) univ := by
    refine ⟨((injOn_univ.1 hf.injOn).comp Bool.involutive_not.injective).injOn, fun v _ _ => ?_,
      fun i p _ v _ _ => hf.out i (!p) trivial (!v) trivial trivial⟩
    cases v
    exacts [(F.moveRoot_up_left hv hw).symm, (F.moveRoot_up_right hv hw).symm]
  exact ((F.moveRoot hv hw).realize_onFormula φ _).symm.trans
    (((hF.moveRoot hv hw).realize_iff hF hf' hf _).trans (F.realize_onFormula φ f))

/-- In some model of the example there are an element `w` and infinitely many elements `vᵢ` such
that all pairs `(w, vᵢ)` have the same type, and `(v₀, w)` has this type, too, and such that in each
orientation the edge between `v₀` and `w` leaves one of its ends. -/
theorem exists_star : ∃ (M : Type) (_ : outLang.Structure M) (_ : Nonempty M) (_ : M ⊨ outTheory)
    (w : M) (v : ℕ → M), Function.Injective v ∧
      (∀ i, outLang.SameType ![w, v i] ![w, v 0]) ∧ outLang.SameType ![v 0, w] ![w, v 0] ∧
      ∀ p : M, (∃ i, funMap (outFunc i) ![p, w] = v 0) ∨
        ∃ i, funMap (outFunc i) ![p, v 0] = w := by
  obtain ⟨M, F, g, hF, hg⟩ := star.exists_isGeneric
  have : Nonempty M := ⟨g none⟩
  have hinj : Function.Injective g := injOn_univ.1 hg.injOn
  have he (i : ℕ) : edge.PartialOn F (g ∘ ray i) univ := hg.comp (partialOn_ray i)
  let _ := F.outStructure
  have hM : M ⊨ outTheory := by
    rw [← hF.completeTheory_eq]
    infer_instance
  have pair (i : ℕ) : ![g none, g (some i)] = (g ∘ ray i) ∘ ![false, true] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine ⟨M, inferInstance, inferInstance, hM, g none, fun i => g (some i),
    hinj.comp (Option.some_injective ℕ), fun i => ?_, ?_, fun p => ?_⟩
  · rw [pair i, pair 0]
    refine SameType.comp (fun φ => ?_) _
    exact (F.realize_onFormula φ _).symm.trans
      ((hF.realize_iff hF (he i) (he 0) _).trans (F.realize_onFormula φ _))
  · have : ![g (some 0), g none] = ((g ∘ ray 0) ∘ not) ∘ ![false, true] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [this, pair 0]
    exact SameType.comp (realize_iff_comp_not hF (he 0)) _
  · have h : F.up (g (some 0)) = g none := (hg.up (some 0) trivial trivial).symm
    rcases F.oriented p (g (some 0)) with h' | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd (hinj (h.symm.trans h')) nofun
    · exact .inr ⟨i, hi.trans h⟩
    · exact .inl ⟨i, by rwa [h] at hi⟩

/-! ### Forking -/

/-- The formula `θ(x; y, z)`: one of the two values `out i x y` is `z`. In other words, the edge
between `y` and `z` leaves `y` in the orientation of `x`. Here `x` is one of the entries of a tuple
of variables. -/
def leaves {m : ℕ} (k : Fin m) : outLang.Formula (Fin m ⊕ Fin 2) :=
  Formula.iSup fun i =>
    ((outFunc i).apply₂ (.var (.inl k)) (.var (.inr 0))).equal (.var (.inr 1))

theorem realize_leaves {N : Type*} [outLang.Structure N] {m : ℕ} {k : Fin m} {a : Fin m → N}
    {d : Fin 2 → N} : (leaves k).Realize (Sum.elim a d) ↔
      ∃ i, funMap (outFunc i) ![a k, d 0] = d 1 := by
  simp [leaves, Formula.realize_iSup, Formula.realize_equal]

/-- The formula which says about `y` and `z` that `θ(x; y, z)` or `θ(x; z, y)` is true for every
element `x`. In other words, in every orientation the edge between `y` and `z` leaves one of its
ends. -/
def directed : outLang.Formula (Fin 2) := ((leaves (0 : Fin 1)).relabel (Sum.elim .inr .inl) ⊔
  (leaves (0 : Fin 1)).relabel (Sum.elim .inr (.inl ∘ ![1, 0]))).iAlls (Fin 1)

theorem realize_directed {N : Type*} [outLang.Structure N] {d : Fin 2 → N} :
    directed.Realize d ↔ ∀ x : Fin 1 → N, (∃ i, funMap (outFunc i) ![x 0, d 0] = d 1) ∨
      ∃ i, funMap (outFunc i) ![x 0, d 1] = d 0 := by
  simp only [directed, Formula.realize_iAlls, Formula.realize_sup, Formula.realize_relabel,
    Sum.comp_elim, Sum.elim_comp_inr, Sum.elim_comp_inl, ← Function.comp_assoc, realize_leaves]
  rfl

/-- **The formula `θ(x; y, z)` divides.** Let `vᵢ` be infinitely many elements such that all pairs
`(w, vᵢ)` have the same type. Then `θ(x; w, v₀)` divides over the empty set, because only two edges
leave `w` in the orientation of `x`. The same is true for all pairs with the type of `(w, v₀)`. -/
theorem divides_leaves {N : Type w} [outLang.Structure N] {w : N} {v : ℕ → N}
    (hv : Function.Injective v) (h : ∀ i, outLang.SameType ![w, v i] ![w, v 0]) {m : ℕ} (k : Fin m)
    {d : Fin 2 → N} (hd : outLang.SameType d ![w, v 0]) : (leaves k).Divides d (∅ : Set N) := by
  refine ⟨N, inferInstance, .refl _ N, 3, fun i => ![w, v i], fun i => ?_, fun s hs => ?_⟩
  · rw [image_empty, sameTypeOver_empty_iff]
    exact (h i).trans hd.symm
  · rintro ⟨a, ha⟩
    choose! i hi using fun l hl => realize_leaves.1 (ha l hl)
    obtain ⟨l, hl, l', hl', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := s)
      (t := Finset.univ) (f := i) (by simp [hs]) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    exact hne (hv ((hi l hl).symm.trans (heq ▸ hi l' hl')))

/-- Two models of a complete theory have a common elementary extension. -/
theorem exists_common_elementaryEmbedding {T : outLang.Theory} (hT : T.IsComplete) (M : Type w)
    [outLang.Structure M] [Nonempty M] [M ⊨ T] (S : Type) [outLang.Structure S] [Nonempty S]
    [S ⊨ T] : ∃ (N : Type w) (_ : outLang.Structure N),
      Nonempty (M ↪ₑ[outLang] N) ∧ Nonempty (S ↪ₑ[outLang] N) := by
  let κ : Cardinal.{w} := max ℵ₀ (Order.succ (lift.{w} #S))
  obtain ⟨N, _, ⟨e⟩, hN⟩ := exists_isMonster.{0, 0, w, 0} (L := outLang) M κ
  have : S ≅[outLang] N := by
    refine .trans ?_ e.elementarilyEquivalent
    exact (hT.eq_complete_theory S).symm.trans (hT.eq_complete_theory M)
  refine ⟨N, inferInstance, ⟨e⟩,
    hN.isSaturated.exists_elementaryEmbedding (le_max_left _ _) ?_ this⟩
  rw [lift_uzero]
  exact (Order.lt_succ _).trans_le (le_max_right _ _)

/-- **Every type over the empty set forks.** Let `a` be a nonempty finite tuple in a model of the
example. Then the type of `a` over the empty set forks over the empty set. -/
theorem typeForks_empty {M : Type w} [outLang.Structure M] [Nonempty M] [M ⊨ outTheory] {m : ℕ}
    (a : Fin m → M) (hm : 0 < m) : outLang.TypeForks a ∅ ∅ := by
  obtain ⟨S, _, _, _, w, v, hv, hvv, hvw, hcov⟩ := exists_star
  obtain ⟨N, _, ⟨e⟩, ⟨f⟩⟩ := exists_common_elementaryEmbedding isComplete_outTheory M S
  have hf (x y : S) : f ∘ ![x, y] = ![f x, f y] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hvv' (i : ℕ) : outLang.SameType ![f w, f (v i)] ![f w, f (v 0)] := by
    rw [← hf, ← hf]
    exact ((f.sameType _).symm.trans (hvv i)).trans (f.sameType _)
  have hvw' : outLang.SameType ![f (v 0), f w] ![f w, f (v 0)] := by
    rw [← hf, ← hf]
    exact ((f.sameType _).symm.trans hvw).trans (f.sameType _)
  have hcov' := realize_directed.1
    ((f.map_formula directed ![w, v 0]).2 (realize_directed.2 fun x => hcov (x 0)))
  refine ⟨0, ⊤, Fin.elim0, fun i => i.elim0, by simp, N, inferInstance, e, 2, fun _ => 2,
    fun _ => leaves ⟨0, hm⟩, ![(![f w, f (v 0)]), (![f (v 0), f w])], fun l => ?_, fun x _ => ?_⟩
  · rw [image_empty]
    have hinj : Function.Injective fun i => f (v i) := f.injective.comp hv
    fin_cases l
    exacts [divides_leaves hinj hvv' _ (.refl _), divides_leaves hinj hvv' _ hvw']
  · rcases hcov' fun _ => x ⟨0, hm⟩ with h | h
    exacts [⟨0, realize_leaves.2 h⟩, ⟨1, realize_leaves.2 h⟩]

/-- The example does not satisfy the existence axiom. -/
theorem not_hasExistence_outTheory : ¬ outTheory.HasExistence := by
  intro h
  obtain ⟨M, _, _, _, w, -⟩ := exists_star
  exact h M ∅ 1 (fun _ => w) (typeForks_empty _ one_pos)

/-! ### The answer -/

/-- **There is an NSOP₁ theory without the existence axiom** (S. Mutchnik, Theorem 1.5). It is a
complete theory in a countable language. -/
theorem exists_isNSOP1_not_hasExistence :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧
      ¬ T.HasExistence :=
  ⟨outLang, outTheory, mk_le_aleph0, isComplete_outTheory, isNSOP1_outTheory,
    not_hasExistence_outTheory⟩

/-- **The answer.** It is not true that every complete NSOP₁ theory satisfies the existence axiom.
-/
theorem answer : ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNSOP1 →
    T.HasExistence := fun h =>
  not_hasExistence_outTheory (h _ _ isComplete_outTheory isNSOP1_outTheory)

/-- **An NSOP₁ theory in which all types over the empty set fork.** There is a complete NSOP₁ theory
in a countable language such that in all its models the type of every nonempty finite tuple over the
empty set forks over the empty set. -/
theorem exists_isNSOP1_forall_typeForks :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧
      ∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M), 0 < m →
        L.TypeForks a ∅ ∅ :=
  ⟨outLang, outTheory, mk_le_aleph0, isComplete_outTheory, isNSOP1_outTheory,
    fun _ _ _ _ _ a hm => typeForks_empty a hm⟩

end P0062
