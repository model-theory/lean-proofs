module

public import Mathlib.ModelTheory.Graph
public import Formalized.Common.SimpleNSOP
public import Formalized.P0128.Parity
public import Formalized.P0128.SpacesForking
import Mathlib.Algebra.Module.ZMod

/-!
# P0128: the graph of the finite sets with odd intersections

Let `S` be an infinite set. We consider the graph whose vertices are the finite subsets of `S`; two
different sets `X` and `Y` are joined by an edge if the number of elements of `X ∩ Y` is odd
(`P0128.parityGraph`). It is a structure in the language of graphs, which has one binary relation
symbol. The theory of this graph is finitely axiomatizable, countably categorical, and supersimple
of SU-rank one.

* `P0128.main_graph`: finitely many sentences axiomatize the theory of the graph, all their models
  are infinite, any two countable models are isomorphic, no formula has the tree property, and no
  definable partial order on tuples has an infinite chain. The statement uses only definitions of
  Mathlib and the graph `P0128.parityGraph`.
* `P0128.properties_graphAxioms`: the same in the notions of the library. Moreover, the theory is
  supersimple of SU-rank one and one-based.

## The proof

In contrast to the relation `R(X, Y)` of `Formalized.P0128.Parity`, the graph does not say directly
whether the number of elements of `X` itself is odd. But this is definable in the graph.

* `P0128.GraphOdd`, `P0128.oddFormula`: the definition of `R(x, y)` in the graph. If `x ≠ y`, then
  `R(x, y)` means that `x` and `y` are joined. Now let `x = y`, and write `b(x, y)` for the parity
  of `x ∩ y`. If `x` is the symmetric difference of `u` and `w`, then `b(x, x) = b(x, u) + b(x, w)`.
  The right side can be seen in the graph if `u` and `w` are different from `x`. That `x` is the
  symmetric difference of `u` and `w` can be seen, too: every other vertex `s` is joined to `x` if
  and only if it is joined to exactly one of `u` and `w`.
* `P0128.toGraph`: the translation of formulas that replaces `R(x, y)` by this definition.
* `P0128.graphAxioms`: finitely many axioms. They say that the structure is a graph, and that the
  relation that is defined in this way satisfies the three sentences `P0128.parityAxioms`.
* `P0128.model_graphAxioms_iff`: a nonempty structure is a model of these axioms if and only if it
  is the graph that belongs to a space over the field with two elements with an alternating form and
  a functional that satisfy (S).
* `P0128.isSpaceTheory_graphAxioms`: two finite tuples in two models satisfy the same formulas if
  and only if they are isometric. So the results of `Formalized.P0128.Spaces` and
  `Formalized.P0128.SpacesForking` apply.
-/

@[expose] public section

namespace P0128

open FirstOrder Language Structure

universe u w

/-! ### The graph -/

/-- **The graph of the finite subsets of `S`**: two different sets `X` and `Y` are joined if the
number of elements of `X ∩ Y` is odd. -/
def parityGraph (S : Type*) [DecidableEq S] : SimpleGraph (Finset S) where
  Adj X Y := X ≠ Y ∧ Odd (X ∩ Y).card
  symm := ⟨fun X Y h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph as a structure in the language of graphs. -/
instance finsetGraphStructure (S : Type*) [DecidableEq S] : Language.graph.Structure (Finset S) :=
  (parityGraph S).structure

section Definition

variable {M : Type*} [Language.graph.Structure M]

/-- The elements `x` and `y` are joined by an edge. -/
def Joined (x y : M) : Prop := RelMap adj ![x, y]

private theorem relMap_adj_iff (x : Fin 2 → M) : RelMap adj x ↔ Joined (x 0) (x 1) :=
  iff_of_eq (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

theorem finset_joined_iff {S : Type*} [DecidableEq S] (X Y : Finset S) :
    Joined X Y ↔ X ≠ Y ∧ Odd (X ∩ Y).card := Iff.rfl

/-- **The definition of `R(x, y)` in the graph.** Either `x` and `y` are joined, or `x = y`, and
there are two different elements `u` and `w`, both different from `x`, such that `x` is joined to
exactly one of them, and such that every element `s` different from `x`, `u` and `w` is joined to
`x` if and only if it is joined to exactly one of `u` and `w`. -/
def GraphOdd (x y : M) : Prop :=
  Joined x y ∨ x = y ∧ ∃ u w : M, x ≠ u ∧ x ≠ w ∧ u ≠ w ∧ ¬ (Joined x u ↔ Joined x w) ∧
    ∀ s, s ≠ x → s ≠ u → s ≠ w → (Joined s x ↔ ¬ (Joined s u ↔ Joined s w))

/-- The formula "`s` and `t` are joined". -/
def edge {α : Type*} {k : ℕ} (s t : Language.graph.Term (α ⊕ Fin k)) :
    Language.graph.BoundedFormula α k :=
  adj.boundedFormula₂ s t

theorem realize_edge {α : Type*} {k : ℕ} (s t : Language.graph.Term (α ⊕ Fin k)) (v : α → M)
    (xs : Fin k → M) : (edge s t).Realize v xs ↔
      Joined (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂

local notation "x₀" => (Term.var (Sum.inl 0))
local notation "y₀" => (Term.var (Sum.inl 1))

/-- The formula for `P0128.GraphOdd`. Its free variables are `x` and `y`, and the bound variables
`0`, `1` and `2` are `u`, `w` and `s`. -/
def oddFormula : Language.graph.Formula (Fin 2) :=
  edge x₀ y₀ ⊔ ((x₀ =' y₀) ⊓ ∃' ∃' (∼(x₀ =' &0) ⊓ (∼(x₀ =' &1) ⊓ (∼(&0 =' &1) ⊓
    (∼(edge x₀ &0 ⇔ edge x₀ &1) ⊓ ∀' (∼(&2 =' x₀) ⟹ ∼(&2 =' &0) ⟹ ∼(&2 =' &1) ⟹
      (edge &2 x₀ ⇔ ∼(edge &2 &0 ⇔ edge &2 &1))))))))

theorem realize_oddFormula_graph (v : Fin 2 → M) :
    oddFormula.Realize v ↔ GraphOdd (v 0) (v 1) := by
  simp only [oddFormula, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_edge]
  exact Iff.rfl

end Definition

/-! ### The translation -/

/-- A term of the language `P0128.parityLang` is a variable. -/
def termVar {α : Type*} : parityLang.Term α → α
  | .var a => a
  | .func f _ => f.elim

/-- **The translation of formulas**: `R(x, y)` is replaced by the formula `P0128.oddFormula` of the
language of graphs. -/
def toGraph {α : Type*} : ∀ {k : ℕ}, parityLang.BoundedFormula α k →
    Language.graph.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal s t => .equal (.var (termVar s)) (.var (termVar t))
  | _, .rel r ts => match r, ts with
    | .odd, ts => BoundedFormula.relabel ![termVar (ts 0), termVar (ts 1)] oddFormula
  | _, .imp φ ψ => .imp (toGraph φ) (toGraph ψ)
  | _, .all φ => .all (toGraph φ)

/-- If `R(x, y)` is the relation that is defined in the graph, then a formula and its translation
have the same meaning. -/
theorem realize_toGraph {M : Type*} [Language.graph.Structure M] [parityLang.Structure M]
    (h : ∀ x y : M, OddMeet x y ↔ GraphOdd x y) {α : Type*} {k : ℕ}
    (φ : parityLang.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (toGraph φ).Realize v xs ↔ φ.Realize v xs := by
  have ht {k : ℕ} (t : parityLang.Term (α ⊕ Fin k)) (xs : Fin k → M) :
      Sum.elim v xs (termVar t) = t.realize (Sum.elim v xs) := by
    cases t with
    | var a => rfl
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    change Sum.elim v xs (termVar s) = Sum.elim v xs (termVar t) ↔ _
    rw [ht, ht]
    exact Iff.rfl
  | rel r ts =>
    match r, ts with
    | .odd, ts =>
      refine BoundedFormula.realize_relabel.trans ((iff_of_eq (congrArg
        (BoundedFormula.Realize oddFormula _) (Subsingleton.elim _ default))).trans ?_)
      refine (realize_oddFormula_graph _).trans ((h _ _).symm.trans ?_)
      change OddMeet (Sum.elim v xs (termVar (ts 0))) (Sum.elim v xs (termVar (ts 1))) ↔
        RelMap oddSymb fun i => (ts i).realize (Sum.elim v xs)
      rw [ht, ht, OddMeet]
      exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all _ ih => exact forall_congr' fun x => ih _

/-! ### The diagonal is definable in the graph -/

section Space

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {F : MixedForms (ZMod 2) Unit Unit V}

/-- For every `z ≠ 0` there are infinitely many vectors `t` with `b(t, z) = 1`. -/
theorem MixedForms.Separates.infinite_symmForm (hF : F.Separates) {z : V} (hz : z ≠ 0) :
    {t | F.symmForm t z = 1}.Infinite := by
  have := hF.infinite
  refine (hF.infinite_values (fun _ : Unit => z) (fun _ _ => 1) 0 fun i c hc => ?_).mono ?_
  · have : c () = 0 := by simpa [hz] using hc
    simp [this]
  · rintro t ⟨ht, ht'⟩
    have h₁ : F.B () t z = 1 := ht () ()
    have h₂ : F.f () t = 0 := ht' ()
    simp [F.symmForm_apply, h₁, h₂]

theorem MixedForms.symmForm_comm (F : MixedForms (ZMod 2) Unit Unit V) (x y : V) :
    F.symmForm x y = F.symmForm y x := by
  rw [F.symmForm_apply, F.symmForm_apply, F.swap, CharTwo.neg_eq, mul_comm]

/-- **The diagonal is definable in the graph.** In a space with (S) over the field with two
elements, let `x` and `y` be joined if `x ≠ y` and `b(x, y) = 1`. Then `b(x, y) = 1` is the relation
`P0128.GraphOdd` of this graph, also for `x = y`. -/
theorem MixedForms.Separates.symmForm_iff_graphOdd [Language.graph.Structure V] (hF : F.Separates)
    (hE : ∀ x y : V, Joined x y ↔ x ≠ y ∧ F.symmForm x y = 1) (x y : V) :
    F.symmForm x y = 1 ↔ GraphOdd x y := by
  classical
  have := hF.infinite
  by_cases hxy : x = y
  swap
  · simp [GraphOdd, hE, hxy]
  subst hxy
  have hirr : ¬ Joined x x := fun h => ((hE x x).1 h).1 rfl
  have hE' {s t : V} (h : s ≠ t) : Joined s t ↔ F.symmForm s t = 1 :=
    (hE s t).trans (and_iff_right h)
  simp only [GraphOdd, hirr, false_or, true_and]
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, x} : Finset V)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have h₁ : x ≠ x + u := by simpa using hu.1
    refine ⟨u, x + u, Ne.symm hu.2, h₁, by simpa using hx0, ?_, fun s hs hs' hs'' => ?_⟩
    · rw [hE' (Ne.symm hu.2), hE' h₁, ← eq_one_iff_of_two.1 (map_add (F.symmForm x) u (x + u)),
        add_left_comm, ZModModule.add_self, add_zero]
      exact hx
    · rw [hE' hs, hE' hs', hE' hs'', ← eq_one_iff_of_two.1 (map_add (F.symmForm s) u (x + u)),
        add_left_comm, ZModModule.add_self, add_zero]
  · rintro ⟨u, w, hu, hw, -, h, h'⟩
    -- `x` is the sum of `u` and `w`, because it has the same values at almost all vectors
    have hsum : x = u + w := by
      by_contra hne
      obtain ⟨s, hs, hs'⟩ := ((hF.infinite_symmForm (sub_ne_zero.2 hne)).sdiff
        ({x, u, w} : Finset V).finite_toSet).nonempty
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hs'
      have h₁ := h' s hs'.1 hs'.2.1 hs'.2.2
      rw [hE' hs'.1, hE' hs'.2.1, hE' hs'.2.2, ← eq_one_iff_of_two, ← map_add] at h₁
      rw [Set.mem_ofPred_eq, map_sub, h₁, sub_self] at hs
      exact zero_ne_one hs
    rw [hE' hu, hE' hw, ← eq_one_iff_of_two.1 (map_add (F.symmForm x) u w), ← hsum] at h
    exact h

end Space

/-! ### The axioms and their models -/

/-- **The axioms for the graph**: the structure is a graph, and the relation `R(x, y)` that is
defined in it by `P0128.oddFormula` satisfies the three sentences `P0128.parityAxioms`. -/
def graphAxioms : Language.graph.Theory :=
  Theory.simpleGraph ∪ (fun φ : parityLang.Sentence => toGraph φ) '' parityAxioms

/-- There are only finitely many axioms. -/
theorem finite_graphAxioms : graphAxioms.Finite :=
  .union (by simp [Theory.simpleGraph]) (.image _ (by simp [parityAxioms]))

/-- The structure on `V` is the graph that belongs to the alternating form `B` and the functional
`f`: they satisfy (S), and `x` and `y` are joined if `x ≠ y` and `B(x, y) + f(x) f(y) = 1`. -/
def RepresentsGraph (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Language.graph.Structure V]
    (F : MixedForms (ZMod 2) Unit Unit V) : Prop :=
  F.Separates ∧ ∀ x y : V, Joined x y ↔ x ≠ y ∧ F.symmForm x y = 1

/-- The structure with the relation `R(x, y)` that belongs to a form and a functional. -/
@[instance_reducible]
def parityStructure {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (F : MixedForms (ZMod 2) Unit Unit V) : parityLang.Structure V where
  funMap := fun f => f.elim
  RelMap := fun r => match r with
    | .odd => fun x => F.symmForm (x 0) (x 1) = 1

/-- **The models of the axioms** are the graphs that belong to a space over the field with two
elements with an alternating form and a functional that satisfy (S). -/
theorem model_graphAxioms_iff {M : Type*} [Language.graph.Structure M] [Nonempty M] :
    M ⊨ graphAxioms ↔ ∃ (_ : AddCommGroup M) (_ : Module (ZMod 2) M)
      (F : MixedForms (ZMod 2) Unit Unit M), RepresentsGraph M F := by
  have hirr : M ⊨ Theory.simpleGraph ↔
      (∀ x : M, ¬ Joined x x) ∧ ∀ x y : M, Joined x y → Joined y x :=
    Theory.simpleGraph_model_iff.trans
      (and_congr ⟨fun h => h.irrefl, fun h => ⟨h⟩⟩ ⟨fun h => h.symm, fun h => ⟨h⟩⟩)
  rw [graphAxioms, Theory.model_union_iff, hirr]
  constructor
  · rintro ⟨⟨h₁, -⟩, h₂⟩
    let _ : parityLang.Structure M := ⟨fun f _ => f.elim, fun r => match r with
      | .odd => fun x => GraphOdd (x 0) (x 1)⟩
    have hR (x y : M) : OddMeet x y ↔ GraphOdd x y := Iff.rfl
    obtain ⟨_, _, F, hF, hF'⟩ := isSpaceTheory_parityAxioms.exists_space M
      ((Theory.model_iff _).2 fun φ hφ =>
        (realize_toGraph hR φ _ _).1 ((Theory.model_iff _).1 h₂ _ ⟨φ, hφ, rfl⟩))
    refine ⟨_, _, F, hF, fun x y => ?_⟩
    rw [← hF', hR]
    exact ⟨fun h => ⟨fun hxy => h₁ x (hxy ▸ h), .inl h⟩,
      fun h => h.2.resolve_right fun h' => h.1 h'.1⟩
  · rintro ⟨_, _, F, hF, hE⟩
    refine ⟨⟨fun x h => ((hE x x).1 h).1 rfl, fun x y h => ?_⟩, (Theory.model_iff _).2 ?_⟩
    · obtain ⟨h₁, h₂⟩ := (hE x y).1 h
      exact (hE y x).2 ⟨h₁.symm, (F.symmForm_comm y x).trans h₂⟩
    · let _ := parityStructure F
      have hM : M ⊨ parityAxioms := model_parityAxioms_iff.2 ⟨_, _, F.symmForm, fun _ _ => Iff.rfl,
        F.symmForm_comm, F.separates_iff.1 hF⟩
      rintro _ ⟨φ, hφ, rfl⟩
      exact (realize_toGraph (hF.symmForm_iff_graphOdd hE) φ _ _).2
        ((Theory.model_iff _).1 hM φ hφ)

/-- **The finite subsets of an infinite set are a model of the axioms.** -/
theorem finset_model_graphAxioms (S : Type*) [DecidableEq S] [Infinite S] :
    Finset S ⊨ graphAxioms := by
  obtain ⟨_, _, F, hF, hF'⟩ := isSpaceTheory_parityAxioms.exists_space (Finset S)
    ((finset_model_parityAxioms_iff S).2 inferInstance)
  exact model_graphAxioms_iff.2 ⟨_, _, F, hF, fun X Y => and_congr_right fun _ => hF' X Y⟩

/-! ### Isometric tuples and formulas -/

section Tuples

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Language.graph.Structure V]
  [AddCommGroup W] [Module (ZMod 2) W] [Language.graph.Structure W]
  {F : MixedForms (ZMod 2) Unit Unit V} {H : MixedForms (ZMod 2) Unit Unit W} {ι : Type*}
  [Fintype ι] {v : ι → V} {w : ι → W}

/-- Isometric tuples satisfy the same atomic formulas. -/
private theorem sameAtomic_graph (hF : RepresentsGraph V F) (hH : RepresentsGraph W H)
    (h : MixedIsometric F H v w) : SameAtomic Language.graph v w := by
  classical
  have hvar (t : Language.graph.Term ι) : ∃ j, t = .var j := match t with
    | .var j => ⟨j, rfl⟩
    | .func f _ => f.elim
  have heq (j k : ι) : v j = v k ↔ w j = w k := by
    simpa [Pi.single_apply] using h.sum_eq_sum_iff (Pi.single j 1) (Pi.single k 1)
  refine ⟨fun s t => ?_, fun {l} r ts => ?_⟩
  · obtain ⟨j, rfl⟩ := hvar s
    obtain ⟨k, rfl⟩ := hvar t
    exact heq j k
  · match l, r, ts with
    | _, .adj, ts =>
      choose j hj using fun i => hvar (ts i)
      rw [relMap_adj_iff, relMap_adj_iff, hF.2, hH.2, hj, hj]
      simp only [Term.realize_var, ne_eq, heq, MixedForms.symmForm_apply, h.form, h.func]

/-- Tuples that satisfy the same formulas are isometric, because the relation `R(x, y)` and all
formulas with it can be translated. -/
theorem mixedIsometric_of_sameType_graph (hF : RepresentsGraph V F) (hH : RepresentsGraph W H)
    (h : Language.graph.SameType v w) : MixedIsometric F H v w := by
  let _ := parityStructure F
  let _ := parityStructure H
  refine mixedIsometric_of_sameType (F := F) (H := H) ⟨hF.1, fun _ _ => Iff.rfl⟩
    ⟨hH.1, fun _ _ => Iff.rfl⟩ fun φ => ?_
  exact (realize_toGraph (hF.1.symmForm_iff_graphOdd hF.2) φ v _).symm.trans
    ((h (toGraph φ)).trans (realize_toGraph (hH.1.symmForm_iff_graphOdd hH.2) φ w _))

end Tuples

/-- **The theory of the graph is a theory of spaces** with one alternating form and one functional
over the field with two elements. -/
theorem isSpaceTheory_graphAxioms :
    IsSpaceTheory.{w} (K := ZMod 2) (I := Unit) (J := Unit) graphAxioms
      fun V _ _ _ F => RepresentsGraph V F where
  exists_space _ _ _ hM := model_graphAxioms_iff.1 hM
  separates hF := hF.1
  infinite hF := hF.1.infinite
  sameType_iff hF hH := by
    refine ⟨mixedIsometric_of_sameType_graph hF hH, fun h => ?_⟩
    have := hF.1.infinite
    have := hH.1.infinite
    exact h.sameType hF.1 hH.1 (sameAtomic_graph hF hH)

/-! ### The main theorems -/

/-- The axioms for the graph axiomatize a complete theory. -/
theorem isComplete_graphAxioms : graphAxioms.IsComplete :=
  have := finset_model_graphAxioms ℕ
  isSpaceTheory_graphAxioms.isComplete (Theory.Model.isSatisfiable (Finset ℕ))

/-- **Theorem.** Let `S` be an infinite set, for example the set of natural numbers. Consider the
graph whose vertices are the finite subsets of `S`, in which two different sets `X` and `Y` are
joined if the number of elements of `X ∩ Y` is odd. There is a finite set `T` of sentences in the
language of graphs with the following properties. All models are nonempty.

1. The theory of the graph is axiomatized by `T`: a structure satisfies `T` if and only if it
   satisfies the same sentences as the graph. So `T` axiomatizes a complete theory.
2. All models of `T` are infinite.
3. Any two countable models of `T` are isomorphic.
4. The theory is simple: no formula `χ(x; y)` has the tree property in a model of `T`.
5. The theory does not have the strict order property: in a model of `T`, a partial order on the set
   of all `r`-tuples that is definable, possibly with parameters, has only finite chains.

So the theory of the graph is an example for the question of Lippel, and by 5. it refutes the
conjecture of Macpherson that every finitely axiomatizable, countably categorical theory has the
strict order property. The question, the conjecture and the notions are explained in
`Formalized.P0128`. -/
theorem main_graph (S : Type) [DecidableEq S] [Infinite S] :
    ∃ T : Language.graph.Theory, T.Finite ∧
    -- 1.
    (∀ (M : Type) [Language.graph.Structure M] [Nonempty M],
      M ⊨ T ↔ ∀ ψ : Language.graph.Sentence, M ⊨ ψ ↔ Finset S ⊨ ψ) ∧
    -- 2.
    (∀ (M : Type) [Language.graph.Structure M] [Nonempty M], M ⊨ T → Infinite M) ∧
    -- 3.
    (∀ (M N : Type) [Language.graph.Structure M] [Language.graph.Structure N] [Nonempty M]
      [Nonempty N] [Countable M] [Countable N], M ⊨ T → N ⊨ T →
        Nonempty (M ≃[Language.graph] N)) ∧
    -- 4.
    (∀ (M : Type) [Language.graph.Structure M] [Nonempty M], M ⊨ T →
      ∀ (m n : ℕ) (χ : Language.graph.Formula (Fin m ⊕ Fin n)),
        ¬ ∃ (k : ℕ) (b : List ℕ → Fin n → M),
          (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
            ¬ ∃ a : Fin m → M, ∀ i ∈ I, χ.Realize (Sum.elim a (b (s ++ [i])))) ∧
          ∀ s : List ℕ, ∃ a : Fin m → M, ∀ t, t <+: s → t ≠ [] → χ.Realize (Sum.elim a (b t))) ∧
    -- 5.
    ∀ (M : Type) [Language.graph.Structure M] [Nonempty M], M ⊨ T →
      ∀ (r : ℕ) (R : (Fin r → M) → (Fin r → M) → Prop),
        (∀ x, R x x) → (∀ x y z, R x y → R y z → R x z) → (∀ x y, R x y → R y x → x = y) →
        (Set.univ : Set M).Definable Language.graph
          {x : Fin r ⊕ Fin r → M | R (x ∘ Sum.inl) (x ∘ Sum.inr)} →
        ∀ C : Set (Fin r → M), IsChain R C → C.Finite := by
  have hT := isSpaceTheory_graphAxioms.{0}
  have hS := finset_model_graphAxioms S
  refine ⟨graphAxioms, finite_graphAxioms, fun M _ _ => ⟨fun hM ψ => ?_, fun h => ?_⟩,
    fun M _ _ hM => hT.infinite_of_model M hM,
    fun M N _ _ _ _ _ _ hM hN => hT.nonempty_equiv M N hM hN,
    fun M _ _ hM m n χ h => hT.isSimple m n χ ⟨M, inferInstance, inferInstance, hM, h⟩,
    fun _ _ _ _ _ _ h₁ h₂ h₃ hR _ hC => hT.isSimple.finite_of_isChain h₁ h₂ h₃ hR hC⟩
  · exact (isComplete_graphAxioms.realize_sentence_iff ψ M).trans
      (isComplete_graphAxioms.realize_sentence_iff ψ (Finset S)).symm
  · exact (Theory.model_iff _).2 fun ψ hψ => (h ψ).2 ((Theory.model_iff _).1 hS ψ hψ)

/-- **Properties of the theory of the graph** in the notions of the library. There are finitely many
axioms, and they axiomatize the theory of the graph of the finite subsets of any infinite set.

1. The theory is complete and countably categorical, and all its models are infinite.
2. It is supersimple, and it does not have the strict order property. The type of a single element
   `a` over a set `C` has SU-rank at most `1`, and it has SU-rank `0` if and only if `a` is
   algebraic over `C`. The theory is one-based: for all sets `A` and `B` in a model, the type of a
   finite tuple from `acl A` over `acl B` does not fork over `acl A ∩ acl B`. (In the usual
   definition the intersection of the algebraic closures in `M^eq` takes the place of
   `acl A ∩ acl B`. This statement is stronger.) -/
theorem properties_graphAxioms :
    graphAxioms.Finite ∧
    (∀ (S : Type u) [DecidableEq S] [Infinite S],
      Language.graph.completeTheory (Finset S) = {ψ | graphAxioms ⊨ᵇ ψ}) ∧
    -- 1.
    graphAxioms.IsComplete ∧ Cardinal.aleph0.{0}.Categorical graphAxioms ∧
    (∀ (M : Type u) [Language.graph.Structure M] [Nonempty M], M ⊨ graphAxioms → Infinite M) ∧
    -- 2.
    graphAxioms.IsSupersimple ∧ graphAxioms.IsNSOP ∧
    (∀ (M : Type) [Language.graph.Structure M] [Nonempty M], M ⊨ graphAxioms →
      ∀ (a : M) (C : Set M), ¬ Language.graph.SURankGE 2 (fun _ : Fin 1 => a) C ∧
        (Language.graph.SURankGE 1 (fun _ : Fin 1 => a) C ↔ a ∉ Language.graph.acl M C)) ∧
    ∀ (M : Type) [Language.graph.Structure M] [Nonempty M], M ⊨ graphAxioms →
      ∀ (A B : Set M) (m : ℕ) (a : Fin m → M), (∀ i, a i ∈ Language.graph.acl M A) →
        ¬ Language.graph.TypeForks a (Language.graph.acl M B)
          (Language.graph.acl M A ∩ Language.graph.acl M B) := by
  have hT := isSpaceTheory_graphAxioms.{0}
  refine ⟨finite_graphAxioms, fun S _ _ => ?_, isComplete_graphAxioms, hT.categorical,
    fun M _ _ hM => isSpaceTheory_graphAxioms.infinite_of_model M hM, hT.isSupersimple,
    hT.isSimple.isNSOP, fun M _ _ hM a C => ⟨hT.not_suRankGE_two hM _ C,
      hT.suRankGE_one_iff hM a C⟩, fun M _ _ hM A B m a ha => hT.not_typeForks_inter hM A B a ha⟩
  have := finset_model_graphAxioms S
  exact (isComplete_graphAxioms.eq_complete_theory (Finset S)).symm

end P0128
