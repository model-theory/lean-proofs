module

public import Formalized.Common.VCMinimal
public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.BooleanSubalgebra
import Formalized.Common.Atoms
import Formalized.Common.UniformlyDefinableOver

/-!
# C-relations and C-minimal structures

A *C-relation* on a set `M` is a ternary relation `C(x; y, z)` that satisfies the following axioms,
for all `x`, `y`, `z`, `w` in `M`.

* (C1) If `C(x; y, z)`, then `C(x; z, y)`.
* (C2) If `C(x; y, z)`, then not `C(y; x, z)`.
* (C3) If `C(x; y, z)`, then `C(w; y, z)` or `C(x; w, z)`.
* (C4) If `x ≠ y`, then there is a `z ≠ y` with `C(x; y, z)`.

The main example is the relation `v (x - y) < v (y - z)` in a field with a nontrivial valuation `v`,
where the values are written additively: `y` and `z` are closer to each other than to `x`.

A structure with a C-relation is *C-minimal* if in every elementarily equivalent structure each
definable set in one variable, with parameters, is a Boolean combination of instances of the
C-relation and of the equality. In the example, the sets that are given by the instances of the
C-relation are balls and complements of balls.

These notions are from D. Macpherson and C. Steinhorn, *On variants of o-minimality*, Ann. Pure
Appl. Logic 79 (1996), 165–209. The axioms are those of S. A. Adeleke and P. M. Neumann. Other
authors use a weaker form of (C4), namely that `C(x; y, y)` holds for `x ≠ y`, and call the
C-relations that are defined here *dense*. The weaker form follows from (C1) to (C4), see
`IsCRelation.rel_self`.

* `IsCRelation`: the axioms.
* `cInstances`: the sets in one variable that are given by the instances of a ternary relation and
  of the equality.
* `FirstOrder.Language.IsCMinimal`: C-minimal structures. The C-relation is given by a formula.
* `FirstOrder.Language.isCMinimal_of_forall_exists`: a criterion that speaks only of one structure.
-/

@[expose] public section

universe u v w w'

/-- **C-relations.** The ternary relation `C` satisfies the axioms (C1), (C2), (C3) and (C4). -/
structure IsCRelation {M : Type*} (C : M → M → M → Prop) : Prop where
  /-- (C1): the last two arguments can be exchanged. -/
  symm : ∀ {x y z}, C x y z → C x z y
  /-- (C2): the first two arguments cannot be exchanged. -/
  not_swap : ∀ {x y z}, C x y z → ¬ C y x z
  /-- (C3): every point `w` can replace `x` or `y`. -/
  or_of_rel : ∀ {x y z} (w), C x y z → C w y z ∨ C x w z
  /-- (C4): near every point `y` there are other points. -/
  exists_rel : ∀ {x y}, x ≠ y → ∃ z, z ≠ y ∧ C x y z

/-- For a C-relation, `C(x; y, y)` holds if and only if `x ≠ y`. -/
theorem IsCRelation.rel_self {M : Type*} {C : M → M → M → Prop} (h : IsCRelation C) {x y : M} :
    C x y y ↔ x ≠ y := by
  constructor
  · rintro hxy rfl
    exact h.not_swap hxy hxy
  · intro hxy
    obtain ⟨z, -, hz⟩ := h.exists_rel hxy
    exact (h.or_of_rel y (h.symm hz)).resolve_left fun h' => h.not_swap (h.symm h') (h.symm h')

/-- The sets in one variable `x` that are given by the instances `C(x; a, b)` and `C(a; x, b)` of
the ternary relation `C` and by the instances `x = a` of the equality. For a C-relation, the sets
that are given by the instances `C(a; b, x)` are the same as those given by `C(a; x, b)`. -/
def cInstances {M : Type*} (C : M → M → M → Prop) : Set (Set M) :=
  {S | ∃ a b, S = {x | C x a b} ∨ S = {x | C a x b} ∨ S = {a}}

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- The ternary relation on the structure `M` that is defined by the formula `c(x, y, z)`. -/
def Formula.rel₃ (c : L.Formula (Fin 3)) (M : Type*) [L.Structure M] (x y z : M) : Prop :=
  c.Realize ![x, y, z]

/-- **C-minimal structures.** Let the formula `c(x, y, z)` define a C-relation on the `L`-structure
`M`. The structure `M` is C-minimal if, for every `L`-structure `N` that is elementarily equivalent
to `M`, each subset of `N` that is definable with parameters is a Boolean combination of instances
of the C-relation and of the equality. -/
def IsCMinimal (c : L.Formula (Fin 3)) (M : Type w) [L.Structure M] : Prop :=
  ∀ (N : Type w') [L.Structure N], M ≅[L] N → ∀ S : Set N, (Set.univ : Set N).Definable₁ L S →
    S ∈ BooleanSubalgebra.closure (cInstances (c.rel₃ N))

/-- Let `c` define the ternary relation `C`. This sentence says that for every tuple `b` there are
elements `a j` and `a' j`, for `j ∈ J`, such that the truth of `φ(x; b)` depends only on the truth
of the conditions `C(x; a j, a' j)` and `C(a' j; x, a j)`. -/
noncomputable def cDeterminedSentence (c : L.Formula (Fin 3)) {n : ℕ}
    (φ : L.Formula (Fin 1 ⊕ Fin n)) (J : Type) [Finite J] : L.Sentence :=
  -- the variables are `b`, then the elements `a j` and `a' j`, then `x` and `y`
  let X (i : Fin 2) : (Fin n ⊕ (J ⊕ J)) ⊕ Fin 2 := .inr i
  let A (j : J) : (Fin n ⊕ (J ⊕ J)) ⊕ Fin 2 := .inl (.inr (.inl j))
  let A' (j : J) : (Fin n ⊕ (J ⊕ J)) ⊕ Fin 2 := .inl (.inr (.inr j))
  let ψ : L.Formula ((Fin n ⊕ (J ⊕ J)) ⊕ Fin 2) :=
    (Formula.iInf fun j : J =>
      (c.relabel ![X 0, A j, A' j]).iff (c.relabel ![X 1, A j, A' j]) ⊓
        (c.relabel ![A' j, X 0, A j]).iff (c.relabel ![A' j, X 1, A j])).imp
      ((φ.relabel (Sum.elim ![X 0] fun i => .inl (.inl i))).iff
        (φ.relabel (Sum.elim ![X 1] fun i => .inl (.inl i))))
  Formula.iAlls (Fin n) (α := Empty) (Formula.iExs (J ⊕ J) (Formula.iAlls (Fin 2)
    (ψ.relabel (Sum.map (Sum.map Sum.inr id) id))))

/-- The meaning of `FirstOrder.Language.cDeterminedSentence`. -/
theorem realize_cDeterminedSentence (c : L.Formula (Fin 3)) {n : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin n))
    (J : Type) [Finite J] (M : Type*) [L.Structure M] : M ⊨ cDeterminedSentence c φ J ↔
      ∀ b : Fin n → M, ∃ a a' : J → M, ∀ x y : M,
        (∀ j, (c.rel₃ M x (a j) (a' j) ↔ c.rel₃ M y (a j) (a' j)) ∧
          (c.rel₃ M (a' j) x (a j) ↔ c.rel₃ M (a' j) y (a j))) →
        (x ∈ φ.unarySet b ↔ y ∈ φ.unarySet b) := by
  have h₃ {α : Type} (v : α → M) (i j k : α) : v ∘ ![i, j, k] = ![v i, v j, v k] := by
    funext l
    exact Fin.cases rfl (fun l => Fin.cases rfl (fun l => Fin.cases rfl (fun l => l.elim0) l) l) l
  have h₁ {α : Type} (v : α → M) (i : α) (f : Fin n → α) :
      v ∘ Sum.elim ![i] f = Sum.elim ![v i] (v ∘ f) := by
    funext l
    rcases l with l | l
    · exact Fin.cases rfl (fun l => l.elim0) l
    · rfl
  simp only [cDeterminedSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_relabel, Formula.realize_imp, Formula.realize_iInf, Formula.realize_inf,
    Formula.realize_iff, h₃, h₁]
  constructor
  · intro H b
    obtain ⟨a, ha⟩ := H b
    exact ⟨fun j => a (.inl j), fun j => a (.inr j), fun x y hxy => ha ![x, y] hxy⟩
  · intro H b
    obtain ⟨a, a', ha⟩ := H b
    exact ⟨Sum.elim a a', fun x hx => ha (x 0) (x 1) hx⟩

/-- **A criterion for C-minimality.** Let `c` define the ternary relation `C` on `M`. Suppose that
for every formula `φ(x; y)`, where `x` is one variable, there is a finite set `J` such that the
following holds for all tuples `b` in `M`. There are elements `a j` and `a' j` of `M`, for `j ∈ J`,
such that the truth of `φ(x; b)` depends only on the truth of the conditions `C(x; a j, a' j)` and
`C(a' j; x, a j)`. Then `M` is C-minimal. (If `C` comes from a distance, then these conditions
compare the distance of `x` and `a j` with the distance of `a' j` and `a j`.) -/
theorem isCMinimal_of_forall_exists {c : L.Formula (Fin 3)} {M : Type w} [L.Structure M]
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), ∃ (J : Type) (_ : Finite J),
      ∀ b : Fin n → M, ∃ a a' : J → M, ∀ x y : M,
        (∀ j, (c.rel₃ M x (a j) (a' j) ↔ c.rel₃ M y (a j) (a' j)) ∧
          (c.rel₃ M (a' j) x (a j) ↔ c.rel₃ M (a' j) y (a j))) →
        (x ∈ φ.unarySet b ↔ y ∈ φ.unarySet b)) :
    IsCMinimal.{u, v, w, w'} c M := by
  intro N _ hMN S hS
  obtain ⟨n, φ, b, rfl⟩ := hS.exists_eq_unarySet
  obtain ⟨J, _, hJ⟩ := h n φ
  have hN := (elementarilyEquivalent_iff.1 hMN _).1 ((realize_cDeterminedSentence c φ J M).2 hJ)
  obtain ⟨a, a', ha⟩ := (realize_cDeterminedSentence c φ J N).1 hN b
  refine BooleanSubalgebra.closure_mono ?_ (BooleanSubalgebra.mem_closure_range_of_forall
    (E := Sum.elim (fun j => {x | c.rel₃ N x (a j) (a' j)}) fun j => {x | c.rel₃ N (a' j) x (a j)})
    fun x y hxy => ha x y fun j => ⟨hxy (.inl j), hxy (.inr j)⟩)
  rintro _ ⟨j | j, rfl⟩
  · exact ⟨a j, a' j, .inl rfl⟩
  · exact ⟨a' j, a j, .inr (.inl rfl)⟩

end FirstOrder.Language
