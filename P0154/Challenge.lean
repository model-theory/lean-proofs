module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Topology.Constructions

/-!
# Projective clone homomorphisms and countable binary tests

The negative answer in the first assertion of M. Okuno, Theorem C, to
M. Bodirsky, M. Pinsker and A. Pongrácz, Question 1.3 (arXiv:1409.4601v3).
We use the polymorphism clone of a countable ω-categorical structure.
The stronger conditions on the example in Theorem C are outside this statement.
-/

@[expose] public section

/-! ### Operations, preservation and composition

We use positive arities and the definitions of function clones and polymorphisms
in the introduction to arXiv:1409.4601v3. For a relational language, preserving
all relations means being a homomorphism from the direct power. A tuple of k
inputs is a map from Fin k to the underlying set. The subtype Pol L 0 is empty.
-/

section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

open Filter Topology

namespace P0154

/-- Inputs to a k-ary operation on ℕ. -/
abbrev Inputs (k : ℕ) := Fin k → ℕ

variable (L : Language.{0, 0}) [L.Structure ℕ] {k m : ℕ}

/-- Coordinatewise preservation of every basic relation. -/
def Preserves (f : Inputs k → ℕ) : Prop :=
  ∀ ⦃n⦄ (r : L.Relations n) (x : Fin n → Inputs k),
    (∀ i, RelMap r (fun j => x j i)) → RelMap r (f ∘ x)

/-- The subspace of k-ary operations in the polymorphism clone. -/
abbrev Pol (k : ℕ) := {f : Inputs k → ℕ // 0 < k ∧ Preserves L f}

/-- Every coordinate projection is a polymorphism. -/
def proj (i : Fin k) : Pol L k :=
  ⟨fun x => x i, Nat.zero_lt_of_lt i.isLt, fun {_} _ _ h => h i⟩

variable {L}

/-- Simultaneous composition in the polymorphism clone. -/
def comp (f : Pol L k) (g : Fin k → Pol L m) : Pol L m :=
  ⟨fun x => f.val (fun i => (g i).val x),
    (g ⟨0, f.property.1⟩).property.1, by
      intro n r x h
      exact f.property.2 r (fun j i => (g i).val (x j)) (fun i => (g i).property.2 r x h)⟩

/-- The projection on a Boolean input tuple at a given index. -/
def boolProj (i : Fin k) (x : Fin k → Bool) := x i

end P0154

end

/-! ### Homomorphisms to the clone of projections

See arXiv:1409.4601v3, §1, before Question 1.3. The two-element set is Bool.
The topology on operations of a fixed arity is pointwise convergence with
discrete underlying sets. Since a clone is the topological sum of its arities,
continuity is equivalent to continuity on each arity separately.
-/

section

namespace P0154

open FirstOrder FirstOrder.Language

/-- Clone homomorphisms into the concrete clone of Boolean coordinate projections. -/
@[ext] structure ProjectionHom (L : Language.{0, 0}) [L.Structure ℕ] where
  /-- Image operations have the same arity as their preimages. -/
  image : ∀ {k}, Pol L k → (Fin k → Bool) → Bool
  /-- Every image operation is a projection. -/
  lands : ∀ {k} (f : Pol L k), ∃ i : Fin k, boolProj i = image f
  /-- Each projection is sent to the corresponding Boolean projection. -/
  fixes : ∀ {k} (i : Fin k), image (proj L i) = boolProj i
  /-- The map respects simultaneous substitution. -/
  substitutes : ∀ {k m} (f : Pol L k) (g : Fin k → Pol L m) (x : Fin m → Bool),
    image (comp f g) x = image f (fun i => image (g i) x)

variable {L : Language.{0, 0}} [L.Structure ℕ]

/-- Continuity in the topology of pointwise convergence in each arity. -/
def ProjectionHom.IsContinuous (h : ProjectionHom L) : Prop :=
  ∀ k, Continuous (fun f : Pol L k => h.image f)

end P0154

end

/-! ### The theorems -/

namespace P0154

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} [L.Structure ℕ]

/-- A countable relational ω-categorical structure whose closed polymorphism clone has a
projective homomorphism but no continuous projective homomorphism. -/
theorem projective_counterexample :
    ∃ (L : Language.{0, 0}) (M : L.Structure ℕ), letI := M
      L.IsRelational ∧ Countable L.Symbols ∧
      Cardinal.aleph0.{0}.Categorical (L.completeTheory ℕ) ∧
      (∀ k, IsClosed {f : Inputs k → ℕ | 0 < k ∧ Preserves L f}) ∧
      Nonempty (ProjectionHom L) ∧ ¬∃ h : ProjectionHom L, h.IsContinuous := by
  sorry

end P0154
