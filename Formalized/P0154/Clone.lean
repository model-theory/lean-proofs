module

public import Mathlib.ModelTheory.Basic
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Constructions

/-!
# Projective homomorphisms of polymorphism clones

We use relational structures on the discrete space ℕ. All arities are positive. A polymorphism is a
function preserving each relation, equivalently a homomorphism from the corresponding
direct power. The topology is inherited from the full function space. In each arity,
Boolean coordinate projections are indexed by the finite discrete set of coordinates.
-/

@[expose] public section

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

/-- The direct power of a relational structure. -/
@[instance_reducible] def power [L.IsRelational] (k : ℕ) : L.Structure (Inputs k) where
  funMap := fun {_} r => isEmptyElim r
  RelMap r x := ∀ i, RelMap r (fun j => x j i)

/-- Preservation is precisely the first-order homomorphism condition. -/
theorem preserves_iff_hom [L.IsRelational] (f : Inputs k → ℕ) :
    letI := power L k
    Preserves L f ↔ ∃ h : Inputs k →[L] ℕ, h.toFun = f := by
  let := power L k
  constructor
  · intro h
    exact ⟨⟨f, fun {_} r => isEmptyElim r, fun {_} r x => h r x⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact fun {_} r x hx => h.map_rel r x hx

/-- Each arity is closed in the topology of pointwise convergence. -/
theorem isClosed_pol (k : ℕ) :
    IsClosed {f : Inputs k → ℕ | 0 < k ∧ Preserves L f} := by
  by_cases hk : 0 < k
  · simp only [hk, true_and, Preserves, Set.ofPred_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun r =>
      isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {y : Fin n → ℕ | RelMap r y}).preimage
      (show Continuous (fun f : Inputs k → ℕ => f ∘ x) from
        continuous_pi fun j => continuous_apply (x j))
  · simp [hk]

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

/-- Distinct coordinates give distinct operations on the two-element set. -/
theorem boolProj_injective : Function.Injective (boolProj (k := k)) := by
  intro i j h
  simpa [boolProj] using (congrFun h (fun t => decide (i = t)))

/-- Composition of Boolean projections is lookup of an index. -/
theorem boolProj_comp (i : Fin k) (j : Fin k → Fin m) (x : Fin m → Bool) :
    boolProj i (fun t => boolProj (j t) x) = boolProj (j i) x := rfl

/-- All arity-preserving maps into the Boolean projection clone preserving projections
and simultaneous composition. The codomain at arity k is indexed by `Fin k`. -/
structure Projective (L : Language.{0, 0}) [L.Structure ℕ] where
  /-- The coordinate of the image projection. -/
  pick : ∀ {k}, Pol L k → Fin k
  /-- Preservation of projections. -/
  on_proj : ∀ {k} (i : Fin k), pick (proj L i) = i
  /-- Preservation of composition. -/
  on_comp : ∀ {k m} (f : Pol L k) (g : Fin k → Pol L m),
    pick (comp f g) = pick (g (pick f))

/-- Arity components are open and disjoint in the topology on clones. -/
def Projective.IsContinuous (h : Projective L) : Prop :=
  ∀ k, Continuous (fun f : Pol L k => h.pick f)

/-- Continuity asks for a finite test at each operation, with the test allowed to vary. -/
theorem Projective.continuous_iff (h : Projective L) :
    h.IsContinuous ↔ ∀ k (f : Pol L k), ∃ s : Finset (Inputs k),
      ∀ g : Pol L k, (∀ x ∈ s, g.val x = f.val x) → h.pick g = h.pick f := by
  unfold IsContinuous
  apply forall_congr'
  intro n
  rw [continuous_iff_continuousAt]
  apply forall_congr'
  intro f
  rw [ContinuousAt, nhds_discrete (Fin n), tendsto_pure]
  change {g : Pol L n | h.pick g = h.pick f} ∈ 𝓝 f ↔ _
  rw [nhds_subtype_eq_comap, nhds_pi, mem_comap]
  constructor
  · rintro ⟨U, hU, hsub⟩
    obtain ⟨s, t, ht, hs⟩ := mem_pi'.mp hU
    refine ⟨s, fun g hg => hsub (hs ?_)⟩
    intro x hx
    change g.val x ∈ t x
    rw [hg x hx]
    exact mem_of_mem_nhds (ht x)
  · rintro ⟨s, hs⟩
    refine ⟨(s : Set (Inputs n)).pi (fun x => {f.val x}), ?_, fun g hg => hs g ?_⟩
    · exact mem_pi'.mpr ⟨s, _, fun x => by simp [nhds_discrete], Set.Subset.rfl⟩
    · exact fun x hx => hg x hx

end P0154
