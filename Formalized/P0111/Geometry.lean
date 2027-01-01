module

public import Formalized.P0111.Strong
public import Formalized.P0111.IsoOn
public import Formalized.Common.AutomorphismGroup
public import Formalized.Common.Forking
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Types

/-!
# P0111: structures of points and lines over a monster model

Let `𝕄` be a monster model of the theory of the graph of the points of a rich structure. Its
elements are the points of a larger structure `Ω` of points and lines on which the automorphisms of
`𝕄` act. This file states the properties of `Ω` that will be used (`P0111.Geometry`). The
construction of `Ω` is in `Formalized.P0111.Big`.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language

open scoped FirstOrder.Language.AutGroup

/-- A **geometry** on a graph `𝕄`. Here `𝕄` is a monster model of a simple theory with finitely
many types of `k`-tuples for every `k`. The geometry is a good structure on a type `Ω` whose points
are the elements of `𝕄`, and on which the automorphisms of `𝕄` act. It is homogeneous, that is,
every isomorphism between finite strong subsets is given by an automorphism of `𝕄`, and finite
strong subsets have all finite extensions. -/
class Geometry (𝕄 Ω : Type 1) [Language.graph.Structure 𝕄] extends
    MulAction (𝕄 ≃[Language.graph] 𝕄) Ω where
  /-- The graph is not empty. -/
  nonempty : Nonempty 𝕄
  /-- The graph is a monster model. -/
  isMonster : Language.graph.IsMonster Cardinal.univ.{0, 1} 𝕄
  /-- The theory has finitely many types. -/
  finite_completeType : ∀ k : ℕ,
    Finite ((Language.graph.completeTheory 𝕄).CompleteType (Fin k))
  /-- The theory is simple. -/
  isSimple : (Language.graph.completeTheory 𝕄).IsSimple
  /-- The structure. -/
  str : Str Ω
  /-- The structure is good. -/
  good : str.Good Set.univ
  /-- Automorphisms of `𝕄` act by automorphisms of the structure. -/
  isoOn_smul : ∀ σ : 𝕄 ≃[Language.graph] 𝕄, IsoOn str str (fun z => σ • z) Set.univ
  /-- The elements of `𝕄` as points. -/
  pt : 𝕄 → Ω
  /-- Different elements are different points. -/
  pt_injective : Function.Injective pt
  /-- The action on the points is the given one. -/
  smul_pt : ∀ (σ : 𝕄 ≃[Language.graph] 𝕄) (x : 𝕄), σ • pt x = pt (σ x)
  /-- The points of the structure are the elements of `𝕄`. -/
  lev_eq_zero_iff : ∀ z, str.lev z = 0 ↔ ∃ x, pt x = z
  /-- Every element is fixed by the automorphisms that fix certain finitely many points. -/
  exists_support : ∀ z : Ω, ∃ F : Finset 𝕄, ∀ σ : 𝕄 ≃[Language.graph] 𝕄, (∀ x ∈ F, σ x = x) →
    σ • z = z
  /-- Homogeneity. -/
  exists_smul_eq : ∀ (A : Finset Ω) (h : Ω → Ω), str.StrongIn Set.univ (A : Set Ω) →
    IsoOn str str h A → str.StrongIn Set.univ (h '' A) →
      ∃ σ : 𝕄 ≃[Language.graph] 𝕄, ∀ z ∈ A, σ • z = h z
  /-- Finite extensions. -/
  exists_extend : ∀ {Ω' : Type 1} {S' : Str Ω'} {U : Finset Ω'} {A : Set Ω'} {g : Ω' → Ω},
    S'.Good (U : Set Ω') → S'.StrongIn (U : Set Ω') A → IsoOn S' str g A →
      str.StrongIn Set.univ (g '' A) →
        ∃ h : Ω' → Ω, IsoOn S' str h U ∧ (∀ x ∈ A, h x = g x) ∧ str.StrongIn Set.univ (h '' U)

end P0111
