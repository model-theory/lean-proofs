module

public import Formalized.P0154.Ultrafilter
public import Formalized.P0154.Discontinuous

/-!
# P0154. Projective clone homomorphisms

Motoji Okuno, *Projective Clone Homomorphisms and Countable Binary Tests* (2026),
<https://github.com/okn0/projective-clone-homomorphisms>, Theorem C, gives a negative
answer to Question 1.3 of Bodirsky, Pinsker and Pongrácz, *Projective clone homomorphisms*
(arXiv:1409.4601). Does a closed function clone with a homomorphism to the projection
clone also have a continuous one?

`P0154.answer` constructs a counterexample among polymorphism clones of countable
ω-categorical structures. `Pol L k` consists of the positive-arity operations preserving
every basic relation. The equivalence with homomorphisms from the direct power is
`preserves_iff_hom`. Each arity is closed in the product of discrete spaces. In
`ProjectionHom` the image operations are the actual projections on Bool. The equivalent
description `Projective` uses their indices. The topology on the clone is the disjoint
union of its arity components. The equivalence with finite determination at each
operation is `Projective.continuous_iff`.

## Construction

We use a variant of the twist and selector construction from the project's
second proof of the negative answer to P0154.
Each nonempty finite set of vertices has a control bit and a data bit. The cardinality
of the set codes a pair of natural numbers. The example uses a countable language of
relations on such sets. We allow operations with constant zero control. This permits a
short proof by switches, with no classification of the homomorphisms. We prove the
original negative answer. Stronger requirements such as a finite signature or a
model-complete core are outside this statement.

* `oligomorphic` follows from the homogeneity of the coloring. We use the direction
  from finite orbits to categoricity of the Ryll-Nardzewski theorem in PaperLib.
* `has_projective` selects a coordinate by an ultrafilter along which every twist of
  the control bits is eventually trivial.
* `no_continuous` uses finite tests. Twists before a binary switch leave the image
  projection unchanged, while they can replace the output colors through any bounded
  set size. A continuous homomorphism would identify a binary operation with its
  transpose.
-/

@[expose] public section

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

/-- Aritywise continuity is continuity of the single map of disjoint unions. -/
theorem ProjectionHom.continuous_sigma_iff (h : ProjectionHom L) :
    Continuous (Sigma.map (β₁ := Pol L) (β₂ := fun k => (Fin k → Bool) → Bool)
      id (fun _ f => h.image f)) ↔ h.IsContinuous :=
  continuous_sigma_map

/-- The full polymorphism clone is closed in the disjoint union of function spaces. -/
theorem isClosed_clone (L : Language.{0, 0}) [L.Structure ℕ] :
    IsClosed {f : Σ k, Inputs k → ℕ | 0 < f.1 ∧ Preserves L f.2} :=
  isClosed_sigma_iff.mpr (isClosed_pol L)

/-- Realize the selected coordinates as actual Boolean operations. -/
def Projective.concrete (h : Projective L) : ProjectionHom L where
  image f := boolProj (h.pick f)
  lands f := ⟨_, rfl⟩
  fixes i := by rw [h.on_proj]
  substitutes f g x := by rw [h.on_comp]; rfl

/-- Every homomorphism to the Boolean projection clone has a description by indices. -/
theorem ProjectionHom.exists_indexed (h : ProjectionHom L) :
    ∃ a : Projective L, a.concrete = h := by
  choose i hi using fun k (f : Pol L k) => h.lands f
  have p {k} (j : Fin k) : i k (proj L j) = j :=
    boolProj_injective ((hi _ _).trans (h.fixes _))
  have c {k m} (f : Pol L k) (g : Fin k → Pol L m) :
      i m (comp f g) = i m (g (i k f)) := by
    apply boolProj_injective
    rw [hi, hi]
    funext x
    rw [h.substitutes, ← hi k f]
    rfl
  refine ⟨⟨fun {k} => i k, p, c⟩, ?_⟩
  apply ProjectionHom.ext
  funext k f
  exact hi k f

/-- The indexed and concrete descriptions correspond bijectively. -/
theorem Projective.concrete_bijective :
    Function.Bijective (Projective.concrete (L := L)) := by
  refine ⟨?_, fun h => h.exists_indexed⟩
  rintro ⟨a, ha, ca⟩ ⟨b, hb, cb⟩ he
  rw [Projective.mk.injEq]
  funext k f
  apply boolProj_injective
  exact congrArg (fun h : ProjectionHom L => h.image f) he

/-- The indexing does not change continuity. -/
theorem Projective.concrete_continuous_iff (a : Projective L) :
    a.concrete.IsContinuous ↔ a.IsContinuous := by
  constructor
  · intro hc k
    apply continuous_iff_continuousAt.mpr
    intro f
    have h := (hc k).continuousAt (x := f)
    rw [ContinuousAt, nhds_discrete ((Fin k → Bool) → Bool), Filter.tendsto_pure] at h
    rw [ContinuousAt, nhds_discrete (Fin k), Filter.tendsto_pure]
    exact h.mono fun g hg => boolProj_injective hg
  · intro hc k
    exact (continuous_of_discreteTopology (f := boolProj)).comp (hc k)

/-- A countable relational ω-categorical structure whose closed polymorphism clone has a
projective homomorphism but no continuous projective homomorphism. -/
theorem answer :
    ∃ (L : Language.{0, 0}) (M : L.Structure ℕ), letI := M
      L.IsRelational ∧ Countable L.Symbols ∧
      Cardinal.aleph0.{0}.Categorical (L.completeTheory ℕ) ∧
      (∀ k, IsClosed {f : Inputs k → ℕ | 0 < k ∧ Preserves L f}) ∧
      Nonempty (ProjectionHom L) ∧ ¬∃ h : ProjectionHom L, h.IsContinuous := by
  obtain ⟨a⟩ := has_projective
  refine ⟨lang, inferInstance, inferInstance, inferInstance, oligomorphic.categorical,
    isClosed_pol lang, ⟨a.concrete⟩, ?_⟩
  rintro ⟨h, hc⟩
  obtain ⟨b, rfl⟩ := h.exists_indexed
  exact no_continuous b (b.concrete_continuous_iff.mp hc)

end P0154
