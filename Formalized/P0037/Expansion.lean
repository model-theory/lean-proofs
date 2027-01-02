module

public import Formalized.P0037.Generic
public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Expansions of the ring language

The automorphism hypothesis used in the proof holds for the usual notion of an expansion
of the language of rings. We also record how to forget the extra structure on elementary
embeddings.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace P0037

variable {k : Type w'} {K : Type w} [Field k] [Field K] [CompatibleRing k] [CompatibleRing K]
  {L : Language.{u, v}} [L.Structure k] [L.Structure K]

/-- Restrict an elementary embedding to the ring language. -/
def ringReduct (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k] [φ.IsExpansionOn K]
    (e : k ↪ₑ[L] K) : k ↪ₑ[Language.ring] K where
  toFun := e
  map_formula' _ p x := by
    rw [← φ.realize_onFormula, ← φ.realize_onFormula (M := k)]
    exact e.map_formula _ _

/-- An elementary embedding between fields in the language of rings is a ring map. -/
def asRingHom (e : k ↪ₑ[Language.ring] K) : k →+* K where
  toFun := e
  map_add' x y := by simpa using! e.map_fun addFunc ![x, y]
  map_mul' x y := by simpa using! e.map_fun mulFunc ![x, y]
  map_zero' := by simpa using! e.map_fun zeroFunc ![]
  map_one' := by simpa using! e.map_fun oneFunc ![]

/-- Automorphisms in an expansion of the ring language preserve the field operations. -/
theorem FieldStructure.of_expansion (φ : Language.ring →ᴸ L) [φ.IsExpansionOn K] :
    FieldStructure L K := by
  constructor
  intro σ
  let e := asRingHom (ringReduct φ σ.toElementaryEmbedding)
  exact ⟨{ σ.toEquiv with map_add' := e.map_add, map_mul' := e.map_mul }, fun _ => rfl⟩

/-- In particular, the pure ring language satisfies the hypothesis. -/
instance ringFieldStructure : FieldStructure Language.ring K :=
  FieldStructure.of_expansion (LHom.id _)

end P0037
