module

public import Formalized.P0096.Bridge

@[expose] public section

/-!
# Changing the constants of an absolute general-type image

The pointed moduli field from the effective fibre power theorem is defined
over the prime field. Passing to the compositum with the given field of
constants preserves general type and all recoverable coordinates.
-/

open IntermediateField

namespace P0096.AbcBridge

variable {L : Type} [Field L] [CharZero L]

theorem generalType_change_constants (k : Type) [Field k] [CharZero k] [Algebra k L]
    (W : IntermediateField ℚ L) (hW : GeneralType ℚ W) :
    GeneralType k (adjoin k (W : Set L)) := by
  have hero := (generalType_iff W.val.toRingHom).mp hW
  have hW' : W.val.toRingHom.fieldRange = W.toSubfield := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [hW'] at hero
  have base : (W.val.toRingHom.comp (algebraMap ℚ W)).fieldRange ≤ (algebraMap k L).fieldRange := by
    rw [RingHom.ext_rat (W.val.toRingHom.comp (algebraMap ℚ W)) ((algebraMap k L).comp (algebraMap ℚ k))]
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap ℚ k x,rfl⟩
  rw [generalType_adjoin_iff,show Subfield.closure (W : Set L) = W.toSubfield from
    Subfield.closure_eq W.toSubfield]
  exact hero.mono base

end P0096.AbcBridge
