module

public import Formalized.P0096.Pluricanonical.RationalImage
public import Formalized.P0096.Pluricanonical.PowerWitness
public import Formalized.P0096.Pluricanonical.PositiveBig

@[expose] public section

/-!
# Fibre powers for the function-field predicate of P0096

We apply the effective fibre power theorem to a single bounded presentation
of the generic fibre. Pointed moduli give an absolute general-type image
over ℚ. A uniform residual degree bound yields rational recovery of the
tuple from this image and any one point. The final step changes the
constants to the field in the original statement.
-/

namespace P0096.AbcBridge

theorem rationalImage : RationalImage := by
  intro F E _ _ _ _ hE
  obtain ⟨l,_,hl⟩ := generalType_iff_exists_pos_big.mp hE
  have big : FunctionField.IsOfLogGeneralType F E := ⟨l,hl⟩
  obtain ⟨m,hm,h⟩ := exists_power_witness big
  refine ⟨m,hm,?_⟩
  intro L _ _ _ σ hs hd
  obtain ⟨W,a,ha,hW,recovery⟩ := h L σ hs hd
  exact ⟨W,generalType_iff_exists_pos_big.mpr ⟨a,ha,hW⟩,recovery⟩

theorem fiberedPowers : P0096.FiberedPowers :=
  fiberedPowers_of_rationalImage rationalImage

end P0096.AbcBridge
