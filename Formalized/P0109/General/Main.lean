module

public import Formalized.P0109.General.Cases

/-!
# The main induction

Every tame group in an o-minimal structure is `Nice`, if the structure theorem `HasStructure` holds
for the definably connected groups without a radical (`nice_of_hasStructure`). The proof is an
induction on the dimension. The steps are the theorems in the file `Cases`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

/-- The induction on the dimension. -/
theorem nice_of_hasStructure
    (hM : ∀ (Q : Type w) [Group Q] (D : L.InterpGroup M Q), IsTame D → IsDefinablyConnected D →
      HasTrivialRadical D → HasStructure D)
    {Q : Type w} [Group Q] (D : L.InterpGroup M Q) (hD : IsTame D) : Nice D := by
  induction hd : dim D using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    -- The identity component.
    obtain ⟨H, hH, _, _, hHc⟩ := exists_identityComponent hD
    refine nice_of_finiteIndex hD hH ?_
    have hHd : dim (D.subgroup H hH) ≤ d := hd ▸ dim_subgroup_le hH
    have hHt := hD.subgroup hH
    -- The quotient by the radical.
    obtain ⟨N, _, hN, hNs, hNt, hr⟩ := exists_radical hHt
    refine nice_of_quotient hHt hN hNs hNt ?_
    have ih' : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' →
        dim D' < dim ((D.subgroup H hH).quotient N hN) → Nice D' := fun Q' _ D' hD' h =>
      ih _ (h.trans_le ((dim_quotient_le hN).trans hHd)) D' hD' rfl
    have hQt := hHt.quotient hN hNt
    have hQc := hHc.quotient hN
    -- The four cases.
    rcases hM _ _ hQt hQc hr with h | h | h | h
    · exact nice_of_commute hQt hQc h
    · exact nice_of_noncompact hQt hQc h ih'
    · exact nice_of_compact hQt hQc h ih'
    · exact nice_of_product hQt h ih'

end P0109.General
