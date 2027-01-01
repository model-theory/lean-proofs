module

public import Formalized.Common.Forking
public import Formalized.P0086.Tame.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.ModelTheory.Algebra.ValuedField.Language
import Formalized.Common.NTP2
import Formalized.P0086.Tame.ArtinSchreierFinite
import Formalized.P0086.Tame.BoundedDegree
import Formalized.P0086.Tame.BoundedMain
import Formalized.P0086.Tame.TrivialValuation
import Formalized.P0086.ValueGroup

/-!
# P0086: henselian fields with finite residue fields

Let `K` be a perfect henselian valued field of characteristic `p` with a finite residue field and a
nonzero divisible archimedean value group. We show that `K` is NTP₂ if and only if it has only
finitely many extensions of each degree (`P0086.tfae_isNTP2_of_finite_residueField`).

If the valued field `K` is NTP₂, then the field `K` is NTP₂, since it is a reduct. By a theorem of
Chernikov, Kaplan and Simon, every finite extension of an NTP₂ field of characteristic `p` has only
finitely many Artin–Schreier extensions. By `Formalized.P0086.Tame.BoundedDegree` this implies that
`K` has only finitely many extensions of each degree. By `Formalized.P0086.Tame.BoundedMain` such a
field is NTP₂.

## References

* A. Chernikov, I. Kaplan and P. Simon, *Groups and fields with NTP₂*, Proc. Amer. Math. Soc. 143
  (2015), 395–406.
-/

@[expose] public section

open FirstOrder FirstOrder.Language IsLocalRing Module P0086.Tame TauCeti

universe u

namespace P0086

/-- **Perfect henselian fields with finite residue fields.** Let `K` be a perfect henselian valued
field of characteristic `p` with a finite residue field and a nonzero divisible archimedean value
group. The valued field `K` is NTP₂ if and only if the field `K` is NTP₂, if and only if every
finite extension of `K` has only finitely many Artin–Schreier extensions, if and only if `K` has
only finitely many extensions of each degree in its algebraic closure. An Artin–Schreier extension
of a field of characteristic `p` is a Galois extension of degree `p`. -/
theorem tfae_isNTP2_of_finite_residueField {K : Type u} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] [Ring.CompatibleRing K] (V : ValuationSubring K)
    [HenselianLocalRing V] [Finite (ResidueField V)] [MulArchimedean V.ValueGroup] (hV : V ≠ ⊤)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ γ : V.ValueGroup, ∃ δ, δ ^ n = γ) :
    List.TFAE [
      (letI := V.valStructure; valLang.completeTheory K).IsNTP2,
      (Language.ring.completeTheory K).IsNTP2,
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        {E : IntermediateField L (AlgebraicClosure L) | IsGalois L E ∧ finrank L E = p}.Finite,
      ∀ n : ℕ, n ≠ 0 →
        {E : IntermediateField K (AlgebraicClosure K) | finrank K E = n}.Finite] := by
  have hdiv' (x : K) (n : ℕ) (hn : n ≠ 0) : ∃ y : K, V.valuation (y ^ n) = V.valuation x := by
    obtain ⟨δ, hδ⟩ := hdiv n hn (V.valuation x)
    obtain ⟨y, rfl⟩ := V.valuation_surjective δ
    exact ⟨y, (map_pow _ _ _).trans hδ⟩
  tfae_have 1 → 2 := fun h => by
    let := V.valStructure
    have := V.isExpansionOn_valStructure
    exact Theory.IsNTP2.completeTheory_of_isExpansionOn (LHom.sumInl : Language.ring →ᴸ valLang) h
  tfae_have 2 → 3 := fun h L _ _ _ => by
    have : PerfectField L := Algebra.IsAlgebraic.perfectField (K := K)
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    exact (isArtinSchreierFinite_of_isNTP2 h).of_finiteDimensional.finite_setOf_isGalois p
  tfae_have 3 → 4 := fun h n hn =>
    finite_setOf_finrank_eq p hdiv' (isArtinSchreierFinite_of_forall_finite p h) hn
  tfae_have 4 → 1 := fun h =>
    isNTP2_of_isBoundedOver p hV hdiv' (isBoundedOver_of_finite h)
  tfae_finish

end P0086
