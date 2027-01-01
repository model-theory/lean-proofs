module

public import Formalized.P0086.Tame.ArtinSchreierFinite
public import Formalized.P0086.Tame.FiniteQuotients
import Formalized.P0086.Tame.Amalgam
import Formalized.P0086.Tame.BoundedModels
import Formalized.P0086.Tame.BoundedResidue
import Formalized.P0086.Tame.Coarsening
import Formalized.P0086.Tame.EmbeddingImmediate
import Formalized.P0086.Tame.Subfield
import Formalized.P0086.Tame.TrivialRamification
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# P0086: Artin–Schreier extensions of perfect fields

Every perfect field of characteristic `p` is a tame field with respect to the trivial valuation
(`P0086.Tame.isTame_top`), and the residue field is the field itself. So the results on tame fields
can be applied to extensions of perfect fields. We show that a perfect field `L` of characteristic
`p` has only finitely many Galois extensions of degree `p` if and only if the group `L / ℘(L)` is
finite (`P0086.Tame.finite_setOf_isGalois` and `P0086.Tame.finite_quotient_of_finite_setOf`).
-/

@[expose] public section

open IntermediateField IsLocalRing Module ValuationSubring

universe u

namespace P0086.Tame

/-- For the trivial valuation ring, the value of every nonzero element is `1`. -/
theorem valuation_top_lt_one_iff {K : Type*} [Field K] {x : K} :
    (⊤ : ValuationSubring K).valuation x < 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]; exact zero_lt_one⟩
  by_contra hx
  have h1 : (⊤ : ValuationSubring K).valuation x⁻¹ ≤ 1 := (valuation_le_one_iff _ _).2 trivial
  rw [map_inv₀] at h1
  have h2 := (one_lt_inv₀ (pos_iff_ne_zero.2 (Valuation.ne_zero_iff _ |>.2 hx))).2 h
  exact not_lt.2 h1 h2

/-- **The trivial valuation.** A perfect field of characteristic `p` is a tame field with respect to
the trivial valuation. -/
theorem isTame_top {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K] :
    (⊤ : ValuationSubring K).IsTame := by
  have hh : HenselianLocalRing (⊤ : ValuationSubring K) :=
    henselianLocalRing_iff_forall.2 fun n _ a ha => by
      refine ⟨1, by rw [sub_self, map_zero]; exact zero_lt_one, ?_⟩
      have h1 (i : Fin (n + 1)) : a i = 0 := valuation_top_lt_one_iff.1 (ha i)
      simp [h1]
  refine isTame_iff.2 ⟨hh, ?_, isPerfectDivisible_of_perfectField p _⟩
  let Ω := AlgebraicClosure K
  have htop {L : Type u} [Field L] [Algebra L Ω] :
      (⊤ : ValuationSubring Ω).comap (algebraMap L Ω) = ⊤ :=
    ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial
  have : HenselianLocalRing ((⊤ : ValuationSubring Ω).comap (algebraMap K Ω)) := by
    rw [htop]
    exact hh
  have h1 := isDefectless_of_forall_ramificationGroup_eq_bot (C := K) (Ω := Ω) (O := ⊤)
    fun N _ _ => by
      rw [htop, Subgroup.eq_bot_iff_forall]
      intro g hg
      refine AlgEquiv.ext fun x => ?_
      have hh' : HenselianLocalRing ((⊤ : ValuationSubring N).comap (algebraMap K N)) := by
        rw [show (⊤ : ValuationSubring N).comap (algebraMap K N) = ⊤ from
          ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial]
        exact hh
      rcases eq_or_ne x 0 with rfl | hx
      · rw [map_zero, map_zero]
      have h2 := mem_ramificationGroup_iff_forall.1 hg x hx
      have h3 : (⊤ : ValuationSubring N).valuation x ≤ 1 := (valuation_le_one_iff _ _).2 trivial
      exact sub_eq_zero.1 (valuation_top_lt_one_iff.1 (h2.trans_le h3))
  rwa [htop] at h1

/-- **Artin–Schreier theory.** A Galois extension of degree `p` of a perfect field of characteristic
`p` contains an element `ϑ` such that `ϑ ^ p - ϑ` belongs to the small field and `ϑ` does not. -/
theorem exists_pow_sub_self_eq {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [PerfectField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : finrank K L = p) :
    ∃ (b : K) (ϑ : L), ϑ ^ p - ϑ = algebraMap K L b ∧ ϑ ∉ (algebraMap K L).range := by
  have hT := isTame_top (K := K) p
  have : HenselianLocalRing (⊤ : ValuationSubring K) := (isTame_iff.1 hT).1
  have hB : (⊤ : ValuationSubring L).comap (algebraMap K L) = ⊤ :=
    ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial
  have : CharP (ResidueField (⊤ : ValuationSubring K)) p := charP_residueField p _
  obtain ⟨c, -, ϑ, hϑ, hϑK⟩ := exists_pow_sub_eq_and_notMem_range hB (p := p)
    (hT.ramificationGroup_eq_bot hB) h (C := Set.univ) fun x => by
      obtain ⟨c, rfl⟩ := residue_surjective x
      exact ⟨c, trivial, 0, by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_self]⟩
  exact ⟨c, ϑ, hϑ, hϑK⟩

/-- The residue field of the trivial valuation is the field itself. -/
theorem IsArtinSchreierFinite.residueField_of_eq_top {K : Type u} [Field K]
    (h : IsArtinSchreierFinite K) {V : ValuationSubring K} (hV : V = ⊤) :
    IsArtinSchreierFinite (ResidueField V) := by
  subst hV
  let f : K →+* ResidueField (⊤ : ValuationSubring K) :=
    (residue (⊤ : ValuationSubring K)).comp ((RingHom.id K).codRestrict
      (⊤ : ValuationSubring K).toSubring fun _ => trivial)
  refine h.of_ringEquiv (RingEquiv.ofBijective f ⟨f.injective, fun y => ?_⟩)
  obtain ⟨x, rfl⟩ := residue_surjective y
  exact ⟨x, rfl⟩

section Extensions

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A finite separable extension has only finitely many intermediate fields. -/
theorem finite_setOf_le (F : IntermediateField K Ω) [FiniteDimensional K F]
    [Algebra.IsSeparable K F] : {E : IntermediateField K Ω | E ≤ F}.Finite := by
  have : Finite (IntermediateField K F) :=
    Field.finite_intermediateField_of_exists_primitive_element K F
      (Field.exists_primitive_element K F)
  refine (Set.finite_range fun E : IntermediateField K F => lift E).subset fun E hE => ?_
  exact ⟨restrict hE, lift_restrict hE⟩

/-- An intermediate field `E` is contained in `F` if all automorphisms that fix the elements of `F`
fix the elements of `E`. -/
theorem le_of_forall_apply_eq [PerfectField K] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    {E F : IntermediateField K Ω}
    (h : ∀ g : Ω ≃ₐ[K] Ω, (∀ x ∈ F, g x = x) → ∀ x ∈ E, g x = x) : E ≤ F := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  have : IsGalois K Ω := {}
  rw [← InfiniteGalois.fixedField_fixingSubgroup F]
  intro x hx
  refine (mem_fixedField_iff _ _).2 fun g hg => h g ?_ x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg

end Extensions

/-- **Artin–Schreier extensions.** Let `K` be a field of characteristic `p`, and let `β` be an
element of an extension such that `β ^ p - β` belongs to `K` and `β` does not. Then `K(β)` is a
Galois extension of degree `p`. -/
theorem isGalois_adjoin_simple {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ)
    [Fact p.Prime] [CharP K p] {β : Ω} {b : K} (hβ : β ^ p - β = algebraMap K Ω b)
    (hβK : β ∉ Set.range (algebraMap K Ω)) : IsGalois K K⟮β⟯ ∧ finrank K K⟮β⟯ = p := by
  have hy : (AdjoinSimple.gen K β) ^ p - AdjoinSimple.gen K β = algebraMap K K⟮β⟯ b :=
    Subtype.ext hβ
  have hgen : K⟮AdjoinSimple.gen K β⟯ = ⊤ := by
    refine map_injective K⟮β⟯.val ?_
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  refine ⟨TauCeti.ArtinSchreier.isGalois hy hgen,
    TauCeti.ArtinSchreier.finrank_eq hy hgen fun w hw => hβK ?_⟩
  -- otherwise `β` differs from an element of `K` by an element of the prime field
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h1 : (β - algebraMap K Ω w) ^ p = β - algebraMap K Ω w := by
    rw [sub_pow_char, ← map_pow, ← sub_eq_zero, sub_sub_sub_comm, hβ, ← hw, map_sub, sub_self]
  have h2 := (Subfield.mem_bot_iff_pow_eq_self Ω p).2 h1
  obtain ⟨c, hc⟩ := (bot_le : (⊥ : Subfield Ω) ≤ (algebraMap K Ω).fieldRange) h2
  exact ⟨c + w, by rw [map_add, hc, sub_add_cancel]⟩

/-- **Finitely many Artin–Schreier extensions.** Let `L` be a perfect field of characteristic `p`
that is Artin–Schreier finite. Then `L` has only finitely many Galois extensions of degree `p`. -/
theorem IsArtinSchreierFinite.finite_setOf_isGalois {L : Type u} [Field L] [PerfectField L] (p : ℕ)
    [Fact p.Prime] [CharP L p] (h : IsArtinSchreierFinite L) :
    {E : IntermediateField L (AlgebraicClosure L) | IsGalois L E ∧ finrank L E = p}.Finite := by
  let Ω := AlgebraicClosure L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : Normal L Ω := IsAlgClosure.normal L Ω
  have : IsGalois L Ω := {}
  have htop : (⊤ : ValuationSubring Ω).comap (algebraMap L Ω) = ⊤ :=
    ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial
  have : CharP (ResidueField ((⊤ : ValuationSubring Ω).comap (algebraMap L Ω))) p :=
    charP_residueField p _
  obtain ⟨T, hT, hTn⟩ := exists_finite_forall_mem_of_index_eq (K := L) (Ω := Ω) (O := ⊤) (p := p)
    (by rw [htop]; exact isTame_top p) (h.residueField_of_eq_top htop)
  have : Finite T := hT
  have : FiniteDimensional L (adjoin L T) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine (finite_setOf_le (adjoin L T)).subset ?_
  rintro E ⟨hE, hEp⟩
  refine le_of_forall_apply_eq fun g hg x hx => ?_
  have hn : E.fixingSubgroup.Normal := by
    rw [← restrictNormalHom_ker]
    infer_instance
  have : FiniteDimensional L E := FiniteDimensional.of_finrank_pos (by
    rw [hEp]
    exact (Fact.out : p.Prime).pos)
  obtain ⟨S, hS, hSE⟩ : ∃ S : Set Ω, S.Finite ∧ adjoin L S = E :=
    IntermediateField.fg_def.1 (IntermediateField.essFiniteType_iff.1 inferInstance)
  have hopen : IsOpenSubgroup E.fixingSubgroup := ⟨S, hS, fun g hg => by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have h1 : adjoin L S ≤ fixedField (Subgroup.zpowers g) := adjoin_le_iff.2 fun x hx =>
      mem_fixedField_zpowers_iff.2 (hg x hx)
    exact mem_fixedField_zpowers_iff.1 (h1 (hSE ▸ hx))⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hTn E.fixingSubgroup hn (by
    rw [← finrank_eq_fixingSubgroup_index, hEp]) hopen g fun x hx =>
      hg x (subset_adjoin L T hx)) x hx

/-- **Artin–Schreier finite fields.** Let `K` be a perfect field of characteristic `p` such that
every finite extension of `K` has only finitely many Galois extensions of degree `p`. Then `K` is
Artin–Schreier finite. -/
theorem isArtinSchreierFinite_of_forall_finite {K : Type u} [Field K] [PerfectField K] (p : ℕ)
    [Fact p.Prime] [CharP K p]
    (h : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      {E : IntermediateField L (AlgebraicClosure L) | IsGalois L E ∧ finrank L E = p}.Finite) :
    IsArtinSchreierFinite K := by
  intro l _ _ _ p' _ hp'
  have hlp : CharP l p := charP_of_injective_algebraMap (algebraMap K l).injective p
  obtain rfl : p = p' := CharP.eq l hlp hp'
  have : PerfectField l := Algebra.IsAlgebraic.perfectField (K := K)
  let Λ := AlgebraicClosure l
  let 𝒮 : Set (IntermediateField l Λ) := {E | IsGalois l E ∧ finrank l E = p}
  have : Finite 𝒮 := h l
  have hfd (E : 𝒮) : FiniteDimensional l E.1 := FiniteDimensional.of_finrank_pos (by
    rw [show finrank l E.1 = p from E.2.2]
    exact (Fact.out : p.Prime).pos)
  let M : IntermediateField l Λ := ⨆ E : 𝒮, E.1
  have : FiniteDimensional l M := IntermediateField.finiteDimensional_iSup_of_finite
  obtain ⟨T, hT, hTM⟩ : ∃ T : Set Λ, T.Finite ∧ adjoin l T = M :=
    IntermediateField.fg_def.1 (IntermediateField.essFiniteType_iff.1 inferInstance)
  refine finite_quotient_artinSchreierGroup_of_forall_exists (Λ := Λ) p hT
    (fun t _ => Algebra.IsAlgebraic.isAlgebraic t) fun b => ?_
  -- a root of the polynomial
  have hq1 : (Polynomial.X + Polynomial.C b : Polynomial l).degree < p := by
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero Λ
    (Polynomial.X ^ p - (Polynomial.X + Polynomial.C b) : Polynomial l) (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
      exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hβb : β ^ p - β = algebraMap l Λ b := by
    rw [map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hβ
    rw [hβ, add_sub_cancel_left]
  refine ⟨β, ?_, hβb⟩
  rw [hTM]
  by_cases hβl : β ∈ Set.range (algebraMap l Λ)
  · obtain ⟨w, rfl⟩ := hβl
    exact M.algebraMap_mem w
  · exact le_iSup (fun E : 𝒮 => E.1) ⟨_, isGalois_adjoin_simple p hβb hβl⟩
      (mem_adjoin_simple_self l β)

end P0086.Tame
