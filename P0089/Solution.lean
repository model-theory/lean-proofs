module

public import Formalized.P0089.All

/-!
# Two quantifiers, but not one, define henselian valuation rings with PAC residue field

The theorems of `P0089.Challenge` with their proofs. The definitions of pseudo-algebraically closed
fields, of fields that contain the algebraic closure of their prime field, of elementarily
equivalent fields and of the language of fields are those of the library, in `Formalized.P0089.Defs`
and `Formalized.P0089.FieldLanguage`. The other four definitions of `P0089.Challenge` are repeated
here word for word. The proofs are in `Formalized.P0089` and `Formalized.P0089.All`. The library
works with formulas of the language of fields. So in the proof of the last theorem, a formula of the
language of rings is regarded as a formula of this larger language.
-/

@[expose] public section

open FirstOrder FirstOrder.Ring IsLocalRing Polynomial

universe u v

namespace P0089

/-! ### The definitions of `P0089.Challenge` -/

/-- The **set that the formula `φ(x)` defines** in the field `K`: the set of all `x` in `K` for
which `φ(x)` is true. -/
def definedSet (K : Type*) [Field K] (φ : Language.ring.Formula (Fin 1)) : Set K :=
  letI := compatibleRingOfRing K
  {x | φ.Realize fun _ => x}

/-- The set that the **separated formula** `∃ y, g(x) = h₁(y) / h₂(y)` defines in the field `K`.
(Anscombe and Boissonneau, Remark 3.4.) -/
def separatedSet (K : Type*) [Field K] (g h₁ h₂ : ℤ[X]) : Set K :=
  {x | ∃ y : K, aeval x g = aeval y h₁ / aeval y h₂}

/-- The formula `φ(x)` **defines the valuation rings over `k`**: in every henselian valued field
whose residue field is elementarily equivalent to `k`, it defines the valuation ring. -/
def DefinesValuationRings (k : Type u) [Field k] (φ : Language.ring.Formula (Fin 1)) : Prop :=
  ∀ (K : Type v) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
    ElemEquiv (ResidueField O) k → definedSet K φ = O

/-- The formulas `Φ(x)` of a language `L` that are obtained by finitely many conjunctions and
disjunctions from **formulas with one quantifier**, that is, from formulas `∃ y, θ(x, y)` with a
quantifier-free formula `θ`. -/
inductive IsCombination {L : Language} : L.Formula (Fin 1) → Prop
  | ex {θ : L.BoundedFormula (Fin 1) 1} (hθ : θ.IsQF) : IsCombination θ.ex
  | inf {Φ Ψ : L.Formula (Fin 1)} (hΦ : IsCombination Φ) (hΨ : IsCombination Ψ) :
      IsCombination (Φ ⊓ Ψ)
  | sup {Φ Ψ : L.Formula (Fin 1)} (hΦ : IsCombination Φ) (hΨ : IsCombination Ψ) :
      IsCombination (Φ ⊔ Ψ)

/-! ### Comparison with the library -/

theorem Defines.definesValuationRings {k : Type u} [Field k]
    {φ : Language.ring.Formula (Fin 1)} (h : Defines.{u, v} k φ) :
    DefinesValuationRings.{u, v} k φ := fun K _ O _ hO => Set.ext fun x => h K O hO x

theorem DefinesValuationRings.defines {k : Type u} [Field k]
    {φ : Language.ring.Formula (Fin 1)} (h : DefinesValuationRings.{u, v} k φ) :
    Defines.{u, v} k φ := fun K _ O _ hO x => Set.ext_iff.1 (h K O hO) x

/-- What it says that a separated formula defines the valuation ring. -/
theorem separatedSet_eq_iff {K : Type*} [Field K] (O : ValuationSubring K) (g h₁ h₂ : ℤ[X]) :
    separatedSet K g h₁ h₂ = O ↔
      ∀ x : K, (∃ y : K, aeval x g = aeval y h₁ / aeval y h₂) ↔ x ∈ O :=
  Set.ext_iff

/-- The combinations of formulas with one quantifier in the language of fields are those of the
library. -/
theorem IsCombination.isOneQuantifierComb {Φ : fieldLanguage.Formula (Fin 1)}
    (h : IsCombination Φ) : IsOneQuantifierComb Φ := by
  induction h with
  | ex hθ => exact .ex hθ
  | inf _ _ ihΦ ihΨ => exact ihΦ.inf ihΨ
  | sup _ _ ihΦ ihΨ => exact ihΦ.sup ihΨ

/-- A combination of formulas with one quantifier in the language of rings is also one in the
language of fields. -/
theorem IsCombination.isOneQuantifierComb_onFormula {Φ : Language.ring.Formula (Fin 1)}
    (h : IsCombination Φ) : IsOneQuantifierComb (ringToField.onFormula Φ) := by
  induction h with
  | ex hθ => exact P0089.isOneQuantifierComb_onFormula hθ
  | inf _ _ ihΦ ihΨ => exact ihΦ.inf ihΨ
  | sup _ _ ihΦ ihΨ => exact ihΦ.sup ihΨ

/-! ### The theorems -/

theorem exists_two_quantifier_formula (k : Type u) [Field k] (hk : IsPAC k)
    (hk' : ¬ ContainsAlgClosurePrimeField k) :
    ∃ θ : Language.ring.BoundedFormula (Fin 1) 2, θ.IsQF ∧
      DefinesValuationRings.{u, v} k θ.ex.ex := by
  obtain ⟨θ, hθ, h⟩ := two_quantifiers.{u, v} k hk hk'
  exact ⟨θ, hθ, h.definesValuationRings⟩

theorem eq_valuationRing (k : Type u) [Field k] (hk : IsPAC k)
    (hk' : ¬ ContainsAlgClosurePrimeField k) :
    (∃ f : ℤ[X], f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom k)).Separable ∧
      ∀ x : k, aeval x f ≠ 0) ∧
    ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom k)).Separable →
      (∀ x : k, aeval x f ≠ 0) →
        ∀ (K : Type v) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
          ElemEquiv (ResidueField O) k → (∀ y : K, aeval y f ≠ 0) ∧
            {x : K | ∃ y z : K, x = z / (aeval y f * aeval z f)} = O := by
  constructor
  · obtain ⟨f, hf, hd, hs, hz⟩ := exists_int_polynomial k hk'
    exact ⟨f, hf, by omega, hs, hz⟩
  · intro f hf hd hs hz K _ O _ hO
    obtain ⟨h, h'⟩ := range_eq_of_isPAC hk hd (by simp [hf.leadingCoeff]) hs hz O hO
    refine ⟨h, h' ▸ Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, z, rfl⟩
      exact ⟨(y, z), rfl⟩
    · rintro ⟨⟨y, z⟩, rfl⟩
      exact ⟨y, z, rfl⟩

theorem powerSeries_not_definable (k : Type u) [Field k] (hk : IsPAC k)
    (Φ : fieldLanguage.Formula (Fin 1)) (hΦ : IsCombination Φ) :
    {x : LaurentSeries k | Φ.Realize fun _ => x} ≠
      Set.range fun f : PowerSeries k => (f : LaurentSeries k) := fun hall =>
  not_forall_realize_iff_mem_powerSeriesRing hk hΦ.isOneQuantifierComb fun x =>
    (Set.ext_iff.1 hall x).trans LaurentSeries.mem_powerSeriesRing.symm

theorem no_one_quantifier_formula (k : Type u) [Field k] (hk : IsPAC k) :
    (∀ Φ : Language.ring.Formula (Fin 1), IsCombination Φ →
      ¬ DefinesValuationRings.{u, u} k Φ) ∧
    ∀ g h₁ h₂ : ℤ[X], ¬ ∀ (K : Type u) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      ElemEquiv (ResidueField O) k → separatedSet K g h₁ h₂ = O := by
  refine ⟨fun Φ hΦ hall => ?_, fun g h₁ h₂ hall => ?_⟩
  · refine not_forall_henselian_realize_iff hk hΦ.isOneQuantifierComb_onFormula
      fun K _ O _ hO x => ?_
    let := compatibleRingOfRing K
    exact (ringToField.realize_onFormula Φ).trans (hall.defines K O hO x)
  · refine not_forall_exists_aeval_eq_iff hk (g.map (Int.castRingHom _))
      (h₁.map (Int.castRingHom _)) (h₂.map (Int.castRingHom _)) fun x => ?_
    simpa only [aeval_map_intCastRingHom] using (separatedSet_eq_iff _ g h₁ h₂).1
      (hall (LaurentSeries k) (LaurentSeries.powerSeriesRing k) (elemEquiv_residueField k)) x

end P0089
