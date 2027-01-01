module

public import Formalized.P0086.Tame.ImmediatePattern
public import Formalized.P0086.Tame.Transfer
public import Mathlib.ModelTheory.Skolem
import Formalized.Common.NTP2Models
import Formalized.Common.NTP2OneVariable
import Formalized.Common.Skolem
import Formalized.Common.ValuedFieldNIP

/-!
# P0086: a regular array from a failure of NTP₂

Let `(K, V)` be a tame field such that the theory of its residue field is NTP₂, and suppose that the
theory of the valued field `K` is not NTP₂. We construct a tame field `U` with Skolem functions that
is a monster model of the theory of `K`, and a regular array in `U` to which the theorem on patterns
with an immediate extension can be applied (`P0086.Tame.exists_patternStage`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing Set TauCeti ValuationSubring

universe u

namespace P0086.Tame

attribute [local instance] orderedGroupStructure Ring.compatibleRingOfRing

/-- The language of valued fields with functions for the solutions of formulas. -/
abbrev skolemLang : Language.{0, 0} := valLang.sum valLang.skolem₁

/-- The inclusion of the language of valued fields. -/
abbrev toSkolemLang : valLang →ᴸ skolemLang := LHom.sumInl

/-- A regular array over a set is regular over the closure of this set, if we only take the middle
rows. -/
theorem IsRegularArray.middleRows {L : Language.{0, 0}} {U : Type} [Field U] [L.Structure U]
    {β : Type} {N : Set U} {c : ℚ → ℤ × β → U} (hc : IsRegularArray L N c) (r : ℚ) :
    IsRegularArray L N (middleRows c r) := by
  refine ⟨fun i => (hc.row i).mono (union_subset_union_right _ ?_), ?_⟩
  · rintro _ ⟨i', hi', k, rfl⟩
    exact ⟨i', fun h => hi' (Subtype.ext h), k, rfl⟩
  · exact (isIndiscernibleSeq_union_entries hc.rows (f := fun i : Ioo (-r) r => (i : ℚ))
      (fun i i' h => h) (Q := ∅) fun i hi => hi.elim).mono subset_union_left

/-- **The monster model.** -/
theorem exists_monster_of_not_isNTP2 {K : Type u} [Field K] {V : ValuationSubring K}
    (hV : V.IsTame) (hres : (Language.ring.completeTheory (ResidueField V)).IsNTP2)
    (hnot : ¬ (letI := V.valStructure; valLang.completeTheory K).IsNTP2) :
    ∃ (U : Type) (_ : Field U) (W : ValuationSubring U) (_ : skolemLang.Structure U)
      (κ : Cardinal.{0}) (_ : RegularUncountable κ) (_ : BigMonster skolemLang κ U) (m k : ℕ)
      (φ : valLang.Formula (Unit ⊕ Fin m)) (b : ℚ → ℤ → Fin m → U),
      W.IsTame ∧ IsSkolemExpansion toSkolemLang W ∧
        (Language.ring.completeTheory (ResidueField W)).IsNTP2 ∧
          skolemLang.MutuallyIndiscernible ∅ b ∧
            (∀ i (s : Finset ℤ), s.card = k →
              ¬ ∃ a : Unit → U, ∀ j ∈ s, W.Realize φ (Sum.elim a (b i j))) ∧
                ∃ a : Unit → U, ∀ i, W.Realize φ (Sum.elim a (b i 0)) := by
  let := V.valStructure
  obtain ⟨m, ψ, M, _, _, hMK, hM⟩ := Theory.exists_hasTreePropertyTwo_fin_one hnot
  have hKM : K ≅[valLang] M :=
    elementarilyEquivalent_iff.2 fun σ => (realize_iff_of_model_completeTheory K M σ).symm
  -- the formula in the language with Skolem functions
  let φ : valLang.Formula (Unit ⊕ Fin m) := ψ.relabel (Sum.map (fun _ => ()) id)
  have hφM : (toSkolemLang.onFormula φ).HasTreePropertyTwoIn M := by
    obtain ⟨k, b, hk, hpath⟩ := hM
    have key (a : Unit → M) (z : Fin m → M) : (toSkolemLang.onFormula φ).Realize (Sum.elim a z) ↔
        ψ.Realize (Sum.elim (fun _ => a ()) z) := by
      refine (toSkolemLang.realize_onFormula φ).trans ?_
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    refine ⟨k, b, fun i J hJ ⟨a, ha⟩ =>
      hk i J hJ ⟨fun _ => a (), fun j hj => (key a _).1 (ha j hj)⟩, fun g l => ?_⟩
    obtain ⟨a, ha⟩ := hpath g l
    refine ⟨fun _ => a 0, fun i hi => (key _ _).2 ?_⟩
    have h1 : (fun _ : Fin 1 => (fun _ : Unit => a 0) ()) = a := funext fun j => by
      rw [Subsingleton.elim j 0]
    rw [h1]
    exact ha i hi
  obtain ⟨κ, U, _, e, k, b, hκ, hU, -, hb, hk, hpath⟩ := hφM.exists_bigMonster ℚ ℤ
  have hMU := e.elementarilyEquivalent
  -- the structure of a valued field on `U`
  obtain ⟨S, hS⟩ : ∃ S : valLang.Structure U, S = toSkolemLang.reduct U := ⟨_, rfl⟩
  have hexp : toSkolemLang.IsExpansionOn U := by
    rw [hS]
    exact toSkolemLang.isExpansionOn_reduct U
  have hMU' : M ≅[valLang] U := elementarilyEquivalent_iff.2 fun σ => by
    rw [← toSkolemLang.realize_onSentence M σ, ← toSkolemLang.realize_onSentence U σ]
    exact hMU.realize_sentence _
  have hKU := hKM.trans hMU'
  have : U ⊨ Theory.valuedField := hKU.theory_model_iff.1 inferInstance
  obtain ⟨_, W, rfl⟩ := exists_valStructure_eq U
  let := W.valStructure
  have hreal {α : Type} (χ : valLang.Formula α) (x : α → U) :
      (toSkolemLang.onFormula χ).Realize x ↔ W.Realize χ x := toSkolemLang.realize_onFormula χ
  refine ⟨U, inferInstance, W, inferInstance, κ, hκ, hU, m, k, φ, b,
    isTame_of_elementarilyEquivalent hV hKU, ⟨hexp, fun S => ?_⟩, ?_, hb,
      fun i s hs ⟨a, ha⟩ => hk i s hs ⟨a, fun j hj => (hreal _ _).2 (ha j hj)⟩, ?_⟩
  · exact ⟨⟨toSkolemLang.substructureReduct S,
      Substructure.isElementary_substructureReduct hMU S⟩, rfl⟩
  · rwa [← completeTheory_residueField_eq hKU]
  · obtain ⟨a, ha⟩ := hpath fun _ => 0
    exact ⟨a, fun i => (hreal _ _).1 (ha i)⟩

/-- **Patterns with an immediate extension.** Let `(K, V)` be a tame field such that the theory of
its residue field is NTP₂, and suppose that the theory of the valued field `K` is not NTP₂. Then
there are a tame field `U` with Skolem functions that is a monster model of the theory of `K`, a
small substructure `N`, a sequence `e` of tuples that is indiscernible over `N`, a formula
`φ(x; y)`, and an element `a`, such that `φ(a; e 0)` is true, no element satisfies `k` of the
formulas `φ(x; e j)`, and for every element `y` of the closure of `N` and `e` there is an element of
`N` that is closer to `a` than `y`. -/
theorem exists_immediate_pattern_of_not_isNTP2 {K : Type u} [Field K] {V : ValuationSubring K}
    (hV : V.IsTame) (hres : (Language.ring.completeTheory (ResidueField V)).IsNTP2)
    (hnot : ¬ (letI := V.valStructure; valLang.completeTheory K).IsNTP2) :
    ∃ (U : Type) (_ : Field U) (W : ValuationSubring U) (_ : skolemLang.Structure U)
      (κ : Cardinal.{0}) (_ : RegularUncountable κ) (_ : BigMonster skolemLang κ U) (m k : ℕ)
      (φ : valLang.Formula (Unit ⊕ Fin m)) (e : ℤ → Fin m → U) (N : skolemLang.Substructure U)
      (a : U), W.IsTame ∧ IsSkolemExpansion toSkolemLang W ∧
        (Language.ring.completeTheory (ResidueField W)).IsNTP2 ∧
          (∀ s : Finset ℤ, s.card = k →
            ¬ ∃ y : U, ∀ j ∈ s, W.Realize φ (Sum.elim (fun _ => y) (e j))) ∧
              SmallerThan κ (N : Set U) ∧ skolemLang.IsIndiscernibleSeq (N : Set U) e ∧
                W.Realize φ (Sum.elim (fun _ => a) (e 0)) ∧
                  ∀ y ∈ Substructure.closure skolemLang
                    ((N : Set U) ∪ range fun p : ℤ × Fin m => e p.1 p.2),
                      ∃ d ∈ N, W.valuation (a - d) < W.valuation (a - y) := by
  obtain ⟨U, _, W, _, κ, _, _, m, k, φ, b, hT, hW, hres', hb, hk, a₀, ha₀⟩ :=
    exists_monster_of_not_isNTP2 hV hres hnot
  let φ' := toSkolemLang.onFormula φ
  have hφ' (x : Unit ⊕ Fin m → U) : φ'.Realize x ↔ W.Realize φ x := hW.realize_onFormula φ x
  -- the extraction of rows
  let c₀ (i : ℚ) (p : ℤ × Fin m) : U := b i p.1 p.2
  obtain ⟨c, hc, h⟩ := exists_isIndiscernibleSeq_of_rows (L := skolemLang) (κ := κ) c₀ (range a₀)
  have hrow (i : ℚ) : skolemLang.IsIndiscernibleSeq (∅ ∪ entries c {i}ᶜ)
      fun (j : ℤ) (y : Fin m) => c i (j, y) := by
    refine isIndiscernibleSeq_row_of_rows (κ := κ) (c₁ := c₀) (fun i => ?_) (fun ψ F hψ => ?_) i
    · refine (hb i).mono (union_subset_union_right _ ?_)
      rintro _ ⟨i', hi', p, rfl⟩
      exact ⟨i', hi', p.1, p.2, rfl⟩
    · obtain ⟨ρ, hρ, h1⟩ := h (ψ.relabel (Sum.map (inclusion (empty_subset _)) id)) F (by
        rw [Formula.realize_relabel, Sum.elim_comp_map]
        exact hψ)
      rw [Formula.realize_relabel, Sum.elim_comp_map] at h1
      exact ⟨ρ, hρ, h1⟩
  have hreg : IsRegularArray skolemLang (∅ : Set U) c := ⟨hrow, hc.mono (empty_subset _)⟩
  -- the first stage
  have hsmall : SmallerThan κ (Substructure.closure skolemLang (∅ : Set U) : Set U) :=
    smallerThan_closure (κ := κ) _
  let x₀ : PatternStage skolemLang κ c :=
    { N := Substructure.closure skolemLang ∅
      r := 1
      a := a₀ ()
      small := hsmall
      pos := one_pos
      isRegularArray := (hreg.middleRows 1).closure
      rows := by
        have h1 := isIndiscernibleSeq_closure ((isIndiscernibleSeq_union_entries hc
          (f := fun i : Ioo (-1 : ℚ) 1 => (i : ℚ)) (fun i i' h => h) (Q := ∅)
            fun i hi => hi.elim).mono subset_union_left)
        refine h1.mono (union_subset (Substructure.closure_mono (empty_subset _)) ?_)
        rintro _ rfl
        exact Substructure.subset_closure ⟨(), rfl⟩ }
  have hk' (s : Finset ℤ) (hs : s.card = k) :
      ¬ ∃ y : U, ∀ j ∈ s, W.Realize φ (Sum.elim (fun _ => y) fun z => c 0 (j, z)) := by
    rintro ⟨y, hy⟩
    obtain ⟨ρ, -, h1⟩ := h ((φ'.commonSolution s).relabel fun p => Sum.inr (0, (p.1, p.2))) {0} (by
      rw [Formula.realize_relabel, Formula.realize_commonSolution]
      exact ⟨fun _ => y, fun j => (hφ' _).2 (hy j j.2)⟩)
    rw [Formula.realize_relabel, Formula.realize_commonSolution] at h1
    obtain ⟨y', hy'⟩ := h1
    exact hk (ρ 0) s hs ⟨y', fun j hj => (hφ' _).1 (hy' ⟨j, hj⟩)⟩
  have hx₀ : W.Realize φ (Sum.elim (fun _ => x₀.a) fun z => c 0 (0, z)) := by
    by_contra hn
    let u (_ : Unit) : range a₀ := ⟨a₀ (), (), rfl⟩
    let Ξ : skolemLang.Formula (range a₀ ⊕ (ℚ × (ℤ × Fin m))) :=
      ∼(φ'.relabel (Sum.elim (Sum.inl ∘ u) fun z => Sum.inr (0, ((0 : ℤ), z))))
    have hΞ (c' : ℚ → ℤ × Fin m → U) : Ξ.Realize (Sum.elim (↑) fun p => c' p.1 p.2) ↔
        ¬ W.Realize φ (Sum.elim (fun _ => a₀ ()) fun z => c' 0 (0, z)) := by
      rw [Formula.realize_not, Formula.realize_relabel, hφ', Sum.comp_elim]
      rfl
    obtain ⟨ρ, -, h1⟩ := h Ξ {0} ((hΞ c).2 hn)
    exact (hΞ fun i => c₀ (ρ i)).1 h1 (ha₀ (ρ 0))
  obtain ⟨N, a, h1, h2, h3, h4⟩ := exists_immediate_pattern hW hT hres' hk' x₀ hx₀
  exact ⟨U, inferInstance, W, inferInstance, κ, inferInstance, inferInstance, m, k, φ,
    fun j z => c 0 (j, z), N, a, hT, hW, hres', hk', h1, h2, h3, h4⟩

end P0086.Tame
