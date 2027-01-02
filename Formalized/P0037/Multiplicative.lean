module

public import Formalized.P0037.Criterion
import Mathlib.Tactic.FinCases

/-!
# The additive and multiplicative generics coincide

Multiplication by nonzero independent parameters preserves the additive generic type.
The finite-cover argument then also characterizes this type by finite coverings of
the multiplicative group.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal Set

namespace P0037

/-- The usual finite-translates definition of a generic of the multiplicative group,
viewed as a type in the field. -/
def MultiplicativeGeneric (L : Language.{u, v}) {K : Type w} [Field K] [L.Structure K]
    (C : Set K) (x : K) : Prop :=
  x ≠ 0 ∧ ∀ D : Set K, C.Definable₁ L D → x ∈ D →
    ∃ s : Finset K, (∀ c ∈ s, c ≠ 0) ∧ ∀ y : K, y ≠ 0 → ∃ c ∈ s, y * c ∈ D

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] [Infinite K] {C D : Set K}
  [SmallerThan κ C] {x : K}

include κ

section Scale

variable [FieldStructure L K] [IsSimpleIn L K] {c : K}

/-- An additive generic is nonzero. -/
theorem Generic.ne_zero (ht : (L.completeTheory K).IsStable) (hx : Generic L C x) : x ≠ 0 := by
  intro e
  subst x
  have hd : L.Dominates C ∅ {(0 : K)} := by
    apply dom_of_fixed
    intro σ _
    obtain ⟨ρ, hr⟩ := FieldStructure.equiv σ
    exact fixes_one ((hr 0).trans (map_zero ρ))
  have hi := hd {(1 : K)} (forkIndep_of_subset (empty_subset _) _)
  obtain ⟨σ, _, he⟩ := hx.translate_set ht hi (show (1 : K) ∈ {1} from rfl)
  obtain ⟨ρ, hr⟩ := FieldStructure.equiv σ
  exact zero_ne_one (by simpa only [hr, map_zero, zero_add] using he)

private theorem Generic.translate_fixed [SmallerThan κ D] (ht : (L.completeTheory K).IsStable)
    (hx : Generic L C x) (hi : L.ForkIndep C {x} D) {b : K}
    (hb : ∀ σ : K ≃[L] K, σ.Fixes (C ∪ D) → σ b = b) :
    ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧ σ x = x + b := by
  have hd : L.Dominates C D (D ∪ {b}) := dom_of_fixed fun σ hσ =>
    (hσ.mono subset_union_right).union (fixes_one (hb σ hσ))
  obtain ⟨σ, hσ, he⟩ := hx.translate_set ht (hd _ hi.symm).symm (show b ∈ D ∪ {b} from .inr rfl)
  exact ⟨σ, hσ.mono (union_subset_union_right _ subset_union_left), he⟩

/-- Multiplication by a nonzero parameter preserves the generic over that parameter. -/
theorem Generic.scale [SmallerThan κ D] (ht : (L.completeTheory K).IsStable)
    (hx : Generic L C x) (hi : L.ForkIndep C {x} D) (hc : c ∈ D) (hne : c ≠ 0) :
    ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧ σ x = c * x := by
  obtain ⟨ρ, hρ, hy⟩ := exists_fixes_forkIndep L C {x} (D ∪ {x})
  rw [image_singleton] at hy
  have hi' : L.ForkIndep C {x} (D ∪ {ρ x}) := by indep only [hi, hy]
  have hg := hx.image hρ
  obtain ⟨σ, hσ, hs⟩ := hx.translate_fixed ht hi' (b := ρ x / c) fun τ hτ => by
    obtain ⟨r, hr⟩ := FieldStructure.equiv τ
    rw [hr, map_div₀, ← hr (ρ x), ← hr c, hτ _ (.inr (.inr rfl)), hτ _ (.inr (.inl hc))]
  obtain ⟨τ, hτ, ht'⟩ := hg.translate_fixed ht hy (b := c * x) fun η hη => by
    rw [mul_map, hη _ (.inr (.inl hc)), hη _ (.inr (.inr rfl))]
  have hx' := hx.extend subset_union_left hi.union_base
  have hy' := hg.extend subset_union_left (hy.mono_right subset_union_left).union_base
  obtain ⟨η, hη, he⟩ := hx'.unique ht hy'
  have hσ' := hσ.mono (union_subset_union_right _ subset_union_left)
  have hτ' := hτ.mono (union_subset_union_right _ subset_union_left)
  refine ⟨σ.symm.comp (τ.comp η), hσ'.symm.comp (hτ'.comp hη), ?_⟩
  apply σ.injective
  rw [Language.Equiv.comp_apply, Language.Equiv.apply_symm_apply,
    Language.Equiv.comp_apply, he, ht', mul_map, hs, hσ' _ (.inr hc),
    mul_add, mul_div_cancel₀ _ hne, add_comm]

end Scale

variable [CompatibleRing K]

omit κ [BigMonster L κ K] [RegularUncountable κ] [Infinite K] in
/-- Pull back a unary definition along multiplication by a parameter. -/
theorem mul_definable (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    {A : Set K} (h : A.Definable₁ L D) {c : K} (hc : c ∈ A) :
    A.Definable₁ L {x | x * c ∈ D} := by
  have hf : A.DefinableMap L (fun v : Fin 1 → K => ![v 0, c]) := by
    intro i
    fin_cases i
    · exact DefinableFun.proj L
    exact definableFun_const L _ hc
  have he : A.DefinableFun L (fun v : Fin 1 → K => v 0 * c) := by
    simpa using! DefinableFun.comp hf
      ((DefinableFun.fun_symbol (ι.onFunction mulFunc)).mono (empty_subset A))
  exact Definable.preimage_map (F := fun (v : Fin 1 → K) (_ : Fin 1) => v 0 * c) (fun _ => he) h

/-- A definable set in the additive generic has finitely many multiplicative translates
covering the multiplicative group. -/
theorem Generic.multiplicativeGeneric (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) (hx : Generic L C x) :
    MultiplicativeGeneric L C x := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion ι
  refine ⟨hx.ne_zero ht, fun D hd hmem => ?_⟩
  apply hx.covering (P := fun z => z ≠ 0) (op := (· * ·)) ht hd hmem (hx.ne_zero ht)
    _ (fun σ a b => mul_map σ a b) (mul_definable ι)
  · intro M _ a t hg hi hne
    obtain ⟨σ, hσ, he⟩ := hg.scale ht hi (show t ∈ {t} from rfl) hne
    exact ⟨σ, hσ.mono subset_union_left, he⟩
  intro σ z hz
  obtain ⟨r, hr⟩ := FieldStructure.equiv σ
  rw [hr]
  exact (map_ne_zero r).2 hz

/-- Every definable set meeting a multiplicative generic also contains the additive
generic over its parameters. -/
theorem MultiplicativeGeneric.generic (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) (hx : MultiplicativeGeneric L C x) :
    Generic L C x := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion ι
  obtain ⟨y, hy⟩ := exists_generic (C := C) ι ht
  apply FormulaGeneric.generic ι ht
  intro D hd hmem
  apply hy.formulaGeneric ι ht _ hd
  obtain ⟨s, hn, hs⟩ := hx.2 _ hd hmem
  obtain ⟨σ, hσ, hi⟩ := exists_fixes_forkIndep L C {y} (s : Set K)
  rw [image_singleton] at hi
  obtain ⟨b, hb, hmem⟩ := hs (σ y) ((hy.image hσ).ne_zero ht)
  obtain ⟨τ, hτ, he⟩ := (hy.image hσ).scale ht hi (show b ∈ (s : Set K) from hb) (hn b hb)
  rw [unary_image hd hσ, unary_image hd (hτ.mono subset_union_left), he, mul_comm]
  exact hmem

/-- Additive and multiplicative generic types coincide in infinite stable fields. -/
theorem formulaGeneric_iff_multiplicativeGeneric (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) :
    FormulaGeneric L C x ↔ MultiplicativeGeneric L C x := by
  rw [← generic_iff_formulaGeneric ι ht]
  exact ⟨Generic.multiplicativeGeneric ι ht, MultiplicativeGeneric.generic ι ht⟩

end P0037
