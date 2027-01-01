module

public import Formalized.P0027.Cases
public import Formalized.P0027.Chain

/-!
# P0027: an extension with a given standard system

This file contains Theorem 1.3 of the paper (`P0027.exists_extension`), on which the answer to the
question in `Formalized.P0027` rests. Let `K` be a countable nonstandard model of Peano arithmetic,
and let `S` be an arithmetically closed family of sets of natural numbers that contains the standard
system of `K`, is different from the family of all sets, and has cardinality at most `ℵ₁`. Then `K`
has a cofinal elementary extension `M` of cardinality `ℵ₁` with the standard system `S`, such that
every minimal cofinal extension of `M` fills the standard cut of `M`.

The model `M` is the union of the chain in `Formalized.P0027.Chain`. Its extensions are studied in
`Formalized.P0027.Cases`. The theorem does not depend on Shelah's theorem.

The file also contains the well-known fact that every consistent theory that contains Peano
arithmetic has a countable nonstandard model (`P0027.exists_countable_nonstandard`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

namespace P0027

universe u

/-- **Theorem 1.3** of the paper. Let `K` be a countable nonstandard model of Peano arithmetic, and
let `S` be an arithmetically closed family of sets of natural numbers that contains the standard
system of `K`, is different from the family of all sets, and has cardinality at most `ℵ₁`. Then `K`
has a cofinal elementary extension `M` of cardinality `ℵ₁` with the standard system `S` such that
the following is true for every proper cofinal elementary extension `N` of `M`. Below every
nonstandard element of `M` there is an element of `N` that does not belong to `M`. If `N` is a
minimal extension of `M`, then `N` fills the standard cut of `M`. -/
theorem exists_extension {K : Type} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable K]
    (hK : ∃ e : K, IsNonstandardElement e) {S : Set (Set ℕ)} (hS : ArithClosed S)
    (hKS : standardSystem K ⊆ S) (hne : S ≠ Set.univ) (hcard : #S ≤ ℵ₁) :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (i : K → M), IsElementary i ∧
      IsCofinalMap i ∧ #M = ℵ₁ ∧ standardSystem M = S ∧
      ∀ (N : Type u) [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (j : M → N), IsElementary j →
        ¬Function.Surjective j → IsCofinalMap j →
          (∀ b : M, IsNonstandardElement b → ∃ y : N, y ∉ Set.range j ∧ y < j b) ∧
            (IsMinimalExtension j → FillsStandardCut j) := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ S := by
    by_contra! h
    exact hne (Set.eq_univ_of_forall h)
  -- the large model, and the image of `K` in it
  obtain ⟨V, _, _, k, hk, hV⟩ := exists_saturated K
  have hcount : (hk.range : Set V).Countable := Set.countable_range k
  have hns : ∃ t ∈ hk.range, IsNonstandardElement t := by
    obtain ⟨e, he⟩ := hK
    exact ⟨k e, ⟨e, rfl⟩, (hk.isNonstandardElement_iff e).mpr he⟩
  have hsys : hk.range.standardSystem ⊆ S := by
    rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩
    exact hKS ⟨B, hk.setOf_mem B⟩
  obtain ⟨M, hKM, hcof, hM, hMS, hr'⟩ := exists_model hV hcount hns hS hsys hcard r
  have hrM : r ∉ M.standardSystem := hMS ▸ hr
  have hi : IsElementary fun x : K ↦ (⟨k x, hKM ⟨x, rfl⟩⟩ : M) := fun n φ v ↦
    (hk n φ v).trans (M.isElementary_val n φ fun i ↦ ⟨k (v i), hKM ⟨v i, rfl⟩⟩).symm
  refine ⟨M, inferInstance, inferInstance, _, hi, ?_, hM, M.standardSystem_eq.trans hMS, ?_⟩
  · intro y
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcof y y.2
    exact ⟨x, hx⟩
  · intro N _ _ j hj hsurj hcofj
    obtain ⟨x, hx⟩ := not_forall.mp hsurj
    obtain ⟨𝒰, h𝒰⟩ := exists_realizes hj x
    have hp := h𝒰.isPoint hcofj hx
    refine ⟨fun b hb ↦ h𝒰.exists_lt (hr'.newBelow hrM hp b.2 ?_), fun hmin ↦
      h𝒰.fillsStandardCut (hr'.fillsCut hV hrM hp (h𝒰.selective hmin))⟩
    exact (M.isElementary_val.isNonstandardElement_iff b).mpr hb

/-- Every consistent theory that contains Peano arithmetic has a countable nonstandard model. -/
theorem exists_countable_nonstandard (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] [Entailment.Consistent T] :
    ∃ (K : Type) (_ : ORingStructure K) (_ : K↓[ℒₒᵣ] ⊧* 𝗣𝗔), K↓[ℒₒᵣ] ⊧* T ∧ Countable K ∧
      ∃ e : K, IsNonstandardElement e := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔) inferInstance
  obtain ⟨M₀, _, hT, -⟩ :=
    exists_countermodel_of_unprovable (Entailment.Consistent.not_bot (𝓢 := T))
  have : M₀↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory hT
  obtain ⟨V, _, _, j, hj, hV⟩ := exists_saturated M₀
  -- a nonstandard element of a large model
  obtain ⟨e, he⟩ := hV.exists_forall (P := fun (n : ℕ) (x : V) ↦ (n : V) < x)
    (fun n ↦ by show_over) fun s ↦
      ⟨((s.sup id + 1 : ℕ) : V), fun n hn ↦ by
        exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
  -- it generates a countable submodel
  obtain ⟨K₀, hK₀⟩ := Submodel.exists_countable V
  let K := K₀.hull e
  have hK : ((K : Submodel V) : Set V).Countable := Submodel.countable_hull hK₀ e
  refine ⟨K, inferInstance, inferInstance, ?_, hK.to_subtype, ⟨e, K₀.self_mem_hull e⟩,
    (K.isElementary_val.isNonstandardElement_iff _).mp he⟩
  exact models_theory_iff.mpr fun σ hσ ↦ (K.isElementary_val.models_iff σ).mpr
    ((hj.models_iff σ).mp (models_theory_iff.mp hT σ hσ))

end P0027
