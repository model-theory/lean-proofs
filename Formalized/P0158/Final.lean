module

public import Formalized.P0158.Bound
public import Formalized.P0158.GridRank
public import Formalized.P0158.Sublang
public import Formalized.P0158.Defs
public import Formalized.P0050.Source
public import Formalized.Common.SaturatedReduct
public import Formalized.Common.Monster.Construction

/-!
# The theorem for arbitrary languages

`P0158.exists_finset_hasVCExponentOn_of_isNIP`: let `T` be a complete theory without the
independence property, let `p(w)` be a partial type of dp-rank at most one, and let `φ(w; x)` be a
formula. For every `r > 1` there is a finite part `p₀` of `p` such that `r` is a possible exponent
for `φ` with respect to `p₀`.

The proof has three steps.

* We take a saturated model `𝕄` of `T`. By `P0158.exists_finset_forall_exists_lt` every pair of
  formulas has a finite part of `p` and a number `N` that exclude grids of size `N`.
* We choose a countable sublanguage that contains the symbols of `φ` and of these finite parts for
  all pairs of its own formulas (`P0158.exists_countable_sublanguage`). For the complete theory of
  `𝕄` in this sublanguage the formulas of `p` in the sublanguage form a partial type of dp-rank at
  most one (`P0158.dpRankLE_completeTheory_of_grid`), and `𝕄` is still saturated. So
  `P0158.exists_card_le_rpow_of_saturated` gives the bound in `𝕄`.
* Every finite set in a model of `T` can be copied into `𝕄`
  (`P0050.Source.exists_finset_ncard_le`).
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Cardinal

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {l m : ℕ} {p : Set (L.Formula (Fin l))}

/-- No formula has the independence property in a model of a theory without the independence
property, for formulas whose variables are indexed by finite types. -/
theorem exists_not_hasIndependencePropertyAt_of_isNIP (hNIP : T.IsNIP) (𝕄 : Type (max u v))
    [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] (α β : Type) [Finite α] [Finite β]
    (θ : L.Formula (α ⊕ β)) : ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n := by
  obtain ⟨a, ⟨eα⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨b, ⟨eβ⟩⟩ := Finite.exists_equiv_fin β
  have h := hNIP a b (θ.relabel (Sum.map eα eβ))
  rw [Theory.HasIndependenceProperty] at h
  push Not at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun ⟨c, hc⟩ => hn 𝕄 inferInstance inferInstance inferInstance
    ⟨fun i => c i ∘ eβ.symm, fun I => ?_⟩⟩
  obtain ⟨x, hx⟩ := hc I
  refine ⟨x ∘ eα.symm, fun i => ?_⟩
  rw [Formula.realize_relabel, ← hx i]
  refine iff_of_eq (congrArg _ ?_)
  funext y
  rcases y with y | y <;> simp

/-- **The bound in a saturated model, for an arbitrary language.** -/
theorem exists_card_le_rpow_of_isNIP (hT : T.IsComplete) (hNIP : T.IsNIP) (hp : T.DpRankLE p 1)
    (φ : L.Formula (Fin l ⊕ Fin m)) {r : ℝ} (hr : 1 < r) :
    ∃ (𝕄 : Type (max u v)) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄) (_ : 𝕄 ⊨ T),
      L.IsSaturated (ℵ₁ : Cardinal.{max u v}) 𝕄 ∧
      ∃ (p₀ : Finset (L.Formula (Fin l))) (C' : ℝ), (↑p₀ : Set (L.Formula (Fin l))) ⊆ p ∧
        ∀ (S : Finset (Fin m → 𝕄)) (Tt : Finset (Fin l → 𝕄)), S.Nonempty →
          (∀ w ∈ Tt, ∀ ψ ∈ p₀, ψ.Realize w) →
          (∀ w ∈ Tt, ∀ w' ∈ Tt,
            (∀ a ∈ S, φ.Realize (Sum.elim w a) ↔ φ.Realize (Sum.elim w' a)) → w = w') →
          (Tt.card : ℝ) ≤ C' * (S.card : ℝ) ^ r := by
  classical
  obtain ⟨M₀⟩ := hT.1
  obtain ⟨𝕄, _, ⟨e⟩, h𝕄, -⟩ :=
    exists_isSaturated_and_exists_equiv.{u, v, max u v, 0} (L := L) M₀ ℵ₁
  have hne : Nonempty 𝕄 := ⟨e (Classical.arbitrary M₀)⟩
  have hmod : 𝕄 ⊨ T := e.elementarilyEquivalent.theory_model
  have hκ : (ℵ₀ : Cardinal.{max u v}) < ℵ₁ := aleph0_lt_aleph_one
  have hNIPL := exists_not_hasIndependencePropertyAt_of_isNIP hNIP 𝕄
  -- finite parts of `p` that exclude large grids
  choose pg Ng hpg hgrid using fun (k₁ k₂ : ℕ) (χ₁ : L.Formula (Fin l ⊕ Fin k₁))
    (χ₂ : L.Formula (Fin l ⊕ Fin k₂)) => exists_finset_forall_exists_lt hκ h𝕄 hp χ₁ χ₂
  -- the countable sublanguage
  obtain ⟨F, R, hFc, hRc, ⟨φ', hφ'⟩, hclosed⟩ := exists_countable_sublanguage φ pg
  have := hFc.to_subtype
  have := hRc.to_subtype
  have hcountL' : Countable (symbSublang F R).Symbols :=
    inferInstanceAs (Countable ((Σ k, (symbSublang F R).Functions k) ⊕
      (Σ k, (symbSublang F R).Relations k)))
  let _ : (symbSublang F R).Structure 𝕄 := (symbSublangIncl F R).reduct 𝕄
  have : (symbSublangIncl F R).IsExpansionOn 𝕄 := LHom.isExpansionOn_reduct _ 𝕄
  have hreal : ∀ {α : Type} (ψ : (symbSublang F R).Formula α) (v : α → 𝕄),
      ((symbSublangIncl F R).onFormula ψ).Realize v ↔ ψ.Realize v := fun ψ v =>
    LHom.realize_onFormula _ ψ
  have hgrid' : ∀ (k₁ k₂ : ℕ) (χ₁ : (symbSublang F R).Formula (Fin l ⊕ Fin k₁))
      (χ₂ : (symbSublang F R).Formula (Fin l ⊕ Fin k₂)),
      ∃ (p₀ : Finset ((symbSublang F R).Formula (Fin l))) (N : ℕ),
        (↑p₀ : Set ((symbSublang F R).Formula (Fin l))) ⊆
          {ψ | (symbSublangIncl F R).onFormula ψ ∈ p} ∧
        ∀ (a : ℕ → Fin k₁ → 𝕄) (b : ℕ → Fin k₂ → 𝕄), ∃ i i' k k', i < i' ∧ i' < N ∧ k < k' ∧
          k' < N ∧ ∀ w : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w) → χ₁.Realize (Sum.elim w (a i)) →
            ¬ χ₁.Realize (Sum.elim w (a i')) → χ₂.Realize (Sum.elim w (b k)) →
            χ₂.Realize (Sum.elim w (b k')) := by
    intro k₁ k₂ χ₁ χ₂
    have hpre : ∀ ψ ∈ pg k₁ k₂ ((symbSublangIncl F R).onFormula χ₁)
        ((symbSublangIncl F R).onFormula χ₂),
        ∃ ψ' : (symbSublang F R).Formula (Fin l), (symbSublangIncl F R).onFormula ψ' = ψ :=
      fun ψ hψ => hclosed k₁ k₂ _ _ ⟨χ₁, rfl⟩ ⟨χ₂, rfl⟩ ψ hψ
    choose! pre hpre using hpre
    refine ⟨(pg k₁ k₂ ((symbSublangIncl F R).onFormula χ₁)
      ((symbSublangIncl F R).onFormula χ₂)).image pre, Ng k₁ k₂
      ((symbSublangIncl F R).onFormula χ₁) ((symbSublangIncl F R).onFormula χ₂),
      fun ψ' hψ' => ?_, fun a b => ?_⟩
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hψ')
      change (symbSublangIncl F R).onFormula (pre ψ) ∈ p
      rw [hpre ψ hψ]
      exact hpg k₁ k₂ _ _ hψ
    · obtain ⟨i, i', k, k', hi, hi', hk, hk', hw⟩ := hgrid k₁ k₂
        ((symbSublangIncl F R).onFormula χ₁) ((symbSublangIncl F R).onFormula χ₂) a b
      refine ⟨i, i', k, k', hi, hi', hk, hk', fun w hw0 h1 h2 h3 => ?_⟩
      have := hw w (fun χ hχ => by
          rw [← hpre χ hχ, hreal]
          exact hw0 _ (Finset.mem_image_of_mem _ hχ)) ((hreal _ _).2 h1)
        (fun h => h2 ((hreal _ _).1 h)) ((hreal _ _).2 h3)
      exact (hreal _ _).1 this
  have hdp' := dpRankLE_completeTheory_of_grid (L := symbSublang F R) (𝕄 := 𝕄)
    (p := {ψ | (symbSublangIncl F R).onFormula ψ ∈ p}) hgrid'
  have hNIP' : ∀ (α β : Type) [Finite α] [Finite β] (θ : (symbSublang F R).Formula (α ⊕ β)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n := by
    intro α β _ _ θ
    obtain ⟨n, hn⟩ := hNIPL α β ((symbSublangIncl F R).onFormula θ)
    exact ⟨n, fun ⟨c, hc⟩ => hn ⟨c, fun I => (hc I).imp fun x hx i =>
      (hreal _ _).trans (hx i)⟩⟩
  obtain ⟨p₀', C', hp₀', hbound⟩ := exists_card_le_rpow_of_saturated (L := symbSublang F R)
    (T := (symbSublang F R).completeTheory 𝕄) hκ
    (IsSaturated.of_isExpansionOn (symbSublangIncl F R) h𝕄 hκ.le) hdp' hNIP' φ' hr
  refine ⟨𝕄, inferInstance, hne, hmod, h𝕄, p₀'.image (symbSublangIncl F R).onFormula, C', ?_,
    fun S Tt hS hTp hTd => ?_⟩
  · intro ψ hψ
    obtain ⟨ψ', hψ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hψ)
    exact hp₀' hψ'
  · refine hbound S Tt hS (fun w hw ψ' hψ' =>
      (hreal _ _).1 (hTp w hw _ (Finset.mem_image_of_mem _ hψ'))) fun w hw w' hw' h =>
        hTd w hw w' hw' fun a ha => ?_
    rw [← hφ', hreal, hreal]
    exact h a ha

/-- **Theorem.** Let `T` be a complete theory without the independence property, let `p(w)` be a
partial type of dp-rank at most one, and let `φ(w; x)` be a formula. For every real number `r > 1`
there is a finite part `p₀` of `p` such that `r` is a possible exponent for `φ` with respect to
`p₀`. -/
theorem exists_finset_hasVCExponentOn_of_isNIP (hT : T.IsComplete) (hNIP : T.IsNIP)
    (hp : T.DpRankLE p 1) (φ : L.Formula (Fin l ⊕ Fin m)) {r : ℝ} (hr : 1 < r) :
    ∃ p₀ : Finset (L.Formula (Fin l)), (↑p₀ : Set (L.Formula (Fin l))) ⊆ p ∧
      T.HasVCExponentOn (↑p₀ : Set (L.Formula (Fin l))) φ r := by
  classical
  obtain ⟨𝕄, _, hne, hmod, h𝕄, p₀, C', hp₀, hbound⟩ :=
    exists_card_le_rpow_of_isNIP hT hNIP hp φ hr
  have hκ : (ℵ₀ : Cardinal.{max u v}) ≤ ℵ₁ := aleph0_lt_aleph_one.le
  refine ⟨p₀, hp₀, max C' 0, fun M _ _ _ B hB => ?_⟩
  obtain ⟨B', hcard, hne', hle⟩ := P0050.Source.exists_finset_ncard_le
    (p := (↑p₀ : Set (L.Formula (Fin l)))) (φ := φ) hκ h𝕄
    (hT.models_elementarily_equivalent M 𝕄) B
  -- one realization of `p₀` for every type over `B'`
  have hfin : (φ.typeOver (↑B' : Set (Fin m → 𝕄)) ''
      {a : Fin l → 𝕄 | ∀ χ ∈ (↑p₀ : Set (L.Formula (Fin l))), χ.Realize a}).Finite :=
    (B'.finite_toSet.finite_subsets).subset (by
      rintro _ ⟨a, -, rfl⟩
      exact fun b hb => hb.1)
  have hrep : ∀ S ∈ hfin.toFinset, ∃ a : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize a) ∧
      φ.typeOver (↑B' : Set (Fin m → 𝕄)) a = S := fun S hS => by
    obtain ⟨a, ha, rfl⟩ := hfin.mem_toFinset.1 hS
    exact ⟨a, fun χ hχ => ha χ hχ, rfl⟩
  choose! rep hrepp hrept using hrep
  have hinj : Set.InjOn rep hfin.toFinset := fun S hS S' hS' h => by
    rw [← hrept S hS, ← hrept S' hS', h]
  have hb := hbound B' (hfin.toFinset.image rep) (hne' hB)
    (fun w hw ψ hψ => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hw
      exact hrepp S hS ψ hψ)
    (fun w hw w' hw' h => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 hw'
      have hSS : S = S' := by
        rw [← hrept S hS, ← hrept S' hS']
        exact Set.ext fun b => and_congr_right fun hb => h b (Finset.mem_coe.1 hb)
      rw [hSS])
  rw [Finset.card_image_of_injOn hinj] at hb
  have hrpow : (B'.card : ℝ) ^ r ≤ (B.card : ℝ) ^ r :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcard) (by linarith)
  calc ((φ.typesOver (↑p₀ : Set (L.Formula (Fin l))) B).ncard : ℝ)
      ≤ ((φ.typeOver (↑B' : Set (Fin m → 𝕄)) ''
          {a : Fin l → 𝕄 | ∀ χ ∈ (↑p₀ : Set (L.Formula (Fin l))), χ.Realize a}).ncard : ℝ) := by
        exact_mod_cast hle
    _ = (hfin.toFinset.card : ℝ) := by rw [Set.ncard_eq_toFinset_card _ hfin]
    _ ≤ C' * (B'.card : ℝ) ^ r := hb
    _ ≤ max C' 0 * (B.card : ℝ) ^ r :=
        mul_le_mul (le_max_left _ _) hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (le_max_right _ _)

end P0158
