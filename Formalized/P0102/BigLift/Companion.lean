module

public import Formalized.P0102.BigLift.Main
public import Formalized.P0102.V4.ConditionS
public import Formalized.P0102.V4.Easy
public import Formalized.P0102.V4.Sentences

/-!
# The model companion of globally valued fields, without a hypothesis

Everything in this file follows from `P0102.BigLift.exists_extension_defectLE`: every globally
valued field has an algebraically closed extension with defects of at most `ρ r log r`
(`Formalized.P0102.BigLift.Main`). No theorem on number fields is used.

* `P0102.BigLift.exists_big`: every globally valued field embeds into an algebraically closed one
  with an element of positive height and with defects of at most `ρ r log r` (Proposition 2.10 of
  the paper on P0102, without the statement on ultraproducts).
* `P0102.BigLift.linear_criterion`: the linear criterion (Theorem 1.5), for every `e ≥ 0`.
* `P0102.BigLift.isExistentiallyClosedModel_iff_models_axB`: the existentially closed globally
  valued fields are the models of the explicit theory `axB e`.
* `P0102.BigLift.isModelCompanion_axB`: the explicit theory `axB e` is a model companion of
  `GVFAx e` (Theorem 1.7(a), for `axB e` in the place of `T*_e`).
* `P0102.exists_modelCompanion`: for every `e ≥ 0` the theory of globally valued fields with
  Archimedean error at most `e` has a model companion. This is the answer to the question of P0102
  (Conjectures 1.4 and 12.7 of Ben Yaacov, Destic, Hrushovski and Szachniewicz, *Globally valued
  fields: foundations*, arXiv 2409.04570).

That this model companion is the common theory `T*_e` of the standard fields is not proved here. It
needs the bound for the defects of the fields `ℚ^alg[a]`, which is a theorem on number fields.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102.BigLift

variable {e : ℝ}

/-- Every globally valued field embeds into an algebraically closed one that contains an element of
positive height and whose defects are at most `ρ r log r`. -/
theorem exists_big (he : 0 ≤ e) {K : Type w} [Field K] (H : GVFHeight e K) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : K →+* U),
      (∀ {n : ℕ} (x : Fin n → K), H'.toFun (g ∘ x) = H.toFun x) ∧ (∃ x, 0 < H'.ht x) ∧
        ∀ r : ℕ, 1 ≤ r → H'.DefectLE r (H'.rho * r * Real.log r) := by
  obtain ⟨M, _, _, H₁, g₁, hg₁, t, ht⟩ : ∃ (M : Type w) (_ : Field M) (_ : IsAlgClosed M)
      (H₁ : GVFHeight e M) (g₁ : K →+* M),
      (∀ {n : ℕ} (x : Fin n → K), H₁.toFun (g₁ ∘ x) = H.toFun x) ∧ ∃ t, 0 < H₁.ht t := by
    by_cases h1 : ∃ t, 0 < H.ht t
    · obtain ⟨t, ht⟩ := h1
      obtain ⟨H', hH'⟩ := H.exists_algebraicClosure
      exact ⟨_, _, inferInstance, H', _, hH', _,
        ht.trans_eq ((H.toEmb H' _ hH').gauge_apply t).symm⟩
    · push Not at h1
      have h2 (z : K) : H.ht z = 0 := le_antisymm (h1 z) (H.ht_nonneg z)
      have h3 {n : ℕ} (x : Fin n → K) : ((heightAlgFun K).ofLE he).toFun
          (algebraMap K (AlgFun K) ∘ x) = H.toFun x := by
        by_cases hx : x = 0
        · rw [hx, H.toFun_zero]
          refine Eq.trans (congrArg _ (funext fun i => ?_)) (GVFHeight.toFun_zero _ n)
          exact map_zero _
        · exact (heightAlgFun_algebraMap K hx).trans (H.toFun_eq_zero h2 hx).symm
      exact ⟨_, _, inferInstance, (heightAlgFun K).ofLE he, _, h3, _,
        ((heightAlgFun_ht_X K).symm ▸ one_pos : 0 < (heightAlgFun K).ht _)⟩
  obtain ⟨U, _, hU, H', g, hg, hd⟩ := exists_extension_defectLE H₁
  exact ⟨U, _, hU, H', g.comp g₁, fun x => (hg _).trans (hg₁ x),
    ⟨g t, ht.trans_eq ((H₁.toEmb H' g hg).gauge_apply t).symm⟩, fun r _ => hd r⟩

/-- **The linear criterion** (Theorem 1.5 of the paper on P0102), for every `e ≥ 0`. -/
theorem linear_criterion (he : 0 ≤ e) {K : Type w} [Field K] [IsAlgClosed K] (H : GVFHeight e K)
    (hpos : ∃ x, 0 < H.ht x) :
    List.TFAE [IsExistentiallyClosedModel (GVFAx e) H.toStr,
      ∀ (L : Type w) [Field L] (H' : GVFHeight e L) (f : K →+* L),
        (∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) → H.LinearEC H' f,
      H.HasS,
      ∀ r : ℕ, 1 ≤ r → H.DefectLE r (H.rho * r * Real.log r)] := by
  tfae_have 1 → 2 := fun h L _ H' f hf =>
    GVFHeight.linearEC_of_isExistentiallyClosed (hf := hf)
      (h.2 H'.toStr H'.models_GVFAx (H.toEmb H' f hf))
  tfae_have 2 → 4 := by
    intro h r hr
    obtain ⟨U, _, _, H', g, hg, -, hU⟩ := exists_big he H
    have h1 := GVFHeight.DefectLE.of_linearEC hg (h U H' g hg) (hU r hr)
    rwa [H.rho_eq_of_ringHom hg] at h1
  tfae_have 4 → 3 := H.hasS_of_forall_defectLE
  tfae_have 3 → 1 := by
    refine fun hS => ⟨H.models_GVFAx, fun N hN f => ?_⟩
    have h := (modelClass_GVFAx_iff N).1 hN
    obtain ⟨L, _, H', rfl⟩ : ∃ (L : Type w) (_ : Field L) (H' : GVFHeight e L), N = H'.toStr :=
      ⟨N, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight N h).symm⟩
    rw [← GVFHeight.toEmb_ringHomOfEmb f]
    exact GVFHeight.isExistentiallyClosed_of_hasS hpos hS H' _ _
  tfae_finish

/-- The existentially closed globally valued fields are the models of the explicit axioms. -/
theorem isExistentiallyClosedModel_iff_models_axB (he : 0 ≤ e) (M : Str.{0, 0, w} (moduli e)) :
    IsExistentiallyClosedModel (GVFAx e) M ↔ Models M (axB e) := by
  refine ⟨fun hM => ?_, fun hM => ?_⟩
  · have h := (modelClass_GVFAx_iff M).1 hM.1
    obtain ⟨K, _, H, rfl⟩ : ∃ (K : Type w) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
      ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
    obtain ⟨hK, hpos⟩ := GVFHeight.isAlgClosed_and_exists_ht_pos hM
    have h4 := ((linear_criterion he H hpos).out 1 4).1 hM
    exact (models_axB_iff H).2 ⟨hK, hpos, fun k n =>
      (H.forall_satB_iff_defectLE Nat.one_le_two_pow).2 (h4 _ Nat.one_le_two_pow) n⟩
  · have h := (modelClass_GVFAx_iff M).1 (hM.mono (GVFAx_subset_axB e))
    obtain ⟨K, _, H, rfl⟩ : ∃ (K : Type w) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
      ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
    obtain ⟨hK, hpos, hB⟩ := (models_axB_iff H).1 hM
    exact ((linear_criterion he H hpos).out 3 1).1 (H.hasS_of_forall_satB hB)

/-- The explicit theory `axB e` is a model companion of the theory `GVF_e` of globally valued fields
with Archimedean error at most `e`, for every `e ≥ 0`. -/
theorem isModelCompanion_axB (he : 0 ≤ e) :
    IsModelCompanion.{0, 0, w} (moduli e) (axB e) (GVFAx e) :=
  isModelCompanion_of_forall.{0, 0, w}
    (fun M hM => (isExistentiallyClosedModel_iff_models_axB he M).2 hM)
    (fun M hM => by
      have h := (modelClass_GVFAx_iff M).1 hM
      obtain ⟨K, _, H, rfl⟩ : ∃ (K : Type w) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
        ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
      obtain ⟨U, _, hU, H', g, hg, hpos, hd⟩ := exists_big he H
      exact ⟨H'.toStr, (models_axB_iff H').2 ⟨hU, hpos, fun k n =>
        (H'.forall_satB_iff_defectLE Nat.one_le_two_pow).2 (hd _ Nat.one_le_two_pow) n⟩,
        ⟨H.toEmb H' g hg⟩⟩)

end P0102.BigLift

namespace P0102

/-- **The theory of globally valued fields with Archimedean error at most `e` has a model
companion**, for every `e ≥ 0` (Conjectures 1.4 and 12.7 of [BDHS]). -/
theorem exists_modelCompanion (e : ℝ) (he : 0 ≤ e) :
    ∃ T : Theory gvf, IsModelCompanion.{0, 0, w} (moduli e) T (GVFAx e) :=
  ⟨axB e, BigLift.isModelCompanion_axB he⟩

end P0102
