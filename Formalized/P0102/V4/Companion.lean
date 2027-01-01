module

public import Formalized.P0102.Extensions.Joint
public import Formalized.P0102.V4.Criterion

/-!
# The model companion of globally valued fields, with explicit axioms

For a real number `e ≥ 0` let `GVF_e` be the theory of globally valued fields with Archimedean
error at most `e`, in unbounded continuous logic, and let `T*_e` be the common theory of the fields
`𝔽_p(t)^alg[1]` for prime numbers `p` and `ℚ^alg[a]` for real numbers `a > 0` with `a log 2 ≤ e`.
I. Ben Yaacov, P. Destic, E. Hrushovski and M. Szachniewicz (*Globally valued fields:
foundations*, arXiv 2409.04570, Conjectures 1.4 and 12.7) conjectured that `GVF_e` has a model
companion. This file contains Theorem 1.7 of the paper on P0102, *Linear criteria for existential
closedness and the model companion of globally valued fields*:

* `T*_e` is a model companion of `GVF_e` (`P0102.StandardDefectLE.main`);
* the theory `P0102.axB e`, an explicit set of conditions, is a model companion of `GVF_e` as well
  and has the same models as `T*_e` (`P0102.StandardDefectLE.isModelCompanion_axB`,
  `P0102.StandardDefectLE.models_axB_iff_models_Tstar`);
* for a globally valued field `K` with Archimedean error at most `e` the following are equivalent:
  `K` is a model of `T*_e`; `K` is existentially closed; `K` is algebraically closed, contains an
  element of positive height, and satisfies the conditions `(B_{k,m})` for all `k ≥ 0` and
  `m ≥ 2 ^ k` (`P0102.StandardDefectLE.models_Tstar_tfae`).

As in `Formalized.P0102.V4.Criterion` the hypothesis is `P0102.StandardDefectLE e`, the bound for
the defects of the standard fields. It is a theorem for `e = 0`. The file `Formalized.P0102` states
the theorems again, with a hypothesis from the literature that implies this bound for all `e`.

The explicit conditions are not those of Appendix B of the paper in all details; see
`Formalized.P0102.V4.Sentences`. They have the same models.

## The proof

By the linear criterion and by the meaning of the sentences (`P0102.models_axB_iff`) the models of
`axB e` are the existentially closed globally valued fields. Every globally valued field embeds into
an algebraically closed one with an element of positive height and with defects of at most
`ρ r log r` (`P0102.StandardDefectLE.exists_big`), and this is a model of `axB e`. Hence `axB e` is
a model companion. The standard fields are models of `axB e` by the bound for their defects, so
`axB e` is a part of `T*_e`. Let `M` be a model of `axB e`. We show that it is a model of `T*_e`.

* If `ht 2 ≠ 0` in `M`, or if the characteristic of `M` is not `0`, then `M` embeds into a model of
  `T*_e` (`P0102.StandardDefectLE.exists_emb_of_isAlgClosed`). The embedding is elementary, because
  `axB e` is model complete, and so `M` is a model of `T*_e`.
* Let `M` have the characteristic `0`, and let `ht 2 = 0`. Any two such models of `axB e` embed into
  one globally valued field, because the heights are trivial on their common subfield `ℚ`
  (`P0102.GVFHeight.exists_joint_of_charP`), and this field embeds into a model of `axB e`. By model
  completeness they have the same theory (`P0102.StandardDefectLE.valueIn_eq_of_charP`). One of them
  is an ultraproduct of the fields `𝔽_p(t)^alg[1]` for infinitely many prime numbers `p`, and it is
  a model of `T*_e` (`P0102.exists_models_Tstar_of_charZero`). So all of them are.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102

variable {e : ℝ}

/-- For every `e ≥ 0` the theory `T*_e` has a model of characteristic `0` in which the element `2`
has the height `0`. -/
theorem exists_models_Tstar_of_charZero (he : 0 ≤ e) :
    ∃ (N : Type w) (_ : Field N) (_ : CharZero N) (H : GVFHeight e N),
      H.ht 2 = 0 ∧ Models H.toStr (Tstar e) := by
  have h0 : (1 : ℝ) * 0 ≤ e := (mul_zero _).trans_le he
  obtain ⟨N₀, hN₀, ⟨i₀⟩⟩ := exists_emb_heightAlgFun_rat he one_pos h0
  -- an ultrapower brings the model into the universe `w`
  obtain ⟨N₁, hN₁, ⟨i₁⟩⟩ : ∃ N₁ : Str.{0, 0, w} (moduli e), Models N₁ (Tstar e) ∧
      Nonempty (Emb gvf (((heightAlgFun ℚ).smul one_pos).ofLE h0).toStr N₁) := by
    let D : Ultrafilter PUnit.{w + 1} := pure PUnit.unit
    exact ⟨ultrapower N₀ D, models_ultrapower hN₀ D, ⟨(diag N₀ D).comp i₀⟩⟩
  have h := (modelClass_GVFAx_iff _).1 (models_GVFAx_of_models_Tstar he hN₁)
  obtain ⟨N, _, H, rfl⟩ : ∃ (N : Type w) (_ : Field N) (H : GVFHeight e N), N₁ = H.toStr :=
    ⟨N₁, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight N₁ h).symm⟩
  let f : AlgFun ℚ →+* N := GVFHeight.ringHomOfEmb i₁
  refine ⟨N, _, charZero_of_injective_ringHom f.injective, H, ?_, hN₁⟩
  have h1 : H.ht (f 2) = ((heightAlgFun ℚ).smul one_pos).ht 2 := i₁.gauge_apply _
  have h2 := heightAlgFun_ht_algebraMap (2 : ℚ)
  rw [map_ofNat] at h1 h2
  rw [h1, GVFHeight.smul_ht, h2, mul_zero]

namespace StandardDefectLE

variable (hD : StandardDefectLE e)

include hD

/-! ### The explicit axioms -/

/-- The existentially closed globally valued fields are the models of the explicit axioms. -/
theorem isExistentiallyClosedModel_iff_models_axB (he : 0 ≤ e) (M : Str.{0, 0, w} (moduli e)) :
    IsExistentiallyClosedModel (GVFAx e) M ↔ Models M (axB e) := by
  refine ⟨fun hM => ?_, fun hM => ?_⟩
  · have h := (modelClass_GVFAx_iff M).1 hM.1
    obtain ⟨K, _, H, rfl⟩ : ∃ (K : Type w) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
      ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
    obtain ⟨hK, hpos⟩ := GVFHeight.isAlgClosed_and_exists_ht_pos hM
    have h4 := ((hD.linear_criterion he H hpos).out 1 4).1 hM
    exact (models_axB_iff H).2 ⟨hK, hpos, fun k n =>
      (H.forall_satB_iff_defectLE Nat.one_le_two_pow).2 (h4 _ Nat.one_le_two_pow) n⟩
  · have h := (modelClass_GVFAx_iff M).1 (hM.mono (GVFAx_subset_axB e))
    obtain ⟨K, _, H, rfl⟩ : ∃ (K : Type w) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
      ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
    obtain ⟨hK, hpos, hB⟩ := (models_axB_iff H).1 hM
    exact ((hD.linear_criterion he H hpos).out 3 1).1 (H.hasS_of_forall_satB hB)

/-- The explicit theory `axB e` is a model companion of the theory `GVF_e` of globally valued fields
with Archimedean error at most `e`. -/
theorem isModelCompanion_axB (he : 0 ≤ e) :
    IsModelCompanion.{0, 0, w} (moduli e) (axB e) (GVFAx e) :=
  isModelCompanion_of_forall.{0, 0, w}
    (fun M hM => (hD.isExistentiallyClosedModel_iff_models_axB he M).2 hM)
    (fun M hM => by
      have h := (modelClass_GVFAx_iff M).1 hM
      obtain ⟨K, _, H, rfl⟩ : ∃ (K : Type w) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
        ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
      obtain ⟨U, _, hU, H', g, hg, hpos, hd⟩ := hD.exists_big he H
      exact ⟨H'.toStr, (models_axB_iff H').2 ⟨hU, hpos, fun k n =>
        (H'.forall_satB_iff_defectLE Nat.one_le_two_pow).2 (hd _ Nat.one_le_two_pow) n⟩,
        ⟨H.toEmb H' g hg⟩⟩)

/-! ### The common theory of the standard fields -/

/-- The explicit axioms hold in all standard fields. -/
theorem axB_subset_Tstar (he : 0 ≤ e) : axB e ⊆ Tstar e := by
  intro φ hφ
  rw [Tstar_eq_commonTheory he]
  intro S hS
  obtain ⟨K, _, hK, H, rfl, x, hx, -⟩ := exists_field_of_mem_standard hS
  exact (models_axB_iff H).2 ⟨hK, ⟨x, one_pos.trans_le hx⟩, fun k n =>
    (H.forall_satB_iff_defectLE Nat.one_le_two_pow).2 (hD K H hS _ Nat.one_le_two_pow) n⟩ φ hφ

/-- A model of the explicit axioms is a model of the common theory `T*_e` of the standard fields,
if `ht 2 ≠ 0` or if its characteristic is not `0`. -/
theorem models_Tstar_of_models_axB (he : 0 ≤ e) {K : Type w} [Field K] (H : GVFHeight e K)
    (hK : H.ht 2 ≠ 0 ∨ ¬ CharP K 0) (hM : Models H.toStr (axB e)) :
    Models H.toStr (Tstar e) := by
  obtain ⟨_, ⟨t, ht⟩, -⟩ := (models_axB_iff H).1 hM
  obtain ⟨N, hN, ⟨g⟩⟩ := hD.exists_emb_of_isAlgClosed he H ht hK
  have hg : g.IsElementary :=
    (hD.isModelCompanion_axB he).isModelComplete H.toStr N hM (hN.mono (hD.axB_subset_Tstar he)) g
  exact hg.models_iff.1 hN

/-- Two models of the explicit axioms with the same characteristic in which the element `2` has the
height `0` have the same theory. -/
theorem valueIn_eq_of_charP (he : 0 ≤ e) {M N : Type w} [Field M] [Field N] {H : GVFHeight e M}
    {H' : GVFHeight e N} (hM : Models H.toStr (axB e)) (hN : Models H'.toStr (axB e)) (p : ℕ)
    [CharP M p] [CharP N p] (h : H.ht 2 = 0) (h' : H'.ht 2 = 0) (φ : Sentence gvf) :
    φ.valueIn H.toStr = φ.valueIn H'.toStr := by
  obtain ⟨E, _, G, f, g, hf, hg⟩ := H.exists_joint_of_charP H' p h h'
  have hA := hD.isModelCompanion_axB he
  obtain ⟨U, hU, ⟨i⟩⟩ := hA.exists_emb G.toStr G.models_GVFAx
  exact ((hA.isModelComplete _ U hM hU (i.comp (H.toEmb G f hf))).valueIn_eq φ).symm.trans
    ((hA.isModelComplete _ U hN hU (i.comp (H'.toEmb G g hg))).valueIn_eq φ)

/-- The explicit theory `axB e` and the common theory `T*_e` of the standard fields have the same
models. -/
theorem models_axB_iff_models_Tstar (he : 0 ≤ e) (M : Str.{0, 0, w} (moduli e)) :
    Models M (axB e) ↔ Models M (Tstar e) := by
  refine ⟨fun hM => ?_, fun hM => hM.mono (hD.axB_subset_Tstar he)⟩
  have h := (modelClass_GVFAx_iff M).1 (hM.mono (GVFAx_subset_axB e))
  obtain ⟨K, _, H, rfl⟩ : ∃ (K : Type w) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
    ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
  by_cases hK : H.ht 2 ≠ 0 ∨ ¬ CharP K 0
  · exact hD.models_Tstar_of_models_axB he H hK hM
  · push Not at hK
    obtain ⟨h2, _⟩ := hK
    obtain ⟨N, _, _, H', h2', hN⟩ := exists_models_Tstar_of_charZero.{w} he
    intro φ hφ
    rw [hD.valueIn_eq_of_charP he hM (hN.mono (hD.axB_subset_Tstar he)) 0 h2 h2' φ]
    exact hN φ hφ

/-! ### The main theorems -/

/-- **The model companion** (Theorem 1.7(a) of the paper on P0102). For a real number `e ≥ 0` the
theory `T*_e`, that is, the common theory of the fields `𝔽_p(t)^alg[1]` for prime numbers `p` and
`ℚ^alg[a]` for real numbers `a > 0` with `a log 2 ≤ e`, is a model companion of the theory `GVF_e`
of globally valued fields with Archimedean error at most `e`: it is model complete, every model of
`GVF_e` embeds into a model of `T*_e`, and every model of `T*_e` embeds into a model of `GVF_e`. The
hypothesis `hD` is the bound for the defects of the standard fields. -/
theorem main (he : 0 ≤ e) : IsModelCompanion.{0, 0, w} (moduli e) (Tstar e) (GVFAx e) where
  isModelComplete M N hM hN f :=
    (hD.isModelCompanion_axB he).isModelComplete M N ((hD.models_axB_iff_models_Tstar he M).2 hM)
      ((hD.models_axB_iff_models_Tstar he N).2 hN) f
  exists_emb M hM := by
    obtain ⟨N, hN, g⟩ := (hD.isModelCompanion_axB he).exists_emb M hM
    exact ⟨N, (hD.models_axB_iff_models_Tstar he N).1 hN, g⟩
  exists_emb' M hM :=
    (hD.isModelCompanion_axB he).exists_emb' M ((hD.models_axB_iff_models_Tstar he M).2 hM)

/-- **The models of the model companion** (Theorem 1.7(b) of the paper on P0102). For a globally
valued field `K` with Archimedean error at most `e` the following are equivalent: `K` is a model of
`T*_e`; `K` is a model of the explicit axioms `axB e`; `K` is existentially closed; `K` is
algebraically closed, contains an element of positive height, and satisfies the bound `k r ht 2` for
the subspaces of dimension `r = 2 ^ k` of all spaces `K ^ (r + n)` on which the first `r`
coordinates are independent. The hypothesis `hD` is the bound for the defects of the standard
fields. -/
theorem models_Tstar_tfae (he : 0 ≤ e) {K : Type w} [Field K] (H : GVFHeight e K) :
    List.TFAE [Models H.toStr (Tstar e), Models H.toStr (axB e),
      IsExistentiallyClosedModel (GVFAx e) H.toStr,
      IsAlgClosed K ∧ (∃ x, 0 < H.ht x) ∧ ∀ k n : ℕ, H.SatB (2 ^ k) n] := by
  tfae_have 1 ↔ 2 := (hD.models_axB_iff_models_Tstar he H.toStr).symm
  tfae_have 3 ↔ 2 := hD.isExistentiallyClosedModel_iff_models_axB he H.toStr
  tfae_have 2 ↔ 4 := models_axB_iff H
  tfae_finish

end StandardDefectLE

end P0102
