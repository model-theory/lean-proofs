module

public import Formalized.P0102.V4.Sentences
public import Formalized.P0102.V4.StandardFields

/-!
# The linear criterion for existential closedness

Let `e ≥ 0`, and let `K` be an algebraically closed globally valued field with Archimedean error at
most `e` that contains an element of positive height. Theorem 1.5 of the paper on P0102 says that
the following are equivalent.

1. `K` is existentially closed.
2. For every extension `L` of `K`, a system of linear equations over `K` with a nonzero right side
   has no solutions in `L` that are smaller than all solutions in `K`.
3. `K` satisfies condition (S): every subspace of dimension `r` of a space `K ^ m` has a basis
   whose heights have a sum of at most the Plücker height of the subspace plus `C r log (r + 1)`,
   with a constant `C` that depends only on `K`.
4. The same with the error `ρ r log r + ε` for every `ε > 0`, where `ρ = ht 2 / log 2`.

This file proves it from the hypothesis `P0102.StandardDefectLE e`, the bound for the defects of the
standard fields (`P0102.StandardDefectLE.linear_criterion`). For `e = 0` the hypothesis is a theorem
(`P0102.standardDefectLE_zero`). For `e > 0` it follows from the bound for the first absolute
minimum of the Hermitian adelic bundles over number fields (`P0102.FirstMinimum.standardDefectLE`).

## The proof

(1) ⇒ (2) and (4) ⇒ (3) are elementary (`P0102.GVFHeight.linearEC_of_isExistentiallyClosed`,
`P0102.GVFHeight.hasS_of_forall_defectLE`), and (3) ⇒ (1) is
`P0102.GVFHeight.isExistentiallyClosed_of_hasS`. These implications do not need the hypothesis.

(2) ⇒ (4). Every globally valued field embeds into an algebraically closed one with an element of
positive height and with defects of at most `ρ r log r` (`P0102.StandardDefectLE.exists_big`). If
(2) holds, then this bound passes from the large field to `K`
(`P0102.GVFHeight.DefectLE.of_linearEC`). The large field is found as follows. If `ht 2 = 0`, then
the extension with small defects of `Formalized.P0102.Extensions.Main` has the defects `0`. If
`ht 2 > 0`, then we may assume that the field is algebraically closed; it contains a copy of the
field `ℚ^alg[a]` with `a log 2 = ht 2`, which is existentially closed in it, so it embeds into an
ultrapower of `ℚ^alg[a]`. The bound for the defects is expressed by sentences, so it holds in the
ultrapower (`P0102.defectLE_of_models_Tstar`).
-/

@[expose] public section

open FirstOrder GaugedLogic TauCeti

universe w

namespace P0102

variable {e : ℝ}

/-- If the standard fields have defects of at most `ρ r log r`, then every model of their common
theory `T*_e` is algebraically closed, contains an element of positive height, and has defects of at
most `ρ r log r`. The proof shows that the sentences `betaSentence r n l` belong to `T*_e`. -/
theorem defectLE_of_models_Tstar {K : Type w} [Field K] (he : 0 ≤ e)
    (hstd : ∀ {k : Type} [Field k] (h : GVFHeight e k), h.toStr ∈ standard e → ∀ r : ℕ, 1 ≤ r →
      h.DefectLE r (h.rho * r * Real.log r))
    (H : GVFHeight e K) (hK : Models H.toStr (Tstar e)) :
    IsAlgClosed K ∧ (∃ x, 0 < H.ht x) ∧ ∀ r : ℕ, 1 ≤ r → H.DefectLE r (H.rho * r * Real.log r) := by
  rw [Tstar_eq_commonTheory he] at hK
  -- a sentence with the value `0` in the standard fields has the value `0` in `K`
  have key (φ : Sentence gvf) (hφ : ∀ {k : Type} [Field k] [IsAlgClosed k] (h : GVFHeight e k),
      h.toStr ∈ standard e → (∃ x, 0 < h.ht x) → φ.valueIn h.toStr = 0) :
      φ.valueIn H.toStr = 0 := by
    refine hK φ fun S hS => ?_
    obtain ⟨k, _, _, h, rfl, x, hx, -⟩ := exists_field_of_mem_standard hS
    exact hφ h hS ⟨x, zero_lt_one.trans_le hx⟩
  have hac : IsAlgClosed K := (models_acTheory_iff H).1 fun φ hφ =>
    key φ fun h _ _ => (models_acTheory_iff h).2 inferInstance φ hφ
  refine ⟨hac, (valueIn_posSentence_eq_zero_iff H).1
    (key _ fun h _ hx => (valueIn_posSentence_eq_zero_iff h).2 hx), fun r hr => ?_⟩
  have : NeZero r := ⟨Nat.one_le_iff_ne_zero.1 hr⟩
  refine (H.forall_satB_iff_defectLE hr).1 fun n =>
    (valueIn_betaSentence_eq_zero_iff H r n).1 fun l => key _ fun h hS _ => ?_
  exact (valueIn_betaSentence_eq_zero_iff h r n).2
    ((h.forall_satB_iff_defectLE hr).2 (hstd h hS r hr) n) l

namespace StandardDefectLE

variable (hD : StandardDefectLE e)

include hD

/-! ### Embeddings into models of `T*_e` -/

/-- An algebraically closed field with a global height that contains an element of positive height
embeds into a model of `T*_e`, if `ht 2 ≠ 0` or if its characteristic is not `0`. -/
theorem exists_emb_of_isAlgClosed (he : 0 ≤ e) {M : Type w} [Field M] [IsAlgClosed M]
    (H : GVFHeight e M) {t : M} (ht : 0 < H.ht t) (hM : H.ht 2 ≠ 0 ∨ ¬ CharP M 0) :
    ∃ N : Str.{0, 0, w} (moduli e), Models N (Tstar e) ∧ Nonempty (Emb gvf H.toStr N) := by
  obtain h2 | h2 := (H.ht_nonneg 2).lt_or_eq
  · -- `M` contains a copy of a field `ℚ^alg[a]`
    have h0 : CharZero M := by
      obtain ⟨q, hq⟩ := CharP.exists M
      obtain hq' | rfl := CharP.char_is_prime_or_zero M q
      · have : Fact q.Prime := ⟨hq'⟩
        exact (h2.ne' (H.ht_two_eq_zero q (ZMod.castHom dvd_rfl M))).elim
      · exact CharP.charP_to_charZero M
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ha : 0 < H.ht 2 / Real.log 2 := div_pos h2 hl
    have h3 : H.ht 2 / Real.log 2 * Real.log 2 = H.ht 2 := div_mul_cancel₀ _ hl.ne'
    have h4 : H.ht 2 / Real.log 2 * Real.log 2 ≤ e := h3.trans_le (by
      have h5 := H.ht_add_le 1 1
      rwa [H.ht_one, one_add_one_eq_two, zero_add, zero_add] at h5)
    let f : Qbar →+* M := (IsAlgClosed.lift : Qbar →ₐ[ℚ] M).toRingHom
    have hf {n : ℕ} (x : Fin n → Qbar) : H.toFun (f ∘ x) = (heightStdQ ha h4).toFun x := by
      refine GVFHeight.toFun_eq_of_ht_two (H.comap f) (heightStdQ ha h4) ?_ x
      rw [GVFHeight.comap_ht, heightStdQ_ht, weilHeight_ht_two, h3, map_ofNat]
    have hS : (heightStdQ ha h4).toStr ∈ standard e := .inr ⟨_, ha, h4, rfl⟩
    obtain ⟨I, D, g, -⟩ := (hD.standard_ec hS H f hf).exists_ultrapower
    refine ⟨ultrapower (heightStdQ ha h4).toStr D, models_ultrapower ?_ D, ⟨g⟩⟩
    rw [Tstar_eq_commonTheory he]
    exact models_commonTheory hS
  · -- `M` contains a copy of a field `𝔽_q(t)^alg[r]`
    obtain ⟨q, hq⟩ := CharP.exists M
    obtain hq' | rfl := CharP.char_is_prime_or_zero M q
    swap
    · exact (hM.elim (fun h => h h2.symm) fun h => h hq).elim
    have : Fact q.Prime := ⟨hq'⟩
    have he' : 0 ≤ (H.ht t)⁻¹ * e := mul_nonneg (inv_nonneg.2 ht.le) he
    have h0 : H.ht t * 0 ≤ e := (mul_zero _).trans_le he
    obtain ⟨f, hf⟩ := H.exists_ringHom_algFun (ZMod.castHom dvd_rfl M)
      (H.ht_map_zmod_eq_zero q _) ht rfl
    have h1 {n : ℕ} {x : Fin n → AlgFun (ZMod q)} (hx : x ≠ 0) : f ∘ x ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Function.ne_iff.2 ⟨i, (map_ne_zero f).2 hi⟩
    have hf' {n : ℕ} (x : Fin n → AlgFun (ZMod q)) :
        (H.smul (inv_pos.2 ht)).toFun (f ∘ x) = (heightAlgFun (ZMod q)).toFun x := by
      by_cases hx : x = 0
      · rw [hx, GVFHeight.toFun_zero]
        refine Eq.trans (congrArg _ (funext fun i => ?_)) (GVFHeight.toFun_zero _ n)
        exact map_zero f
      · rw [GVFHeight.smul_toFun _ _ (h1 hx), hf, GVFHeight.smul_toFun _ _ hx,
          inv_mul_cancel_left₀ ht.ne']
    -- the field `𝔽_q(t)^alg[1]` is existentially closed in `M` with the height divided by `r`
    have h5 := GVFHeight.isExistentiallyClosed_of_smul
      (H := (heightAlgFun (ZMod q)).ofLE he') (H' := H.smul (inv_pos.2 ht))
      (G := ((heightAlgFun (ZMod q)).smul ht).ofLE h0) (G' := H) hf ht
      (fun x hx => GVFHeight.smul_toFun _ ht hx)
      (fun x hx => by rw [GVFHeight.smul_toFun _ _ hx, mul_inv_cancel_left₀ ht.ne'])
      (isExistentiallyClosed_of_mem_standard (h := (heightAlgFun (ZMod q)).ofLE he')
        (.inl ⟨q, inferInstance, he', rfl⟩)
        (GVFHeight.hasS_of_forall_defectLE _ fun r _ => defectLE_of_toStr_eq_stdF _ q he' rfl r)
        _ f hf')
    obtain ⟨I, D, g, -⟩ := h5.exists_ultrapower
    obtain ⟨N, hN, ⟨i⟩⟩ := exists_emb_heightAlgFun_zmod he q ht h0
    exact ⟨ultrapower N D, models_ultrapower hN D, ⟨(Ultraproduct.map D fun _ => i).comp g⟩⟩

/-! ### The linear criterion -/

/-- Every globally valued field embeds into an algebraically closed one that contains an element of
positive height and whose defects are at most `ρ r log r`. This is Proposition 2.10 of the
paper, without the statement on ultraproducts of standard fields. -/
theorem exists_big (he : 0 ≤ e) {K : Type w} [Field K] (H : GVFHeight e K) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : K →+* U),
      (∀ {n : ℕ} (x : Fin n → K), H'.toFun (g ∘ x) = H.toFun x) ∧ (∃ x, 0 < H'.ht x) ∧
        ∀ r : ℕ, 1 ≤ r → H'.DefectLE r (H'.rho * r * Real.log r) := by
  -- an algebraically closed extension with an element of positive height
  obtain ⟨M, _, _, H₁, g₁, hg₁, t, ht⟩ : ∃ (M : Type w) (_ : Field M) (_ : IsAlgClosed M)
      (H₁ : GVFHeight e M) (g₁ : K →+* M),
      (∀ {n : ℕ} (x : Fin n → K), H₁.toFun (g₁ ∘ x) = H.toFun x) ∧ ∃ t, 0 < H₁.ht t := by
    by_cases h1 : ∃ t, 0 < H.ht t
    · obtain ⟨t, ht⟩ := h1
      obtain ⟨H', hH'⟩ := H.exists_algebraicClosure
      exact ⟨_, _, inferInstance, H', _, hH', _,
        ht.trans_eq ((H.toEmb H' _ hH').gauge_apply t).symm⟩
    · -- the height is trivial, and we adjoin a variable
      push Not at h1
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
  obtain h2 | h2 := (H₁.ht_nonneg 2).lt_or_eq
  · -- `ht 2 > 0`: an ultrapower of a field `ℚ^alg[a]`
    obtain ⟨N, hN, ⟨g⟩⟩ := hD.exists_emb_of_isAlgClosed he H₁ ht (.inl h2.ne')
    have h := (modelClass_GVFAx_iff N).1 (models_GVFAx_of_models_Tstar he hN)
    obtain ⟨U, _, H', rfl⟩ : ∃ (U : Type w) (_ : Field U) (H' : GVFHeight e U), N = H'.toStr :=
      ⟨N, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight N h).symm⟩
    obtain ⟨h3, h4, h5⟩ := defectLE_of_models_Tstar he (fun h hS r hr => hD _ h hS r hr) H' hN
    exact ⟨U, _, h3, H', (GVFHeight.ringHomOfEmb g).comp g₁,
      fun x => (GVFHeight.toFun_ringHomOfEmb g _).trans (hg₁ x), h4, h5⟩
  · -- `ht 2 = 0`: the defects of the extension are `0`
    obtain ⟨U, _, hU, H', g, hg, hd⟩ := H₁.exists_extension_smallDefects
    have h3 : H'.rho = 0 := by
      rw [H₁.rho_eq_of_ringHom hg, GVFHeight.rho, ← h2, zero_div]
    refine ⟨U, _, hU, H', g.comp g₁, fun x => (hg _).trans (hg₁ x),
      ⟨g t, ht.trans_eq ((H₁.toEmb H' g hg).gauge_apply t).symm⟩, fun r _ => ?_⟩
    have h4 := hd r
    rw [h3, mul_zero] at h4
    rw [h3, zero_mul, zero_mul]
    exact h4

/-- **The linear criterion** (Theorem 1.5 of the paper on P0102). For an algebraically closed
globally valued field `K` with Archimedean error at most `e` that contains an element of positive
height the following are equivalent: `K` is existentially closed; linear systems over `K` with a
nonzero right side have no smaller solutions in extensions of `K`; `K` satisfies condition (S);
the defect of `K` in every rank `r ≥ 1` is at most `ρ r log r`. The hypothesis `hD` is the bound
for the defects of the standard fields. It is used only for the step from the second statement to
the fourth. -/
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
    obtain ⟨U, _, _, H', g, hg, -, hU⟩ := hD.exists_big he H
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

end StandardDefectLE

end P0102
