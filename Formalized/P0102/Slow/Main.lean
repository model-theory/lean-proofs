module

public import Formalized.P0102.Slow.Theory
public import Formalized.P0102.BigLift.Companion

/-!
# Existential closedness and the growth of the defects

* `P0102.GVFHeight.isExistentiallyClosed_of_slowGrowth`: Proposition 6.2 of the paper on P0102. An
  algebraically closed globally valued field with an element of positive height whose defects have
  slow growth is existentially closed in every extension.
* `P0102.slowGrowth_tfae`: Corollary 6.6 of the paper. For an algebraically closed model `K` of
  `GVF_e` with an element of positive height the following are equivalent: `K` is existentially
  closed; for every `κ > 0` there are arbitrarily large ranks `r` with defect at most
  `r ^ (1 + κ)`; the defect in every rank `r ≥ 1` is at most `ρ r log r`.
-/

@[expose] public section

open GaugedLogic

universe w

namespace P0102

variable {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K]

/-- **Proposition 6.2** of the paper on P0102: defects of slow growth imply existential
closedness. -/
theorem GVFHeight.isExistentiallyClosed_of_slowGrowth {H : GVFHeight e K}
    (hpos : ∃ x, 0 < H.ht x) (hslow : H.SlowGrowth) {L : Type w} [Field L] (H' : GVFHeight e L)
    (f : K →+* L) (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) :
    (H.toEmb H' f hf).IsExistentiallyClosed :=
  GVFHeight.isExistentiallyClosed_of_propertyU hpos (H.propertyU_of_slowGrowth hpos hslow)
    (fun _ _ H' => H'.exists_extension_finiteDefects) H' f hf

/-- **Corollary 6.6** of the paper on P0102: existential closedness can be read off from the
growth of the defects. -/
theorem slowGrowth_tfae (he : 0 ≤ e) (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x) :
    List.TFAE [IsExistentiallyClosedModel (GVFAx e) H.toStr,
      H.SlowGrowth,
      ∀ r : ℕ, 1 ≤ r → H.DefectLE r (H.rho * r * Real.log r)] := by
  tfae_have 1 → 3 := ((BigLift.linear_criterion he H hpos).out 1 4).1
  tfae_have 3 → 2 := fun h => (H.hasS_of_forall_defectLE h).slowGrowth
  tfae_have 2 → 1 := by
    refine fun hslow => ⟨H.models_GVFAx, fun N hN f => ?_⟩
    have h := (modelClass_GVFAx_iff N).1 hN
    obtain ⟨L, _, H', rfl⟩ : ∃ (L : Type w) (_ : Field L) (H' : GVFHeight e L), N = H'.toStr :=
      ⟨N, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight N h).symm⟩
    rw [← GVFHeight.toEmb_ringHomOfEmb f]
    exact GVFHeight.isExistentiallyClosed_of_slowGrowth hpos hslow H' _ _
  tfae_finish

end P0102
