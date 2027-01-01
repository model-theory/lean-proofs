module

public import Formalized.P0102.FunctionField.Main
public import Formalized.P0102.NumberField.Reduction
public import Formalized.P0102.V4.ConditionS
public import TauCeti.FieldTheory.IsAlgClosed.ULift

/-!
# The standard fields are existentially closed

## The standard fields

* `P0102.StandardDefectLE e`: the statement that the defect of every standard field with Archimedean
  error at most `e` is at most `ρ r log r` in every rank `r ≥ 1` (Proposition 2.8 of the paper).
* `P0102.standardDefectLE_zero`: this is true for `e = 0`. Then the standard fields are the fields
  `𝔽_p(t)^alg[1]`, and all their defects are `0` (`Formalized.P0102.FunctionField.Main`).
* `P0102.FirstMinimum.standardDefectLE`: for every `e` it follows from the bound for the first
  absolute minimum of the Hermitian adelic bundles over number fields (`P0102.FirstMinimum`), which
  gives the bound for the fields `ℚ^alg[a]` (`Formalized.P0102.NumberField.Reduction`). This
  statement is not proved here; see `Formalized.P0102.NumberField.Minima` for its source.
* `P0102.StandardDefectLE.standard_ec`: if the defects have this bound, then every standard field is
  existentially closed in every extension that is a globally valued field.

The last statement is the part of Fact 2.7 of the paper that concerns the standard fields. It is due
to I. Ben Yaacov and E. Hrushovski for the fields `𝔽_p(t)^alg[1]` and to M. Szachniewicz for the
fields `ℚ^alg[a]`. The paper cites it and uses it in the proof of the linear criterion. Here it is a
consequence of the proof of the criterion.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w w'

namespace P0102

variable {e : ℝ}

namespace GVFHeight

/-- The defects of a field are at most those of its image under a surjective homomorphism that
preserves the heights. -/
theorem DefectLE.of_surjective {K : Type w} {L : Type w'} [Field K] [Field L] {H : GVFHeight e K}
    {H' : GVFHeight e L} {φ : K →+* L}
    (hφ : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (φ ∘ x) = H.toFun x)
    (hsurj : Function.Surjective φ) {r : ℕ} {c : ℝ} (hL : H'.DefectLE r c) : H.DefectLE r c := by
  intro m Y hY ε hε
  have hY' : LinearIndependent L (Y.map φ).col := by
    rw [linearIndependent_col_iff, minors_map φ Y]
    obtain ⟨g, hg⟩ := Function.ne_iff.1 (minors_ne_zero hY)
    exact Function.ne_iff.2 ⟨g, (map_ne_zero _).2 hg⟩
  obtain ⟨C', hC', hle⟩ := hL m (Y.map φ) hY' ε hε
  choose C hC using fun i j => hsurj (C' i j)
  have h1 : (Matrix.of C).map φ = C' := Matrix.ext hC
  refine ⟨Matrix.of C, fun h0 => hC' ?_, ?_⟩
  · rw [← h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · rw [← h1, ← Matrix.map_mul, plucker_map hφ] at hle
    refine le_trans (le_of_eq ?_) hle
    exact Finset.sum_congr rfl fun j _ => (height_comp_ringHom hφ _).symm

/-- `P0102.GVFHeight.isExistentiallyClosed_of_hasS` for a field in the lowest universe and an
extension in any universe. -/
theorem isExistentiallyClosed_of_hasS_uzero {k : Type} [Field k] [IsAlgClosed k]
    {h : GVFHeight e k} (hpos : ∃ x, 0 < h.ht x) (hS : h.HasS) {L : Type w} [Field L]
    (H' : GVFHeight e L) (f : k →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → k), H'.toFun (f ∘ x) = h.toFun x) :
    (h.toEmb H' f hf).IsExistentiallyClosed := by
  let u : ULift.{w} k →+* k := ULift.ringEquiv.toRingHom
  have hu {n : ℕ} (x : Fin n → ULift.{w} k) : h.toFun (u ∘ x) = (h.comap u).toFun x := rfl
  have hS' : (h.comap u).HasS := by
    obtain ⟨C, hC⟩ := hS
    exact ⟨C, fun r hr => (hC r hr).of_surjective hu ULift.ringEquiv.surjective⟩
  have hpos' : ∃ x, 0 < (h.comap u).ht x := by
    obtain ⟨x, hx⟩ := hpos
    exact ⟨⟨x⟩, hx.trans_eq (((h.comap u).toEmb h u hu).gauge_apply ⟨x⟩)⟩
  have hec := isExistentiallyClosed_of_hasS hpos' hS' H' (f.comp u) fun x => hf (u ∘ x)
  refine Emb.isExistentiallyClosed_of_forall_exists fun n b => ?_
  exact ⟨ULift.{w} k, (h.comap u).toStructure, (h.comap u).toEmb h u fun _ => rfl,
    fun j => ⟨⟨b j⟩, rfl⟩, hec⟩

end GVFHeight

/-! ### The standard fields -/

/-- The defects of the standard fields with Archimedean error at most `e` are at most `ρ r log r`
(Proposition 2.8 of the paper on P0102). -/
def StandardDefectLE (e : ℝ) : Prop :=
  ∀ (k : Type) [Field k] (h : GVFHeight e k), h.toStr ∈ standard e →
    ∀ r : ℕ, 1 ≤ r → h.DefectLE r (h.rho * r * Real.log r)

/-- For `e = 0` the standard fields are the fields `𝔽_p(t)^alg[1]`, and all their defects are `0`.
-/
theorem standardDefectLE_zero : StandardDefectLE 0 := by
  intro k _ h hS r hr
  rcases hS with ⟨p, hp, he, hS⟩ | ⟨a, ha, hae, hS⟩
  · exact defectLE_of_toStr_eq_stdF h p he hS r
  · exact absurd hae (not_le.2 (mul_pos ha (Real.log_pos one_lt_two)))

/-- The bound for the first absolute minimum of Hermitian adelic bundles over number fields implies
the bound for the defects of all standard fields. -/
theorem FirstMinimum.standardDefectLE (hFM : FirstMinimum) (e : ℝ) : StandardDefectLE e := by
  intro k _ h hS r hr
  rcases hS with ⟨p, hp, he, hS⟩ | ⟨a, ha, hae, hS⟩
  · exact defectLE_of_toStr_eq_stdF h p he hS r
  · exact standard_defect_rat_of_firstMinimum hFM h ha hae hS r hr

/-- Every field with a global height that gives a standard structure is algebraically closed and
contains an element of positive height. -/
theorem isAlgClosed_and_exists_ht_pos_of_mem_standard {k : Type} [Field k] {h : GVFHeight e k}
    (hS : h.toStr ∈ standard e) : IsAlgClosed k ∧ ∃ x, 0 < h.ht x := by
  obtain ⟨K, _, _, H, hH, x, hx, -⟩ := exists_field_of_mem_standard hS
  obtain ⟨g, hg⟩ := exists_emb_surjective hH
  let φ : k →+* K := GVFHeight.ringHomOfEmb g
  have hφ : Function.Bijective φ := ⟨φ.injective, hg⟩
  obtain ⟨y, hy⟩ := hφ.2 x
  refine ⟨IsAlgClosed.of_ringEquiv K k (RingEquiv.ofBijective φ hφ).symm, y, ?_⟩
  exact (one_pos.trans_le (hy ▸ hx)).trans_eq (g.gauge_apply y)

/-- A standard field that satisfies condition (S) is existentially closed in every extension that is
a globally valued field. -/
theorem isExistentiallyClosed_of_mem_standard {k : Type} [Field k] {h : GVFHeight e k}
    (hS : h.toStr ∈ standard e) (hd : h.HasS) {L : Type w} [Field L] (H' : GVFHeight e L)
    (f : k →+* L) (hf : ∀ {n : ℕ} (x : Fin n → k), H'.toFun (f ∘ x) = h.toFun x) :
    (h.toEmb H' f hf).IsExistentiallyClosed := by
  obtain ⟨_, hpos⟩ := isAlgClosed_and_exists_ht_pos_of_mem_standard hS
  exact GVFHeight.isExistentiallyClosed_of_hasS_uzero hpos hd H' f hf

/-- If the defects of the standard fields are at most `ρ r log r`, then every standard field
`𝔽_p(t)^alg[1]` or `ℚ^alg[a]` is existentially closed in every extension that is a globally valued
field. This is a part of Fact 2.7 of the paper on P0102. -/
theorem StandardDefectLE.standard_ec (hD : StandardDefectLE e) {k : Type} [Field k]
    {h : GVFHeight e k} (hS : h.toStr ∈ standard e) {L : Type w} [Field L] (H' : GVFHeight e L)
    (f : k →+* L) (hf : ∀ {n : ℕ} (x : Fin n → k), H'.toFun (f ∘ x) = h.toFun x) :
    (h.toEmb H' f hf).IsExistentiallyClosed :=
  isExistentiallyClosed_of_mem_standard hS (h.hasS_of_forall_defectLE (hD k h hS)) H' f hf

end P0102
