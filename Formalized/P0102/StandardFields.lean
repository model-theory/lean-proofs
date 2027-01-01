module

public import Formalized.P0102.HeightDensity
public import Formalized.P0102.StandardF
public import Formalized.P0102.StandardQ
public import Formalized.Common.GaugedLogic.Compactness

/-!
# The class of standard globally valued fields

## Main definitions

* `P0102.standard e`: the set of the globally valued fields `𝔽_p(t)^alg[1]` for prime numbers `p`
  and `ℚ^alg[a]` for real numbers `a > 0` with `a log 2 ≤ e`.

## Main results

* `P0102.Tstar_eq_commonTheory`: the theory `T*_e` is the common theory of these structures.
* `P0102.exists_field_of_mem_standard`: every standard globally valued field is an algebraically
  closed field with a global height and contains an element whose height is between `1` and `2`.
* `P0102.GVFAx_subset_Tstar`, `P0102.models_GVFAx_of_models_Tstar`: the axioms of globally valued
  fields belong to `T*_e`, so the models of `T*_e` are globally valued fields.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102

variable {e : ℝ}

/-- The standard globally valued fields: the fields `𝔽_p(t)^alg[1]` for prime numbers `p` and the
fields `ℚ^alg[a]` for real numbers `a > 0` with `a log 2 ≤ e`. -/
def standard (e : ℝ) : Set (Str.{0, 0, 0} (moduli e)) :=
  {S | (∃ (p : ℕ) (_ : Fact p.Prime) (he : 0 ≤ e), S = stdF p he) ∨
    ∃ (a : ℝ) (ha : 0 < a) (h : a * Real.log 2 ≤ e), S = stdQ ha h}

/-- For `e ≥ 0` the theory `T*_e` is the common theory of the standard globally valued fields. -/
theorem Tstar_eq_commonTheory (he : 0 ≤ e) : Tstar e = commonTheory (standard e) := by
  ext φ
  refine ⟨fun h S hS => ?_, fun h => ⟨fun p _ => ?_, fun a ha h' => ?_⟩⟩
  · rcases hS with ⟨p, _, he, rfl⟩ | ⟨a, ha, h', rfl⟩
    · exact (valueIn_stdF p he φ).trans (h.1 p)
    · exact (valueIn_stdQ ha h' φ).trans (h.2 a ha h')
  · exact (valueIn_stdF p he φ).symm.trans (h _ (.inl ⟨p, inferInstance, he, rfl⟩))
  · exact (valueIn_stdQ ha h' φ).symm.trans (h _ (.inr ⟨a, ha, h', rfl⟩))

/-- Every standard globally valued field is an algebraically closed field with a global height, and
it contains an element whose height is between `1` and `2`. -/
theorem exists_field_of_mem_standard {S : Str.{0, 0, 0} (moduli e)} (hS : S ∈ standard e) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (H : GVFHeight e K),
      S = H.toStr ∧ ∃ x : K, 1 ≤ H.ht x ∧ H.ht x ≤ 2 := by
  rcases hS with ⟨p, _, he, rfl⟩ | ⟨a, ha, h, rfl⟩
  · have h1 := heightAlgFun_ht_X (ZMod p)
    exact ⟨AlgFun (ZMod p), inferInstance, inferInstance, (heightStdF p).ofLE he, rfl, _, h1.ge,
      h1.le.trans one_le_two⟩
  · refine ⟨Qbar, inferInstance, inferInstance, heightStdQ ha h, rfl, ?_⟩
    have h2 : 0 < (heightStdQ ha h).ht 2 := by
      rw [heightStdQ_ht, weilHeight_ht_two]
      exact mul_pos ha (Real.log_pos one_lt_two)
    obtain ⟨y, hy⟩ := (heightStdQ ha h).exists_ht_mem_Ioo h2 zero_le_one one_lt_two
    exact ⟨y, hy.1.le, hy.2.le⟩

theorem models_GVFAx_of_mem_standard {S : Str.{0, 0, 0} (moduli e)} (hS : S ∈ standard e) :
    Models S (GVFAx e) := by
  obtain ⟨K, _, _, H, rfl, -⟩ := exists_field_of_mem_standard hS
  exact H.models_GVFAx

/-- The axioms of globally valued fields hold in the standard globally valued fields. -/
theorem GVFAx_subset_Tstar (he : 0 ≤ e) : GVFAx e ⊆ Tstar e := by
  rw [Tstar_eq_commonTheory he]
  exact fun φ hφ S hS => models_GVFAx_of_mem_standard hS φ hφ

/-- For `e ≥ 0` every model of `T*_e` is a globally valued field. -/
theorem models_GVFAx_of_models_Tstar (he : 0 ≤ e) {M : Str.{0, 0, w} (moduli e)}
    (hM : Models M (Tstar e)) : Models M (GVFAx e) :=
  hM.mono (GVFAx_subset_Tstar he)

end P0102
