module

public import Formalized.P0102.FunctionFieldHeight

/-!
# The field of algebraic functions is a globally valued field

Let `k` be a field. The algebraic closure of the field `k(t)` of rational functions carries a global
height without Archimedean error for which `t` has the height `1` and all elements of `k` have the
height `0`.

## Main definitions

* `P0102.heightAlgFun k`: the height of `k(t)^alg`, as a global height without Archimedean error.
* `P0102.heightStdF p`: the height of the field `𝔽_p(t)^alg[1]`.
* `P0102.stdF`: the globally valued field `𝔽_p(t)^alg[1]` as a structure for the language with the
  moduli `P0102.moduli e`, for `e ≥ 0`.

## Main results

* `P0102.absPlaceHeight_eq`: the absolute height of a tuple can be computed in every finite
  extension of `k(t)` that contains the entries.
* `P0102.heightAlgFun_ht_X`: the element `t` has the height `1`.
* `P0102.heightAlgFun_algebraMap`: a tuple `x ≠ 0` of elements of `k` has the height `0`.
* `P0102.toStructure_heightStdF`: the structure `P0102.StdF p` is given by the field `𝔽_p(t)^alg`
  and the height `P0102.heightStdF p`.
-/

@[expose] public section

open FirstOrder GaugedLogic TauCeti Module

universe u

namespace P0102

variable (k : Type u) [Field k] {n : ℕ}

theorem isFunctionField_intermediateField (F : IntermediateField (RatFunc k) (AlgFun k))
    [FiniteDimensional (RatFunc k) F] : IsFunctionField k F :=
  (IsFunctionField.ratFunc k).finite_extension

/-- The absolute height of a tuple can be computed in every finite extension of `k(t)` that contains
the entries. -/
theorem absPlaceHeight_eq (F : IntermediateField (RatFunc k) (AlgFun k))
    [FiniteDimensional (RatFunc k) F] {y : Fin n → F} (hy : y ≠ 0) :
    absPlaceHeight k (fun i => (y i : AlgFun k)) = placeHeight k F y / finrank (RatFunc k) F := by
  have h : IntermediateField.adjoin (RatFunc k) (Set.range fun i => (y i : AlgFun k)) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (y i).2
  let E := IntermediateField.adjoin (RatFunc k) (Set.range fun i => (y i : AlgFun k))
  let _ : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : @IsScalarTower k E F Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (RatFunc k) E := .left _ E F
  have : FiniteDimensional E F := .right (RatFunc k) E F
  let x : Fin n → E := fun i => ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine Function.ne_iff.2 ⟨i, fun h => hi ?_⟩
    exact Subtype.ext (congrArg (fun z : E => (z : AlgFun k)) h)
  have h1 : placeHeight k F y = finrank E F * placeHeight k E x :=
    placeHeight_algebraMap (isFunctionField_intermediateField k E) F hx
  have h3 : (finrank E F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [h1, ← finrank_mul_finrank (RatFunc k) E F, Nat.cast_mul,
    mul_comm (finrank (RatFunc k) E : ℝ), mul_div_mul_left _ _ h3]
  rfl

/-- The height of `k(t)^alg`, as a global height without Archimedean error. -/
noncomputable def heightAlgFun : GVFHeight 0 (AlgFun k) :=
  .ofLocal.{u, u} (fun x => open Classical in if x = 0 then -1 else absPlaceHeight k x)
    fun s hs => by
    let F := IntermediateField.adjoin (RatFunc k) s
    have : Finite s := hs
    have : FiniteDimensional (RatFunc k) F :=
      IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
    have hF : (0 : ℝ) < (finrank (RatFunc k) F : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 finrank_pos)
    refine ⟨F, inferInstance, ((functionFieldHeight
      (isFunctionField_intermediateField k F)).smul hF).ofLE (mul_zero _).le,
      algebraMap F (AlgFun k),
      fun x hx => ⟨⟨x, IntermediateField.subset_adjoin _ _ hx⟩, rfl⟩, fun {n} x => ?_⟩
    have h : algebraMap F (AlgFun k) ∘ x = 0 ↔ x = 0 := by
      refine ⟨fun h => funext fun i => ?_, fun h => by rw [h]; exact funext fun _ => map_zero _⟩
      exact (map_eq_zero (algebraMap F (AlgFun k))).1 (congrFun h i)
    by_cases hx : x = 0
    · rw [ite_eq_left (h.2 hx), hx, GVFHeight.toFun_zero]
    · rw [ite_eq_right (h.not.2 hx)]
      refine (absPlaceHeight_eq k F hx).trans ?_
      refine Eq.trans ?_ (((functionFieldHeight (isFunctionField_intermediateField k F)).smul_toFun
        hF hx).trans (congrArg _ (functionFieldHeight_toFun _ hx))).symm
      rw [div_eq_inv_mul]

theorem heightAlgFun_toFun {x : Fin n → AlgFun k} (hx : x ≠ 0) :
    (heightAlgFun k).toFun x = absPlaceHeight k x := ite_eq_right hx

/-- The height of a tuple of rational functions. -/
theorem heightAlgFun_toFun_algebraMap {x : Fin n → RatFunc k} (hx : x ≠ 0) :
    (heightAlgFun k).toFun (algebraMap (RatFunc k) (AlgFun k) ∘ x) =
      placeHeight k (RatFunc k) x := by
  let E : IntermediateField (RatFunc k) (AlgFun k) := ⊥
  have h1 : (fun i => algebraMap (RatFunc k) E (x i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Function.ne_iff.2 ⟨i, (map_ne_zero _).2 hi⟩
  have h2 : algebraMap (RatFunc k) (AlgFun k) ∘ x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Function.ne_iff.2 ⟨i, (map_ne_zero _).2 hi⟩
  refine (heightAlgFun_toFun k h2).trans ((absPlaceHeight_eq k E h1).trans ?_)
  rw [placeHeight_algebraMap (IsFunctionField.ratFunc k) E hx, IntermediateField.finrank_bot]
  simp

/-- The element `t` of `k(t)^alg` has the height `1`. -/
theorem heightAlgFun_ht_X :
    (heightAlgFun k).ht (algebraMap (RatFunc k) (AlgFun k) RatFunc.X) = 1 := by
  have h1 : ![algebraMap (RatFunc k) (AlgFun k) RatFunc.X, 1] =
      algebraMap (RatFunc k) (AlgFun k) ∘ ![RatFunc.X, 1] := by
    funext i
    fin_cases i
    · rfl
    · exact (map_one (algebraMap (RatFunc k) (AlgFun k))).symm
  rw [GVFHeight.ht, h1, heightAlgFun_toFun_algebraMap k (Function.ne_iff.2 ⟨1, by simp⟩),
    placeHeight_X]

/-- A tuple `x ≠ 0` of elements of `k` has the height `0` in `k(t)^alg`. -/
theorem heightAlgFun_algebraMap {x : Fin n → k} (hx : x ≠ 0) :
    (heightAlgFun k).toFun (algebraMap k (AlgFun k) ∘ x) = 0 := by
  have h1 : algebraMap k (RatFunc k) ∘ x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Function.ne_iff.2 ⟨i, (map_ne_zero _).2 hi⟩
  rw [IsScalarTower.algebraMap_eq k (RatFunc k) (AlgFun k), RingHom.coe_comp, Function.comp_assoc,
    heightAlgFun_toFun_algebraMap k h1]
  exact placeHeight_eq_zero_of_isAlgebraic h1 fun i => isAlgebraic_algebraMap (x i)

section PrimeField

variable (p : ℕ) [Fact p.Prime]

/-- The height of `𝔽_p(t)^alg[1]`, as a global height without Archimedean error. -/
noncomputable abbrev heightStdF : GVFHeight 0 (AlgFun (ZMod p)) := heightAlgFun (ZMod p)

/-- The globally valued field `𝔽_p(t)^alg[1]` as a structure for the language with the moduli
`P0102.moduli e`, where `e ≥ 0`. -/
noncomputable def stdF {e : ℝ} (he : 0 ≤ e) : Str.{0, 0, 0} (moduli e) :=
  ((heightStdF p).ofLE he).toStr

/-- The structure `P0102.StdF p` is given by the field `𝔽_p(t)^alg` and the height
`P0102.heightStdF p`. -/
theorem toStructure_heightStdF :
    (heightStdF p).toStructure = (inferInstance : Structure gvf (StdF p)) := rfl

/-- The values of sentences in `P0102.stdF` are the values in `P0102.StdF`. -/
theorem valueIn_stdF {e : ℝ} (he : 0 ≤ e) (φ : Sentence gvf) :
    φ.valueIn (stdF p he) = φ.valueIn (StdF p) := rfl

end PrimeField

end P0102
