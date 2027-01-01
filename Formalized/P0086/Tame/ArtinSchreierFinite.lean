module

public import Formalized.Common.NTP2Interpretation
import Formalized.Common.ACFStable
public import Formalized.P0086.ValueGroup

/-!
# P0086: Artin–Schreier finite fields

A field `k` is *Artin–Schreier finite* (`P0086.Tame.IsArtinSchreierFinite`) if, for every finite
extension `l` of `k` of characteristic `p > 0`, the additive group of `l` modulo the group of the
elements `z ^ p - z` is finite. We show that `k` has this property if the theory of `k` in the
language of rings is NTP₂ (`P0086.Tame.isArtinSchreierFinite_of_isNTP2`). For `l = k` this is a
theorem of Chernikov, Kaplan and Simon, and every finite extension of `k` is interpretable in `k`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Module Set

universe u

namespace P0086.Tame

/-- For every finite extension `l` of `k` of characteristic `p`, the quotient of `l` by the additive
group of the elements `z ^ p - z` is finite. -/
def IsArtinSchreierFinite (k : Type u) [Field k] : Prop :=
  ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] (p : ℕ) [Fact p.Prime]
    [CharP l p], Finite (l ⧸ artinSchreierGroup l p)

section Interpretation

variable {k l : Type u} [Field k] [Field l] [Algebra k l] [Ring.CompatibleRing k]
  [Ring.CompatibleRing l] {n : ℕ} (b : Basis (Fin n) k l)

omit [Field l] [Algebra k l] [Ring.CompatibleRing l] in
/-- The equality of the values of two polynomials is definable in the language of rings. -/
theorem uniformlyDefinableOver_aeval_eq {α π : Type*} (c : π → k) (P Q : MvPolynomial (α ⊕ π) ℤ) :
    Language.ring.UniformlyDefinableOver (fun _ : Unit => c) fun _ (v : α → k) =>
      MvPolynomial.aeval (Sum.elim v c) P = MvPolynomial.aeval (Sum.elim v c) Q := by
  refine (UniformlyDefinableOver.of_formula (Field.aevalEqZero (P - Q))).congr fun _ v => ?_
  rw [Field.realize_aevalEqZero, map_sub, sub_eq_zero]

/-- The parameters of the interpretation: the coordinates of the products of two elements of the
basis, and the coordinates of `1`. -/
noncomputable def structureConstants : (Fin n × Fin n × Fin n) ⊕ Fin n → k :=
  Sum.elim (fun p => b.repr (b p.1 * b p.2.1) p.2.2) fun i => b.repr 1 i

open MvPolynomial in
/-- A finite extension of a field `k` is interpretable in `k`. -/
noncomputable def finiteExtensionInterpretation :
    UniformInterpretation Language.ring Language.ring (fun _ : Unit => structureConstants b)
      (fun _ => l) (Fin n) where
  domain _ := univ
  proj _ z := b.equivFun.symm z
  surjOn _ x _ := ⟨b.equivFun x, mem_univ _, b.equivFun.symm_apply_apply x⟩
  definable_domain := (UniformlyDefinableOver.const True).congr fun _ _ => by simp
  definable_eq := by
    refine (UniformlyDefinableOver.forall_finite fun i : Fin n =>
      uniformlyDefinableOver_aeval_eq (structureConstants b) (X (Sum.inl (Sum.inl i)))
        (X (Sum.inl (Sum.inr i)))).congr fun _ v => ?_
    simp only [aeval_X, Sum.elim_inl, mem_univ, true_and]
    rw [b.equivFun.symm.injective.eq_iff]
    exact funext_iff.symm
  definable_fun {m} f := by
    -- the coordinates of the value are given by polynomials
    suffices H : ∃ P : Fin n → MvPolynomial (((Fin m × Fin n) ⊕ Fin n) ⊕ _) ℤ,
        ∀ (v : (Fin m × Fin n) ⊕ Fin n → k) (i : Fin n),
          b.repr (Structure.funMap f fun j : Fin m =>
            b.equivFun.symm fun i => v (Sum.inl (j, i))) i =
              aeval (Sum.elim v (structureConstants b)) (P i) by
      obtain ⟨P, hP⟩ := H
      refine (UniformlyDefinableOver.forall_finite fun i : Fin n =>
        uniformlyDefinableOver_aeval_eq (structureConstants b) (P i)
          (X (Sum.inl (Sum.inr i)))).congr fun _ v => ?_
      simp only [← hP, aeval_X, Sum.elim_inl, mem_univ, implies_true, true_and]
      rw [LinearEquiv.eq_symm_apply]
      exact funext_iff.symm
    cases f with
    | add =>
      refine ⟨fun i => X (Sum.inl (Sum.inl (0, i))) + X (Sum.inl (Sum.inl (1, i))), fun v i => ?_⟩
      have h1 (j : Fin 2) (i : Fin n) :
          b.repr (b.equivFun.symm fun i => v (Sum.inl (j, i))) i = v (Sum.inl (j, i)) :=
        congrFun (b.equivFun.apply_symm_apply _) i
      refine (congrArg (b.coord i) (Ring.CompatibleRing.funMap_add _)).trans ?_
      rw [map_add, Basis.coord_apply, Basis.coord_apply, h1, h1]
      simp
    | mul =>
      refine ⟨fun i => ∑ j, ∑ j', X (Sum.inl (Sum.inl (0, j))) * X (Sum.inl (Sum.inl (1, j'))) *
        X (Sum.inr (Sum.inl (j, j', i))), fun v i => ?_⟩
      refine (congrArg (b.coord i) (Ring.CompatibleRing.funMap_mul _)).trans ?_
      simp only [Basis.equivFun_symm_apply, Finset.sum_mul_sum, smul_mul_smul_comm, map_sum,
        map_smul, smul_eq_mul, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, structureConstants,
        Basis.coord_apply]
    | neg =>
      refine ⟨fun i => -X (Sum.inl (Sum.inl (0, i))), fun v i => ?_⟩
      have h1 : b.repr (b.equivFun.symm fun i => v (Sum.inl (0, i))) i = v (Sum.inl (0, i)) :=
        congrFun (b.equivFun.apply_symm_apply _) i
      refine (congrArg (b.coord i) (Ring.CompatibleRing.funMap_neg _)).trans ?_
      rw [map_neg, Basis.coord_apply, h1]
      simp
    | zero =>
      refine ⟨fun _ => 0, fun v i => ?_⟩
      refine (congrArg (fun x => b.repr x i) (Ring.CompatibleRing.funMap_zero _)).trans ?_
      simp
    | one =>
      refine ⟨fun i => X (Sum.inr (Sum.inr i)), fun v i => ?_⟩
      refine (congrArg (fun x => b.repr x i) (Ring.CompatibleRing.funMap_one _)).trans ?_
      simp [structureConstants]
  definable_rel R := isEmptyElim R

end Interpretation

/-- **Fields with an NTP₂ theory are Artin–Schreier finite.** -/
theorem isArtinSchreierFinite_of_isNTP2 {k : Type u} [Field k] [Ring.CompatibleRing k]
    (h : (Language.ring.completeTheory k).IsNTP2) : IsArtinSchreierFinite k := by
  intro l _ _ _ p _ _
  let _ : Ring.CompatibleRing l := Ring.compatibleRingOfRing l
  rcases finite_or_infinite k with hk | hk
  · have : Finite l := Module.finite_of_finite k
    infer_instance
  · have : Infinite l := Infinite.of_injective _ (algebraMap k l).injective
    refine finite_quotient_artinSchreierGroup_of_isNTP2 ?_
    exact h.completeTheory_of_interpretation (finiteExtensionInterpretation (finBasis k l))

end P0086.Tame
