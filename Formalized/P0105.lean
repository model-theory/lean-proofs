module

public import Formalized.Vendor.OAI.Analysis.FreeGroupFactor.Main
public import PaperLib.Analysis.VonNeumannAlgebra.ContinuousLogic

/-!
# Elementary equivalence of the free group factors

Problem 36 of S. Kunnawalkam Elayavalli, *50 open problems: ultraproduct II₁ factors*
(arXiv:2511.20377v3), asks if free group factors of different ranks are elementarily
equivalent. The answer is yes. `answer` treats finite ranks at least two and
`answer_infinity` compares each of them with countably infinite rank.

We use the concrete free group factors and the language of continuous logic in PaperLib.
`TracialElemEquiv` means that every continuous sentence has equal values in both algebras.
The predicates are the 2-metric and the real and imaginary parts of the trace. The language
has continuous connectives and quantifies over closed operator-norm balls.

In the source of `openai/math`, *An isomorphism of the free group factors*, the Lean proofs of
`rank_step_ge_two` and `rankThreeInfinite` give trace-preserving isomorphisms for successive
finite ranks and from rank three to infinite rank. Our `identification` is the identity on
operators in the two libraries. Both traces are vector states at the identity element.
We can therefore apply PaperLib's `TracialElemEquiv.of_starAlgEquiv` and use transitivity.
This argument does not assert that a particular inclusion is elementary.
-/

@[expose] public section
noncomputable section

namespace P0105

open OAI.FreeGroupFactorMain VonNeumannAlgebra

/-- The two algebras have exactly the same underlying set of bounded operators. -/
theorem same_operators (G : Type*) [Group G] (T : GroupOperator G) :
    T ∈ groupVonNeumann G ↔ T ∈ groupVonNeumannAlgebra G := by
  have h : leftTranslations G = Set.range (leftRegularCLM G) := by
    rw [leftTranslations_eq_range]
    have e : (leftRegular (G := G)) = leftRegularCLM G := by
      funext g
      ext ξ x
      rw [leftRegular_apply, leftRegularCLM_apply]
    rw [e]
  suffices (groupVonNeumann G : Set (GroupOperator G)) = groupVonNeumannAlgebra G from
    Set.ext_iff.mp this T
  unfold groupVonNeumann
  rw [h, groupVonNeumannAlgebra_def, coe_adjoin, StarSubalgebra.coe_centralizer_centralizer]

/-- The identity on operators is an isomorphism of the two concrete realizations. -/
def identification (G : Type*) [Group G] :
    groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumannAlgebra G where
  toFun x := ⟨x.val, (same_operators G _).mp x.property⟩
  invFun x := ⟨x.val, (same_operators G _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- In both realizations the trace is the matrix coefficient at the identity. -/
theorem identification_trace {G : Type*} [Group G] (x : groupVonNeumann G) :
    groupTrace G (identification G x) = canonicalTrace x := by
  classical
  rw [groupTrace_apply_single, canonicalTrace_eq_inner]
  rfl

/-- A trace-preserving isomorphism between the group algebras in `openai/math` gives equality
of values for all sentences in PaperLib's tracial language. -/
theorem of_equiv {G H : Type*} [Group G] [Group H]
    (e : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann H)
    (he : ∀ x, canonicalTrace (e x) = canonicalTrace x) :
    TracialElemEquiv (groupVonNeumannAlgebra G) (groupTrace G)
      (groupVonNeumannAlgebra H) (groupTrace H) := by
  apply TracialElemEquiv.of_starAlgEquiv (((identification G).symm.trans e).trans
    (identification H))
  intro x
  change groupTrace H (identification H (e ((identification G).symm x))) = _
  rw [identification_trace, he, ← identification_trace ((identification G).symm x),
    StarAlgEquiv.apply_symm_apply]

/-- The isomorphism hypothesis supplied by the rank theorems in `openai/math`. -/
theorem of_normalTracialIso {G H : Type*} [Group G] [Group H]
    (h : HasNormalTracialIso G H) :
    TracialElemEquiv (groupVonNeumannAlgebra G) (groupTrace G)
      (groupVonNeumannAlgebra H) (groupTrace H) := by
  obtain ⟨e, he, _⟩ := h
  exact of_equiv e he

/-- Starting with rank two, each successive rank has the same continuous theory. -/
theorem from_two (n : ℕ) (hn : 2 ≤ n) :
    TracialElemEquiv (groupVonNeumannAlgebra (FreeGroup (Fin 2))) (groupTrace _)
      (groupVonNeumannAlgebra (FreeGroup (Fin n))) (groupTrace _) := by
  induction n, hn using Nat.le_induction with
  | base => exact TracialElemEquiv.refl _ _
  | succ n hn ih => exact ih.trans (of_normalTracialIso (rank_step_ge_two n hn))

/-- The free group factors of all finite ranks at least two are elementarily equivalent. -/
theorem answer (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    TracialElemEquiv (groupVonNeumannAlgebra (FreeGroup (Fin m))) (groupTrace _)
      (groupVonNeumannAlgebra (FreeGroup (Fin n))) (groupTrace _) :=
  (from_two m hm).symm.trans (from_two n hn)

/-- The same continuous theory is realized by the free group factor of countable rank. -/
theorem answer_infinity (m : ℕ) (hm : 2 ≤ m) :
    TracialElemEquiv (groupVonNeumannAlgebra (FreeGroup (Fin m))) (groupTrace _)
      (groupVonNeumannAlgebra (FreeGroup ℕ)) (groupTrace _) :=
  (answer m 3 hm (by decide)).trans (of_normalTracialIso rankThreeInfinite)

end P0105
