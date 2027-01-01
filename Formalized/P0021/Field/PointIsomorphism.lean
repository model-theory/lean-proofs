module

public import Formalized.P0021.Field.InterpretedSort
public import Formalized.P0021.Field.PureField
import Formalized.Common.DefinableExtensionOver
import Formalized.P0021.Reduction
import Formalized.P0021.ResidueField
import Formalized.P0021.Subsets.Extension
import Formalized.P0021.Subsets.Field
import Formalized.P0021.Subsets.LabelsExist
import Formalized.P0021.Subsets.PlaneFamilies
import Formalized.P0021.Subsets.Valuation
import Mathlib.Algebra.Field.ULift

/-!
# The isomorphism for structures on a set of points

Let `M` be a strongly minimal structure that is not locally modular, and let the elements of `M` be
represented by points of `K ^ n`, where `K` is an algebraically closed field. We prove the following
two statements.

* If `K` is a valued field and the relations of `M` are definable in the valued field `K`, then the
  field `K` is interpretable in `M` by a map that is definable in the valued field `K`
  (`P0021.exists_interpRing_points`).
* If the relations of `M` are definable in the field `K`, then the field `K` is interpretable in `M`
  by a map that is definable in the field `K` (`P0021.exists_interpRing_points_field`).

*Proof.* In the first case there are elementary extensions of `K` and `M` such that the larger field
is interpretable in the larger structure by a definable map (`P0021.Labels.exists_interpRing`). This
property is transferred to `K` and `M` by `P0021.exists_interpRing_of_elementary_points`. In the
second case we take elementary extensions of `K` and `M` such that the larger field has a valuation.
By the first case the larger field is interpretable in the larger structure by a map that is
definable in the valued field. This map is definable in the field without the valuation
(`P0021.definableOver_ring_graph`), and so the same transfer is possible in the language of rings.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] {n : ℕ} {inc : M → Fin n → K}

/-- **Without the valuation.** Let the elements of the structure `M` be represented by points of
`K ^ n` such that the images of the relations of `M` are definable in the field `K`. If the field
`K` is interpretable in `M` by a map that is definable in the valued field `K`, then this map is
definable in the field `K`. -/
theorem definableOver_ring_graph [CompatibleRing K] [Nonempty M]
    (hR : Language.ring.IsStronglyMinimal K) (hinc : Function.Injective inc)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (univ : Set M) S →
      Language.ring.IsDefinableSetOver (univ : Set K)
        {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) = inc (x i) l})
    (D : Trichotomy.InterpRing L' M K) (hD : Def[K] fun p : (Fin D.n → Fin n → K) × K =>
      ∃ u ∈ D.carrier, (fun i => inc (u i)) = p.1 ∧ D.proj u = p.2) :
    Language.ring.DefinableOver (univ : Set K) fun p : (Fin D.n → Fin n → K) × K =>
      ∃ u ∈ D.carrier, (fun i => inc (u i)) = p.1 ∧ D.proj u = p.2 := by
  classical
  let Q : Trichotomy.InducedReduct Language.ring K L' M := inducedReductOfInjective inc hinc
    fun k S hS => isDefinableSetOver_iff_definable.1 ((hdef k S
      (isDefinableSetOver_iff_definable.2 hS)).congr fun z => exists_congr fun x =>
        and_congr_right fun _ => forall_congr' fun i => forall_congr' fun l => eq_comm)
  have hQ (X : Fin (D.n * n) → K) (t : K) :
      (∃ u ∈ D.carrier, (fun i => inc (u i)) = points X ∧ D.proj u = t) ↔
        X ∈ (compRing D Q).carrier ∧ (compRing D Q).proj X = t := by
    refine Iff.trans ?_ (compRing_iff D Q X t)
    constructor
    · rintro ⟨u, hu, hu', h⟩
      have h₁ : (fun i => Function.invFun inc (points X i)) = u := by
        rw [← hu']
        exact funext fun i => Function.leftInverse_invFun hinc (u i)
      exact ⟨fun i => ⟨u i, congrFun hu' i⟩, h₁ ▸ hu, h₁ ▸ h⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨_, h₂, funext fun i => Function.invFun_eq (h₁ i), h₃⟩
  -- a copy of the field as a sort of the field `K`
  let D' : Trichotomy.InterpRing Language.ring K (ULift.{0} K) :=
    mapRing (compRing D Q) (ULift.ringEquiv (R := K)).symm
  let _ := (ringSort (F := ULift.{0} K) D').plotSpace
  have := definableFieldSort (F := ULift.{0} K) D'
  have hπ : Language.ring.DefinableOver (univ : Set K) (ringProj (F := ULift.{0} K) D') :=
    (ringSort (F := ULift.{0} K) D').definableOver_proj subset_rfl
  -- the same copy as a sort of the valued field `K`
  let _ : PlotSpace valLang K (ULift.{0} K) := PlotSpace.comap (ULift.down : ULift.{0} K → K)
  have he : Def[K] (ULift.down : ULift.{0} K → K) := IsSort.definableOver_comap _
  have _ : IsSort valLang K (ULift.{0} K) := by
    refine IsSort.isSort_comap ULift.down_injective ?_
    rw [ULift.down_surjective.range_eq]
    exact .const_prop True
  have hD' (X : Fin (D.n * n) → K) (t : K) :
      (∃ u ∈ D.carrier, (fun i => inc (u i)) = points X ∧ D.proj u = t) ↔
        X ∈ D'.carrier ∧ (ringProj (F := ULift.{0} K) D' X).down = t := by
    refine (hQ X t).trans (and_congr_right fun hX => ?_)
    rw [ringProj_of_mem (F := ULift.{0} K) D' hX]
    rfl
  have hdown : Def[K] fun X => (ringProj (F := ULift.{0} K) D' X).down := by
    have h₁ : Def[K] fun p : (Fin (D.n * n) → K) × K =>
        ∃ u ∈ D.carrier, (fun i => inc (u i)) = points p.1 ∧ D.proj u = p.2 :=
      hD.comp (g := fun p : (Fin (D.n * n) → K) × K => (points p.1, p.2)) (by fun_prop)
    have h₂ : Def[K] fun p : (Fin (D.n * n) → K) × K =>
        (∃ u ∈ D.carrier, (fun i => inc (u i)) = points p.1 ∧ D.proj u = p.2) ∨
          (¬ ∃ t, ∃ u ∈ D.carrier, (fun i => inc (u i)) = points p.1 ∧ D.proj u = t) ∧ p.2 = 0 :=
      .or h₁ (.and (.not (.exists_elem (h₁.comp
        (g := fun p : ((Fin (D.n * n) → K) × K) × K => (p.1.1, p.2)) (by fun_prop))))
          (by fun_prop))
    refine .of_graph (h₂.congr fun p => ?_)
    simp only [hD']
    by_cases hX : p.1 ∈ D'.carrier
    · simp [hX]
    · rw [ringProj_of_notMem (F := ULift.{0} K) D' hX]
      simp [hX, eq_comm]
  have hπ' : Def[K] (ringProj (F := ULift.{0} K) D') := by
    refine .of_graph_sort (DefinableOver.congr (P := fun p : (Fin (D.n * n) → K) × ULift.{0} K =>
      (ringProj (F := ULift.{0} K) D' p.1).down = p.2.down) ?_ fun p => ULift.down_inj)
    exact .eq (hdown.comp .fst) (he.comp .snd)
  have _ : CommonSort K Language.ring K (ULift.{0} K) :=
    ⟨_, ringProj (F := ULift.{0} K) D', (ringSort (F := ULift.{0} K) D').surjective, hπ, hπ'⟩
  have h := definableOver_ring_of_def (e := (ULift.ringEquiv : ULift.{0} K ≃+* K)) hR he
  -- back to the points
  have hC : Language.ring.IsDefinableSetOver (univ : Set K) D'.carrier :=
    isDefinableSetOver_iff_definable.2 D'.definable_carrier
  let g (X : Fin D.n → Fin n → K) (p : Fin (D.n * n)) : K :=
    X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hg (X : Fin D.n → Fin n → K) : points (g X) = X := by
    funext i l
    exact congrArg (fun p : Fin D.n × Fin n => X p.1 p.2)
      (finProdFinEquiv.symm_apply_apply (i, l))
  have hg' : Language.ring.DefinableOver (univ : Set K)
      fun p : (Fin D.n → Fin n → K) × K => g p.1 := by fun_prop
  refine DefinableOver.congr (P := fun p : (Fin D.n → Fin n → K) × K => g p.1 ∈ D'.carrier ∧
    (ringProj (F := ULift.{0} K) D' (g p.1)).down = p.2) (.and (hC.comp hg')
      (.eq (h.comp (hπ.comp hg')) .snd)) fun p => ?_
  rw [← hD', hg]

/-- **Structures on a set of points of a valued field.** Let `M` be a strongly minimal structure
that is not locally modular, and let its elements be represented by points of `K ^ n` such that the
images of the relations of `M` are definable in the valued field `K`. Then the field `K` is
interpretable in `M` by a map that is definable in the valued field `K`. -/
theorem exists_interpRing_points (hM : L'.IsStronglyMinimal M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M) (hinc : Function.Injective inc)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (univ : Set M) S →
      valLang.IsDefinableSetOver (univ : Set K)
        {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) = inc (x i) l}) :
    ∃ D : Trichotomy.InterpRing L' M K, Def[K] fun p : (Fin D.n → Fin n → K) × K =>
      ∃ u ∈ D.carrier, (fun i => inc (u i)) = p.1 ∧ D.proj u = p.2 := by
  obtain ⟨K₁, _, _, _, κ, M₁, _, j, jM, BP, hadd, hmul, hE, hjM, hpt⟩ :=
    exists_bigPair_over hM hlm hinc hdef
  let := BP.plotSpace
  have := BP.isSort
  have hemb := BP.def_emb
  obtain ⟨G⟩ := BP.exists_labels
  obtain ⟨D₁, hD₁⟩ := G.exists_interpRing BP.sm
    (fun A hA => BP.acl_ne_univ A (hA.mk_lt_aleph0.trans BP.aleph0_lt)) BP.defSet
  have hD₁' : Def[K₁] fun p : (Fin D₁.n → Fin n → K₁) × K₁ =>
      ∃ u ∈ D₁.carrier, (fun i => BP.emb (u i)) = p.1 ∧ D₁.proj u = p.2 := by
    have h : Def[K₁] fun p : (Fin D₁.n → Fin n → K₁) × K₁ => ∃ u : Fin D₁.n → M₁,
        (u ∈ D₁.carrier ∧ D₁.proj u = p.2) ∧ ∀ i, BP.emb (u i) = p.1 i :=
      .exists_sort (.and (hD₁.comp
        (g := fun q : ((Fin D₁.n → Fin n → K₁) × K₁) × (Fin D₁.n → M₁) => (q.2, q.1.2))
          (by fun_prop)) (.forall_finite fun i => by fun_prop))
    exact h.congr fun p => ⟨fun ⟨u, ⟨h₁, h₂⟩, h₃⟩ => ⟨u, h₁, funext h₃, h₂⟩,
      fun ⟨u, h₁, h₃, h₂⟩ => ⟨u, ⟨h₁, h₂⟩, congrFun h₃⟩⟩
  obtain ⟨D₀, hD₀⟩ := exists_interpRing_of_elementary_points j hadd hmul jM BP.injective hjM hpt
    (fun k S hS => hE ▸ BP.definable k S hS) D₁ hD₁'
  exact ⟨ofDefinableRel D₀, hD₀⟩

omit [ValuedField K] in
/-- **Structures on a set of points of a field.** Let `M` be a strongly minimal structure that is
not locally modular, and let its elements be represented by points of `K ^ n` such that the images
of the relations of `M` are definable in the algebraically closed field `K`. Then the field `K` is
interpretable in `M` by a map that is definable in the field `K`. -/
theorem exists_interpRing_points_field [CompatibleRing K]
    (hK : Language.ring.IsStronglyMinimal K) (hM : L'.IsStronglyMinimal M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M) (hinc : Function.Injective inc)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (univ : Set M) S →
      Language.ring.IsDefinableSetOver (univ : Set K)
        {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) = inc (x i) l}) :
    ∃ D : Trichotomy.InterpRing L' M K, Language.ring.DefinableOver (univ : Set K)
      fun p : (Fin D.n → Fin n → K) × K =>
        ∃ u ∈ D.carrier, (fun i => inc (u i)) = p.1 ∧ D.proj u = p.2 := by
  -- an extension with a valuation
  obtain ⟨K₁, _, _, _, V, M₁, _, j, jM, inc₁, hV, hinc₁, hjM, hpt, hdef₁⟩ :=
    exists_valuedField_extension_over hinc hdef
  let _ : ValuedField K₁ := ⟨V, hV⟩
  have hM₁ := jM.elementarilyEquivalent.isStronglyMinimal_iff.1 (isStronglyMinimal_definableRel hM)
  have hlm₁ := not_isLocallyModular_of_elementary hM jM hlm
  have hdef₁' (k : ℕ) (S : Set (Fin k → M₁))
      (hS : (definableRel L' M).IsDefinableSetOver (univ : Set M₁) S) :
      Language.ring.IsDefinableSetOver (univ : Set K₁)
        {z : Fin k × Fin n → K₁ | ∃ x ∈ S, ∀ i l, z (i, l) = inc₁ (x i) l} :=
    isDefinableSetOver_image_of_forall hinc₁
      (fun k S hS => (hdef₁ k S hS).mono (subset_univ _)) hS
  have hexp : (LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K₁ :=
    (O K₁).isExpansionOn_valStructure
  obtain ⟨D₁, hD₁⟩ := exists_interpRing_points hM₁ hlm₁ hinc₁ fun k S hS =>
    isDefinableSetOver_iff_definable.2 ((isDefinableSetOver_iff_definable.1
      (hdef₁' k S hS)).map_expansion (LHom.sumInl : Language.ring →ᴸ valLang))
  -- the isomorphism is definable without the valuation
  have _ : Infinite M₁ := hM₁.1
  have hD₁' := definableOver_ring_graph (j.elementarilyEquivalent.isStronglyMinimal_iff.1 hK)
    hinc₁ hdef₁' D₁ hD₁
  have := definableField_ring (F := K₁)
  have hadd (x y : K) : j (x + y) = j x + j y := by simpa using j.map_fun Ring.addFunc ![x, y]
  have hmul (x y : K) : j (x * y) = j x * j y := by simpa using j.map_fun Ring.mulFunc ![x, y]
  obtain ⟨D₀, hD₀⟩ := exists_interpRing_of_elementary_points j hadd hmul jM hinc₁ hjM hpt hdef₁ D₁
    hD₁'
  exact ⟨ofDefinableRel D₀, hD₀⟩

end P0021
