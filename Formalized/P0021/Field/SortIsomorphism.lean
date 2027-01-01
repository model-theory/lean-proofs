module

public import Formalized.P0021.Interpretation
public import Formalized.P0021.Subsets.Sorts
import Formalized.P0021.Embedding
import Formalized.P0021.Field.InterpretedSort
import Formalized.P0021.Field.PointIsomorphism
import Formalized.P0021.ResidueField

/-!
# The interpreted field, for sorts of the valued field

Let `M` be a strongly minimal structure that is a sort of the algebraically closed valued field `K`,
such that the relations of `M` are definable in `K`. Suppose that `M` is not locally modular. Then
`M` has a definable embedding in a power of `K`, and the field `K` is interpretable in `M` by a map
that is definable in `K`, or the same is true for the residue field
(`P0021.exists_interpRing_of_sort`). This follows from Theorem 1.2 (i) of the paper
(`P0021.exists_definable_embedding`) and from the theorems on structures on a set of points in
`Formalized.P0021.Field.PointIsomorphism`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M]

theorem def_comp_interpProj [Nonempty M] (I : Trichotomy.InducedReduct valLang K L' M) {Y : Type*}
    [PlotSpace valLang K Y] {e : M → Y} (he : letI := interpPlotSpace I; Def[K] e) :
    Def[K] fun z => e (interpProj I z) := by
  let := interpPlotSpace I
  exact he.comp (def_interpProj I)

variable [PlotSpace valLang K M] [IsSort valLang K M] [IsInduced K L' M]

omit [IsSort valLang K M] in
/-- A sort of `K` whose relations are definable in `K` is interpreted in `K`. -/
theorem exists_inducedReduct_of_sort (h : ∃ (n : ℕ) (π : (Fin n → K) → M),
    Function.Surjective π ∧ Def[K] π) : ∃ I : Trichotomy.InducedReduct valLang K L' M,
      I.carrier = univ ∧ Def[K] I.proj := by
  obtain ⟨n, π, hπ, hπ'⟩ := h
  refine ⟨⟨n, univ, π, fun m _ => (hπ m).imp fun _ h => ⟨mem_univ _, h⟩, fun l S hS => ?_⟩, rfl,
    hπ'⟩
  refine definableOver_iff_definable.1 (.and (.forall_finite fun i => .const_prop True) ?_)
  exact (def_of_definable_pi (L' := L') (isDefinableSetOver_iff_definable.2 hS)).comp
    (g := fun (z : Fin l × Fin n → K) i => π fun j => z (i, j)) (by fun_prop)

/-- **The interpreted field, for sorts.** Let `M` be a strongly minimal structure that is a sort of
the algebraically closed valued field `K` and not locally modular, such that the relations of `M`
are definable in `K`. Then `M` has a definable embedding in a power of `K`, and the field `K` is
interpretable in `M` by a map that is definable in `K`, or the same is true for the residue field in
place of `K`. -/
theorem exists_interpRing_of_sort [IsAlgClosed K] (hM : L'.IsStronglyMinimal M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M) :
    (∃ (n : ℕ) (emb : M → Fin n → K) (D : Trichotomy.InterpRing L' M K), Function.Injective emb ∧
      Def[K] emb ∧ Def[K] fun p : (Fin D.n → M) × K => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2) ∨
    ∃ (n : ℕ) (emb : M → Fin n → k K) (D : Trichotomy.InterpRing L' M (k K)),
      Function.Injective emb ∧ Def[K] emb ∧ Def[K] fun p : (Fin D.n → M) × k K =>
        p.1 ∈ D.carrier ∧ D.proj p.1 = p.2 := by
  have _ : Infinite M := hM.1
  obtain ⟨I, hI, hI'⟩ := exists_inducedReduct_of_sort (L' := L') (by
    obtain ⟨n, π, h⟩ := IsSort.exists_param valLang K M
    exact ⟨n, π, h⟩)
  have hproj : interpProj I = I.proj :=
    funext fun z => interpProj_of_mem I (hI.symm ▸ mem_univ z)
  have hsurj : Function.Surjective I.proj := fun m => (I.surjOn (mem_univ m)).imp fun _ h => h.2
  have hdefe {Y : Type u} [PlotSpace valLang K Y] [IsSort valLang K Y] {e : M → Y}
      (he : Def[K] fun z => e (interpProj I z)) : Def[K] e :=
    .of_comp_surjective hsurj hI' (hproj ▸ he)
  obtain ⟨n, ⟨emb, hemb, hdef⟩ | ⟨emb, hemb, hdef⟩⟩ := exists_definable_embedding hM I hlm
  · -- the universe has an embedding in a power of `K`
    have hdef := hdefe (def_comp_interpProj I hdef)
    have hdef' (l : ℕ) (S : Set (Fin l → M)) (hS : L'.IsDefinableSetOver (univ : Set M) S) :
        valLang.IsDefinableSetOver (univ : Set K)
          {z : Fin l × Fin n → K | ∃ x ∈ S, ∀ i j, z (i, j) = emb (x i) j} := by
      have hS' : DefSet[K] S := IsInduced.defSet hS
      refine .exists_sort (.and (by fun_prop (disch := assumption))
        (.forall_finite fun i => .forall_finite fun j => .eq (by fun_prop) ?_))
      fun_prop
    obtain ⟨D, hD⟩ := exists_interpRing_points hM hlm hemb hdef'
    refine .inl ⟨n, emb, D, hemb, hdef, (hD.comp
      (g := fun p : (Fin D.n → M) × K => (fun i => emb (p.1 i), p.2)) (by fun_prop)).congr
        fun p => ⟨fun ⟨u, hu, h, h'⟩ => ?_, fun h => ⟨p.1, h.1, rfl, h.2⟩⟩⟩
    obtain rfl : u = p.1 := funext fun i => hemb (congrFun h i)
    exact ⟨hu, h'⟩
  · -- the universe has an embedding in a power of the residue field
    have hdef := hdefe (def_comp_interpProj I hdef)
    let := compatibleRingOfRing (k K)
    have := definableFieldSort_k (K := K)
    have hdef' (l : ℕ) (S : Set (Fin l → M)) (hS : L'.IsDefinableSetOver (univ : Set M) S) :
        Language.ring.IsDefinableSetOver (univ : Set (k K))
          {z : Fin l × Fin n → k K | ∃ x ∈ S, ∀ i j, z (i, j) = emb (x i) j} := by
      have hS' : DefSet[K] S := IsInduced.defSet hS
      refine isDefinableSetOver_iff_definable.2 (definable_ring_of_defSet
        (.exists_sort (.and (by fun_prop (disch := assumption))
          (.forall_finite fun i => .forall_finite fun j => .eq_sort (by fun_prop) ?_))))
      fun_prop
    obtain ⟨D, hD⟩ := exists_interpRing_points_field isStronglyMinimal_k hM hlm hemb hdef'
    have h₁ : Language.ring.IsDefinableSetOver (univ : Set (k K))
        {z : (Fin D.n × Fin n) ⊕ Fin 1 → k K | ∃ u ∈ D.carrier,
          (fun i => emb (u i)) = (fun i j => z (.inl (i, j))) ∧ D.proj u = z (.inr 0)} :=
      hD.comp (g := fun z : (Fin D.n × Fin n) ⊕ Fin 1 → k K =>
        (fun i j => z (.inl (i, j)), z (.inr 0))) (by fun_prop)
    refine .inr ⟨n, emb, D, hemb, hdef, (DefinableOver.comp
      (definable_of_ring (L := valLang) (M := K) h₁) (g := fun p : (Fin D.n → M) × k K =>
        Sum.elim (fun q : Fin D.n × Fin n => emb (p.1 q.1) q.2) fun _ : Fin 1 => p.2)
          (by fun_prop)).congr fun p => ⟨fun ⟨u, hu, h, h'⟩ => ?_, fun h => ⟨p.1, h.1, rfl, h.2⟩⟩⟩
    obtain rfl : u = p.1 := funext fun i => hemb (congrFun h i)
    exact ⟨hu, h'⟩

end P0021
