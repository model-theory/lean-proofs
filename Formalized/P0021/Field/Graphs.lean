module

public import Formalized.P0021.Field.Defs
public import Formalized.P0021.Interpretation
import Formalized.P0021.Covering

/-!
# Definable maps in terms of representatives

Let `M` be a structure that is interpreted in the valued field `K`. Then `M` is a sort of `K`
(`P0021.interpPlotSpace`). The notions of `Formalized.P0021.Field.Defs` speak of sets of tuples of
elements of `K` that represent elements of `M`. In this file we translate them to definable maps
between sorts.

* `P0021.EmbedsInField.exists_def`, `P0021.EmbedsInResidueField.exists_def`: the embeddings in the
  powers of `K` and of the residue field are definable maps.
* `P0021.isDefinableToField_of_def`, `P0021.isDefinableToResidueField_of_def`: a map from an
  interpreted ring to `K` or to the residue field is definable if its composition with the
  projection from the tuples of elements of `M` is definable.
* `P0021.finite_of_embeds`: a set that has a definable embedding in a power of `K` and in a power of
  the residue field is finite. So for an infinite `M` only one of the two cases of Theorem 1.2 is
  possible.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w' w

namespace P0021

/-! ### The two embeddings exclude each other -/

/-- A sort of `K` that has a definable embedding in a power of `K` and a definable embedding in a
power of the residue field is finite. -/
theorem finite_of_embeds {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {Y : Type*}
    [PlotSpace valLang K Y] [IsSort valLang K Y] {n m : ℕ} {e : Y → Fin n → K}
    (he : Function.Injective e) (hed : Def[K] e) {e' : Y → Fin m → k K}
    (he' : Function.Injective e') (hed' : Def[K] e') : Finite Y := by
  have h : Cov K (univ : Set Y) := by
    refine ⟨m, 1, fun α => {y | e' y = α}, .ofPred (.eq_sort (hed'.comp .snd) .fst), fun α => ?_,
      fun y _ => mem_iUnion.2 ⟨e' y, rfl⟩⟩
    rw [Nat.cast_one, encard_le_one_iff]
    exact fun a b ha hb => he' (ha.trans hb.symm)
  have h₁ (l : Fin n) : (range fun y => e y l).Finite := by
    have h₂ : Def[K] fun y => e y l := (DefinableOver.apply l).comp hed
    refine finite_of_cov_K ?_ (image_univ ▸ h.image h₂)
    exact .exists_sort (.eq (h₂.comp .snd) .fst)
  refine Finite.of_finite_univ (((Finite.pi' h₁).preimage he.injOn).subset fun y _ l => ?_)
  exact mem_range_self y

/-! ### Embeddings -/

variable {K : Type u} [Field K] {V : ValuationSubring K} {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M]

/-- A map from `M` to a sort of `K` is definable if the relation between the representatives and the
values is definable. -/
theorem def_of_def_graph [ValuedField K] [Nonempty M] (I : Trichotomy.InducedReduct valLang K L' M)
    {Y : Type*} [PlotSpace valLang K Y] [IsSort valLang K Y] {f : M → Y}
    (h : Def[K] fun p : (Fin I.n → K) × Y => p.1 ∈ I.carrier ∧ f (I.proj p.1) = p.2) :
    letI := interpPlotSpace I; Def[K] f := by
  let := interpPlotSpace I
  have := interp_isSort I
  have hπ := def_interpProj I
  have h₁ : Def[K] fun p : M × Y => ∃ z : Fin I.n → K, interpProj I z = p.1 ∧
      z ∈ I.carrier ∧ f (I.proj z) = p.2 :=
    .exists_tuple (.and (.eq_sort (by fun_prop) (by fun_prop))
      (h.comp (g := fun q : (M × Y) × (Fin I.n → K) => (q.2, q.1.2)) (by fun_prop)))
  refine .of_graph_sort ((congrArg Def[K] (funext fun p => propext ?_)).mp h₁)
  constructor
  · rintro ⟨z, hz, hz', h₂⟩
    rw [← hz, interpProj_of_mem I hz', h₂]
  · intro h₂
    obtain ⟨z, hz, hz'⟩ := exists_interpProj_eq I p.1
    exact ⟨z, hz', hz, by rw [← interpProj_of_mem I hz, hz', h₂]⟩

theorem rs_of_mem [ValuedField K] {x : K} (hx : x ∈ O K) :
    rs x = IsLocalRing.residue (O K) ⟨x, hx⟩ :=
  rs_of_le (((O K).valuation_le_one_iff x).2 hx)

theorem EmbedsInField.exists_def (hV : V ≠ ⊤) [Nonempty M]
    {I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M} (h : EmbedsInField V I) :
    letI : ValuedField K := ⟨V, hV⟩
    letI := interpPlotSpace I
    ∃ (n : ℕ) (e : M → Fin n → K), Function.Injective e ∧ Def[K] e := by
  let _ : ValuedField K := ⟨V, hV⟩
  let := interpPlotSpace I
  obtain ⟨n, e, he, h⟩ := h
  refine ⟨n, e, he, def_of_def_graph I ?_⟩
  exact DefinableOver.comp (definableOver_iff_definable.2 h)
    (g := fun p : (Fin I.n → K) × (Fin n → K) => Sum.elim p.1 p.2) (by fun_prop)

theorem EmbedsInResidueField.exists_def (hV : V ≠ ⊤) [Nonempty M]
    {I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M}
    (h : EmbedsInResidueField V I) :
    letI : ValuedField K := ⟨V, hV⟩
    letI := interpPlotSpace I
    ∃ (n : ℕ) (e : M → Fin n → k K), Function.Injective e ∧ Def[K] e := by
  let _ : ValuedField K := ⟨V, hV⟩
  let := interpPlotSpace I
  obtain ⟨n, e, he, h⟩ := h
  refine ⟨n, e, he, def_of_def_graph I ?_⟩
  have h₁ : Def[K] fun p : (Fin I.n → K) × (Fin n → k K) => ∃ w : Fin n → K,
      Sum.elim p.1 w ∈ {z : Fin I.n ⊕ Fin n → K |
        z ∘ .inl ∈ I.carrier ∧ ∃ h : ∀ i, z (.inr i) ∈ V,
          e (I.proj (z ∘ .inl)) = fun i => IsLocalRing.residue V ⟨z (.inr i), h i⟩} ∧
      (fun i => rs (w i)) = p.2 :=
    .exists_tuple (.and (DefinableOver.comp (definableOver_iff_definable.2 h)
      (g := fun q : ((Fin I.n → K) × (Fin n → k K)) × (Fin n → K) => Sum.elim q.1.1 q.2)
        (by fun_prop)) (.eq_sort (by fun_prop) (by fun_prop)))
  refine (congrArg Def[K] (funext fun p => propext ?_)).mp h₁
  constructor
  · rintro ⟨w, ⟨hz, hw, h₂⟩, h₃⟩
    refine ⟨hz, h₃ ▸ h₂.trans (funext fun i => ?_)⟩
    exact (rs_of_mem (K := K) (hw i)).symm
  · rintro ⟨hz, h₂⟩
    choose w hw hw' using fun i => exists_rs_eq (p.2 i)
    have hw₁ (i) : w i ∈ V := ((O K).valuation_le_one_iff (w i)).1 (hw i)
    refine ⟨w, ⟨hz, hw₁, h₂.trans (funext fun i => ?_)⟩, funext hw'⟩
    exact (hw' i).symm.trans (rs_of_mem (K := K) (hw₁ i))

/-! ### Maps from an interpreted ring -/

variable {F : Type w} [Ring F]

theorem isDefinableToField_of_def (hV : V ≠ ⊤) [Nonempty M]
    {I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M}
    {D : Trichotomy.InterpRing L' M F}
    {e : F → K} (h : letI : ValuedField K := ⟨V, hV⟩; letI := interpPlotSpace I
      Def[K] fun p : (Fin D.n → M) × K => p.1 ∈ D.carrier ∧ e (D.proj p.1) = p.2) :
    IsDefinableToField V I D e := by
  let _ : ValuedField K := ⟨V, hV⟩
  let := interpPlotSpace I
  have hπ := def_interpProj I
  have hC := defSet_carrier I
  have h₁ : Def[K] fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K =>
      (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => interpProj I fun j => z (.inl (i, j))) ∈ D.carrier ∧
          e (D.proj fun i => interpProj I fun j => z (.inl (i, j))) = z (.inr 0) :=
    .and (.forall_finite fun i => hC.comp (g := fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K =>
      fun j => z (.inl (i, j))) (by fun_prop)) (h.comp
        (g := fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K =>
          (fun i => interpProj I fun j => z (.inl (i, j)), z (.inr 0))) (by fun_prop))
  refine definableOver_iff_definable.1 ((congrArg Def[K] (funext fun z => propext ?_)).mp h₁)
  constructor
  · rintro ⟨hz, h₂, h₃⟩
    have h₄ : (fun i => interpProj I fun j => z (.inl (i, j))) =
        fun i => I.proj fun j => z (.inl (i, j)) := funext fun i => interpProj_of_mem I (hz i)
    rw [h₄] at h₂ h₃
    exact ⟨_, ⟨hz, h₂, rfl⟩, h₃⟩
  · rintro ⟨x, ⟨hz, h₂, rfl⟩, h₃⟩
    have h₄ : (fun i => interpProj I fun j => z (.inl (i, j))) =
        fun i => I.proj fun j => z (.inl (i, j)) := funext fun i => interpProj_of_mem I (hz i)
    refine ⟨hz, ?_⟩
    rw [h₄]
    exact ⟨h₂, h₃⟩

theorem isDefinableToResidueField_of_def (hV : V ≠ ⊤) [Nonempty M]
    {I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M}
    {D : Trichotomy.InterpRing L' M F}
    {e : F → IsLocalRing.ResidueField V}
    (h : letI : ValuedField K := ⟨V, hV⟩; letI := interpPlotSpace I
      Def[K] fun p : (Fin D.n → M) × k K => p.1 ∈ D.carrier ∧ e (D.proj p.1) = p.2) :
    IsDefinableToResidueField V I D e := by
  let _ : ValuedField K := ⟨V, hV⟩
  let := interpPlotSpace I
  have hπ := def_interpProj I
  have hC := defSet_carrier I
  have hO : Def[K] fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K => z (.inr 0) ∈ V := by
    refine (congrArg Def[K] (funext fun z => propext ?_)).mp (definableOver_v_le
      (f := fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K => z (.inr 0)) (g := fun _ => (1 : K))
        (by fun_prop) (by fun_prop))
    rw [map_one]
    exact (O K).valuation_le_one_iff _
  have h₁ : Def[K] fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K =>
      (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧ z (.inr 0) ∈ V ∧
        (fun i => interpProj I fun j => z (.inl (i, j))) ∈ D.carrier ∧
          e (D.proj fun i => interpProj I fun j => z (.inl (i, j))) = rs (z (.inr 0)) :=
    .and (.forall_finite fun i => hC.comp (g := fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K =>
      fun j => z (.inl (i, j))) (by fun_prop)) (.and hO (h.comp
        (g := fun z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K =>
          (fun i => interpProj I fun j => z (.inl (i, j)), rs (z (.inr 0)))) (by fun_prop)))
  refine definableOver_iff_definable.1 ((congrArg Def[K] (funext fun z => propext ?_)).mp h₁)
  constructor
  · rintro ⟨hz, hz', h₂, h₃⟩
    have h₄ : (fun i => interpProj I fun j => z (.inl (i, j))) =
        fun i => I.proj fun j => z (.inl (i, j)) := funext fun i => interpProj_of_mem I (hz i)
    rw [h₄] at h₂ h₃
    exact ⟨_, ⟨hz, h₂, rfl⟩, hz', h₃.trans (rs_of_mem (K := K) hz')⟩
  · rintro ⟨x, ⟨hz, h₂, rfl⟩, hz', h₃⟩
    have h₄ : (fun i => interpProj I fun j => z (.inl (i, j))) =
        fun i => I.proj fun j => z (.inl (i, j)) := funext fun i => interpProj_of_mem I (hz i)
    refine ⟨hz, hz', ?_⟩
    rw [h₄]
    exact ⟨h₂, h₃.trans (rs_of_mem (K := K) hz').symm⟩

end P0021
