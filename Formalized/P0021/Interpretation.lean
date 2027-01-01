module

public import Formalized.Common.SortOver
public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0021.Basic

/-!
# Structures that are interpreted in a valued field

Let `K` be a valued field and let `M` be a structure that is a reduct of a structure interpreted in
`K`, in the sense of `Trichotomy.InducedReduct`. Then `M` is a sort of `K` (`P0021.interpSort`), and
all relations that are definable in `M` are definable in `K` (`P0021.defSet_of_definable`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] (I : Trichotomy.InducedReduct valLang K L' M)

/-- The set of the tuples that represent an element of `M` is definable. -/
theorem defSet_carrier : DefSet[K] I.carrier := by
  have h := isDefinableSetOver_iff_definable.2 (I.definable 1 univ definable_univ)
  refine (congrArg Def[K] (funext fun z => propext ?_)).mp
    (h.comp (g := fun (z : Fin I.n → K) (p : Fin 1 × Fin I.n) => z p.2) (by fun_prop))
  exact ⟨fun h => h.1 0, fun h => ⟨fun _ => h, mem_univ _⟩⟩

/-- A relation that is definable in `M`, as a relation between tuples from `K`. -/
theorem def_rel_of_definable {k : ℕ} {S : Set (Fin k → M)}
    (hS : L'.IsDefinableSetOver (univ : Set M) S) :
    Def[K] fun z : Fin k → Fin I.n → K => (∀ i, z i ∈ I.carrier) ∧ (fun i => I.proj (z i)) ∈ S :=
  have h := isDefinableSetOver_iff_definable.2
    (I.definable k S (isDefinableSetOver_iff_definable.1 hS))
  h.comp (g := fun (z : Fin k → Fin I.n → K) p => z p.1 p.2) (by fun_prop)

open Classical in
/-- The element of `M` that is represented by a tuple. We choose an element of `M`, and all tuples
outside of the set `I.carrier` represent this element. -/
noncomputable def interpProj [Nonempty M] (z : Fin I.n → K) : M :=
  if z ∈ I.carrier then I.proj z else Classical.arbitrary M

theorem interpProj_of_mem [Nonempty M] {z : Fin I.n → K} (hz : z ∈ I.carrier) :
    interpProj I z = I.proj z := ite_eq_left hz

theorem exists_interpProj_eq [Nonempty M] (m : M) : ∃ z ∈ I.carrier, interpProj I z = m := by
  obtain ⟨z, hz, rfl⟩ := I.surjOn (mem_univ m)
  exact ⟨z, hz, interpProj_of_mem I hz⟩

/-- The structure `M` as a sort of `K`. -/
noncomputable def interpSort [Nonempty M] : SortOver valLang (univ : Set K) M where
  n := I.n
  proj := interpProj I
  surjective m := (exists_interpProj_eq I m).imp fun _ h => h.2
  definable_eq := by
    have hC := defSet_carrier I
    -- two tuples in `I.carrier` represent the same element
    have h₁ : Def[K] fun p : (Fin I.n → K) × (Fin I.n → K) =>
        (p.1 ∈ I.carrier ∧ p.2 ∈ I.carrier) ∧ I.proj p.1 = I.proj p.2 := by
      have h := (def_rel_of_definable I (S := {v : Fin 2 → M | v 0 = v 1}) (by
        change L'.DefinableOver univ fun v : Fin 2 → M => v 0 = v 1
        fun_prop)).comp (g := fun p : (Fin I.n → K) × (Fin I.n → K) => ![p.1, p.2]) (by fun_prop)
      refine (congrArg Def[K] (funext fun p => propext ?_)).mp h
      exact and_congr_left fun _ => Fin.forall_fin_two
    -- a tuple in `I.carrier` represents the chosen element
    have h₂ : Def[K] fun z : Fin I.n → K => z ∈ I.carrier ∧ I.proj z = Classical.arbitrary M := by
      have h := (def_rel_of_definable I (S := {v : Fin 1 → M | v 0 = Classical.arbitrary M}) (by
        have hm : Classical.arbitrary M ∈ L'.dcl M (univ : Set M) :=
          (L'.dcl M).le_closure _ (mem_univ _)
        change L'.DefinableOver univ fun v : Fin 1 → M => v 0 = Classical.arbitrary M
        fun_prop (disch := assumption))).comp (g := fun (z : Fin I.n → K) _ => z) (by fun_prop)
      refine (congrArg Def[K] (funext fun z => propext ?_)).mp h
      exact and_congr_left fun _ => ⟨fun h => h 0, fun h _ => h⟩
    have h₃ : Def[K] fun p : (Fin I.n → K) × (Fin I.n → K) =>
        interpProj I p.1 = interpProj I p.2 := by
      refine (congrArg Def[K] (funext fun p => propext ?_)).mp (h₁.or ((((h₂.comp .fst).and
        (.not (hC.comp .snd))).or ((h₂.comp .snd).and (.not (hC.comp .fst)))).or
          ((DefinableOver.not (hC.comp .fst)).and (.not (hC.comp .snd)))))
      by_cases h₄ : p.1 ∈ I.carrier <;> by_cases h₅ : p.2 ∈ I.carrier <;>
        simp [interpProj, h₄, h₅, eq_comm]
    exact definableOver_iff_definable.1 (h₃.comp (g := fun z : Fin I.n ⊕ Fin I.n → K =>
      (fun i => z (.inl i), fun i => z (.inr i))) (by fun_prop))

/-- The plots of the sort `M`. This is not an instance, because it depends on the
interpretation. -/
noncomputable abbrev interpPlotSpace [Nonempty M] : PlotSpace valLang K M :=
  (interpSort I).plotSpace

theorem interp_isSort [Nonempty M] :
    letI := interpPlotSpace I; IsSort valLang K M := (interpSort I).isSort

theorem def_interpProj [Nonempty M] : letI := interpPlotSpace I; Def[K] (interpProj I) :=
  (interpSort I).definableOver_proj subset_rfl

/-- A relation that is definable in the structure `M` is definable in `K`. -/
theorem defSet_of_definable [Nonempty M] {k : ℕ} {S : Set (Fin k → M)}
    (hS : L'.IsDefinableSetOver (univ : Set M) S) : letI := interpPlotSpace I; DefSet[K] S := by
  let := interpPlotSpace I
  have := interp_isSort I
  have h := def_rel_of_definable I hS
  have hp := def_interpProj I
  have h₁ : Def[K] fun v : Fin k → M => ∃ z : Fin k → Fin I.n → K,
      ((∀ i, z i ∈ I.carrier) ∧ (fun i => I.proj (z i)) ∈ S) ∧ ∀ i, interpProj I (z i) = v i := by
    refine .exists_sort (.and (h.comp .snd) (.forall_finite fun i => ?_))
    exact .eq_sort (by fun_prop) (by fun_prop)
  refine (congrArg Def[K] (funext fun v => propext ?_)).mp h₁
  constructor
  · rintro ⟨z, ⟨hz, hS⟩, hv⟩
    rwa [← funext hv, funext fun i => interpProj_of_mem I (hz i)]
  · intro hv
    choose z hz hz' using fun i => exists_interpProj_eq I (v i)
    refine ⟨z, ⟨hz, ?_⟩, hz'⟩
    rwa [← funext fun i => interpProj_of_mem I (hz i), funext hz']

/-- A relation between two pairs of elements of `M` that is definable in `M` is definable in `K`. -/
theorem defSet_pairs_of_definable [Nonempty M] {S : Set ((M × M) × (M × M))}
    (hS : L'.IsDefinableSetOver (univ : Set M) S) : letI := interpPlotSpace I; DefSet[K] S := by
  let := interpPlotSpace I
  have := interp_isSort I
  have h : L'.IsDefinableSetOver (univ : Set M)
      {w : Fin 4 → M | ((w 0, w 1), (w 2, w 3)) ∈ S} := by
    change L'.DefinableOver _ fun w : Fin 4 → M => ((w 0, w 1), (w 2, w 3)) ∈ S
    fun_prop (disch := assumption)
  exact (defSet_of_definable I h).comp (g := fun p : (M × M) × (M × M) =>
    ![p.1.1, p.1.2, p.2.1, p.2.2]) (by fun_prop)

end P0021
