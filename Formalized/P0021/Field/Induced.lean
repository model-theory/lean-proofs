module

public import Formalized.P0021.Field.Dimension
public import Formalized.P0021.Field.InterpretedSort
import Formalized.P0021.ResidueField
import Mathlib.Algebra.Field.TransferInstance

/-!
# The structure on the interpreted field

Let `M` be a structure that is a sort of the algebraically closed valued field `K`, such that the
relations of `M` are definable in `K`. Suppose that `K` or its residue field is interpreted in `M`
by a map that is definable in `K`. In this file we show that every subset of a power of the
interpreted field that is definable in `M` is definable in the field
(`P0021.definable_ring_of_isDefinable`, `P0021.definable_ring_of_isDefinable_k`). For `K` this is
the theorem on the purity of a strongly minimal field from `Formalized.P0021.Field.Purity`. For the
residue field it is true for all sets that are definable in `K`
(`P0021.definable_ring_of_defSet`).

At the end we replace an interpreted field by an isomorphic field in the universe of `M`
(`P0021.exists_ringEquiv_of_interpRing`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u u' v' w' w

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] [PlotSpace valLang K M] [IsSort valLang K M] [IsInduced K L' M]

omit [IsAlgClosed K] [IsSort valLang K M] in
/-- The projection to an interpreted field is definable in `K`, if its graph is. -/
theorem def_ringProj {F : Type w} [Field F] [PlotSpace valLang K F] [IsSort valLang K F]
    (D : Trichotomy.InterpRing L' M F)
    (hD : Def[K] fun p : (Fin D.n → M) × F => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2) :
    Def[K] (ringProj D) := by
  have hC : DefSet[K] D.carrier :=
    def_of_definable_pi (L' := L') (isDefinableSetOver_iff_definable.2 D.definable_carrier)
  refine .of_graph_sort (DefinableOver.congr (.or hD (.and (.not (hC.comp .fst))
    (.eq_sort (g := fun _ => (0 : F)) .snd (.const_sort 0)))) fun p => ?_)
  by_cases hp : p.1 ∈ D.carrier
  · simp [hp, ringProj_of_mem D hp]
  · simp [hp, ringProj_of_notMem D hp, eq_comm]

/-- **The structure on the field `K`.** Let `M` be strongly minimal, with a definable embedding in a
power of `K`, and let the field `K` be interpreted in `M` by a map that is definable in the valued
field `K`. Then every subset of a power of `K` that is definable in `M` is definable in the field
`K`. -/
theorem definable_ring_of_isDefinable [CompatibleRing K] (hM : L'.IsStronglyMinimal M) {n : ℕ}
    {emb : M → Fin n → K} (hinj : Function.Injective emb) (hemb : Def[K] emb)
    (D : Trichotomy.InterpRing L' M K)
    (hD : Def[K] fun p : (Fin D.n → M) × K => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2) {m : ℕ}
    {S : Set (Fin m → K)} (hS : D.IsDefinable S) : (univ : Set K).Definable Language.ring S := by
  have := hM.isMinimalSort
  let := (ringSort D).plotSpace
  have := definableFieldSort D
  have _ : CommonSort K L' M K := ⟨D.n, ringProj D, (ringSort D).surjective,
    (ringSort D).definableOver_proj subset_rfl, def_ringProj D hD⟩
  have hid : Def[K] (RingEquiv.refl K) := .id
  have _ : IsMinimalSort L' M K := isMinimalSort hemb hinj hid
  exact definable_ring_of_isDefinableSetOver (algebraicFibres (L' := L') (M := M) hid)
    (isDefinableSetOver_of_isDefinable D hS)

/-- **The structure on the residue field.** Let the residue field be interpreted in `M` by a map
that is definable in the valued field `K`. Then every subset of a power of the residue field that is
definable in `M` is definable in the residue field. -/
theorem definable_ring_of_isDefinable_k (D : Trichotomy.InterpRing L' M (k K))
    (hD : Def[K] fun p : (Fin D.n → M) × k K => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2) {m : ℕ}
    {S : Set (Fin m → k K)} (hS : D.IsDefinable S) :
    letI := compatibleRingOfRing (k K); (univ : Set (k K)).Definable Language.ring S := by
  refine definable_ring_of_defSet ?_
  have h₁ : Def[K] fun t : Fin m → k K => ∃ z : Fin m × Fin D.n → M,
      (∀ i, (fun j => z (i, j)) ∈ D.carrier ∧ D.proj (fun j => z (i, j)) = t i) ∧
        z ∈ {z : Fin m × Fin D.n → M | (∀ i, (fun j => z (i, j)) ∈ D.carrier) ∧
          (fun i => D.proj fun j => z (i, j)) ∈ S} := by
    refine .exists_sort (.and (.forall_finite fun i => ?_) ?_)
    · exact hD.comp (g := fun q : (Fin m → k K) × (Fin m × Fin D.n → M) =>
        (fun j => q.2 (i, j), q.1 i)) (by fun_prop)
    · exact (def_of_definable_pi (L' := L') (isDefinableSetOver_iff_definable.2 hS)).comp .snd
  refine h₁.congr fun t => ⟨fun ⟨z, hz, _, hz'⟩ => ?_, fun ht => ?_⟩
  · exact (funext fun i => (hz i).2 : (fun i => D.proj fun j => z (i, j)) = t) ▸ hz'
  · choose u hu hu' using fun i => D.surjOn (mem_univ (t i))
    exact ⟨fun p => u p.1 p.2, fun i => ⟨hu i, hu' i⟩, hu,
      (funext hu' : (fun i => D.proj (u i)) = t) ▸ ht⟩

/-! ### A copy of the field -/

omit [PlotSpace valLang K M] [IsSort valLang K M] [IsInduced K L' M] in
/-- If a field is interpretable in `M`, then there is an isomorphic field in the universe of
`M`. -/
theorem exists_ringEquiv_of_interpRing {F : Type w} [Field F] (D : Trichotomy.InterpRing L' M F) :
    ∃ (F' : Type w') (_ : Field F'), Nonempty (F' ≃+* F) := by
  choose s _ hs using fun x : F => D.surjOn (mem_univ x)
  have hs' : Function.Injective s := fun x y h => by rw [← hs x, h, hs y]
  let e := (_root_.Equiv.ofInjective s hs').symm
  exact ⟨range s, e.field, ⟨letI := e.field; e.ringEquiv⟩⟩

omit [PlotSpace valLang K M] [IsSort valLang K M] [IsInduced K L' M] in
/-- The preimage of a set that is definable in a field under an isomorphism is definable. -/
theorem definable_ring_preimage {F : Type w} [Field F] [CompatibleRing F] {F' : Type w'} [Field F']
    [CompatibleRing F'] (e : F' ≃+* F) {m : ℕ} {S : Set (Fin m → F)}
    (hS : (univ : Set F).Definable Language.ring S) :
    (univ : Set F').Definable Language.ring {x : Fin m → F' | (fun i => e (x i)) ∈ S} := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hS
  refine definable_iff_exists_formula_sum.2 ⟨φ.relabel (Sum.map
    (fun a : (univ : Set F) => (⟨e.symm a, mem_univ _⟩ : (univ : Set F'))) id),
      Set.ext fun x => ?_⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
  refine (iff_of_eq (congrArg φ.Realize (funext fun i => ?_))).trans
    (StrongHomClass.realize_formula (languageEquivEquivRingEquiv.symm e) φ)
  rcases i with i | i
  · exact (e.apply_symm_apply _).symm
  · rfl

end P0021
