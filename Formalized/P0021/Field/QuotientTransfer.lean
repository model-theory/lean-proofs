module

public import Formalized.P0021.Field.Defs
public import Formalized.P0021.Field.InterpretedExtension
public import Formalized.P0021.Field.InterpretedSort
public import Formalized.P0021.Field.SaturatedInterpretation
public import Formalized.P0021.Field.Transfer
public import Formalized.P0021.Interpretation

/-!
# The transfer for interpreted structures

Let `M` be a structure that is interpreted in the valued field `K`, and let `M₁` be the structure
that is given by the same formulas in an elementary extension `K₁` of `K`. Let `S` be a structure
that is interpreted in `M₁`, and suppose that a ring is interpretable in `S`, by a map that is
definable in `K₁`. Then the ring is interpretable in `M₁`, and the map from the representatives in
`K₁` of tuples of elements of `M₁` to the ring is definable in `K₁` (`P0021.def_graph_compRing`).
So we can apply the theorem `P0021.exists_interpRing_transfer`, and get an interpretation in `M` of
the corresponding ring for `K` (`P0021.SameDefinition.exists_interpRing`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w' w u₁ v₁ w₁ u₂ v₂

namespace P0021

/-- The elements of two structures that are interpreted by the same formulas have compatible
representatives. -/
theorem SameDefinition.exists_isCompatible {L : Language.{u, v'}} {R : Type w} {K : Type w'}
    [L.Structure R] [L.Structure K] {j : R ↪ₑ[L] K} {n : ℕ} {L' : Language.{u₁, v₁}}
    [L'.IsRelational] {M : Type w₁} [L'.Structure M] {M₁ : Type w'} [L'.Structure M₁]
    {C : Set (Fin n → R)} {p : (Fin n → R) → M} {C₁ : Set (Fin n → K)} {p₁ : (Fin n → K) → M₁}
    (h : SameDefinition j L' C p C₁ p₁) : ∃ jM : M ↪ₑ[L'] M₁,
      IsCompatible j jM (fun m z => z ∈ C ∧ p z = m) fun m z => z ∈ C₁ ∧ p₁ z = m := by
  obtain ⟨jM, hjM⟩ := h.exists_elementaryEmbedding
  exact ⟨jM,
    { unique := fun _ _ _ h h' => h.2.symm.trans h'.2
      exists_rep₀ := fun m => h.surjOn (mem_univ m)
      exists_rep₁ := fun m => h.surjOn₁ (mem_univ m)
      map := fun m z hz => ⟨(h.mem_iff z).2 hz.1, (hjM z hz.1).trans (congrArg jM hz.2)⟩
      exists_of_comp := fun _ z hz => ⟨p z, (h.mem_iff z).1 hz.1, rfl⟩ }⟩

/-- **The graph in terms of representatives.** Let the structure `M` be interpreted in the valued
field `K` and the structure `S` in `M`, and let the ring `T` be interpreted in `S` by a map that is
definable in `K`. Then the map from the representatives in `K` of tuples of elements of `M` to `T`
is definable in `K`. -/
theorem def_graph_compRing {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}}
    {M : Type w'} [L'.Structure M] {L'' : Language.{u₁, v₁}} {S : Type w₁} [L''.Structure S]
    [Nonempty S] (Q : Trichotomy.InducedReduct valLang K L' M)
    (Q' : Trichotomy.InducedReduct L' M L'' S)
    {T : Type w} [Ring T] [PlotSpace valLang K T] [IsSort valLang K T]
    (D : Trichotomy.InterpRing L'' S T) (hD : letI := interpPlotSpace (compReduct Q Q')
      Def[K] fun p : (Fin D.n → S) × T => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2)
    {m : ℕ} {τ : T → (Fin m → K) → Prop} (hτ : Def[K] fun q : T × (Fin m → K) => τ q.1 q.2) :
    Def[K] fun q : (Fin (D.n * Q'.n) → Fin Q.n → K) × (Fin m → K) =>
      ∃ u ∈ (compRing D Q').carrier, (∀ i, q.1 i ∈ Q.carrier ∧ Q.proj (q.1 i) = u i) ∧
        τ ((compRing D Q').proj u) q.2 := by
  let := interpPlotSpace (compReduct Q Q')
  have hπ := def_interpProj (compReduct Q Q')
  have hC := defSet_carrier (compReduct Q Q')
  -- the representatives of elements of `S`
  let Z (X : Fin (D.n * Q'.n) → Fin Q.n → K) (i : Fin D.n) (p : Fin (Q'.n * Q.n)) : K :=
    X (finProdFinEquiv (i, (finProdFinEquiv.symm p).1)) (finProdFinEquiv.symm p).2
  have hZ (X : Fin (D.n * Q'.n) → Fin Q.n → K) (i : Fin D.n) (l : Fin Q'.n) :
      points (Z X i) l = X (finProdFinEquiv (i, l)) := by
    funext l'
    exact congrArg (fun p : Fin Q'.n × Fin Q.n => X (finProdFinEquiv (i, p.1)) p.2)
      (finProdFinEquiv.symm_apply_apply (l, l'))
  have h : Def[K] fun q : (Fin (D.n * Q'.n) → Fin Q.n → K) × (Fin m → K) =>
      (∀ i, Z q.1 i ∈ (compReduct Q Q').carrier) ∧ ∃ t,
        ((fun i => interpProj (compReduct Q Q') (Z q.1 i)) ∈ D.carrier ∧
          D.proj (fun i => interpProj (compReduct Q Q') (Z q.1 i)) = t) ∧ τ t q.2 := by
    refine .and (.forall_finite fun i => hC.comp (g := fun q : (Fin (D.n * Q'.n) → Fin Q.n → K) ×
      (Fin m → K) => Z q.1 i) (by fun_prop)) (.exists_sort (.and ?_ ?_))
    · exact hD.comp (g := fun q : ((Fin (D.n * Q'.n) → Fin Q.n → K) × (Fin m → K)) × T =>
        (fun i => interpProj (compReduct Q Q') (Z q.1.1 i), q.2)) (by fun_prop)
    · exact hτ.comp (g := fun q : ((Fin (D.n * Q'.n) → Fin Q.n → K) × (Fin m → K)) × T =>
        (q.2, q.1.2)) (by fun_prop)
  refine h.congr fun q => ?_
  have hu (i : Fin D.n) : (fun l => Q.proj (points (Z q.1 i) l)) =
      points (fun i => Q.proj (q.1 i)) i := funext fun l => congrArg Q.proj (hZ q.1 i l)
  constructor
  · rintro ⟨h₁, t, ⟨h₂, h₃⟩, h₄⟩
    have h₅ : (fun i => interpProj (compReduct Q Q') (Z q.1 i)) =
        fun i => Q'.proj (points (fun i => Q.proj (q.1 i)) i) := funext fun i =>
      (interpProj_of_mem _ (h₁ i)).trans (congrArg Q'.proj (hu i))
    rw [h₅] at h₂ h₃
    obtain ⟨h₆, h₇⟩ := (compRing_iff D Q' (fun i => Q.proj (q.1 i)) t).1
      ⟨fun i => hu i ▸ (h₁ i).2, h₂, h₃⟩
    refine ⟨_, h₆, fun i => ⟨?_, rfl⟩, h₇ ▸ h₄⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact hZ q.1 i l ▸ (h₁ i).1 l
  · rintro ⟨u, h₁, h₂, h₃⟩
    obtain rfl : (fun i => Q.proj (q.1 i)) = u := funext fun i => (h₂ i).2
    obtain ⟨h₄, h₅, h₆⟩ := (compRing_iff D Q' (fun i => Q.proj (q.1 i)) _).2 ⟨h₁, rfl⟩
    have h₇ (i : Fin D.n) : Z q.1 i ∈ (compReduct Q Q').carrier :=
      ⟨fun l => (hZ q.1 i l).symm ▸ (h₂ _).1, (hu i).symm ▸ h₄ i⟩
    have h₈ : (fun i => interpProj (compReduct Q Q') (Z q.1 i)) =
        fun i => Q'.proj (points (fun i => Q.proj (q.1 i)) i) := funext fun i =>
      (interpProj_of_mem _ (h₇ i)).trans (congrArg Q'.proj (hu i))
    exact ⟨h₇, _, ⟨h₈ ▸ h₅, (congrArg D.proj h₈).trans h₆⟩, h₃⟩

/-- **The transfer for interpreted structures.** Let `j : K → K₁` be an elementary embedding of
valued fields, and let `M` and `M₁` be structures that are interpreted in `K` and in `K₁` by the
same formulas. Let `S` be interpreted in `M₁`, and let the ring `T₁` be interpreted in `S` by a map
that is definable in `K₁`. Let `T₀` be a ring with representatives in `K` that are compatible with
those of `T₁`. Then `T₀` is interpretable in `M` by a map that is definable in `K`. -/
theorem SameDefinition.exists_interpRing {K : Type u} {K₁ : Type w'} [Field K₁]
    [ValuedField K₁] [valLang.Structure K] {j : K ↪ₑ[valLang] K₁} {n : ℕ} {L' : Language.{u', v'}}
    [L'.IsRelational] {M : Type w} [L'.Structure M] {M₁ : Type w'} [L'.Structure M₁]
    {C : Set (Fin n → K)} {p : (Fin n → K) → M} {C₁ : Set (Fin n → K₁)} {p₁ : (Fin n → K₁) → M₁}
    (h : SameDefinition j L' C p C₁ p₁) {L'' : Language.{u₁, v₁}} {S : Type w₁} [L''.Structure S]
    [Nonempty S] (Q : Trichotomy.InducedReduct L' M₁ L'' S) {T₀ : Type u₂} {T₁ : Type v₂} [Ring T₀]
    [Ring T₁] [PlotSpace valLang K₁ T₁] [IsSort valLang K₁ T₁] (D : Trichotomy.InterpRing L'' S T₁)
    (hD : letI := interpPlotSpace (compReduct h.inducedReduct Q)
      Def[K₁] fun p : (Fin D.n → S) × T₁ => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2)
    {f : T₀ →+* T₁} (hf : Function.Injective f) {m : ℕ} {τ₀ : T₀ → (Fin m → K) → Prop}
    {τ₁ : T₁ → (Fin m → K₁) → Prop} (hτ : IsCompatible j f τ₀ τ₁)
    (hτ₁ : Def[K₁] fun q : T₁ × (Fin m → K₁) => τ₁ q.1 q.2)
    (hE : valLang.DefinableOver (range j) fun q : (Fin m → K₁) × (Fin m → K₁) =>
      ∃ t, τ₁ t q.1 ∧ τ₁ t q.2)
    (hA : valLang.DefinableOver (range j) fun q : ((Fin m → K₁) × (Fin m → K₁)) × (Fin m → K₁) =>
      ∃ t t', (τ₁ t q.1.1 ∧ τ₁ t' q.1.2) ∧ τ₁ (t + t') q.2)
    (hP : valLang.DefinableOver (range j) fun q : ((Fin m → K₁) × (Fin m → K₁)) × (Fin m → K₁) =>
      ∃ t t', (τ₁ t q.1.1 ∧ τ₁ t' q.1.2) ∧ τ₁ (t * t') q.2) :
    ∃ D₀ : Trichotomy.InterpRing L' M T₀, valLang.DefinableOver (univ : Set K)
      fun q : (Fin D₀.n → Fin n → K) × (Fin m → K) =>
        ∃ u ∈ D₀.carrier, (∀ i, q.1 i ∈ C ∧ p (q.1 i) = u i) ∧ τ₀ (D₀.proj u) q.2 := by
  obtain ⟨jM, hrep⟩ := h.exists_isCompatible
  refine exists_interpRing_transfer j jM hrep (fun k X hX => ?_) hf hτ hE hA hP (compRing D Q)
    (def_graph_compRing h.inducedReduct Q D hD hτ₁)
  refine (congrArg _ (Set.ext fun z => ?_)).mp (h.isDefinableSetOver hX)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₂, fun i => ⟨h₁ i, rfl⟩⟩
  · rintro ⟨x, hx, h₁⟩
    have h₂ : (fun i => p₁ fun l => z (i, l)) = x := funext fun i => (h₁ i).2
    exact ⟨fun i => (h₁ i).1, h₂ ▸ hx⟩

/-- The relation between an interpreted ring `T` and an isomorphic ring `F`, in terms of
representatives in `K`. -/
theorem exists_represents_iff {K : Type u} [Field K] (V : ValuationSubring K)
    {L : Language.{u', v'}} {N : Type w} [L.Structure N]
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L N) {T : Type u₂} [Ring T]
    (D : Trichotomy.InterpRing L N T) {F : Type v₂} [Ring F] (e : F ≃+* T)
    (z : letI := V.valStructure; Fin D.n × Fin I.n → K) (P : T → Prop) :
    (∃ x, Represents I (mapRing D e.symm) z x ∧ P (e x)) ↔ letI := V.valStructure
      ∃ u ∈ D.carrier, (∀ i, (fun j => z (i, j)) ∈ I.carrier ∧ I.proj (fun j => z (i, j)) = u i) ∧
        P (D.proj u) := by
  let _ := V.valStructure
  constructor
  · rintro ⟨x, ⟨h₁, h₂, rfl⟩, h₃⟩
    exact ⟨_, h₂, fun i => ⟨h₁ i, rfl⟩, e.apply_symm_apply (D.proj _) ▸ h₃⟩
  · rintro ⟨u, hu, h₁, h₂⟩
    obtain rfl : (fun i => I.proj fun j => z (i, j)) = u := funext fun i => (h₁ i).2
    exact ⟨_, ⟨fun i => (h₁ i).1, hu, rfl⟩, (e.apply_symm_apply (D.proj _)).symm ▸ h₂⟩

end P0021
