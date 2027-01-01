module

public import Formalized.Common.FieldSort
public import Formalized.P0109.General.OMinimal.Sorts
public import Formalized.P0109.General.Structure

/-!
# The automorphism group of a Lie algebra over a definable field

Let `F` be a field that is definable in the ordered structure `M` (`DefField`), and let `𝔰` be
a finite-dimensional Lie algebra over `F`.

* `DefField.isFieldSort`: `F` is a sort of `M` with definable operations, so the calculus of
  `Formalized.Common.FieldSort` can be used for `F`, for `𝔰` and for its automorphisms.
* `DefField.autGroup`: the automorphism group of `𝔰` as a definable group. Its definable subsets are
  the definable sets in the sense of the calculus (`DefField.isDefinable_autGroup_iff`).
* `DefField.IsDefinableRep.isDefinableHom`: a homomorphism that is given by definable functions is
  a definable homomorphism to this group.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [LinearOrder M]

/-! ### Groups with coordinates -/

section Coordinates

variable {Q : Type w} [Group Q] [PlotSpace L M Q] [IsSort L M Q] {n : ℕ} (e : Q → Fin n → M)

omit [L.Structure M] [LinearOrder M] [PlotSpace L M Q] [IsSort L M Q] in
open scoped Classical in
/-- The element of the group with given coordinates, and `1` if there is none. -/
noncomputable def ofCoordinates (u : Fin n → M) : Q := if h : ∃ q, e q = u then h.choose else 1

variable {e} (he : Function.Injective e) (hd : L.DefinableOver (univ : Set M) e)
  (hmul : L.DefinableOver (univ : Set M) fun p : Q × Q => p.1 * p.2)

omit [L.Structure M] [LinearOrder M] [PlotSpace L M Q] [IsSort L M Q] in
include he in
theorem ofCoordinates_coord (q : Q) : ofCoordinates e (e q) = q := by
  have h : ∃ q', e q' = e q := ⟨q, rfl⟩
  rw [ofCoordinates, dite_eq_left h]
  exact he h.choose_spec

omit [L.Structure M] [LinearOrder M] [PlotSpace L M Q] [IsSort L M Q] in
include he in
theorem ofCoordinates_eq {q : Q} {u : Fin n → M} (h : e q = u) : ofCoordinates e u = q :=
  h ▸ ofCoordinates_coord he q

omit [LinearOrder M] in
include he hd in
theorem definableOver_ofCoordinates : L.DefinableOver (univ : Set M) (ofCoordinates e) := by
  refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × Q =>
      e p.2 = p.1 ∨ (¬ (∃ q, e q = p.1) ∧ p.2 = 1)))
  · constructor
    · rintro (h | ⟨h, h'⟩)
      · rw [← h, ofCoordinates_coord he]
      · rw [ofCoordinates, dite_eq_right h, h']
    · intro h
      by_cases h' : ∃ q, e q = p.1
      · obtain ⟨q, hq⟩ := h'
        rw [← hq, ofCoordinates_coord he] at h
        exact .inl (h ▸ hq)
      · rw [ofCoordinates, dite_eq_right h'] at h
        exact .inr ⟨h', h.symm⟩
  · fun_prop

/-- A sort with a definable group structure and with an injective definable map to a power of `M` is
a definable group. -/
noncomputable def interpGroupOfCoordinates : L.InterpGroup M Q where
  n := n
  carrier := range e
  proj := ofCoordinates e
  surjOn := fun q _ => ⟨e q, mem_range_self q, ofCoordinates_coord he q⟩
  definable_carrier := definableOver_iff_definable.1
    (by fun_prop : L.DefinableOver (univ : Set M) fun u : Fin n → M => ∃ q, e q = u)
  definable_eq := by
    have h := definableOver_ofCoordinates he hd
    exact definableOver_iff_definable.1 (by fun_prop :
      L.DefinableOver (univ : Set M) fun z : Fin n ⊕ Fin n → M =>
        ((∃ q, e q = fun i => z (.inl i)) ∧ ∃ q, e q = fun i => z (.inr i)) ∧
          ofCoordinates e (fun i => z (.inl i)) = ofCoordinates e fun i => z (.inr i))
  definable_mul := by
    have h := definableOver_ofCoordinates he hd
    have hmul' : L.DefinableOver (univ : Set M) fun z : (Fin n ⊕ Fin n) ⊕ Fin n → M =>
        ofCoordinates e (fun i => z (.inl (.inl i))) * ofCoordinates e fun i => z (.inl (.inr i)) :=
      hmul.comp (g := fun z : (Fin n ⊕ Fin n) ⊕ Fin n → M =>
        (ofCoordinates e fun i => z (.inl (.inl i)), ofCoordinates e fun i => z (.inl (.inr i))))
        (by fun_prop)
    exact definableOver_iff_definable.1 (by fun_prop :
      L.DefinableOver (univ : Set M) fun z : (Fin n ⊕ Fin n) ⊕ Fin n → M =>
        ((∃ q, e q = fun i => z (.inl (.inl i))) ∧ (∃ q, e q = fun i => z (.inl (.inr i))) ∧
          ∃ q, e q = fun i => z (.inr i)) ∧
          ofCoordinates e (fun i => z (.inl (.inl i))) *
            ofCoordinates e (fun i => z (.inl (.inr i))) = ofCoordinates e fun i => z (.inr i))

omit [LinearOrder M] in
theorem isDefinableGroup_interpGroupOfCoordinates :
    (interpGroupOfCoordinates he hd hmul).IsDefinableGroup := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
  have h' : ofCoordinates e (e q) = ofCoordinates e (e q') := h
  rw [ofCoordinates_coord he, ofCoordinates_coord he] at h'
  rw [h']

omit [LinearOrder M] in
theorem isDefinable_interpGroupOfCoordinates_iff {S : Set Q} :
    (interpGroupOfCoordinates he hd hmul).IsDefinable S ↔
      L.IsDefinableSetOver (univ : Set M) S := by
  have h := definableOver_ofCoordinates he hd
  constructor
  · intro hS
    refine (congrArg _ (funext fun q => propext ?_)).mp
      ((definableOver_iff_definable.2 hS).comp hd)
    change (_ ∧ ofCoordinates e (e q) ∈ S) ↔ _
    rw [ofCoordinates_coord he]
    exact and_iff_right (mem_range_self q)
  · intro hS
    exact definableOver_iff_definable.1 (by fun_prop (disch := assumption) :
      L.DefinableOver (univ : Set M) fun u : Fin n → M =>
        (∃ q, e q = u) ∧ ofCoordinates e u ∈ S)

end Coordinates

/-! ### The definable field as a sort -/

section DefField

variable {F : Type w} [Field F] [LinearOrder F] (C : DefField L M F)

/-- The plots of a definable field: a map to `F` is definable if the map to `M` that gives the
elements of `M` that represent the values is definable. -/
@[reducible] def DefField.plotSpace : PlotSpace L M F := PlotSpace.comap C.code

theorem DefField.definableOver_code :
    letI := C.plotSpace; L.DefinableOver (univ : Set M) C.code := IsSort.definableOver_comap _

theorem DefField.definableOver_iff {X : Type*} [PlotSpace L M X] {f : X → F} :
    letI := C.plotSpace
    L.DefinableOver (univ : Set M) f ↔ L.DefinableOver (univ : Set M) fun x => C.code (f x) := by
  let := C.plotSpace
  exact ⟨fun h => C.definableOver_code.comp h, fun h => definableOver_univ_iff.2
    (definableOver_univ_iff.1 h)⟩

/-- A definable field is a sort. -/
theorem DefField.isSort : letI := C.plotSpace; IsSort L M F := by
  refine IsSort.isSort_comap C.strictMono.injective ?_
  refine (congrArg _ (funext fun m => propext ?_)).mp (.exists_tuple (α := Fin 2)
    (P := fun m y => ![m, y 0, y 1] ∈ {z : Fin 3 → M | ∃ x y : F, z = ![C.code x, C.code y,
      C.code (x + y)]}) ((definableOver_iff_definable.2 C.definable_add).comp
        (g := fun p : M × (Fin 2 → M) => ![p.1, p.2 0, p.2 1]) (by fun_prop)))
  constructor
  · rintro ⟨y, x, x', h⟩
    exact ⟨x, (congrFun h 0).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨![C.code 0, C.code x], x, 0, ?_⟩
    ext i
    fin_cases i <;> simp

/-- A subset of the field is definable for the calculus if and only if the set of the elements of
`M` that represent its elements is definable. -/
theorem DefField.isDefinableSetOver_iff {S : Set F} :
    letI := C.plotSpace
    L.IsDefinableSetOver (univ : Set M) S ↔ L.IsDefinableSetOver (univ : Set M) (C.code '' S) := by
  let := C.plotSpace
  have := C.isSort
  have hcode := C.definableOver_code
  constructor
  · intro h
    exact .exists_sort (.and (h.comp .snd) (.eq_sort (hcode.comp .snd) .fst))
  · intro h
    exact (h.comp hcode).congr' fun x => propext (C.strictMono.injective.mem_set_image)

/-- The operations and the order of a definable field are definable for the calculus. -/
theorem DefField.isFieldSort [L.IsOrdered] [L.OrderedStructure M] :
    letI := C.plotSpace; IsFieldSort L M F := by
  let := C.plotSpace
  have := C.isSort
  have hcode := C.definableOver_code
  have hinj := C.strictMono.injective
  refine { definable_add := ?_, definable_mul := ?_, definable_le := ?_ }
  · refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
      ((definableOver_iff_definable.2 C.definable_add).comp
        (g := fun p : (F × F) × F => ![C.code p.1.1, C.code p.1.2, C.code p.2]) (by fun_prop)))
    constructor
    · rintro ⟨x, y, h⟩
      have h₁ : C.code p.1.1 = C.code x := congrFun h 0
      have h₂ : C.code p.1.2 = C.code y := congrFun h 1
      have h₃ : C.code p.2 = C.code (x + y) := congrFun h 2
      rw [hinj h₁, hinj h₂, hinj h₃]
    · intro h
      exact ⟨p.1.1, p.1.2, by rw [h]⟩
  · refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
      ((definableOver_iff_definable.2 C.definable_mul).comp
        (g := fun p : (F × F) × F => ![C.code p.1.1, C.code p.1.2, C.code p.2]) (by fun_prop)))
    constructor
    · rintro ⟨x, y, h⟩
      have h₁ : C.code p.1.1 = C.code x := congrFun h 0
      have h₂ : C.code p.1.2 = C.code y := congrFun h 1
      have h₃ : C.code p.2 = C.code (x * y) := congrFun h 2
      rw [hinj h₁, hinj h₂, hinj h₃]
    · intro h
      exact ⟨p.1.1, p.1.2, by rw [h]⟩
  · refine (congrArg _ (funext fun p => propext C.strictMono.le_iff_le)).mp
      (?_ : L.DefinableOver (univ : Set M) fun p : F × F => C.code p.1 ≤ C.code p.2)
    exact .le (hcode.comp .fst) (hcode.comp .snd)

variable [L.IsOrdered] [L.OrderedStructure M] (𝔰 : Type w) [LieRing 𝔰] [LieAlgebra F 𝔰]
  [Module.Finite F 𝔰]

/-- The entries of the matrix of an automorphism for a basis of the Lie algebra, as elements of
`M`. -/
noncomputable def DefField.autCoord (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) :
    Fin (Module.finrank F 𝔰 * Module.finrank F 𝔰) → M := fun k =>
  C.code ((Module.finBasis F 𝔰).coord (finProdFinEquiv.symm k).1
    (g (Module.finBasis F 𝔰 (finProdFinEquiv.symm k).2)))

omit [L.IsOrdered] [L.OrderedStructure M] in
theorem DefField.autCoord_injective : Function.Injective (C.autCoord 𝔰) := by
  intro g h hgh
  let b := Module.finBasis F 𝔰
  have h₁ : ∀ i j, b.coord i (g (b j)) = b.coord i (h (b j)) := fun i j => by
    have h₂ := C.strictMono.injective (congrFun hgh (finProdFinEquiv (i, j)))
    simpa using h₂
  refine autToEnd_injective (b.ext fun j => b.ext_elem fun i => h₁ i j)

theorem DefField.definableOver_autCoord :
    letI := C.plotSpace; L.DefinableOver (univ : Set M) (C.autCoord 𝔰) := by
  let := C.plotSpace
  have := C.isFieldSort
  refine .pi fun k => C.definableOver_code.comp ?_
  exact definableOver_aut_iff.1 .id _ _

/-- The automorphism group of a finite-dimensional Lie algebra over a definable field, as
a definable group. An automorphism is represented by the entries of its matrix. -/
noncomputable def DefField.autGroup : L.InterpGroup M (𝔰 ≃ₗ⁅F⁆ 𝔰) :=
  letI := C.plotSpace
  haveI := C.isFieldSort
  interpGroupOfCoordinates (C.autCoord_injective 𝔰) (C.definableOver_autCoord 𝔰)
    (.aut_mul .fst .snd)

theorem DefField.isDefinableGroup_autGroup : (C.autGroup 𝔰).IsDefinableGroup :=
  letI := C.plotSpace
  haveI := C.isFieldSort
  isDefinableGroup_interpGroupOfCoordinates _ _ _

theorem DefField.isTame_autGroup : IsTame (C.autGroup 𝔰) :=
  isTame_of_isDefinableGroup (C.isDefinableGroup_autGroup 𝔰)

/-- The definable sets of automorphisms are those that are definable in the sense of the
calculus. -/
theorem DefField.isDefinable_autGroup_iff {S : Set (𝔰 ≃ₗ⁅F⁆ 𝔰)} : (C.autGroup 𝔰).IsDefinable S ↔
    letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) S :=
  letI := C.plotSpace
  haveI := C.isFieldSort
  isDefinable_interpGroupOfCoordinates_iff _ _ _

variable {C 𝔰} {Q : Type w} [Group Q] {D : L.InterpGroup M Q} {φ : Q →* (𝔰 ≃ₗ⁅F⁆ 𝔰)}

/-- A homomorphism that is given by definable functions is a definable map in the sense of the
calculus. -/
theorem DefField.isDefinableRep_iff : C.IsDefinableRep D φ ↔
    letI := C.plotSpace
    letI := plots D
    L.DefinableOver (univ : Set M) φ := by
  let := C.plotSpace
  have := C.isFieldSort
  let := plots D
  have := isSort_plots D
  rw [definableOver_aut_iff]
  refine forall_congr' fun v => forall_congr' fun l => ?_
  have h₁ := definableOver_proj_iff (D := D) (X := M) (P := fun m q => m = C.code (l (φ q v)))
  rw [C.definableOver_iff]
  constructor
  · intro h
    refine .of_graph_sort (((h₁.2 ((definableOver_iff_definable.2 h).comp
      (g := fun p : M × (Fin D.n → M) => Sum.elim p.2 fun _ => p.1) (by fun_prop))).comp
        (g := fun p : Q × M => (p.2, p.1)) (by fun_prop)).congr' fun p => propext eq_comm)
  · intro h
    exact definableOver_iff_definable.1 ((h₁.1 (.eq_sort .fst (h.comp .snd))).comp
      (g := fun z : Fin D.n ⊕ Unit → M => (z (.inr ()), fun i => z (.inl i))) (by fun_prop))

/-- A homomorphism to the automorphism group that is given by definable functions is a definable
homomorphism. -/
theorem DefField.IsDefinableRep.isDefinableHom (h : C.IsDefinableRep D φ) :
    IsDefinableHom D (C.autGroup 𝔰) φ := by
  let := C.plotSpace
  have := C.isFieldSort
  let := plots D
  have := isSort_plots D
  have h' := C.isDefinableRep_iff.1 h
  have h₁ := definableOver_proj_iff (D := D)
    (X := Fin (Module.finrank F 𝔰 * Module.finrank F 𝔰) → M)
    (P := fun m q => C.autCoord 𝔰 (φ q) = m)
  have hc := C.definableOver_autCoord 𝔰
  refine definableOver_iff_definable.1 (((h₁.1 (.eq_sort (hc.comp (h'.comp .snd)) .fst)).comp
    (g := fun z : Fin D.n ⊕ Fin (C.autGroup 𝔰).n → M => (fun i => z (.inr i), fun i => z (.inl i)))
      (by fun_prop)).congr' fun z => propext ?_)
  constructor
  · rintro ⟨hz, hz'⟩
    refine ⟨⟨hz, _, hz'⟩, ?_⟩
    exact (ofCoordinates_eq (C.autCoord_injective 𝔰) hz').symm
  · rintro ⟨⟨hz, g, hg⟩, hz'⟩
    refine ⟨hz, ?_⟩
    have hz'' : φ (D.proj (z ∘ Sum.inl)) = g :=
      hz'.trans (ofCoordinates_eq (C.autCoord_injective 𝔰) hg)
    exact (congrArg _ hz'').trans hg

/-- The image of a definable set of elements of `Q` is a definable set of automorphisms. -/
theorem DefField.IsDefinableRep.isDefinable_image (h : C.IsDefinableRep D φ) {S : Set Q}
    (hS : D.IsDefinable S) : (C.autGroup 𝔰).IsDefinable (φ '' S) := by
  have h₁ := h.isDefinableHom.swap.isDefinable_exists hS
  exact h₁

theorem DefField.IsDefinableRep.isDefinable_range (h : C.IsDefinableRep D φ) :
    (C.autGroup 𝔰).IsDefinable (φ.range : Set (𝔰 ≃ₗ⁅F⁆ 𝔰)) := by
  have h₁ := h.isDefinable_image isDefinable_univ
  rwa [image_univ] at h₁

end DefField

end P0109.General
