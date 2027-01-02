module

public import Formalized.P0010.General.Defs
public import Formalized.P0010.General.InducedSort
public import Formalized.P0109.General.Structure
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import PaperLib.ModelTheory.Stability.DefinableClosure
import Formalized.P0010.General.FinalStep
import Formalized.P0109.General.Linear.AutGroup
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj

/-!
# The theorem, if a definable field covers the strongly minimal structure

We bring the theorem of `Formalized.P0010.General.FinalStep` into its final form. A definable
ordered field whose universe is a convex subset of an o-minimal structure `U` can be replaced by a
field whose universe is an open interval `J` of `U` (`P0010.isOpenIntervalOrRay_range_code`). So if
`M` is covered by the images of finitely many definable maps from powers of this field, then we get
all statements of Theorem 1.2 (`P0010.exists_field_of_defField`). The order of `U` is arbitrary.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0109.General Trichotomy

universe u v u' v' w w'

namespace P0010

/-- A convex set without least and without greatest element is an open interval, if the sets of all
elements above and below its elements are finite unions of points and open intervals. -/
theorem isOpenIntervalOrRay_of_ordConnected {U : Type w} [LinearOrder U] {J : Set U}
    (hup : {x | ∃ y ∈ J, y ≤ x}.IsFiniteUnionOfPointsAndIntervals)
    (hlow : {x | ∃ y ∈ J, x ≤ y}.IsFiniteUnionOfPointsAndIntervals) (hne : J.Nonempty)
    (hJ : J.OrdConnected) (hmin : ∀ x ∈ J, ∃ y ∈ J, y < x) (hmax : ∀ x ∈ J, ∃ y ∈ J, x < y) :
    J.IsOpenIntervalOrRay := by
  obtain ⟨y₀, hy₀⟩ := hne
  have h₁ : {x | ∃ y ∈ J, y ≤ x}.IsOpenIntervalOrRay := by
    by_cases h : {x | ∃ y ∈ J, y ≤ x} = univ
    · rw [h]
      exact .univ
    · obtain ⟨c, hc | hc⟩ := hup.exists_Ici_or_Ioi_of_isUpperSet ⟨y₀, y₀, hy₀, le_rfl⟩ h
        (fun x x' hx ⟨y, hy, hyx⟩ => ⟨y, hy, hyx.trans hx⟩)
      · obtain ⟨y, hy, hyc⟩ : c ∈ {x | ∃ y ∈ J, y ≤ x} := by rw [hc]; exact self_mem_Ici
        obtain ⟨y', hy', hlt⟩ := hmin y hy
        have : y' ∈ Ici c := by rw [← hc]; exact ⟨y', hy', le_rfl⟩
        exact absurd (hlt.trans_le hyc) (not_lt.2 this)
      · rw [hc]
        exact .Ioi c
  have h₂ : {x | ∃ y ∈ J, x ≤ y}.IsOpenIntervalOrRay := by
    by_cases h : {x | ∃ y ∈ J, x ≤ y} = univ
    · rw [h]
      exact .univ
    · obtain ⟨c, hc | hc⟩ := hlow.exists_Iic_or_Iio_of_isLowerSet ⟨y₀, y₀, hy₀, le_rfl⟩ h
        (fun x x' hx ⟨y, hy, hyx⟩ => ⟨y, hy, hx.trans hyx⟩)
      · obtain ⟨y, hy, hyc⟩ : c ∈ {x | ∃ y ∈ J, x ≤ y} := by rw [hc]; exact self_mem_Iic
        obtain ⟨y', hy', hlt⟩ := hmax y hy
        have : y' ∈ Iic c := by rw [← hc]; exact ⟨y', hy', le_rfl⟩
        exact absurd (hyc.trans_lt hlt) (not_lt.2 this)
      · rw [hc]
        exact .Iio c
  have h₃ : J = {x | ∃ y ∈ J, y ≤ x} ∩ {x | ∃ y ∈ J, x ≤ y} := by
    ext x
    constructor
    · exact fun hx => ⟨⟨x, hx, le_rfl⟩, x, hx, le_rfl⟩
    · rintro ⟨⟨y, hy, hyx⟩, z, hz, hxz⟩
      exact hJ.out hy hz ⟨hyx, hxz⟩
  rw [h₃]
  exact h₁.inter h₂

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [L.Structure U] [L.IsOrdered]
  [L.OrderedStructure U] [L.IsOMinimal U]

/-- The universe of a definable ordered field is an open interval. -/
theorem isOpenIntervalOrRay_range_code {E : Type w} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] (C : DefField L U E) : (range C.code).IsOpenIntervalOrRay := by
  have hC : L.IsDefinableSetOver (univ : Set U) (range C.code) := by
    let _ := C.plotSpace
    have h : L.IsDefinableSetOver (univ : Set U) (univ : Set E) := .const_prop True
    rw [← image_univ]
    exact C.isDefinableSetOver_iff.1 h
  refine isOpenIntervalOrRay_of_ordConnected ?_ ?_ (range_nonempty _) C.ordConnected ?_ ?_
  · have h : L.IsDefinableSetOver (univ : Set U) {x | ∃ y ∈ range C.code, y ≤ x} :=
      .exists_elem (P := fun x y => y ∈ range C.code ∧ y ≤ x)
        (.and (hC.comp .snd) (.le .snd .fst))
    exact (isDefinableSetOver_iff_definable₁.1 h).isFiniteUnionOfPointsAndIntervals
  · have h : L.IsDefinableSetOver (univ : Set U) {x | ∃ y ∈ range C.code, x ≤ y} :=
      .exists_elem (P := fun x y => y ∈ range C.code ∧ x ≤ y)
        (.and (hC.comp .snd) (.le .fst .snd))
    exact (isDefinableSetOver_iff_definable₁.1 h).isFiniteUnionOfPointsAndIntervals
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x - 1, rfl⟩, C.strictMono (sub_one_lt x)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x + 1, rfl⟩, C.strictMono (lt_add_one x)⟩

variable {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

/-- **Theorem 1.2, if a definable field covers the strongly minimal structure.** Let `E` be a
definable ordered field whose universe is a convex subset of the o-minimal structure `U`, with the
order of `U`. Suppose that `M` is the union of the images of finitely many definable maps from a
power of this subset. Then all statements of Theorem 1.2 hold, and the universe `J` of the field is
this convex subset. -/
theorem exists_field_of_defField (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M)
    (hlm : ¬ IsLocallyModular L' M) [Nonempty M] {E : Type w} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] (C : DefField L U E) {K m : ℕ} {c : Fin K → (Fin m → U) → M}
    (hc : letI := I.toSort.plotSpace; ∀ k, L.DefinableOver (univ : Set U) (c k))
    (hcover : ∀ v, ∃ k x, (∀ i, x i ∈ range C.code) ∧ c k x = v) :
    ∃ (J : Set U) (_ : Field J), J.IsOpenIntervalOrRay ∧ IsStrictOrderedRing J ∧ IsRealClosed J ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x + y)]} ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x * y)]} ∧
      ∃ D : InterpRing L' M (QuadraticAlgebra J (-1) 0), D.IsStronglyMinimal ∧
        (univ : Set U).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → U |
          (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
          (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
          ∃ x y : J, z (.inr 0) = x ∧ z (.inr 1) = y ∧
            D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨x, y⟩} ∧
        ∃ Γ : Set (QuadraticAlgebra J (-1) 0 × M), D.IsDefinableRel Γ ∧
          IsFiniteCorrespondence Γ := by
  let e : E ≃ range C.code := Equiv.ofInjective C.code C.strictMono.injective
  let f : Field (range C.code) := e.symm.field
  have hadd (x y : range C.code) : e.symm (x + y) = e.symm x + e.symm y := e.symm_apply_apply _
  have hmul (x y : range C.code) : e.symm (x * y) = e.symm x * e.symm y := e.symm_apply_apply _
  have hval (x : range C.code) : C.code (e.symm x) = x :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have hlt {x y : range C.code} : e.symm x < e.symm y ↔ x < y := by
    rw [← C.strictMono.lt_iff_lt, hval, hval]
    exact Iff.rfl
  have hle {x y : range C.code} : e.symm x ≤ e.symm y ↔ x ≤ y := by
    rw [← C.strictMono.le_iff_le, hval, hval]
    exact Iff.rfl
  have hord : IsStrictOrderedRing (range C.code) :=
    Function.Injective.isStrictOrderedRing e.symm (e.symm_apply_apply _) (e.symm_apply_apply _)
      hadd hmul hle hlt
  have h₁ : (univ : Set U).Definable L
      {z : Fin 3 → U | ∃ x y : range C.code, z = ![↑x, ↑y, ↑(x + y)]} := by
    refine (congrArg ((univ : Set U).Definable L) ?_).mp C.definable_add
    ext z
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨e x, e y, ?_⟩
      rw [← hval (e x + e y), hadd, e.symm_apply_apply, e.symm_apply_apply]
      rfl
    · rintro ⟨x, y, rfl⟩
      exact ⟨e.symm x, e.symm y, by rw [← hadd, hval, hval, hval]⟩
  have h₂ : (univ : Set U).Definable L
      {z : Fin 3 → U | ∃ x y : range C.code, z = ![↑x, ↑y, ↑(x * y)]} := by
    refine (congrArg ((univ : Set U).Definable L) ?_).mp C.definable_mul
    ext z
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨e x, e y, ?_⟩
      rw [← hval (e x * e y), hmul, e.symm_apply_apply, e.symm_apply_apply]
      rfl
    · rintro ⟨x, y, rfl⟩
      exact ⟨e.symm x, e.symm y, by rw [← hmul, hval, hval, hval]⟩
  obtain ⟨hreal, h₃⟩ := exists_field_of_cover hM I hlm C.ordConnected h₁ h₂ hc hcover
  exact ⟨range C.code, f, isOpenIntervalOrRay_range_code C, hord, hreal, h₁, h₂, h₃⟩

end P0010
