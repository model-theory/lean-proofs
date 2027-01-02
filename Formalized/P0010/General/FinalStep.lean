module

public import Formalized.P0010.General.FieldTheorem
public import Formalized.P0010.General.InducedSort
public import Formalized.P0109.General.Linear.AutGroup
public import Formalized.P0109.General.Structure
import Formalized.P0010.General.Discrete.Covers
import Formalized.P0010.General.Reinterpret
import Formalized.P0109.General.Field.Induced

/-!
# From a field on an interval to the theorem

Let `U` be an o-minimal structure, and let `M` be a strongly minimal structure that is a reduct of a
structure interpreted in `U` and that is not locally modular. Suppose that there are an interval `J`
of `U`, a definable structure of an ordered field on `J` whose order is the order of `U`, and
finitely many definable maps from powers of `J` to `M` whose images cover `M`. Then we can apply the
theorem for expansions of ordered fields (`P0010.exists_stronglyMinimal_field`) to the structure
that `U` induces on `J`, because this is an o-minimal expansion of an ordered field
(`P0109.General.DefField.exists_structure`), and `M` is a reduct of a structure interpreted in it.
The result is `P0010.exists_field_of_cover`.

The order of `U` is arbitrary here.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0109.General Trichotomy

universe u v u' v' w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [L.Structure U]

/-- An ordered field whose universe is a convex subset of `U`, with the order of `U` and definable
operations, as a definable field in the sense of `P0109.General.DefField`. -/
def defFieldOfConvex {J : Set U} [Field J] (hJ : J.OrdConnected)
    (hadd : (univ : Set U).Definable L
      {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x + y)]})
    (hmul : (univ : Set U).Definable L
      {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x * y)]}) : DefField L U J where
  code := Subtype.val
  strictMono _ _ h := h
  ordConnected := by rwa [Subtype.range_coe]
  definable_add := hadd
  definable_mul := hmul

variable [L.IsOrdered] [L.OrderedStructure U] [L.IsOMinimal U] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M]

/-- Let `F` be a definable field whose universe is a convex subset of `U`. There is an o-minimal
expansion of the ordered field `F` such that the sets of tuples that are definable in this expansion
are the sets that are definable in `U`. -/
theorem exists_induced_structure {F : Type w} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (C : DefField L U F) :
    ∃ (Λ : Language.{0, w}) (_ : Λ.IsOrdered) (_ : Λ.Structure F), Λ.OrderedStructure F ∧
      Λ.IsOMinimal F ∧ DefinableField Λ F ∧ ∀ {α : Type} [Finite α] (X : Set (α → F)),
        letI := C.plotSpace
        Λ.IsDefinableSetOver (univ : Set F) X ↔ L.IsDefinableSetOver (univ : Set U) X := by
  obtain ⟨Λ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := C.exists_structure
  refine ⟨Λ, h₁, h₂, h₃, h₄, h₅, fun {α} _ X => ?_⟩
  let _ := C.plotSpace
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h (X : Set (Fin n → F)) :
      Λ.IsDefinableSetOver (univ : Set F) X ↔ L.IsDefinableSetOver (univ : Set U) X :=
    isDefinableSetOver_iff_definable.trans ((h₆ n X).trans C.isDefinableSetOver_pi_iff.symm)
  have hX : X = {x | (fun i => x (e.symm i)) ∈ {y : Fin n → F | (fun a => y (e a)) ∈ X}} := by
    ext x
    simp
  constructor
  · intro hX'
    have h' : Λ.IsDefinableSetOver (univ : Set F) {y : Fin n → F | (fun a => y (e a)) ∈ X} :=
      DefinableOver.comp hX' (g := fun (y : Fin n → F) a => y (e a)) (by fun_prop)
    rw [hX]
    exact DefinableOver.comp ((h _).1 h') (g := fun (x : α → F) i => x (e.symm i)) (by fun_prop)
  · intro hX'
    have h' : L.IsDefinableSetOver (univ : Set U) {y : Fin n → F | (fun a => y (e a)) ∈ X} :=
      DefinableOver.comp hX' (g := fun (y : Fin n → F) a => y (e a)) (by fun_prop)
    rw [hX]
    exact DefinableOver.comp ((h _).2 h') (g := fun (x : α → F) i => x (e.symm i)) (by fun_prop)

/-- **The theorem, if there is a field on an interval that covers `M`.** Let `J` be a convex subset
of `U` with a structure of an ordered field that is definable in `U` and has the order of `U`.
Suppose that `M` is the union of the images of finitely many definable maps from a power of `J`.
Then all statements of Theorem 1.2 hold for the field `J`. -/
theorem exists_field_of_cover (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M)
    (hlm : ¬ IsLocallyModular L' M) [Nonempty M] {J : Set U} [Field J] [IsStrictOrderedRing J]
    (hJ : J.OrdConnected)
    (hadd : (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x + y)]})
    (hmul : (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x * y)]})
    {K m : ℕ} {c : Fin K → (Fin m → U) → M}
    (hc : letI := I.toSort.plotSpace; ∀ k, L.DefinableOver (univ : Set U) (c k))
    (hcover : ∀ v, ∃ k x, (∀ i, x i ∈ J) ∧ c k x = v) :
    IsRealClosed J ∧ ∃ D : InterpRing L' M (QuadraticAlgebra J (-1) 0), D.IsStronglyMinimal ∧
      (univ : Set U).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → U |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        ∃ x y : J, z (.inr 0) = x ∧ z (.inr 1) = y ∧
          D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨x, y⟩} ∧
      ∃ Γ : Set (QuadraticAlgebra J (-1) 0 × M), D.IsDefinableRel Γ ∧
        IsFiniteCorrespondence Γ := by
  classical
  let C := defFieldOfConvex hJ hadd hmul
  let _ := C.plotSpace
  have _ : IsSort L U J := C.isSort
  let _ := I.toSort.plotSpace
  have _ : IsSort L U M := I.toSort.isSort
  have hcode : L.DefinableOver (univ : Set U) (Subtype.val : J → U) := C.definableOver_code
  obtain ⟨Λ, _, _, _, _, _, hΛ⟩ := exists_induced_structure C
  -- `M` is a reduct of a structure interpreted in the induced structure
  have _ : Infinite J := Infinite.of_injective ((↑) : ℕ → J) Nat.cast_injective
  obtain ⟨π, hπ, hπs⟩ := exists_surjective_of_cover hcode hc (by rwa [Subtype.range_coe])
  let I₁ : InducedReduct Λ J L' M := inducedReductOfSurjective hΛ I.isReduct hπ hπs
  obtain ⟨hreal, D, hD, hiso, hΓ⟩ := exists_stronglyMinimal_field (L := Λ) (R := J)
    (definableOver_iff_definable.1 (.lt (.apply 0) (.apply 1)))
    (definableOver_iff_definable.1 (.eq (.add (.apply 0) (.apply 1)) (.apply 2)))
    (definableOver_iff_definable.1 (.eq (.mul (.apply 0) (.apply 1)) (.apply 2))) hM I₁ hlm
  refine ⟨hreal, D, hD, ?_, hΓ⟩
  -- the isomorphism as a relation between tuples from `M` and pairs from `J`
  have h₁ := (hΛ _).1 (isDefinableSetOver_iff_definable.2 hiso)
  have h₂ : L.DefinableOver (univ : Set U) fun p : (Fin D.n → M) × (Fin 2 → J) =>
      p.1 ∈ D.carrier ∧ D.proj p.1 = ⟨p.2 0, p.2 1⟩ := by
    have h₃ : L.DefinableOver (univ : Set U) fun p : (Fin D.n → M) × (Fin 2 → J) =>
        ∃ z : Fin D.n × Fin (m + 1) → J, (∀ i, π (fun j => z (i, j)) = p.1 i) ∧
          Sum.elim z p.2 ∈ {z : (Fin D.n × Fin I₁.n) ⊕ Fin 2 → J |
            (∀ i, (fun j => z (.inl (i, j))) ∈ I₁.carrier) ∧
            (fun i => I₁.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
            D.proj (fun i => I₁.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} := by
      refine .exists_sort (.and (.forall_finite fun i => .eq_sort (hπ.comp (.pi fun j =>
        (DefinableOver.apply (i, j)).comp .snd)) ((DefinableOver.apply i).comp
          (DefinableOver.fst.comp .fst))) (DefinableOver.comp h₁ ?_))
      exact .sumElim .snd (DefinableOver.snd.comp .fst)
    refine (congrArg _ (funext fun p => propext ?_)).mp h₃
    constructor
    · rintro ⟨z, hz, -, h⟩
      have h₄ : (fun i => π fun j => z (i, j)) = p.1 := funext hz
      have h₅ : (fun i => π fun j => z (i, j)) ∈ D.carrier ∧
        D.proj (fun i => π fun j => z (i, j)) = ⟨p.2 0, p.2 1⟩ := h
      rwa [h₄] at h₅
    · intro h
      choose z hz using fun i => hπs (p.1 i)
      have h₄ : (fun i => π fun j => z i j) = p.1 := funext hz
      refine ⟨fun q => z q.1 q.2, hz, fun _ => mem_univ _, ?_⟩
      change (fun i => π fun j => z i j) ∈ D.carrier ∧
        D.proj (fun i => π fun j => z i j) = ⟨p.2 0, p.2 1⟩
      rwa [h₄]
  have hproj : L.DefinableOver (univ : Set U) I.toSort.proj :=
    I.toSort.definableOver_proj subset_rfl
  have h₃ : L.DefinableOver (univ : Set U) fun z : (Fin D.n × Fin I.n) ⊕ Fin 2 → U =>
      (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧ ∃ a : Fin 2 → J,
        (z (.inr 0) = a 0 ∧ z (.inr 1) = a 1) ∧
          ((fun i => I.toSort.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
            D.proj (fun i => I.toSort.proj fun j => z (.inl (i, j))) = ⟨a 0, a 1⟩) := by
    refine .and (.forall_finite fun i => DefinableOver.comp I.definable_carrier
      (.pi fun j => .apply (Sum.inl (i, j)))) (.exists_sort (.and (.and
        (.eq ((DefinableOver.apply (Sum.inr 0)).comp .fst)
          (hcode.comp ((DefinableOver.apply 0).comp .snd)))
        (.eq ((DefinableOver.apply (Sum.inr 1)).comp .fst)
          (hcode.comp ((DefinableOver.apply 1).comp .snd)))) ?_))
    exact h₂.comp (g := fun p : ((Fin D.n × Fin I.n) ⊕ Fin 2 → U) × (Fin 2 → J) =>
      (fun i => I.toSort.proj fun j => p.1 (.inl (i, j)), p.2)) (.prodMk (.pi fun i =>
        hproj.comp (.pi fun j => (DefinableOver.apply (Sum.inl (i, j))).comp .fst)) .snd)
  refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp h₃)
  refine and_congr_right fun hz => ?_
  have h₄ : (fun i => I.toSort.proj fun j => z (.inl (i, j))) =
      fun i => I.proj fun j => z (.inl (i, j)) := funext fun i => I.toSort_proj (hz i)
  rw [h₄]
  constructor
  · rintro ⟨a, ⟨h₀, h₁⟩, h, h'⟩
    exact ⟨h, a 0, a 1, h₀, h₁, h'⟩
  · rintro ⟨h, x, y, h₀, h₁, h'⟩
    exact ⟨![x, y], ⟨h₀, h₁⟩, h, h'⟩

end P0010
