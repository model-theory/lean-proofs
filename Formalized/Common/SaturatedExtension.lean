module

public import Formalized.Common.DefinableRelations
public import Formalized.Common.ElementaryDefinable
public import Formalized.Common.Generic.Points
import Formalized.Common.ElementaryTransfer
import Formalized.Common.Monster
import Formalized.Common.OMinimalExtension
import Formalized.Common.OrderedFieldExtension

/-!
# Saturated extensions of o-minimal expansions of ordered fields

Let `R` be an o-minimal expansion of an ordered field. In the language with one relation symbol for
every relation of `R` that is definable with parameters, `R` has a saturated elementary extension
`K`. It is again an o-minimal expansion of an ordered field, and all definable relations of `R` are
definable without parameters in the new language (`FirstOrder.Language.SaturatedExtension`,
`FirstOrder.Language.exists_saturatedExtension`).

We collect the rules for the passage between `R` and `K`.

* `SaturatedExtension.exists_ext`: every definable set of tuples from `R` is the trace of a set of
  tuples from `K` that is definable without parameters.
* `SaturatedExtension.exists_ext_fun`: the same for definable maps between spaces of tuples.
* `SaturatedExtension.forall_of_forall`, `SaturatedExtension.exists_mem`: a condition that is
  definable with parameters from `R` and holds for all tuples from `R` holds for all tuples from
  `K`; a nonempty set that is definable with parameters from `R` contains a tuple from `R`.
* `SaturatedExtension.definable_trace`: the trace in `R` of a definable set of `K` with parameters
  from `R` is definable in `R`.
* `SaturatedExtension.exists_restrict`: a definable map of `K` with parameters from `R` restricts to
  a definable map of `R`.
-/

@[expose] public section

open Set Cardinal

universe u v w

namespace FirstOrder.Language

/-- A saturated elementary extension `K` of the o-minimal expansion `R` of an ordered field. The
language has a relation symbol for every definable relation of `R`. -/
structure SaturatedExtension (L : Language.{u, v}) (R : Type w) [Field R] [L.Structure R] where
  /-- A language with a relation symbol for every definable relation of `R`. -/
  Λ : Language.{0, w}
  [isOrdered : Λ.IsOrdered]
  [strR : Λ.Structure R]
  /-- Definable without parameters in `Λ` means definable with parameters in `L`. -/
  definable_iff : ∀ {α : Type} [Finite α] (S : Set (α → R)),
    Λ.IsDefinableSetOver (∅ : Set R) S ↔ L.IsDefinableSetOver (univ : Set R) S
  /-- The extension of `R`. -/
  K : Type w
  [field : Field K]
  [linearOrder : LinearOrder K]
  [isStrictOrderedRing : IsStrictOrderedRing K]
  [topology : TopologicalSpace K]
  [orderTopology : OrderTopology K]
  [strK : Λ.Structure K]
  [orderedStructure : Λ.OrderedStructure K]
  [isOMinimal : Λ.IsOMinimal K]
  [definableField : DefinableField Λ K]
  /-- The embedding of `R` into `K` is an elementary embedding and a homomorphism of rings. -/
  j : R ↪ₑ[Λ] K
  j_add : ∀ x y, j (x + y) = j x + j y
  j_mul : ∀ x y, j (x * y) = j x * j y
  /-- The degree of saturation of `K`. -/
  κ : Cardinal.{w}
  big : IsBig Λ K κ

attribute [instance] SaturatedExtension.isOrdered SaturatedExtension.strR SaturatedExtension.field
  SaturatedExtension.linearOrder SaturatedExtension.isStrictOrderedRing SaturatedExtension.topology
  SaturatedExtension.orderTopology SaturatedExtension.strK SaturatedExtension.orderedStructure
  SaturatedExtension.isOMinimal SaturatedExtension.definableField

/-- Every o-minimal expansion of an ordered field has a saturated extension. -/
theorem exists_saturatedExtension (L : Language.{u, v}) (R : Type w) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [L.IsOrdered] [L.Structure R] [L.OrderedStructure R] [L.IsOMinimal R]
    [DefinableField L R] : Nonempty (SaturatedExtension L R) := by
  -- the language of all definable relations of `R` has a symbol for the order
  have hle : L.IsDefinableSetOver (univ : Set R) {z : Fin 2 → R | z 0 ≤ z 1} := by
    change L.DefinableOver (univ : Set R) fun z : Fin 2 → R => z 0 ≤ z 1
    exact .le (.apply 0) (.apply 1)
  let : (definableRel L R).IsOrdered := ⟨⟨_, hle⟩⟩
  have : (definableRel L R).OrderedStructure R := ⟨fun x => Iff.rfl⟩
  have hdef {α : Type} [Finite α] (S : Set (α → R)) :
      (definableRel L R).IsDefinableSetOver (∅ : Set R) S ↔ L.IsDefinableSetOver (univ : Set R) S :=
    isDefinableSetOver_definableRel_iff
  have hfun (f : (Fin 2 → R) → R) (hf : L.DefinableOver (univ : Set R) f) :
      (∅ : Set R).DefinableFun (definableRel L R) f := by
    refine definableOver_iff_definableFun.1 (.of_graph ?_)
    have h₁ : L.IsDefinableSetOver (univ : Set R) {z : Fin 2 ⊕ Unit → R |
        f (fun i => z (.inl i)) = z (.inr ())} := by
      have h₂ : L.DefinableOver (univ : Set R) fun z : Fin 2 ⊕ Unit → R => f fun i => z (.inl i) :=
        hf.comp (.pi fun i => .apply _)
      exact .eq h₂ (.apply _)
    exact DefinableOver.comp ((hdef _).2 h₁)
      (g := fun (p : (Fin 2 → R) × R) => Sum.elim p.1 fun _ => p.2)
      (.sumElim .fst (.pi fun _ => .snd))
  have : DefinableField (definableRel L R) R :=
    ⟨hfun _ (.add (.apply 0) (.apply 1)), hfun _ (.mul (.apply 0) (.apply 1))⟩
  have hdefuniv (S : Set (Fin 1 → R)) (h : (univ : Set R).Definable (definableRel L R) S) :
      (univ : Set R).Definable L S := by
    obtain ⟨s, c, F, -, hF, rfl⟩ := (isDefinableSetOver_iff_definable.2 h).exists_family
    have h₁ : L.IsDefinableSetOver (univ : Set R) {z : Fin s ⊕ Fin 1 → R |
        (fun i => z (.inr i)) ∈ F fun i => z (.inl i)} := by
      refine (hdef _).1 ?_
      change (definableRel L R).DefinableOver (∅ : Set R) fun z : Fin s ⊕ Fin 1 → R =>
        (fun i => z (.inr i)) ∈ F fun i => z (.inl i)
      exact .mem (hF.comp (.pi fun i => .apply _)) (.pi fun i => .apply _)
    refine isDefinableSetOver_iff_definable.1 (DefinableOver.comp h₁
      (g := fun z : Fin 1 → R => Sum.elim c z) (.sumElim (.const_tuple fun i => ?_) .id))
    exact (L.dcl R).le_closure _ (mem_univ _)
  have : (definableRel L R).IsOMinimal R := ⟨fun S hS =>
    IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := L) (hdefuniv _ hS)⟩
  -- a saturated elementary extension of `R`
  obtain ⟨K, _, ⟨j⟩, hK⟩ := exists_isMonster.{0, w, w, w} (L := definableRel L R) R
    (Order.succ (max ℵ₀ (definableRel L R).card))
  obtain ⟨_, _, _, _, _, jadd, jmul⟩ := j.exists_orderedField
  have : (definableRel L R).IsOMinimal K := IsOMinimal.of_elementaryEmbedding j
  let : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  refine ⟨{
    Λ := definableRel L R
    definable_iff := hdef
    K := K
    j := j
    j_add := jadd
    j_mul := jmul
    κ := _
    big := ⟨hK.isSaturated, (le_max_left _ _).trans_lt (Order.lt_succ _), ?_⟩ }⟩
  rw [lift_id, lift_id]
  exact (le_max_right _ _).trans_lt (Order.lt_succ _)

namespace SaturatedExtension

variable {L : Language.{u, v}} {R : Type w} [Field R] [L.Structure R] (E : SaturatedExtension L R)
  {α β : Type} [Finite α] [Finite β]

/-- The embedding as a homomorphism of rings. -/
def jHom : R →+* E.K where
  toFun := E.j
  map_zero' := by
    have h := E.j_add 0 0
    rwa [add_zero, left_eq_add] at h
  map_one' := by
    have h := E.j_mul 1 1
    rw [mul_one] at h
    have h₁ : E.j 1 ≠ 0 := by
      have h₂ := E.j_add 0 0
      rw [add_zero, left_eq_add] at h₂
      rw [← h₂]
      exact fun h₃ => one_ne_zero (E.j.injective h₃)
    exact (mul_eq_left₀ h₁).1 h.symm
  map_add' := E.j_add
  map_mul' := E.j_mul

@[simp] theorem jHom_apply (x : R) : E.jHom x = E.j x := rfl

/-- The parameters from `R`. -/
def params : Set E.K := range E.j

/-- Every definable set of tuples from `R` is the trace of a set that is definable without
parameters. -/
theorem exists_ext {S : Set (α → R)} (hS : L.IsDefinableSetOver (univ : Set R) S) :
    ∃ T : Set (α → E.K), E.Λ.IsDefinableSetOver (∅ : Set E.K) T ∧
      ∀ v : α → R, E.j ∘ v ∈ T ↔ v ∈ S := by
  obtain ⟨T, hT, h⟩ := E.j.exists_isDefinableSetOver_comp ((E.definable_iff S).2 hS)
  rw [image_empty] at hT
  exact ⟨T, hT, h⟩

/-- A condition that is definable with parameters from `R` and holds for all tuples from `R` holds
for all tuples from `K`. -/
theorem forall_of_forall {P : (α → E.K) → Prop} (hP : E.Λ.DefinableOver E.params P)
    (h : ∀ v : α → R, P (E.j ∘ v)) (x : α → E.K) : P x :=
  E.j.forall_of_forall_comp hP h x

/-- A nonempty set that is definable with parameters from `R` contains a tuple from `R`. -/
theorem exists_mem {P : (α → E.K) → Prop} (hP : E.Λ.DefinableOver E.params P) (h : ∃ x, P x) :
    ∃ v : α → R, P (E.j ∘ v) :=
  E.j.exists_comp_mem (S := {x | P x}) hP h

/-- The trace in `R` of a set that is definable with parameters from `R` is definable. -/
theorem definable_trace {P : (α → E.K) → Prop} (hP : E.Λ.DefinableOver E.params P) :
    L.DefinableOver (univ : Set R) fun v : α → R => P (E.j ∘ v) := by
  have h₁ : E.Λ.IsDefinableSetOver (univ : Set R) {v : α → R | E.j ∘ v ∈ {x | P x}} := by
    refine E.j.isDefinableSetOver_comp ?_
    rw [image_univ]
    exact hP
  obtain ⟨s, c, F, -, hF, hFc⟩ := h₁.exists_family
  have h₂ : L.IsDefinableSetOver (univ : Set R) {z : Fin s ⊕ α → R |
      (fun i => z (.inr i)) ∈ F fun i => z (.inl i)} := by
    refine (E.definable_iff _).1 ?_
    change E.Λ.DefinableOver (∅ : Set R) fun z : Fin s ⊕ α → R =>
      (fun i => z (.inr i)) ∈ F fun i => z (.inl i)
    exact .mem (hF.comp (.pi fun i => .apply _)) (.pi fun i => .apply _)
  have h₃ : L.DefinableOver (univ : Set R) fun v : α → R => v ∈ F c :=
    DefinableOver.comp h₂ (g := fun v : α → R => Sum.elim c v) (.sumElim
      (.const_tuple fun i => (L.dcl R).le_closure _ (mem_univ _)) .id)
  rw [hFc] at h₃
  exact h₃

omit [Finite β] in
/-- Every definable map between spaces of tuples from `R` extends to a map between spaces of tuples
from `K` that is definable without parameters. -/
theorem exists_ext_fun {f : (α → R) → β → R} (hf : L.DefinableOver (univ : Set R) f) :
    ∃ g : (α → E.K) → β → E.K, E.Λ.DefinableOver (∅ : Set E.K) g ∧
      ∀ v : α → R, g (E.j ∘ v) = E.j ∘ f v := by
  have h (b : β) : ∃ g : (α → E.K) → E.K, E.Λ.DefinableOver (∅ : Set E.K) g ∧
      ∀ v : α → R, g (E.j ∘ v) = E.j (f v b) := by
    have h₁ : E.Λ.DefinableOver (∅ : Set R) fun v : α → R => f v b := by
      refine .of_graph ?_
      have h₂ : L.IsDefinableSetOver (univ : Set R) {z : α ⊕ Unit → R |
          f (fun i => z (.inl i)) b = z (.inr ())} := by
        have h₃ : L.DefinableOver (univ : Set R) fun z : α ⊕ Unit → R =>
            f (fun i => z (.inl i)) b :=
          (DefinableOver.apply b).comp (hf.comp (.pi fun i => .apply _))
        exact .eq h₃ (.apply _)
      exact DefinableOver.comp ((E.definable_iff _).2 h₂)
        (g := fun (p : (α → R) × R) => Sum.elim p.1 fun _ => p.2)
        (.sumElim .fst (.pi fun _ => .snd))
    obtain ⟨g, hg, h⟩ := E.j.exists_definableOver_comp_eq h₁
    rw [image_empty] at hg
    exact ⟨g, hg, h⟩
  choose g hg h using h
  exact ⟨fun x b => g b x, .pi hg, fun v => funext fun b => h b v⟩

/-- An element of `K` that is definable over `R` belongs to `R`. -/
theorem mem_range_of_mem_dcl {x : E.K} (hx : x ∈ E.Λ.dcl E.K E.params) : ∃ a, E.j a = x := by
  obtain ⟨v, hv⟩ := E.exists_mem (α := Unit) (P := fun y => y () = x)
    (.eq (.apply ()) (.const hx)) ⟨fun _ => x, rfl⟩
  exact ⟨v (), hv⟩

omit [Finite α] in
/-- A tuple from `R` is definable over `R`. -/
theorem definableOver_const {X : Type*} [PlotSpace E.Λ E.K X] (v : α → R) :
    E.Λ.DefinableOver E.params fun _ : X => E.j ∘ v :=
  .const_tuple fun k => (E.Λ.dcl E.K).le_closure _ ⟨v k, rfl⟩

omit [Finite β] in
/-- A map between spaces of tuples from `K` that is definable with parameters from `R` maps tuples
from `R` to tuples from `R`, and the restriction is definable in `R`. -/
theorem exists_restrict {f : (α → E.K) → β → E.K} (hf : E.Λ.DefinableOver E.params f) :
    ∃ g : (α → R) → β → R, L.DefinableOver (univ : Set R) g ∧
      ∀ v : α → R, f (E.j ∘ v) = E.j ∘ g v := by
  have h (v : α → R) (b : β) : ∃ x, E.j x = f (E.j ∘ v) b :=
    E.mem_range_of_mem_dcl (DefinableOver.mem_dcl
      ((DefinableOver.apply b).comp (hf.comp (E.definableOver_const v))))
  choose g hg using h
  refine ⟨g, .pi fun b => .of_graph ?_, fun v => funext fun b => (hg v b).symm⟩
  have h₁ : E.Λ.DefinableOver E.params fun z : α ⊕ Unit → E.K =>
      f (fun i => z (.inl i)) b = z (.inr ()) :=
    .eq ((DefinableOver.apply b).comp (hf.comp (.pi fun i => .apply _))) (.apply _)
  refine (congrArg _ (funext fun p => propext ?_)).mp ((E.definable_trace h₁).comp
    (g := fun p : (α → R) × R => Sum.elim p.1 fun _ => p.2) (.sumElim .fst (.pi fun _ => .snd)))
  change f (E.j ∘ p.1) b = E.j p.2 ↔ g p.1 b = p.2
  rw [← hg]
  exact E.j.injective.eq_iff

end SaturatedExtension

end FirstOrder.Language
