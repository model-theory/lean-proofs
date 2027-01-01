module

public import Formalized.Common.DefinableGroup
public import Formalized.Common.SortOver
import Formalized.Common.SortOverMap
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Interpretable groups with an explicit set of parameters

Let `U` be a structure. A group that is definable in `U^eq` is given by a definable set of tuples, a
definable equivalence relation, and a definable multiplication (`InterpGroup`, see
`Formalized.Common.DefinableGroup`). This file connects these groups with the sorts of
`Formalized.Common.SortOver`.

* `InterpGroup.IsOver`: the sets in the definition of the group are definable over a given set `A`.
* `InterpGroup.toSort`: such a group is a sort over `A`. So the calculus of definable maps can be
  used for its elements. The multiplication and the inverse are definable over `A`
  (`InterpGroup.IsOver.definableOver_mul`, `InterpGroup.IsOver.definableOver_inv`), and the
  definable subsets of the group are the definable subsets of the sort
  (`InterpGroup.isDefinable_iff`).
* `InterpGroup.IsStronglyMinimal`: the group is infinite, and in every definable family of subsets
  there is a number `k` such that each member of the family has at most `k` elements or its
  complement has at most `k` elements. This says that the sort is strongly minimal
  (`InterpGroup.isStronglyMinimal_toSort_iff`).
* `InterpGroup.DefinableHom`: an endomorphism of the group whose graph is definable. This says that
  it is a definable map of the sort (`InterpGroup.definableHom_iff`).
* `InterpGroup.congr`: if two languages have the same definable sets, then the same groups are
  interpretable.

The last part of the file has some facts about definable subgroups and definable endomorphisms.

* An infinite definable subgroup of a strongly minimal group is the whole group
  (`SortOver.IsStronglyMinimal.subgroup_eq_top`). So a strongly minimal group with infinitely many
  elements that commute with each other is commutative
  (`InterpGroup.IsStronglyMinimal.mul_comm_of_infinite`).
* A definable endomorphism is a member of a definable family of endomorphisms, and the relation
  "some member of the family maps `g` to `g'`" is definable over the parameters of the group
  (`InterpGroup.exists_family_of_monoidHom`).
-/

@[expose] public section

open Set

universe u v u' v' w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {A B : Set U} {G : Type w'} [Group G]

namespace InterpGroup

/-- The set of the tuples that represent the elements of the group, the equality of the elements,
and the multiplication are definable over `A`. -/
structure IsOver (D : L.InterpGroup U G) (A : Set U) : Prop where
  /-- The set of the representing tuples is definable over `A`. -/
  carrier : A.Definable L D.carrier
  /-- The equality of the represented elements is definable over `A`. -/
  eq : A.Definable L {z : Fin D.n ⊕ Fin D.n → U |
    (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
      D.proj (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)}
  /-- The multiplication is definable over `A`. -/
  mul : A.Definable L {z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
      z ∘ Sum.inr ∈ D.carrier) ∧
      D.proj (z ∘ Sum.inl ∘ Sum.inl) * D.proj (z ∘ Sum.inl ∘ Sum.inr) = D.proj (z ∘ Sum.inr)}

/-- Every interpretable group is definable over the whole structure. -/
theorem isOver_univ (D : L.InterpGroup U G) : D.IsOver univ :=
  ⟨D.definable_carrier, D.definable_eq, D.definable_mul⟩

namespace IsOver

variable {D : L.InterpGroup U G}

/-- A group that is definable over `A` is definable over every larger set. -/
theorem mono (hD : D.IsOver A) (h : A ⊆ B) : D.IsOver B :=
  ⟨hD.carrier.mono h, hD.eq.mono h, hD.mul.mono h⟩

/-- It is definable over `A` whether a tuple belongs to the carrier. -/
theorem definableOver_mem (hD : D.IsOver A) :
    L.DefinableOver A fun u : Fin D.n → U => u ∈ D.carrier :=
  definableOver_iff_definable.2 hD.carrier

/-- It is definable over `A` whether two tuples represent the same element. -/
theorem definableOver_proj_eq (hD : D.IsOver A) :
    L.DefinableOver A fun p : (Fin D.n → U) × (Fin D.n → U) =>
      (p.1 ∈ D.carrier ∧ p.2 ∈ D.carrier) ∧ D.proj p.1 = D.proj p.2 :=
  (definableOver_iff_definable.2 hD.eq).comp
    (g := fun p : (Fin D.n → U) × (Fin D.n → U) => Sum.elim p.1 p.2) (by fun_prop)

/-- It is definable over `A` whether an element is the product of two others. -/
theorem definableOver_proj_mul (hD : D.IsOver A) :
    L.DefinableOver A fun p : ((Fin D.n → U) × (Fin D.n → U)) × (Fin D.n → U) =>
      (p.1.1 ∈ D.carrier ∧ p.1.2 ∈ D.carrier ∧ p.2 ∈ D.carrier) ∧
        D.proj p.1.1 * D.proj p.1.2 = D.proj p.2 :=
  (definableOver_iff_definable.2 hD.mul).comp
    (g := fun p : ((Fin D.n → U) × (Fin D.n → U)) × (Fin D.n → U) =>
      Sum.elim (Sum.elim p.1.1 p.1.2) p.2) (by fun_prop)

end IsOver

open Classical in
/-- An interpretable group as a sort. The tuples outside of the carrier represent the element `1`.
-/
noncomputable def toSort (D : L.InterpGroup U G) (hD : D.IsOver A) : SortOver L A G where
  n := D.n
  proj u := if u ∈ D.carrier then D.proj u else 1
  surjective g := by
    obtain ⟨u, hu, rfl⟩ := D.surjOn (mem_univ g)
    exact ⟨u, ite_eq_left hu⟩
  definable_eq := by
    have h₁ : L.DefinableOver A fun u : Fin D.n → U => u ∈ D.carrier ∧ D.proj u = 1 := by
      have := hD.definableOver_proj_mul.comp
        (g := fun u : Fin D.n → U => ((u, u), u)) (by fun_prop)
      simpa using this
    have hc := hD.definableOver_mem
    have h : L.DefinableOver A fun z : Fin D.n ⊕ Fin D.n → U =>
        ((z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
          D.proj (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)) ∨
        ((z ∘ Sum.inl ∈ D.carrier ∧ D.proj (z ∘ Sum.inl) = 1) ∧ ¬ z ∘ Sum.inr ∈ D.carrier) ∨
        (¬ z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier ∧ D.proj (z ∘ Sum.inr) = 1) ∨
        (¬ z ∘ Sum.inl ∈ D.carrier ∧ ¬ z ∘ Sum.inr ∈ D.carrier) := by
      have hl : L.DefinableOver A fun z : Fin D.n ⊕ Fin D.n → U => z ∘ Sum.inl := by fun_prop
      have hr : L.DefinableOver A fun z : Fin D.n ⊕ Fin D.n → U => z ∘ Sum.inr := by fun_prop
      exact (hD.definableOver_proj_eq.comp (hl.prodMk hr)).or
        (((h₁.comp hl).and (hc.comp hr).not).or
          (((hc.comp hl).not.and (h₁.comp hr)).or ((hc.comp hl).not.and (hc.comp hr).not)))
    refine (congrArg (A.Definable L) ?_).mp (definableOver_iff_definable.1 h)
    ext z
    simp only [mem_ofPred_eq]
    by_cases hl : z ∘ Sum.inl ∈ D.carrier <;> by_cases hr : z ∘ Sum.inr ∈ D.carrier <;>
      simp [hl, hr, eq_comm]

/-- A tuple of the carrier represents the same element of the group and of the sort. -/
theorem toSort_proj {D : L.InterpGroup U G} (hD : D.IsOver A) {u : Fin D.n → U}
    (hu : u ∈ D.carrier) : (D.toSort hD).proj u = D.proj u := by
  classical exact ite_eq_left hu

/-- On the tuples of the carrier the projection to the sort is given by the projection to the
group. A condition on elements of the group is definable if the corresponding condition on the
tuples of the carrier is. -/
theorem IsOver.definableOver_iff {D : L.InterpGroup U G} (hD : D.IsOver A) {X : Type*}
    [PlotSpace L U X] {P : X → G → Prop} (h : A ⊆ B) :
    (letI := (D.toSort hD).plotSpace; L.DefinableOver B fun x : X × G => P x.1 x.2) ↔
      L.DefinableOver B fun x : X × (Fin D.n → U) => x.2 ∈ D.carrier ∧ P x.1 (D.proj x.2) := by
  let π := D.toSort hD
  let _ := π.plotSpace
  have hπ : L.DefinableOver B π.proj := π.definableOver_proj h
  have hc : L.DefinableOver B fun u : Fin D.n → U => u ∈ D.carrier :=
    hD.definableOver_mem.mono h
  constructor
  · intro hP
    have h₁ : L.DefinableOver B fun x : X × (Fin D.n → U) => P x.1 (π.proj x.2) :=
      hP.comp (DefinableOver.fst.prodMk (hπ.comp DefinableOver.snd))
    refine (congrArg (L.DefinableOver B) ?_).mp ((hc.comp DefinableOver.snd).and h₁)
    ext x
    exact and_congr_right fun hx => by rw [toSort_proj hD hx]
  · intro hP
    have h₁ : L.DefinableOver B fun x : X × G => ∃ u : Fin D.n → U,
        (u ∈ D.carrier ∧ P x.1 (D.proj u)) ∧ x.2 = π.proj u :=
      DefinableOver.exists_tuple ((hP.comp ((DefinableOver.fst.comp DefinableOver.fst).prodMk
        DefinableOver.snd)).and (π.definableOver_eq (DefinableOver.snd.comp DefinableOver.fst)
          (hπ.comp DefinableOver.snd)))
    refine (congrArg (L.DefinableOver B) ?_).mp h₁
    ext x
    constructor
    · rintro ⟨u, ⟨hu, hP⟩, hx⟩
      rwa [hx, toSort_proj hD hu]
    · intro hx
      obtain ⟨u, hu, hux⟩ := D.surjOn (mem_univ x.2)
      exact ⟨u, ⟨hu, by rwa [hux]⟩, by rw [toSort_proj hD hu, hux]⟩

/-- A condition on two elements of the group is definable if and only if the corresponding condition
on two tuples of the carrier is. -/
theorem IsOver.definableOver_iff₂ {D : L.InterpGroup U G} (hD : D.IsOver A) {X : Type*}
    [PlotSpace L U X] {P : X → G → G → Prop} (h : A ⊆ B) :
    (letI := (D.toSort hD).plotSpace;
      L.DefinableOver B fun x : (X × G) × G => P x.1.1 x.1.2 x.2) ↔
      L.DefinableOver B fun x : (X × (Fin D.n → U)) × (Fin D.n → U) =>
        (x.1.2 ∈ D.carrier ∧ x.2 ∈ D.carrier) ∧ P x.1.1 (D.proj x.1.2) (D.proj x.2) := by
  let _ := (D.toSort hD).plotSpace
  have h₁ := hD.definableOver_iff (X := X × G) (P := fun x g => P x.1 x.2 g) h
  have h₂ := hD.definableOver_iff (X := X × (Fin D.n → U))
    (P := fun x g => x.2 ∈ D.carrier ∧ P x.1 g (D.proj x.2)) h
  constructor
  · intro hP
    have h₃ := (h₂.1 ((h₁.1 hP).comp (g := fun x : (X × (Fin D.n → U)) × G =>
      ((x.1.1, x.2), x.1.2)) (by fun_prop))).comp
        (g := fun x : (X × (Fin D.n → U)) × (Fin D.n → U) => ((x.1.1, x.2), x.1.2)) (by fun_prop)
    simpa only [and_assoc] using h₃
  · intro hP
    have h₃ := hP.comp (g := fun x : (X × (Fin D.n → U)) × (Fin D.n → U) =>
      ((x.1.1, x.2), x.1.2)) (by fun_prop)
    refine h₁.2 ((h₂.2 ?_).comp
      (g := fun x : (X × G) × (Fin D.n → U) => ((x.1.1, x.2), x.1.2)) (by fun_prop))
    simpa only [and_assoc] using h₃

/-- The multiplication of an interpretable group is definable. -/
theorem IsOver.definableOver_mul {D : L.InterpGroup U G} (hD : D.IsOver A) :
    letI := (D.toSort hD).plotSpace
    L.DefinableOver A fun p : G × G => p.1 * p.2 := by
  let π := D.toSort hD
  let _ := π.plotSpace
  have hπ : L.DefinableOver A π.proj := π.definableOver_proj subset_rfl
  refine π.definableOver_of_graph subset_rfl ?_
  have h₁ : L.DefinableOver A fun x : (G × G) × G => ∃ u : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → U,
      ((u ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ u ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
        u ∘ Sum.inr ∈ D.carrier) ∧ D.proj (u ∘ Sum.inl ∘ Sum.inl) *
          D.proj (u ∘ Sum.inl ∘ Sum.inr) = D.proj (u ∘ Sum.inr)) ∧
        x.1.1 = π.proj (u ∘ Sum.inl ∘ Sum.inl) ∧ x.1.2 = π.proj (u ∘ Sum.inl ∘ Sum.inr) ∧
          x.2 = π.proj (u ∘ Sum.inr) := by
    refine DefinableOver.exists_tuple (((definableOver_iff_definable.2 hD.mul).comp
      DefinableOver.snd).and ((π.definableOver_eq ?_ ?_).and ((π.definableOver_eq ?_ ?_).and
        (π.definableOver_eq ?_ ?_))))
    · fun_prop
    · exact hπ.comp (by fun_prop)
    · fun_prop
    · exact hπ.comp (by fun_prop)
    · fun_prop
    · exact hπ.comp (by fun_prop)
  refine (congrArg (L.DefinableOver A) ?_).mp h₁
  ext ⟨⟨g, h⟩, k⟩
  constructor
  · rintro ⟨u, ⟨⟨h₁, h₂, h₃⟩, hm⟩, e₁, e₂, e₃⟩
    have e₁ : g = D.proj (u ∘ Sum.inl ∘ Sum.inl) := e₁.trans (toSort_proj hD h₁)
    have e₂ : h = D.proj (u ∘ Sum.inl ∘ Sum.inr) := e₂.trans (toSort_proj hD h₂)
    have e₃ : k = D.proj (u ∘ Sum.inr) := e₃.trans (toSort_proj hD h₃)
    change g * h = k
    rw [e₁, e₂, e₃, hm]
  · rintro (rfl : g * h = k)
    obtain ⟨u₁, h₁, rfl⟩ := D.surjOn (mem_univ g)
    obtain ⟨u₂, h₂, rfl⟩ := D.surjOn (mem_univ h)
    obtain ⟨u₃, h₃, e⟩ := D.surjOn (mem_univ (D.proj u₁ * D.proj u₂))
    exact ⟨Sum.elim (Sum.elim u₁ u₂) u₃, ⟨⟨h₁, h₂, h₃⟩, e.symm⟩, (toSort_proj hD h₁).symm,
      (toSort_proj hD h₂).symm, e.symm.trans (toSort_proj hD h₃).symm⟩

/-- The inverse in an interpretable group is definable. -/
theorem IsOver.definableOver_inv {D : L.InterpGroup U G} (hD : D.IsOver A) :
    letI := (D.toSort hD).plotSpace
    L.DefinableOver A fun g : G => g⁻¹ := by
  let π := D.toSort hD
  let _ := π.plotSpace
  have hm : L.DefinableOver A fun p : G × G => p.1 * p.2 := hD.definableOver_mul
  refine π.definableOver_of_graph subset_rfl ?_
  refine (congrArg (L.DefinableOver A) ?_).mp
    (π.definableOver_eq (f := fun p : G × G => p.1 * p.2 * (p.1 * p.2))
      (g := fun p => p.1 * p.2) (hm.comp (hm.prodMk hm)) hm)
  ext p
  simp [inv_eq_iff_mul_eq_one]

/-- The definable subsets of an interpretable group are the definable subsets of the sort. -/
theorem isDefinable_iff {D : L.InterpGroup U G} (hD : D.IsOver A) {S : Set G} :
    D.IsDefinable S ↔
      letI := (D.toSort hD).plotSpace; L.IsDefinableSetOver (univ : Set U) S := by
  let _ := (D.toSort hD).plotSpace
  have h₁ := hD.definableOver_iff (B := univ) (X := Fin 0 → U) (P := fun _ g => g ∈ S)
    (subset_univ A)
  constructor
  · intro h
    have h₂ : L.DefinableOver (univ : Set U) fun x : Fin D.n → U =>
      x ∈ D.carrier ∧ D.proj x ∈ S := definableOver_iff_definable.2 h
    exact (h₁.2 (h₂.comp DefinableOver.snd)).comp (DefinableOver.vecEmpty.prodMk DefinableOver.id)
  · intro h
    exact definableOver_iff_definable.1 ((h₁.1 (DefinableOver.comp h DefinableOver.snd)).comp
      (DefinableOver.vecEmpty.prodMk DefinableOver.id))

/-- Every definable family of subsets of an interpretable group is given by a definable set of
tuples. -/
theorem exists_definable_family (D : L.InterpGroup U G) (hD : D.IsOver A) {m : ℕ}
    {S : (Fin m → U) → Set G}
    (hS : letI := (D.toSort hD).plotSpace; L.DefinableOver (univ : Set U) S) :
    ∃ S' : Set (Fin D.n ⊕ Fin m → U), (univ : Set U).Definable L S' ∧
      ∀ c, D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S'} = S c := by
  let _ := (D.toSort hD).plotSpace
  refine ⟨{z | z ∘ Sum.inl ∈ D.carrier ∧ D.proj (z ∘ Sum.inl) ∈ S (z ∘ Sum.inr)}, ?_, fun c => ?_⟩
  · exact definableOver_iff_definable.1 (((hD.definableOver_iff (subset_univ A)
      (P := fun c g => g ∈ S c)).1 (DefinableOver.set_iff.1 hS)).comp
      (g := fun z : Fin D.n ⊕ Fin m → U => (z ∘ Sum.inr, z ∘ Sum.inl)) (by fun_prop))
  · ext g
    constructor
    · rintro ⟨u, ⟨-, -, h⟩, rfl⟩
      exact h
    · intro hg
      obtain ⟨u, hu, rfl⟩ := D.surjOn (mem_univ g)
      exact ⟨u, ⟨hu, hu, hg⟩, rfl⟩

/-- An interpretable group is *strongly minimal* if it is infinite, and if for every definable
family of definable subsets there is a number `k` such that every member of the family has at most
`k` elements, or its complement has at most `k` elements. -/
def IsStronglyMinimal (D : L.InterpGroup U G) : Prop :=
  Infinite G ∧ ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
    ∃ k : ℕ, ∀ c : Fin m → U,
      (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S})ᶜ.encard ≤ k

/-- An interpretable group is strongly minimal if and only if it is strongly minimal as a sort. -/
theorem isStronglyMinimal_toSort_iff (D : L.InterpGroup U G) (hD : D.IsOver A) :
    (D.toSort hD).IsStronglyMinimal ↔ D.IsStronglyMinimal := by
  let π := D.toSort hD
  let _ := π.plotSpace
  refine and_congr_right fun _ => forall_congr' fun m => ?_
  constructor
  · intro H S hS
    refine H (fun c => D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}) ?_
    refine DefinableOver.set_iff.2 ((hD.definableOver_iff (subset_univ A)
      (P := fun c g => g ∈ D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S})).2 ?_)
    have hS' : L.IsDefinableSetOver (univ : Set U) S := isDefinableSetOver_iff_definable.2 hS
    have h₁ : L.DefinableOver (univ : Set U) fun x : (Fin m → U) × (Fin D.n → U) =>
        ∃ u : Fin D.n → U, ((x.2 ∈ D.carrier ∧ u ∈ D.carrier) ∧ D.proj x.2 = D.proj u) ∧
          Sum.elim u x.1 ∈ S := by
      refine DefinableOver.exists_tuple (((hD.definableOver_proj_eq.mono (subset_univ A)).comp
        (g := fun x : ((Fin m → U) × (Fin D.n → U)) × (Fin D.n → U) => (x.1.2, x.2))
        (by fun_prop)).and ?_)
      fun_prop (disch := assumption)
    refine (congrArg (L.DefinableOver (univ : Set U)) ?_).mp h₁
    ext x
    constructor
    · rintro ⟨u, ⟨⟨hx, hu⟩, e⟩, h⟩
      exact ⟨hx, u, ⟨hu, h⟩, e.symm⟩
    · rintro ⟨hx, u, ⟨hu, h⟩, e⟩
      exact ⟨u, ⟨⟨hx, hu⟩, e.symm⟩, h⟩
  · intro H S hS
    obtain ⟨S', hS', h⟩ := D.exists_definable_family hD hS
    obtain ⟨k, hk⟩ := H S' hS'
    exact ⟨k, fun c => h c ▸ hk c⟩

/-- The endomorphism `φ` of an interpretable group has a definable graph. -/
def DefinableHom (D : L.InterpGroup U G) (φ : G →* G) : Prop :=
  (univ : Set U).Definable L {z : Fin D.n ⊕ Fin D.n → U |
    (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
      φ (D.proj (z ∘ Sum.inl)) = D.proj (z ∘ Sum.inr)}

/-- An endomorphism of an interpretable group has a definable graph if and only if it is a definable
map of the sort. -/
theorem definableHom_iff {D : L.InterpGroup U G} (hD : D.IsOver A) {φ : G →* G} :
    D.DefinableHom φ ↔
      letI := (D.toSort hD).plotSpace; L.DefinableOver (univ : Set U) φ := by
  let π := D.toSort hD
  let _ := π.plotSpace
  have h₁ := hD.definableOver_iff₂ (B := univ) (X := Fin 0 → U) (P := fun _ a b => φ a = b)
    (subset_univ A)
  constructor
  · intro h
    have h₂ := (definableOver_iff_definable.2 h).comp
      (g := fun x : ((Fin 0 → U) × (Fin D.n → U)) × (Fin D.n → U) => Sum.elim x.1.2 x.2)
      (by fun_prop)
    exact π.definableOver_of_graph (subset_univ A)
      ((h₁.2 h₂).comp (g := fun p : G × G => ((![], p.1), p.2)) (by fun_prop))
  · intro h
    exact definableOver_iff_definable.1 ((h₁.1 (π.definableOver_eq
      (h.comp (g := fun x : ((Fin 0 → U) × G) × G => x.1.2) (by fun_prop)) (by fun_prop))).comp
        (g := fun z : Fin D.n ⊕ Fin D.n → U => ((![], z ∘ Sum.inl), z ∘ Sum.inr)) (by fun_prop))

/-- If two languages have the same definable sets (with parameters), then the same groups are
interpretable. -/
def congr {Λ : Language.{u', v'}} [Λ.Structure U]
    (h : ∀ {α : Type} [Finite α] (S : Set (α → U)),
      (univ : Set U).Definable Λ S ↔ (univ : Set U).Definable L S)
    (D : Λ.InterpGroup U G) : L.InterpGroup U G where
  n := D.n
  carrier := D.carrier
  proj := D.proj
  surjOn := D.surjOn
  definable_carrier := (h _).1 D.definable_carrier
  definable_eq := (h _).1 D.definable_eq
  definable_mul := (h _).1 D.definable_mul

/-! ### Definable subgroups -/

/-- A definable subgroup of a group that is definable over `A` is definable over `A` if the set of
the tuples that represent its elements is. -/
theorem IsOver.subgroup {D : L.InterpGroup U G} (hD : D.IsOver A) {H : Subgroup G}
    (hH : D.IsDefinable (H : Set G))
    (h : A.Definable L {x | x ∈ D.carrier ∧ D.proj x ∈ (H : Set G)}) :
    (D.subgroup H hH).IsOver A := by
  have hval : ∀ {x y : Fin D.n → U} (_ : D.proj x ∈ H) (_ : D.proj y ∈ H),
      (D.subgroup H hH).proj x = (D.subgroup H hH).proj y ↔ D.proj x = D.proj y := by
    intro x y hx hy
    rw [Subtype.ext_iff, coe_proj_subgroup hH hx, coe_proj_subgroup hH hy]
  refine ⟨h, ?_, ?_⟩
  · refine (congrArg (A.Definable L) ?_).mp
      (hD.eq.inter ((h.preimage_comp Sum.inl).inter (h.preimage_comp Sum.inr)))
    ext z
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h⟩, ⟨-, h₃⟩, -, h₄⟩
      exact ⟨⟨⟨h₁, h₃⟩, h₂, h₄⟩, (hval h₃ h₄).2 h⟩
    · rintro ⟨⟨⟨h₁, h₃⟩, h₂, h₄⟩, h⟩
      exact ⟨⟨⟨h₁, h₂⟩, (hval h₃ h₄).1 h⟩, ⟨h₁, h₃⟩, h₂, h₄⟩
  · refine (congrArg (A.Definable L) ?_).mp (hD.mul.inter
      ((h.preimage_comp (Sum.inl ∘ Sum.inl)).inter
        ((h.preimage_comp (Sum.inl ∘ Sum.inr)).inter (h.preimage_comp Sum.inr))))
    ext z
    have hmul : ∀ {x y u : Fin D.n → U} (_ : D.proj x ∈ H) (_ : D.proj y ∈ H) (_ : D.proj u ∈ H),
        (D.subgroup H hH).proj x * (D.subgroup H hH).proj y = (D.subgroup H hH).proj u ↔
          D.proj x * D.proj y = D.proj u := by
      intro x y u hx hy hu
      rw [Subtype.ext_iff, Subgroup.coe_mul, coe_proj_subgroup hH hx,
        coe_proj_subgroup hH hy, coe_proj_subgroup hH hu]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, h₃⟩, h⟩, ⟨-, h₄⟩, ⟨-, h₅⟩, -, h₆⟩
      exact ⟨⟨⟨h₁, h₄⟩, ⟨h₂, h₅⟩, h₃, h₆⟩, (hmul h₄ h₅ h₆).2 h⟩
    · rintro ⟨⟨⟨h₁, h₄⟩, ⟨h₂, h₅⟩, h₃, h₆⟩, h⟩
      exact ⟨⟨⟨h₁, h₂, h₃⟩, (hmul h₄ h₅ h₆).1 h⟩, ⟨h₁, h₄⟩, ⟨h₂, h₅⟩, h₃, h₆⟩

/-- An infinite definable subgroup of a strongly minimal group is the whole group. -/
theorem _root_.FirstOrder.Language.SortOver.IsStronglyMinimal.subgroup_eq_top {π : SortOver L A G}
    (hπ : π.IsStronglyMinimal) {N : Subgroup G}
    (hN : letI := π.plotSpace; L.DefinableOver (univ : Set U) fun x => x ∈ N)
    (h : (N : Set G).Infinite) : N = ⊤ := by
  rcases hπ.eventually_or hN with h₁ | h₁
  · by_contra hne
    obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by simpa [Subgroup.eq_top_iff'] using hne
    refine (h.image (mul_right_injective g).injOn) (h₁.subset ?_)
    rintro _ ⟨x, hx, rfl⟩ h₂
    exact hg ((N.mul_mem_cancel_right hx).1 h₂)
  · exact (h (by simpa using h₁)).elim

/-- A strongly minimal group with infinitely many elements that commute with each other is
commutative. -/
theorem IsStronglyMinimal.mul_comm_of_infinite {D : L.InterpGroup U G} (hD : D.IsStronglyMinimal)
    {S : Set G} (hS : S.Infinite) (h : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) (a b : G) :
    a * b = b * a := by
  have hD' := D.isOver_univ
  have hπ := (D.isStronglyMinimal_toSort_iff hD').2 hD
  let _ := (D.toSort hD').plotSpace
  -- the elements that commute with a given element form a definable subgroup
  have key : ∀ c : G, (∀ s ∈ S, s * c = c * s) → ∀ x, x * c = c * x := fun c hc x => by
    have h₁ : ∀ y, y ∈ Subgroup.centralizer {c} ↔ y * c = c * y := fun y =>
      Subgroup.mem_centralizer_singleton_iff
    have h₂ : Subgroup.centralizer {c} = ⊤ := by
      refine hπ.subgroup_eq_top ?_ (hS.mono fun s hs => (h₁ s).2 (hc s hs))
      simp only [h₁]
      have hm := hD'.definableOver_mul
      have hc := (D.toSort hD').definableOver_const (X := G) c
      exact (D.toSort hD').definableOver_eq (hm.comp (DefinableOver.id.prodMk hc))
        (hm.comp (hc.prodMk DefinableOver.id))
    exact (h₁ x).1 (h₂ ▸ Subgroup.mem_top x)
  exact key b (fun s hs => (key s (fun t ht => h t ht s hs) b).symm) a

/-! ### Families of endomorphisms -/

open Classical in
/-- Every definable endomorphism of an interpretable group is a member of a definable family of
endomorphisms, such that the condition that `g'` is the image of `g` under some member of the family
is definable over the parameters of the group. -/
theorem exists_family_of_monoidHom {D : L.InterpGroup U G} (hD : D.IsOver A) {φ₀ : G →* G}
    (hφ₀ : D.DefinableHom φ₀) :
    ∃ (m : ℕ) (C : Set (Fin m → U)) (φ : (Fin m → U) → G →* G), (univ : Set U).Definable L C ∧
      (univ : Set U).Definable L {z : Fin m ⊕ (Fin D.n ⊕ Fin D.n) → U | z ∘ Sum.inl ∈ C ∧
        (z ∘ Sum.inr ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∘ Sum.inr ∈ D.carrier) ∧
          φ (z ∘ Sum.inl) (D.proj (z ∘ Sum.inr ∘ Sum.inl)) = D.proj (z ∘ Sum.inr ∘ Sum.inr)} ∧
      (∃ c ∈ C, φ c = φ₀) ∧
      (letI := (D.toSort hD).plotSpace;
        L.IsDefinableSetOver A {p : G × G | ∃ c ∈ C, φ c p.1 = p.2}) := by
  let π := D.toSort hD
  let _ := π.plotSpace
  have hmul : L.DefinableOver A fun p : G × G => p.1 * p.2 := hD.definableOver_mul
  have hφ : L.DefinableOver (univ : Set U) φ₀ := (definableHom_iff hD).1 hφ₀
  have hπ : ∀ {B : Set U}, A ⊆ B → L.DefinableOver B π.proj := fun hB => π.definableOver_proj hB
  -- the graph as a member of a family that is definable without parameters
  obtain ⟨m, c₀, R, -, hR, hRc⟩ := IsDefinableSetOver.exists_family (L := L)
    (S := {z : Fin D.n ⊕ Fin D.n → U | φ₀ (π.proj (z ∘ Sum.inl)) = π.proj (z ∘ Sum.inr)})
    (π.definableOver_eq (hφ.comp ((hπ (subset_univ A)).comp (by fun_prop)))
      ((hπ (subset_univ A)).comp (by fun_prop)))
  let W : (Fin m → U) → Set (G × G) := fun c => {p | ∃ z : Fin D.n ⊕ Fin D.n → U,
    (p.1 = π.proj (z ∘ Sum.inl) ∧ p.2 = π.proj (z ∘ Sum.inr)) ∧ z ∈ R c}
  have hW : L.DefinableOver A W := by
    refine DefinableOver.ofPred (DefinableOver.exists_tuple (DefinableOver.and (DefinableOver.and
      (π.definableOver_eq (by fun_prop) ((hπ subset_rfl).comp (by fun_prop)))
      (π.definableOver_eq (by fun_prop) ((hπ subset_rfl).comp (by fun_prop)))) ?_))
    exact DefinableOver.mem ((hR.mono (empty_subset A)).comp (by fun_prop)) (by fun_prop)
  have hW₀ : ∀ g g', (g, g') ∈ W c₀ ↔ φ₀ g = g' := by
    intro g g'
    constructor
    · rintro ⟨z, ⟨rfl, rfl⟩, hz⟩
      rwa [hRc] at hz
    · intro hg
      obtain ⟨u, rfl⟩ := π.surjective g
      obtain ⟨u', rfl⟩ := π.surjective g'
      exact ⟨Sum.elim u u', ⟨rfl, rfl⟩, by rw [hRc]; exact hg⟩
  -- the parameters for which the member of the family is the graph of an endomorphism
  let C : Set (Fin m → U) := {c | (∀ g, ∃ g', (g, g') ∈ W c ∧ ∀ g'', (g, g'') ∈ W c → g'' = g') ∧
    ∀ g h g' h', (g, g') ∈ W c → (h, h') ∈ W c → (g * h, g' * h') ∈ W c}
  have hC : L.DefinableOver A fun c => c ∈ C := by
    refine DefinableOver.and (π.definableOver_forall subset_rfl (π.definableOver_exists subset_rfl
      (DefinableOver.and ?_ (π.definableOver_forall subset_rfl (DefinableOver.imp ?_ ?_)))))
      (π.definableOver_forall subset_rfl (π.definableOver_forall subset_rfl
        (π.definableOver_forall subset_rfl (π.definableOver_forall subset_rfl
          (DefinableOver.imp ?_ (DefinableOver.imp ?_ ?_))))))
    · exact DefinableOver.mem (hW.comp (by fun_prop)) (by fun_prop)
    · exact DefinableOver.mem (hW.comp (by fun_prop)) (by fun_prop)
    · exact π.definableOver_eq (by fun_prop) (by fun_prop)
    · exact DefinableOver.mem (hW.comp (by fun_prop)) (by fun_prop)
    · exact DefinableOver.mem (hW.comp (by fun_prop)) (by fun_prop)
    · exact DefinableOver.mem (hW.comp (by fun_prop))
        ((hmul.comp (g := fun q : ((((Fin m → U) × G) × G) × G) × G => (q.1.1.1.2, q.1.1.2))
          (by fun_prop)).prodMk (hmul.comp (g := fun q : ((((Fin m → U) × G) × G) × G) × G =>
            (q.1.2, q.2)) (by fun_prop)))
  have hex : ∀ c ∈ C, ∃ ψ : G →* G, ∀ g g', ψ g = g' ↔ (g, g') ∈ W c := by
    rintro c ⟨h₁, h₂⟩
    choose f hf hf' using h₁
    refine ⟨MonoidHom.mk' f fun g h => (hf' _ _ (h₂ _ _ _ _ (hf g) (hf h))).symm, fun g g' => ?_⟩
    exact ⟨fun h => h ▸ hf g, fun h => (hf' _ _ h).symm⟩
  let φ : (Fin m → U) → G →* G := fun c => if h : c ∈ C then (hex c h).choose else 1
  have hφC : ∀ c ∈ C, ∀ g g', φ c g = g' ↔ (g, g') ∈ W c := fun c hc => by
    rw [show φ c = (hex c hc).choose from dite_eq_left hc]
    exact (hex c hc).choose_spec
  have hc₀ : c₀ ∈ C := by
    refine ⟨fun g => ⟨φ₀ g, (hW₀ _ _).2 rfl, fun g'' h => ((hW₀ _ _).1 h).symm⟩, ?_⟩
    intro g h g' h' hg hh
    rw [hW₀] at hg hh ⊢
    rw [map_mul, hg, hh]
  refine ⟨m, C, φ, (definableOver_iff_definable.1 hC).mono (subset_univ A), ?_,
    ⟨c₀, hc₀, MonoidHom.ext fun g => (hφC c₀ hc₀ _ _).2 ((hW₀ _ _).2 rfl)⟩, ?_⟩
  · have h₁ : L.DefinableOver A fun z : Fin m ⊕ (Fin D.n ⊕ Fin D.n) → U => z ∘ Sum.inl ∈ C ∧
        (z ∘ Sum.inr ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∘ Sum.inr ∈ D.carrier) ∧
          (π.proj (z ∘ Sum.inr ∘ Sum.inl), π.proj (z ∘ Sum.inr ∘ Sum.inr)) ∈ W (z ∘ Sum.inl) := by
      refine (hC.comp (by fun_prop)).and (((hD.definableOver_mem.comp (by fun_prop)).and
        (hD.definableOver_mem.comp (by fun_prop))).and (DefinableOver.mem (hW.comp (by fun_prop))
          (((hπ subset_rfl).comp (by fun_prop)).prodMk ((hπ subset_rfl).comp (by fun_prop)))))
    refine (congrArg ((univ : Set U).Definable L) ?_).mp
      ((definableOver_iff_definable.1 h₁).mono (subset_univ A))
    ext z
    refine and_congr_right fun hz => and_congr_right fun hz' => ?_
    have h₂ : (π.proj (z ∘ Sum.inr ∘ Sum.inl), π.proj (z ∘ Sum.inr ∘ Sum.inr)) =
        (D.proj (z ∘ Sum.inr ∘ Sum.inl), D.proj (z ∘ Sum.inr ∘ Sum.inr)) :=
      Prod.ext (toSort_proj hD hz'.1) (toSort_proj hD hz'.2)
    exact (iff_of_eq (congrArg (· ∈ W (z ∘ Sum.inl)) h₂)).trans (hφC _ hz _ _).symm
  · refine (congrArg (L.DefinableOver A) ?_).mp (DefinableOver.exists_tuple
      (P := fun (p : G × G) c => c ∈ C ∧ p ∈ W c) ((hC.comp DefinableOver.snd).and
        (DefinableOver.mem (hW.comp (by fun_prop)) (by fun_prop))))
    ext p
    exact exists_congr fun c => and_congr_right fun hc => (hφC c hc _ _).symm

end InterpGroup

end FirstOrder.Language
