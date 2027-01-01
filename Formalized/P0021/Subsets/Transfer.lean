module

public import Formalized.Common.DefinableRelations
public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0021.Subsets.FieldRelations
import Formalized.Common.ElementaryDefinable

/-!
# Fields that are interpretable in an elementary extension

Let `M₁` be an elementary extension of a structure `M`, and let `F₁` be a field that is
interpretable in `M₁` such that all equations `x * x + x = a` have a solution in `F₁`. This is true
for every algebraically closed field. We prove that there is a field with the same property that is
interpretable in `M` (`P0021.exists_interpRing_of_elementary`). It is infinite
(`P0021.infinite_of_exists_mul_self_add_self`).

Proof. The equality, the addition and the multiplication of `F₁` are given by three relations
between tuples from `M₁`. They are members of families of relations that are definable without
parameters. The condition on the parameters that the members of the families define a field with
this property is definable without parameters (`P0021.definableOver_isFieldRel`). So there are
parameters in `M` with this property. The restrictions of the three relations to `M` also satisfy
the conditions, because a nonempty set of tuples that is definable over `M` has a point in `M`
(`P0021.IsFieldRel.restrict`).

We also show that a ring that is interpretable in `M` for the language of all relations of `M` that
are definable with parameters is interpretable for the given language
(`P0021.nonempty_interpRing_of_definableRel`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w w' w''

namespace P0021

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {M₁ : Type w'} [L.Structure M₁]

/-- For definable families of relations it is a definable condition that they define a field. -/
theorem definableOver_isFieldRel {X : Type*} [PlotSpace L M X] {B : Set M} {n : ℕ}
    {E : X → Set (Fin n ⊕ Fin n → M)} {A P : X → Set ((Fin n ⊕ Fin n) ⊕ Fin n → M)}
    (hE : L.DefinableOver B E) (hA : L.DefinableOver B A) (hP : L.DefinableOver B P) :
    L.DefinableOver B fun w => IsFieldRel (fun x y => Sum.elim x y ∈ E w)
      (fun x y z => Sum.elim (Sum.elim x y) z ∈ A w)
      fun x y z => Sum.elim (Sum.elim x y) z ∈ P w := by
  simp only [isFieldRel_iff, isOpRel_iff]
  fun_prop

/-- The relations of a field that is interpretable in `M`, in which every equation `x * x + x = a`
has a solution, satisfy the conditions. -/
theorem _root_.Trichotomy.InterpRing.isFieldRel {F : Type*} [Field F]
    (D : Trichotomy.InterpRing L M F) (hF : ∀ a : F, ∃ x, x * x + x = a) :
    IsFieldRel (fun x y : Fin D.n → M => (x ∈ D.carrier ∧ y ∈ D.carrier) ∧ D.proj x = D.proj y)
      (fun x y z => (x ∈ D.carrier ∧ y ∈ D.carrier ∧ z ∈ D.carrier) ∧
        D.proj x + D.proj y = D.proj z)
      fun x y z => (x ∈ D.carrier ∧ y ∈ D.carrier ∧ z ∈ D.carrier) ∧
        D.proj x * D.proj y = D.proj z := by
  have hs (a : F) : ∃ x ∈ D.carrier, D.proj x = a := D.surjOn (mem_univ a)
  have hop (f : F → F → F) :
      IsOpRel (fun x y : Fin D.n → M => (x ∈ D.carrier ∧ y ∈ D.carrier) ∧ D.proj x = D.proj y)
        fun x y z => (x ∈ D.carrier ∧ y ∈ D.carrier ∧ z ∈ D.carrier) ∧
          f (D.proj x) (D.proj y) = D.proj z := by
    refine ⟨fun x y z h => ⟨⟨⟨h.1.1, h.1.1⟩, rfl⟩, ⟨⟨h.1.2.1, h.1.2.1⟩, rfl⟩, ⟨h.1.2.2, h.1.2.2⟩,
      rfl⟩, fun x y hx hy => ?_, fun x y z x' y' z' h h' hx hy => ⟨⟨h.1.2.2, h'.1.2.2⟩, ?_⟩,
      fun x y z z' h hz => ⟨⟨h.1.1, h.1.2.1, hz.1.2⟩, h.2.trans hz.2⟩⟩
    · obtain ⟨z, hz, hz'⟩ := hs (f (D.proj x) (D.proj y))
      exact ⟨z, ⟨hx.1.1, hy.1.1, hz⟩, hz'.symm⟩
    · rw [← h.2, ← h'.2, hx.2, hy.2]
  refine ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩, fun x y z h h' => ⟨⟨h.1.1, h'.1.2⟩, h.2.trans h'.2⟩,
    hop (· + ·), hop (· * ·), fun x y z r s t h₁ h₂ h₃ => ⟨⟨h₁.1.1, h₃.1.2.2, h₂.1.2.2⟩, ?_⟩,
    fun x y z r s t h₁ h₂ h₃ => ⟨⟨h₁.1.1, h₃.1.2.2, h₂.1.2.2⟩, ?_⟩,
    fun x y z h => ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, (mul_comm _ _).trans h.2⟩,
    fun x y z r s t s' h₁ h₂ h₃ h₄ => ⟨⟨h₃.1.2.2, h₄.1.2.2, h₂.1.2.2⟩, ?_⟩, ?_, fun a ha => ?_⟩
  · rw [← h₂.2, ← h₁.2, ← h₃.2, add_assoc]
  · rw [← h₂.2, ← h₁.2, ← h₃.2, mul_assoc]
  · rw [← h₂.2, ← h₁.2, ← h₃.2, ← h₄.2, mul_add]
  · obtain ⟨o, ho, ho'⟩ := hs 0
    obtain ⟨e, he, he'⟩ := hs 1
    refine ⟨o, e, ⟨⟨⟨he, he⟩, rfl⟩, fun h => ?_⟩, fun x hx => ⟨⟨ho, hx.1⟩, by rw [ho', zero_add]⟩,
      fun x hx => ?_, fun x hx => ⟨⟨he, hx.1⟩, by rw [he', one_mul]⟩, fun x hx hx' => ?_⟩
    · exact zero_ne_one (ho'.symm.trans (h.2.trans he'))
    · obtain ⟨y, hy, hy'⟩ := hs (-D.proj x)
      exact ⟨y, ⟨hy, hx.1.1, ho⟩, by rw [hy', ho', neg_add_cancel]⟩
    · obtain ⟨y, hy, hy'⟩ := hs (D.proj x)⁻¹
      refine ⟨y, ⟨hx.1.1, hy, he⟩, ?_⟩
      rw [hy', he', mul_inv_cancel₀ fun h => hx' ⟨⟨hx.1.1, ho⟩, h.trans ho'.symm⟩]
  · obtain ⟨b, hb⟩ := hF (D.proj a)
    obtain ⟨x, hx, rfl⟩ := hs b
    obtain ⟨s, hs, hs'⟩ := hs (D.proj x * D.proj x)
    exact ⟨x, s, ⟨⟨hx, hx, hs⟩, hs'.symm⟩, ⟨hs, hx, ha.1.1⟩, by rw [hs', hb]⟩

/-- If three relations on the tuples from `M₁` that are definable over the elementary substructure
`M` satisfy the conditions, then their restrictions to `M` do. -/
theorem IsFieldRel.restrict (j : M ↪ₑ[L] M₁) {n : ℕ} {E : Set (Fin n ⊕ Fin n → M₁)}
    {A P : Set ((Fin n ⊕ Fin n) ⊕ Fin n → M₁)} (hE : L.IsDefinableSetOver (range j) E)
    (hA : L.IsDefinableSetOver (range j) A) (hP : L.IsDefinableSetOver (range j) P)
    (h : IsFieldRel (fun x y => Sum.elim x y ∈ E) (fun x y z => Sum.elim (Sum.elim x y) z ∈ A)
      fun x y z => Sum.elim (Sum.elim x y) z ∈ P) :
    IsFieldRel (fun x y : Fin n → M => Sum.elim (j ∘ x) (j ∘ y) ∈ E)
      (fun x y z => Sum.elim (Sum.elim (j ∘ x) (j ∘ y)) (j ∘ z) ∈ A)
      fun x y z => Sum.elim (Sum.elim (j ∘ x) (j ∘ y)) (j ∘ z) ∈ P := by
  have hj (x : Fin n → M) (i : Fin n) : (j ∘ x) i ∈ L.dcl M₁ (range j) :=
    (L.dcl M₁).le_closure _ (mem_range_self _)
  have hop {A : Set ((Fin n ⊕ Fin n) ⊕ Fin n → M₁)} (hA : L.IsDefinableSetOver (range j) A)
      (h : IsOpRel (fun x y => Sum.elim x y ∈ E) fun x y z => Sum.elim (Sum.elim x y) z ∈ A) :
      IsOpRel (fun x y : Fin n → M => Sum.elim (j ∘ x) (j ∘ y) ∈ E)
        fun x y z => Sum.elim (Sum.elim (j ∘ x) (j ∘ y)) (j ∘ z) ∈ A := by
    refine ⟨fun x y z => h.mem _ _ _, fun x y hx hy => ?_,
      fun x y z x' y' z' => h.unique _ _ _ _ _ _, fun x y z z' => h.congr _ _ _ _⟩
    exact j.exists_comp_mem (S := {z | Sum.elim (Sum.elim (j ∘ x) (j ∘ y)) z ∈ A})
      (DefinableOver.comp hA (g := fun z => Sum.elim (Sum.elim (j ∘ x) (j ∘ y)) z)
        (.sumElim (.sumElim (.const_tuple (hj x)) (.const_tuple (hj y))) .id)) (h.total _ _ hx hy)
  refine ⟨fun x y => h.symm _ _, fun x y z => h.trans _ _ _, hop hA h.add, hop hP h.mul,
    fun x y z r s t => h.add_assoc _ _ _ _ _ _, fun x y z r s t => h.mul_assoc _ _ _ _ _ _,
    fun x y z => h.mul_comm _ _ _, fun x y z r s t s' => h.left_distrib _ _ _ _ _ _ _, ?_,
    fun a ha => ?_⟩
  · obtain ⟨o, e, h₁⟩ := h.exists_zero_one
    have hd : L.IsDefinableSetOver (range j) {p : Fin n ⊕ Fin n → M₁ |
        (Sum.elim (p ∘ Sum.inr) (p ∘ Sum.inr) ∈ E ∧ Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr) ∉ E) ∧
        (∀ x : Fin n → M₁, Sum.elim x x ∈ E → Sum.elim (Sum.elim (p ∘ Sum.inl) x) x ∈ A) ∧
        (∀ x : Fin n → M₁, Sum.elim x x ∈ E → ∃ y : Fin n → M₁,
          Sum.elim (Sum.elim y x) (p ∘ Sum.inl) ∈ A) ∧
        (∀ x : Fin n → M₁, Sum.elim x x ∈ E → Sum.elim (Sum.elim (p ∘ Sum.inr) x) x ∈ P) ∧
        ∀ x : Fin n → M₁, Sum.elim x x ∈ E → Sum.elim x (p ∘ Sum.inl) ∉ E →
          ∃ y : Fin n → M₁, Sum.elim (Sum.elim x y) (p ∘ Sum.inr) ∈ P} := by
      change L.DefinableOver (range j) fun p : Fin n ⊕ Fin n → M₁ => _ ∧ _
      fun_prop (disch := assumption)
    obtain ⟨q, h₂, h₃, h₄, h₅, h₆⟩ := j.exists_comp_mem hd ⟨Sum.elim o e, by simpa using h₁⟩
    refine ⟨q ∘ Sum.inl, q ∘ Sum.inr, h₂, fun x hx => h₃ _ hx, fun x hx => ?_, fun x hx => h₅ _ hx,
      fun x hx hx' => ?_⟩
    · exact j.exists_comp_mem (S := {y | Sum.elim (Sum.elim y (j ∘ x)) (j ∘ q ∘ Sum.inl) ∈ A})
        (DefinableOver.comp hA (g := fun y => Sum.elim (Sum.elim y (j ∘ x)) (j ∘ q ∘ Sum.inl))
          (.sumElim (.sumElim .id (.const_tuple (hj x))) (.const_tuple (hj _)))) (h₄ _ hx)
    · exact j.exists_comp_mem (S := {y | Sum.elim (Sum.elim (j ∘ x) y) (j ∘ q ∘ Sum.inr) ∈ P})
        (DefinableOver.comp hP (g := fun y => Sum.elim (Sum.elim (j ∘ x) y) (j ∘ q ∘ Sum.inr))
          (.sumElim (.sumElim (.const_tuple (hj x)) .id) (.const_tuple (hj _)))) (h₆ _ hx hx')
  · obtain ⟨x, s, h₁, h₂⟩ := h.exists_root _ ha
    obtain ⟨q, h₃, h₄⟩ := j.exists_comp_mem (S := {p : Fin n ⊕ Fin n → M₁ |
      Sum.elim (Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inl)) (p ∘ Sum.inr) ∈ P ∧
        Sum.elim (Sum.elim (p ∘ Sum.inr) (p ∘ Sum.inl)) (j ∘ a) ∈ A})
      (.and (DefinableOver.comp hP (g := fun p : Fin n ⊕ Fin n → M₁ =>
          Sum.elim (Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inl)) (p ∘ Sum.inr)) (by fun_prop))
        (DefinableOver.comp hA (g := fun p : Fin n ⊕ Fin n → M₁ =>
          Sum.elim (Sum.elim (p ∘ Sum.inr) (p ∘ Sum.inl)) (j ∘ a))
            (.sumElim (by fun_prop) (.const_tuple (hj a))))) ⟨Sum.elim x s, by simpa using ⟨h₁, h₂⟩⟩
    exact ⟨q ∘ Sum.inl, q ∘ Sum.inr, h₃, h₄⟩

/-- **Fields in elementary extensions.** If a field `F₁` in which all equations `x * x + x = a` have
a solution is interpretable in an elementary extension of `M`, then a field with this property is
interpretable in `M`. -/
theorem exists_interpRing_of_elementary (j : M ↪ₑ[L] M₁) {F₁ : Type w''} [Field F₁]
    (hF₁ : ∀ a : F₁, ∃ x, x * x + x = a) (D : Trichotomy.InterpRing L M₁ F₁) :
    ∃ (F : Type w) (_ : Field F), (∀ a : F, ∃ x, x * x + x = a) ∧
      Nonempty (Trichotomy.InterpRing L M F) := by
  -- the three relations are members of families that are definable without parameters
  obtain ⟨s₁, c₁, E, -, hE, hEc⟩ :=
    (isDefinableSetOver_iff_definable.2 D.definable_eq).exists_family
  obtain ⟨s₂, c₂, A, -, hA, hAc⟩ :=
    (isDefinableSetOver_iff_definable.2 D.definable_add).exists_family
  obtain ⟨s₃, c₃, P, -, hP, hPc⟩ :=
    (isDefinableSetOver_iff_definable.2 D.definable_mul).exists_family
  have hW : L.IsDefinableSetOver (∅ : Set M₁) {w : Fin s₁ ⊕ (Fin s₂ ⊕ Fin s₃) → M₁ |
      IsFieldRel (fun x y => Sum.elim x y ∈ E fun i => w (.inl i))
        (fun x y z => Sum.elim (Sum.elim x y) z ∈ A fun i => w (.inr (.inl i)))
        fun x y z => Sum.elim (Sum.elim x y) z ∈ P fun i => w (.inr (.inr i))} :=
    definableOver_isFieldRel (hE.comp (by fun_prop)) (hA.comp (by fun_prop))
      (hP.comp (by fun_prop))
  -- the parameters can be chosen in `M`
  obtain ⟨w, hw⟩ := j.exists_comp_mem (hW.mono (empty_subset _))
    ⟨Sum.elim c₁ (Sum.elim c₂ c₃), by
      change IsFieldRel (fun x y => Sum.elim x y ∈ E c₁)
        (fun x y z => Sum.elim (Sum.elim x y) z ∈ A c₂)
        fun x y z => Sum.elim (Sum.elim x y) z ∈ P c₃
      rw [hEc, hAc, hPc]
      exact D.isFieldRel hF₁⟩
  have hj {s : ℕ} (e : Fin s → Fin s₁ ⊕ (Fin s₂ ⊕ Fin s₃)) (i : Fin s) :
      (j ∘ w) (e i) ∈ L.dcl M₁ (j '' univ) :=
    (L.dcl M₁).le_closure _ ⟨_, mem_univ _, rfl⟩
  have hE' : L.IsDefinableSetOver (j '' univ) (E fun i => (j ∘ w) (.inl i)) :=
    (hE.mono (empty_subset _)).isDefinableSetOver (.const_tuple (hj Sum.inl))
  have hA' : L.IsDefinableSetOver (j '' univ) (A fun i => (j ∘ w) (.inr (.inl i))) :=
    (hA.mono (empty_subset _)).isDefinableSetOver (.const_tuple (hj fun i => .inr (.inl i)))
  have hP' : L.IsDefinableSetOver (j '' univ) (P fun i => (j ∘ w) (.inr (.inr i))) :=
    (hP.mono (empty_subset _)).isDefinableSetOver (.const_tuple (hj fun i => .inr (.inr i)))
  have hr : j '' univ = range j := image_univ
  -- the restrictions to `M` define a field
  obtain ⟨F, _, π, h₁, h₂, h₃, h₄, h₅⟩ := (IsFieldRel.restrict j (hr ▸ hE') (hr ▸ hA') (hr ▸ hP')
    hw).exists_field
  have hsum {α β : Type} (z : α ⊕ β → M) :
      Sum.elim (j ∘ z ∘ Sum.inl) (j ∘ z ∘ Sum.inr) = j ∘ z := by
    ext i
    rcases i with i | i <;> rfl
  refine ⟨F, _, h₅, ⟨{
    n := D.n
    carrier := {x | Sum.elim (j ∘ x) (j ∘ x) ∈ E fun i => (j ∘ w) (.inl i)}
    proj := π
    surjOn := fun a _ => h₁ a
    definable_carrier := ?_
    definable_eq := ?_
    definable_add := ?_
    definable_mul := ?_ }⟩⟩
  · refine isDefinableSetOver_iff_definable.1 ((congrArg (L.DefinableOver _) (funext fun x =>
      propext (iff_of_eq (congrArg (· ∈ E _) ?_)))).mp (DefinableOver.comp
        (j.isDefinableSetOver_comp hE') (g := fun x : Fin D.n → M => Sum.elim x x) (by fun_prop)))
    exact Sum.comp_elim _ _ _
  · refine isDefinableSetOver_iff_definable.1 ((congrArg (L.DefinableOver _) (funext fun z =>
      propext ?_)).mp (j.isDefinableSetOver_comp hE'))
    refine Iff.trans ?_ (h₂ (z ∘ Sum.inl) (z ∘ Sum.inr))
    rw [hsum]
    rfl
  · refine isDefinableSetOver_iff_definable.1 ((congrArg (L.DefinableOver _) (funext fun z =>
      propext ?_)).mp (j.isDefinableSetOver_comp hA'))
    refine Iff.trans ?_ (h₃ (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))
    have h₆ : Sum.elim (j ∘ z ∘ Sum.inl ∘ Sum.inl) (j ∘ z ∘ Sum.inl ∘ Sum.inr) =
        j ∘ z ∘ Sum.inl := hsum (z ∘ Sum.inl)
    rw [h₆, hsum]
    rfl
  · refine isDefinableSetOver_iff_definable.1 ((congrArg (L.DefinableOver _) (funext fun z =>
      propext ?_)).mp (j.isDefinableSetOver_comp hP'))
    refine Iff.trans ?_ (h₄ (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))
    have h₆ : Sum.elim (j ∘ z ∘ Sum.inl ∘ Sum.inl) (j ∘ z ∘ Sum.inl ∘ Sum.inr) =
        j ∘ z ∘ Sum.inl := hsum (z ∘ Sum.inl)
    rw [h₆, hsum]
    rfl

/-- A ring that is interpretable in `M` for the language of all definable relations of `M` is
interpretable for the given language. -/
theorem nonempty_interpRing_of_definableRel {F : Type w'} [Ring F]
    (D : Trichotomy.InterpRing (definableRel L M) M F) :
    Nonempty (Trichotomy.InterpRing L M F) := by
  have h {α : Type} [Finite α] {S : Set (α → M)}
      (hS : (univ : Set M).Definable (definableRel L M) S) : (univ : Set M).Definable L S := by
    obtain ⟨s, c, R, -, hR, rfl⟩ := (isDefinableSetOver_iff_definable.2 hS).exists_family
    have h₁ : L.IsDefinableSetOver (univ : Set M) {z : Fin s ⊕ α → M |
        z ∘ Sum.inr ∈ R (z ∘ Sum.inl)} :=
      isDefinableSetOver_definableRel_iff.1 (DefinableOver.mem
        (E := fun z : Fin s ⊕ α → M => R (z ∘ Sum.inl)) (f := fun z => z ∘ Sum.inr)
        (hR.comp (by fun_prop)) (by fun_prop))
    refine isDefinableSetOver_iff_definable.1 (DefinableOver.comp h₁
      (g := fun x : α → M => Sum.elim c x) (.sumElim (.const_tuple fun i =>
        (L.dcl M).le_closure _ (mem_univ (c i))) .id))
  exact ⟨⟨D.n, D.carrier, D.proj, D.surjOn, h D.definable_carrier, h D.definable_eq,
    h D.definable_add, h D.definable_mul⟩⟩

end P0021
