module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Definable groups, and groups with definable or finitely satisfiable generics

Let `U` be a structure. *Definable* means definable with parameters from `U`. This file has the
usual definitions for groups that are definable in `U` or in `U^eq`.

* `FirstOrder.Language.InterpGroup`: a group `Γ` together with a definable set `carrier` of tuples
  from `U` and a map `proj` of this set onto `Γ`, such that the relations `proj x = proj y` and
  `proj x * proj y = proj z` are definable. If `proj` is injective on `carrier`
  (`InterpGroup.IsDefinableGroup`), then `Γ` is a copy of a definable group: its underlying set is
  `carrier`, and the graph of its multiplication is definable. In general, `Γ` is a copy of the
  quotient of the definable set `carrier` by a definable equivalence relation, with a definable
  multiplication. These are the groups that are definable in `U^eq`.
* `InterpGroup.IsDefinable`: the definable subsets of `Γ`. They are the images of the definable
  subsets of `carrier`.
* `InterpGroup.subgroup` and `InterpGroup.quotient`: a definable subgroup of `Γ`, and the quotient
  of `Γ` by a definable normal subgroup, are given in the same way.
* `InterpGroup.GlobalType`: a complete type over `U` that contains the formula `x ∈ Γ`, given by the
  definable subsets of `Γ` that belong to it, that is, an ultrafilter on the Boolean algebra of
  these subsets.
* `InterpGroup.IsDfg` and `InterpGroup.IsFsg`: there are a global type `p` on `Γ` and a small
  elementary substructure `M₀` of `U` such that all left translates of `p` are definable over `M₀`,
  or such that all of them are finitely satisfiable in `M₀`. *Small* means that `M₀` has fewer than
  `κ` elements. In the applications `U` is `κ`-saturated.
* `InterpGroup.DefinablyAmenable`: there is a finitely additive probability measure on the definable
  subsets of `Γ` that is invariant under left translation.

The *left translate* `g p` of a type `p` by an element `g` consists of the formulas `φ(x)` such that
`φ(g x)` belongs to `p`. So a definable set `S` belongs to `g p` if and only if `(g * ·) ⁻¹' S`
belongs to `p`.

It does not matter that `M₀` need not contain the parameters that are used in the definition of `Γ`:
if a type and a structure `M₀` are as in the definition of `IsDfg` or `IsFsg`, then the same type
and every larger small elementary substructure are.
-/

@[expose] public section

universe u v w w'

open Cardinal Set

namespace FirstOrder.Language

/-- A group `Γ` that is given by a definable set `carrier` of tuples from the structure `U` and a
map `proj` of this set onto `Γ`, such that equality and multiplication are definable. If `proj` is
injective on `carrier`, this is a definable group, and in general it is a group that is definable in
`U^eq`. -/
structure InterpGroup (L : Language.{u, v}) (U : Type w) [L.Structure U] (Γ : Type w')
    [Group Γ] where
  /-- The length of the tuples that represent the elements of the group. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the group. -/
  carrier : Set (Fin n → U)
  /-- The element that is represented by a tuple. The values outside of `carrier` do not matter. -/
  proj : (Fin n → U) → Γ
  /-- Every element of the group is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The set of the representing tuples is definable. -/
  definable_carrier : (univ : Set U).Definable L carrier
  /-- It is a definable relation that two tuples represent the same element. -/
  definable_eq : (univ : Set U).Definable L {z : Fin n ⊕ Fin n → U |
    (z ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧ proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}
  /-- The multiplication is definable. -/
  definable_mul : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) * proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}

namespace InterpGroup

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {Γ : Type w'} [Group Γ]
  (D : L.InterpGroup U Γ)

/-- The group is a definable group, not only a definable group of `U^eq`: every element is
represented by a single tuple. -/
def IsDefinableGroup : Prop := InjOn D.proj D.carrier

/-- The definable subsets of the group. -/
def IsDefinable (S : Set Γ) : Prop :=
  (univ : Set U).Definable L {x | x ∈ D.carrier ∧ D.proj x ∈ S}

variable {D}

theorem IsDefinable.compl {S : Set Γ} (h : D.IsDefinable S) : D.IsDefinable Sᶜ := by
  unfold IsDefinable at *
  convert D.definable_carrier.inter h.compl using 1
  ext x
  simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  tauto

theorem IsDefinable.inter {S S' : Set Γ} (h : D.IsDefinable S) (h' : D.IsDefinable S') :
    D.IsDefinable (S ∩ S') := by
  unfold IsDefinable at *
  convert h.inter h' using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

theorem IsDefinable.union {S S' : Set Γ} (h : D.IsDefinable S) (h' : D.IsDefinable S') :
    D.IsDefinable (S ∪ S') := by
  simpa only [compl_inter, compl_compl] using (h.compl.inter h'.compl).compl

/-- Left translates of definable sets are definable. -/
theorem IsDefinable.preimage_mul_left {S : Set Γ} (hS : D.IsDefinable S) (g : Γ) :
    D.IsDefinable ((g * ·) ⁻¹' S) := by
  obtain ⟨a, ha, rfl⟩ := D.surjOn (mem_univ g)
  have hF : (univ : Set U).DefinableMap L fun z : Fin D.n ⊕ Fin D.n → U =>
      (Sum.elim (Sum.elim a (z ∘ Sum.inl)) (z ∘ Sum.inr) : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → U) := by
    rintro ((i | i) | i)
    · exact L.definableFun_const _ (mem_univ _)
    · exact DefinableFun.proj L
    · exact DefinableFun.proj L
  unfold IsDefinable at *
  convert Definable.exists_of_finite ((D.definable_mul.preimage_map hF).inter
    (hS.preimage_comp Sum.inr)) using 1
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, hy'⟩ := D.surjOn (mem_univ (D.proj a * D.proj x))
    refine ⟨y, ⟨⟨ha, hx, hy⟩, hy'.symm⟩, hy, ?_⟩
    change D.proj y ∈ S
    rw [hy']
    exact h
  · rintro ⟨y, ⟨⟨-, hx, -⟩, h⟩, -, hy⟩
    refine ⟨hx, ?_⟩
    change D.proj a * D.proj x ∈ S
    rw [show D.proj a * D.proj x = D.proj y from h]
    exact hy

variable (D)

/-- The set of all elements that are represented by a tuple in a given definable set is definable.
In particular, the sets `φ(Γ, b)` in the definition of `InterpGroup.IsDfg` below are definable. -/
theorem isDefinable_image {S : Set (Fin D.n → U)} (hS : (univ : Set U).Definable L S) :
    D.IsDefinable (D.proj '' {x | x ∈ D.carrier ∧ x ∈ S}) := by
  unfold IsDefinable
  convert Definable.exists_of_finite (D.definable_eq.inter (hS.preimage_comp Sum.inr)) using 1
  ext x
  constructor
  · rintro ⟨hx, y, ⟨hy, hyS⟩, h⟩
    exact ⟨y, ⟨⟨hx, hy⟩, h.symm⟩, hyS⟩
  · rintro ⟨y, ⟨⟨hx, hy⟩, h⟩, hyS⟩
    exact ⟨hx, y, ⟨hy, hyS⟩, h.symm⟩

/-! ### Subgroups and quotients -/

section Subgroup

variable (H : Subgroup Γ) (hH : D.IsDefinable (H : Set Γ))

open scoped Classical in
/-- A definable subgroup `H` of the group. It is represented by those tuples that represent an
element of `H`. -/
noncomputable def subgroup : L.InterpGroup U H where
  n := D.n
  carrier := {x | x ∈ D.carrier ∧ D.proj x ∈ H}
  proj x := if h : D.proj x ∈ H then ⟨D.proj x, h⟩ else 1
  surjOn := by
    rintro ⟨γ, hγ⟩ -
    obtain ⟨x, hx, rfl⟩ := D.surjOn (mem_univ γ)
    exact ⟨x, ⟨hx, hγ⟩, dite_eq_left hγ⟩
  definable_carrier := hH
  definable_eq := by
    refine (congrArg _ ?_).mp
      (D.definable_eq.inter ((hH.preimage_comp Sum.inl).inter (hH.preimage_comp Sum.inr)))
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h⟩, ⟨-, h₃⟩, -, h₄⟩
      exact ⟨⟨⟨h₁, h₃⟩, h₂, h₄⟩, by rw [dite_eq_left h₃, dite_eq_left h₄]; exact Subtype.ext h⟩
    · rintro ⟨⟨⟨h₁, h₃⟩, h₂, h₄⟩, h⟩
      rw [dite_eq_left h₃, dite_eq_left h₄] at h
      exact ⟨⟨⟨h₁, h₂⟩, congrArg Subtype.val h⟩, ⟨h₁, h₃⟩, h₂, h₄⟩
  definable_mul := by
    refine (congrArg _ ?_).mp (D.definable_mul.inter ((hH.preimage_comp (Sum.inl ∘ Sum.inl)).inter
      ((hH.preimage_comp (Sum.inl ∘ Sum.inr)).inter (hH.preimage_comp Sum.inr))))
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, h₃⟩, h⟩, ⟨-, h₄⟩, ⟨-, h₅⟩, -, h₆⟩
      exact ⟨⟨⟨h₁, h₄⟩, ⟨h₂, h₅⟩, h₃, h₆⟩, by
        rw [dite_eq_left h₄, dite_eq_left h₅, dite_eq_left h₆]; exact Subtype.ext h⟩
    · rintro ⟨⟨⟨h₁, h₄⟩, ⟨h₂, h₅⟩, h₃, h₆⟩, h⟩
      rw [dite_eq_left h₄, dite_eq_left h₅, dite_eq_left h₆] at h
      exact ⟨⟨⟨h₁, h₂, h₃⟩, congrArg Subtype.val h⟩, ⟨h₁, h₄⟩, ⟨h₂, h₅⟩, h₃, h₆⟩

variable {D H} in
/-- A tuple that represents an element of `H` represents the same element in the subgroup. -/
theorem coe_proj_subgroup {x : Fin D.n → U} (hx : D.proj x ∈ H) :
    ((D.subgroup H hH).proj x : Γ) = D.proj x := by
  rw [show (D.subgroup H hH).proj x = ⟨D.proj x, hx⟩ from dite_eq_left hx]

variable {D H} in
/-- A subset of a definable subgroup is definable in the subgroup if and only if it is definable in
the whole group. -/
theorem isDefinable_subgroup_iff {S : Set H} :
    (D.subgroup H hH).IsDefinable S ↔ D.IsDefinable (Subtype.val '' S) := by
  suffices {x | x ∈ (D.subgroup H hH).carrier ∧ (D.subgroup H hH).proj x ∈ S} =
      {x | x ∈ D.carrier ∧ D.proj x ∈ Subtype.val '' S} from iff_of_eq (congrArg _ this)
  ext x
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    exact ⟨h₁, _, h, coe_proj_subgroup hH h₂⟩
  · rintro ⟨h₁, y, hy, h⟩
    have h₂ : D.proj x ∈ H := h ▸ y.2
    have : (D.subgroup H hH).proj x = y := Subtype.ext ((coe_proj_subgroup hH h₂).trans h.symm)
    exact ⟨⟨h₁, h₂⟩, by rwa [this]⟩

variable {D H} in
include hH in
/-- It is a definable relation that two tuples represent elements of the same coset of `H`. -/
theorem definable_coset : (univ : Set U).Definable L {z : Fin D.n ⊕ Fin D.n → U |
    (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
      (D.proj (z ∘ Sum.inl) : Γ ⧸ H) = D.proj (z ∘ Sum.inr)} := by
  refine (congrArg _ ?_).mp (Definable.exists_of_finite ((D.definable_mul.preimage_comp
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr) :
      (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n)).inter
    (hH.preimage_comp Sum.inr)))
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, SetLike.mem_coe, QuotientGroup.eq]
  constructor
  · rintro ⟨w, ⟨⟨h₁, -, h₂⟩, h⟩, -, h₃⟩
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    have h' : D.proj (z ∘ Sum.inl) * D.proj w = D.proj (z ∘ Sum.inr) := h
    rw [← h', inv_mul_cancel_left]
    exact h₃
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    obtain ⟨w, hw, hw'⟩ := D.surjOn (mem_univ ((D.proj (z ∘ Sum.inl))⁻¹ * D.proj (z ∘ Sum.inr)))
    refine ⟨w, ⟨⟨h₁, hw, h₂⟩, ?_⟩, hw, ?_⟩
    · change D.proj (z ∘ Sum.inl) * D.proj w = D.proj (z ∘ Sum.inr)
      rw [hw', mul_inv_cancel_left]
    · change D.proj w ∈ H
      rwa [hw']

/-- The quotient of the group by a definable normal subgroup `H`. A coset is represented by the
tuples that represent the elements of the coset. -/
def quotient [H.Normal] : L.InterpGroup U (Γ ⧸ H) where
  n := D.n
  carrier := D.carrier
  proj x := D.proj x
  surjOn := by
    rintro γ -
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨x, hx, rfl⟩ := D.surjOn (mem_univ g)
    exact ⟨x, hx, rfl⟩
  definable_carrier := D.definable_carrier
  definable_eq := definable_coset hH
  definable_mul := by
    refine (congrArg _ ?_).mp (Definable.exists_of_finite ((D.definable_mul.preimage_comp
      (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr :
        (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → ((Fin D.n ⊕ Fin D.n) ⊕ Fin D.n) ⊕ Fin D.n)).inter
      ((definable_coset hH).preimage_comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))))
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨⟨h₁, h₂, -⟩, h⟩, ⟨-, h₃⟩, h'⟩
      refine ⟨⟨h₁, h₂, h₃⟩, ?_⟩
      have h'' : (D.proj w : Γ ⧸ H) = D.proj (z ∘ Sum.inr) := h'
      have h₀ : D.proj (z ∘ Sum.inl ∘ Sum.inl) * D.proj (z ∘ Sum.inl ∘ Sum.inr) = D.proj w := h
      rw [← h'', ← h₀, QuotientGroup.mk_mul]
    · rintro ⟨⟨h₁, h₂, h₃⟩, h⟩
      obtain ⟨w, hw, hw'⟩ := D.surjOn
        (mem_univ (D.proj (z ∘ Sum.inl ∘ Sum.inl) * D.proj (z ∘ Sum.inl ∘ Sum.inr)))
      refine ⟨w, ⟨⟨h₁, h₂, hw⟩, hw'.symm⟩, ⟨hw, h₃⟩, ?_⟩
      change (D.proj w : Γ ⧸ H) = D.proj (z ∘ Sum.inr)
      rw [hw', QuotientGroup.mk_mul, h]

variable {D H} in
/-- A subset of the quotient is definable if and only if its preimage in the group is definable. -/
theorem isDefinable_quotient_iff [H.Normal] {S : Set (Γ ⧸ H)} :
    (D.quotient H hH).IsDefinable S ↔ D.IsDefinable (QuotientGroup.mk ⁻¹' S) := Iff.rfl

end Subgroup

/-! ### Global types -/

/-- A *global type* on the group: a complete type over `U` that contains the formula `x ∈ Γ`. It is
given by the set of all definable subsets of `Γ` that belong to it. -/
structure GlobalType where
  /-- The definable sets that belong to the type. -/
  sets : Set (Set Γ)
  isDefinable : ∀ {S}, S ∈ sets → D.IsDefinable S
  empty_notMem : ∅ ∉ sets
  inter_mem : ∀ {S S'}, S ∈ sets → S' ∈ sets → S ∩ S' ∈ sets
  mem_of_superset : ∀ {S S'}, S ∈ sets → S ⊆ S' → D.IsDefinable S' → S' ∈ sets
  mem_or_compl_mem : ∀ {S}, D.IsDefinable S → S ∈ sets ∨ Sᶜ ∈ sets

/-- Every ultrafilter on the group gives a global type. In particular, there are global types. -/
def GlobalType.ofUltrafilter (F : Ultrafilter Γ) : D.GlobalType where
  sets := {S | S ∈ F ∧ D.IsDefinable S}
  isDefinable h := h.2
  empty_notMem h := F.empty_notMem h.1
  inter_mem h h' := ⟨Filter.inter_mem h.1 h'.1, h.2.inter h'.2⟩
  mem_of_superset h hS hS' := ⟨Filter.mem_of_superset h.1 hS, hS'⟩
  mem_or_compl_mem {S} hS := (F.mem_or_compl_mem S).imp (fun h => ⟨h, hS⟩) fun h => ⟨h, hS.compl⟩

instance : Nonempty D.GlobalType := ⟨.ofUltrafilter D (pure 1)⟩

variable {D} in
theorem GlobalType.notMem_of_disjoint (p : D.GlobalType) {S S' : Set Γ} (h : S ∈ p.sets)
    (hS : Disjoint S S') : S' ∉ p.sets :=
  fun h' => p.empty_notMem (hS.inter_eq ▸ p.inter_mem h h')

/-- The group is a **dfg group** (it has *definable f-generics*): there are a global type `p` on it
and a small elementary substructure `M₀` such that all left translates `g p` are definable over
`M₀`. This means that for every formula `φ(x, y)` without parameters, the set of all tuples `b` for
which the set `φ(Γ, b)` belongs to `g p` is definable with parameters from `M₀`. Here `φ(Γ, b)` is
the set of all elements of the group that are represented by a tuple that satisfies `φ(x, b)`. -/
def IsDfg (κ : Cardinal.{w}) : Prop :=
  ∃ (p : D.GlobalType) (M₀ : L.ElementarySubstructure U), #M₀ < κ ∧
    ∀ (g : Γ) (m : ℕ) (φ : L.Formula (Fin D.n ⊕ Fin m)), (M₀ : Set U).Definable L {b : Fin m → U |
      (g * ·) ⁻¹' (D.proj '' {x | x ∈ D.carrier ∧ φ.Realize (Sum.elim x b)}) ∈ p.sets}

/-- The group is an **fsg group** (it has *finitely satisfiable generics*): there are a global type
`p` on it and a small elementary substructure `M₀` such that all left translates `g p` are finitely
satisfiable in `M₀`. This means that every definable set in `g p` contains an element that is
represented by a tuple of elements of `M₀`. -/
def IsFsg (κ : Cardinal.{w}) : Prop :=
  ∃ (p : D.GlobalType) (M₀ : L.ElementarySubstructure U), #M₀ < κ ∧
    ∀ (g : Γ) (S : Set Γ), D.IsDefinable S → (g * ·) ⁻¹' S ∈ p.sets →
      ∃ x ∈ D.carrier, (∀ i, x i ∈ M₀) ∧ D.proj x ∈ S

/-- The group is **definably amenable**: there is a finitely additive probability measure on its
definable subsets that is invariant under left translation. -/
def DefinablyAmenable : Prop :=
  ∃ m : Set Γ → ℝ, m univ = 1 ∧ (∀ S, D.IsDefinable S → 0 ≤ m S) ∧
    (∀ S S', D.IsDefinable S → D.IsDefinable S' → Disjoint S S' → m (S ∪ S') = m S + m S') ∧
    ∀ (g : Γ) (S : Set Γ), D.IsDefinable S → m ((g * ·) ⁻¹' S) = m S

end InterpGroup

end FirstOrder.Language
