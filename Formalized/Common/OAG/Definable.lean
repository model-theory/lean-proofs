module

public import Formalized.Common.DefinableMap
public import Formalized.Vendor.TauCeti.ModelTheory.Algebra.OrderedGroup.Language
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

/-!
# Definable sets in ordered abelian groups

We regard an ordered abelian group `N`, written additively, as a structure in the language of
ordered groups (`OAG.addStructure`). The language is written multiplicatively, but this makes no
difference. The group operations, the absolute value, and the order are definable. These facts are
added to the calculus of `Formalized.Common.DefinableMap`, so that `fun_prop` can prove that
conditions like `∃ t, |g + 3 • t| ≤ 3 • |x|` are definable.

A set is called type-definable here if it is the intersection of countably many definable sets
(`OAG.IsTypeDef`).
-/

@[expose] public section

namespace OAG

open FirstOrder FirstOrder.Language TauCeti

/-- An ordered abelian group, written additively, as a structure in the language of ordered
groups. -/
@[instance_reducible]
def addStructure (N : Type*) [AddGroup N] [LE N] : orderedGroup.Structure N :=
  orderedGroupStructure (Multiplicative N)

attribute [local instance] addStructure

variable {N : Type*} [AddCommGroup N] [LinearOrder N]

instance orderedStructure_addStructure : orderedGroup.OrderedStructure N :=
  orderedStructure_orderedGroupStructure (Γ := Multiplicative N)

theorem funMap_zero (v : Fin 0 → N) :
    Structure.funMap (L := orderedGroup) (M := N) (Sum.inl Group.oneFunc) v = 0 :=
  (congrFun (orderedGroupStructure_funMap (Γ := Multiplicative N) Group.oneFunc) v).trans
    (Group.funMap_one (G := Multiplicative N) v)

theorem funMap_neg (v : Fin 1 → N) :
    Structure.funMap (L := orderedGroup) (M := N) (Sum.inl Group.invFunc) v = -v 0 :=
  (congrFun (orderedGroupStructure_funMap (Γ := Multiplicative N) Group.invFunc) v).trans
    (Group.funMap_inv (G := Multiplicative N) v)

theorem funMap_add (v : Fin 2 → N) :
    Structure.funMap (L := orderedGroup) (M := N) (Sum.inl Group.mulFunc) v = v 0 + v 1 :=
  (congrFun (orderedGroupStructure_funMap (Γ := Multiplicative N) Group.mulFunc) v).trans
    (Group.funMap_mul (G := Multiplicative N) v)

variable {X : Type*} [DefinableSpace orderedGroup N X] {f g : X → N}

@[fun_prop]
theorem definableMap_add (hf : orderedGroup.DefinableMap N f) (hg : orderedGroup.DefinableMap N g) :
    orderedGroup.DefinableMap N fun x => f x + g x := by
  have h : orderedGroup.DefinableMap N fun x : Fin 2 → N => x 0 + x 1 := by
    simp only [← funMap_add]
    exact fun ι _ p hp => Set.DefinableFun.comp hp (.of_empty (.fun_symbol _))
  exact h.comp (g := fun x => ![f x, g x]) (by fun_prop)

@[fun_prop]
theorem definableMap_neg (hf : orderedGroup.DefinableMap N f) :
    orderedGroup.DefinableMap N fun x => -f x := by
  have h : orderedGroup.DefinableMap N fun x : Fin 1 → N => -x 0 := by
    simp only [← funMap_neg]
    exact fun ι _ p hp => Set.DefinableFun.comp hp (.of_empty (.fun_symbol _))
  exact h.comp (g := fun x => ![f x]) (by fun_prop)

@[fun_prop]
theorem definableMap_sub (hf : orderedGroup.DefinableMap N f) (hg : orderedGroup.DefinableMap N g) :
    orderedGroup.DefinableMap N fun x => f x - g x := by
  simp only [sub_eq_add_neg]
  fun_prop

@[fun_prop]
theorem definableMap_nsmul (n : ℕ) (hf : orderedGroup.DefinableMap N f) :
    orderedGroup.DefinableMap N fun x => n • f x := by
  induction n with
  | zero => simpa using DefinableMap.const 0
  | succ n ih =>
    simp only [succ_nsmul]
    fun_prop

@[fun_prop]
theorem definableMap_abs [IsOrderedAddMonoid N] (hf : orderedGroup.DefinableMap N f) :
    orderedGroup.DefinableMap N fun x => |f x| := by
  refine DefinableMap.of_graph ?_
  have (p : X × N) : |f p.1| = p.2 ↔ (0 ≤ f p.1 ∧ f p.1 = p.2) ∨ (f p.1 ≤ 0 ∧ -f p.1 = p.2) := by
    rcases le_total 0 (f p.1) with h | h
    · rw [abs_of_nonneg h]
      constructor
      · exact fun h' => Or.inl ⟨h, h'⟩
      · rintro (h' | ⟨h', h''⟩)
        · exact h'.2
        · rw [← h'', le_antisymm h' h, neg_zero]
    · rw [abs_of_nonpos h]
      constructor
      · exact fun h' => Or.inr ⟨h, h'⟩
      · rintro (⟨h', h''⟩ | h')
        · rw [← h'', le_antisymm h h', neg_zero]
        · exact h'.2
  simp only [this]
  fun_prop

/-- A subset of `N` is **type-definable** if it is the intersection of countably many definable
sets. -/
def IsTypeDef (s : Set N) : Prop :=
  ∃ S : Set (Set N), S.Countable ∧ (∀ t ∈ S, orderedGroup.IsDefinableSet N t) ∧
    ∀ x, x ∈ s ↔ ∀ t ∈ S, x ∈ t

theorem IsTypeDef.of_isDefinableSet {s : Set N} (h : orderedGroup.IsDefinableSet N s) :
    IsTypeDef s :=
  ⟨{s}, Set.countable_singleton s, by simpa using h, by simp⟩

/-- A definable condition defines a type-definable set. -/
theorem IsTypeDef.of_definableMap {P : N → Prop} (h : orderedGroup.DefinableMap N P) :
    IsTypeDef {x | P x} := .of_isDefinableSet h

theorem IsTypeDef.iInter {I : Type*} [Countable I] {s : I → Set N} (h : ∀ i, IsTypeDef (s i)) :
    IsTypeDef {x | ∀ i, x ∈ s i} := by
  choose S hS hdef hs using h
  refine ⟨⋃ i, S i, Set.countable_iUnion hS, fun t ht => ?_, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact hdef i t hi
  · simp only [Set.mem_ofPred_eq, Set.mem_iUnion, forall_exists_index, hs]
    exact forall_comm

theorem IsTypeDef.preimage {s : Set N} (h : IsTypeDef s) {f : N → N}
    (hf : orderedGroup.DefinableMap N f) : IsTypeDef {x | f x ∈ s} := by
  obtain ⟨S, hS, hdef, hs⟩ := h
  refine ⟨(fun t => f ⁻¹' t) '' S, hS.image _, ?_, fun x => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact DefinableMap.comp (f := fun x => x ∈ t) (hdef t ht) hf
  · rw [Set.mem_ofPred_eq, hs]
    simp

end OAG
