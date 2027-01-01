module

public import Formalized.Common.GenericallyStable.Basic
public import Mathlib.Data.Finset.Max

/-!
# Morley sequences of generically stable types are independent sets

Let `p` be a global type that is generically stable over a set `A`. A family `a` of tuples,
indexed by a linear order, is a Morley sequence of `p` over `A` if every member realizes `p` over
`A` and the earlier members. We show that the order does not matter: every member realizes `p`
over `A` and any finitely many other members
(`FirstOrder.Language.GlobalType.IsMorleyOn.realizes_finset`). So every injective sequence of
members is again a Morley sequence (`FirstOrder.Language.GlobalType.IsMorleyOn.comp_injective`).
This is the total indiscernibility of Morley sequences of generically stable types (P. Simon,
*A guide to NIP theories*, Theorem 2.29).
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁}
  {p : L.GlobalType U α} {A B : Set U}

theorem IsDefinableOver.mono (h : p.IsDefinableOver A) (hAB : A ⊆ B) : p.IsDefinableOver B :=
  fun n φ => by
    obtain ⟨m, ψ, c, hc, hψ⟩ := h n φ
    exact ⟨m, ψ, c, fun i => hAB (hc i), hψ⟩

theorem IsFinitelySatisfiableIn.mono (h : p.IsFinitelySatisfiableIn A) (hAB : A ⊆ B) :
    p.IsFinitelySatisfiableIn B := fun s hs => by
  obtain ⟨a, ha, hs'⟩ := h s hs
  exact ⟨a, fun k => hAB (ha k), hs'⟩

theorem IsGenericallyStableOver.mono (h : p.IsGenericallyStableOver A) (hAB : A ⊆ B) :
    p.IsGenericallyStableOver B :=
  ⟨h.1.mono hAB, h.2.mono hAB⟩

variable (p) in
/-- The family `a`, indexed by a linear order, is a **Morley sequence** of the global type `p` over
the set `A`: every member realizes the restriction of `p` to `A` and the entries of the earlier
members. -/
def IsMorleyOn (A : Set U) {ι : Type*} [LinearOrder ι] (a : ι → α → U) : Prop :=
  ∀ i, p.Realizes (A ∪ {x | ∃ j < i, ∃ k, x = a j k}) (a i)

theorem isMorleyOn_nat_iff {a : ℕ → α → U} : p.IsMorleyOn A a ↔ p.IsMorleySequence A a :=
  Iff.rfl

variable {ι : Type*} [LinearOrder ι] {a : ι → α → U}

/-- **The order does not matter.** In a Morley sequence of a generically stable type every member
realizes the type over `A` and any finitely many other members. -/
theorem IsMorleyOn.realizes_finset [Finite α] (hp : p.IsGenericallyStableOver A)
    (ha : p.IsMorleyOn A a) (F : Finset ι) :
    ∀ j ∉ F, p.Realizes (A ∪ {x | ∃ i ∈ F, ∃ k, x = a i k}) (a j) := by
  classical
  induction F using Finset.induction_on_max with
  | empty =>
    intro j _
    exact (ha j).mono (Set.union_subset_union_right _ fun x hx => by simp at hx)
  | insert m F hm ih =>
    intro j hj
    have hjm : j ≠ m := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    have hjF : j ∉ F := fun h => hj (Finset.mem_insert_of_mem h)
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · -- `j < m`: exchange `a j` and `a m`
      have h1 := ih j hjF
      have h2 : p.Realizes ((A ∪ {x | ∃ i ∈ F, ∃ k, x = a i k}) ∪ Set.range (a j)) (a m) := by
        refine (ha m).mono (Set.union_subset (Set.union_subset_union_right _ ?_) ?_)
        · rintro x ⟨i, hi, k, rfl⟩
          exact ⟨i, hm i hi, k, rfl⟩
        · rintro x ⟨k, rfl⟩
          exact Or.inr ⟨j, hlt, k, rfl⟩
      have hA' : A ⊆ A ∪ {x | ∃ i ∈ F, ∃ k, x = a i k} := Set.subset_union_left
      have h3 := (hp.1.mono hA').realizes_union_range (hp.2.mono hA') h1 h2
      refine h3.mono ?_
      rintro x (hx | ⟨i, hi, k, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inr ⟨k, rfl⟩
        · exact Or.inl (Or.inr ⟨i, hi, k, rfl⟩)
    · -- `m < j`: all members are earlier than `a j`
      refine (ha j).mono (Set.union_subset_union_right _ ?_)
      rintro x ⟨i, hi, k, rfl⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨i, hgt, k, rfl⟩
      · exact ⟨i, (hm i hi).trans hgt, k, rfl⟩

/-- Every injective sequence of members of a Morley sequence of a generically stable type is a
Morley sequence. -/
theorem IsMorleyOn.comp_injective [Finite α] (hp : p.IsGenericallyStableOver A)
    (ha : p.IsMorleyOn A a) {e : ℕ → ι} (he : Function.Injective e) :
    p.IsMorleySequence A (a ∘ e) := by
  classical
  intro i
  refine (ha.realizes_finset hp ((Finset.range i).image e) (e i) ?_).mono
    (Set.union_subset_union_right _ ?_)
  · intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
    exact (Finset.mem_range.1 hj).ne (he hji)
  · rintro x ⟨j, hj, k, rfl⟩
    exact ⟨e j, Finset.mem_image_of_mem e (Finset.mem_range.2 hj), k, rfl⟩

end FirstOrder.Language.GlobalType
