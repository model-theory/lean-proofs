module

public import Formalized.Common.DividesWith
public import Formalized.Common.InvariantTypes
public import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.NTP2
import Formalized.Common.Supersimple
import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Mathlib.ModelTheory.Skolem

/-!
# Dividing with a fixed number, and global types that do not fork

This file contains notions that are used in all other files on P0046, and their basic properties. We
work in a monster model `𝕄` of an arbitrary theory. The definition of `k`-dividing and its first
properties are in `Formalized.Common.DividesWith`.

* `FirstOrder.Language.Formula.divides_iff_exists_dividesWith`: a formula divides over a small set
  `C` if and only if it `k`-divides over `C` for some number `k`.
* `FirstOrder.Language.Formula.DividesWith.union_of_forkIndep`: if `φ(x; b)` `k`-divides over `C`
  and `A` is independent from `b` over `C`, then `φ(x; b)` `k`-divides over `C ∪ A`.
* `FirstOrder.Language.Formula.DividesWith.union_entries`: the same for a sequence of tuples.
* `FirstOrder.Language.GlobalType.NonforkingOver`: a global type does not fork over a set. For small
  sets this means that it contains no formula that divides over the set
  (`FirstOrder.Language.GlobalType.nonforkingOver_iff_forall_not_divides`).
* `FirstOrder.Language.GlobalType.IsFinitelySatisfiable`: a global type is finitely satisfiable in a
  set. Then it does not fork over this set. The same is true for a type that is invariant over a
  set.
* `FirstOrder.Language.ElementarySubstructure.exists_le_of_card_le`: the downward Löwenheim–Skolem
  theorem for elementary substructures of a given elementary substructure.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

/-! ### A recursive choice -/

/-- **A recursive choice.** Suppose that for every number `j` and every small set `D` there is an
object `z` with the property `Q j D z`, and that every object `z` has a small support. Then there is
a sequence of objects `z₀, z₁, …` such that `Q j D zⱼ` is true for all `j`, where `D` is the union
of the supports of the `zᵢ` with `i < j`. -/
theorem exists_seq_of_forall_smallerThan {κ : Cardinal.{w}} [RegularUncountable κ] {X : Type w}
    {Z : Type u₁} (supp : Z → Set X) (hsupp : ∀ z, SmallerThan κ (supp z))
    {Q : ℕ → Set X → Z → Prop} (h : ∀ (j : ℕ) (D : Set X), SmallerThan κ D → ∃ z, Q j D z) :
    ∃ z : ℕ → Z, ∀ j, Q j (⋃ i ∈ Iio j, supp (z i)) (z j) := by
  have hD (j : ℕ) (z : Iio j → Z) : SmallerThan κ (⋃ i, supp (z i) : Set X) := inferInstance
  choose f hf using h
  -- the recursion
  let z : ℕ → Z := fun j => Nat.strongRec (fun j ih =>
    f j (⋃ i : Iio j, supp (ih i i.2)) (hD j fun i => ih i i.2)) j
  have hz (j : ℕ) : z j = f j (⋃ i : Iio j, supp (z i)) (hD j fun i => z i) := by
    simp only [z]
    rw [Nat.strongRec_eq]
  refine ⟨z, fun j => ?_⟩
  have := hf j (⋃ i : Iio j, supp (z i)) (hD j fun i => z i)
  rw [← hz, iUnion_coe_set] at this
  exact this

/-! ### Dividing with a fixed number -/

section DividesWith

variable {n m k : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} {A C : Set 𝕄}

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- A formula divides over the small set `C` if and only if it `k`-divides over `C` for some `k`. -/
theorem Formula.divides_iff_exists_dividesWith [SmallerThan κ C] :
    φ.Divides b C ↔ ∃ k, φ.DividesWith k b C := Formula.divides_iff_exists_conjOver

namespace Formula.DividesWith

theorem divides [SmallerThan κ C] (h : φ.DividesWith k b C) : φ.Divides b C :=
  Formula.divides_iff_exists_dividesWith.2 ⟨k, h⟩

/-- **Enlarging the base.** Suppose that `φ(x; b)` `k`-divides over the small set `C`, and that the
type of the small set `A` over `C` and `b` does not fork over `C`. Then `φ(x; b)` `k`-divides over
`C ∪ A`. -/
theorem union_of_forkIndep [SmallerThan κ A] [SmallerThan κ C] (h : φ.DividesWith k b C)
    (hA : L.ForkIndep C A (range b)) : φ.DividesWith k b (C ∪ A) := by
  obtain ⟨c, hc, rfl, hk⟩ := h.exists_isIndiscernibleSeq
  obtain ⟨σ, hσ, hσc⟩ := hA.exists_fixes_isIndiscernibleSeq hc
  have h₀ : σ ∘ c 0 = c 0 := Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)
  refine ⟨fun i => σ ∘ c i, fun i => ?_, fun s hs => ?_⟩
  · simpa only [h₀] using hσc.conjOver 0 i
  · rintro ⟨a, ha⟩
    exact hk s hs ⟨σ.symm ∘ a, fun i hi => (σ.realize_sumElim_symm a _).2 (ha i hi)⟩

end Formula.DividesWith

/-- **Enlarging the base by a sequence.** Suppose that `φ(x; b)` `k`-divides over the small set `C`.
Let `a₀, a₁, …` be small tuples and `J` a set of indices such that, for every `j ∈ J`, the type of
`aⱼ` over `C`, `b` and all `aᵢ` with `i < j` in `J` does not fork over some subset of `C`. Then
`φ(x; b)` `k`-divides over `C` and the entries of all `aⱼ` with `j ∈ J`, `j < r`, for every number
`r`. -/
theorem Formula.DividesWith.union_entries [SmallerThan κ C] (h : φ.DividesWith k b C)
    {γ : Type u₁} [SmallerThan κ γ] {a : ℕ → γ → 𝕄} {J : Set ℕ} {N : ℕ → Set 𝕄}
    (hN : ∀ j ∈ J, N j ⊆ C)
    (ha : ∀ j ∈ J, L.ForkIndep (N j) (range (a j)) (C ∪ range b ∪ entries a (J ∩ Iio j))) (r : ℕ) :
    φ.DividesWith k b (C ∪ entries a (J ∩ Iio r)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    by_cases hr : r ∈ J
    · have h₁ : J ∩ Iio (r + 1) = insert r (J ∩ Iio r) := by
        ext i
        simp only [mem_inter_iff, mem_Iio, mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨hi, hi' | rfl⟩
          exacts [.inr ⟨hi, hi'⟩, .inl rfl]
        · rintro (rfl | ⟨hi, hi'⟩)
          exacts [⟨hr, .inr rfl⟩, ⟨hi, .inl hi'⟩]
      rw [h₁, entries_insert, union_comm (range (a r)), ← union_assoc]
      refine ih.union_of_forkIndep (((ha r hr).mono_base ?_ ?_).mono_right ?_)
      · exact (hN r hr).trans subset_union_left
      · exact union_subset (subset_union_of_subset_right
          (subset_union_of_subset_left subset_union_left _) _)
          (subset_union_of_subset_right subset_union_right _)
      · exact subset_union_of_subset_left subset_union_right _
    · have h₁ : J ∩ Iio (r + 1) = J ∩ Iio r := by
        ext i
        simp only [mem_inter_iff, mem_Iio, Nat.lt_succ_iff_lt_or_eq, and_congr_right_iff,
          or_iff_left_iff_imp]
        rintro hi rfl
        exact absurd hi hr
      rwa [h₁]

end DividesWith

/-! ### Global types -/

namespace GlobalType

section Definitions

variable {α : Type u₁} (p : L.GlobalType 𝕄 α) (A : Set 𝕄)

/-- The global type `p` **does not fork** over the set `A`: no formula `φ(x; b)` in `p` forks over
`A`. A type is closed under finite conjunctions, and so this is the usual definition by which a type
forks if it implies a finite disjunction of formulas that divide. -/
def NonforkingOver : Prop :=
  ∀ ⦃m : ℕ⦄ (φ : L.Formula (α ⊕ Fin m)) (b : Fin m → 𝕄), p.Contains φ b → ¬ φ.Forks b A

/-- The global type `p` is **finitely satisfiable** in the set `A`: every formula `φ(x; b)` in `p`
is satisfied by a tuple from `A`. -/
def IsFinitelySatisfiable : Prop :=
  ∀ ⦃m : ℕ⦄ (φ : L.Formula (α ⊕ Fin m)) (b : Fin m → 𝕄), p.Contains φ b →
    ∃ a : α → 𝕄, (∀ i, a i ∈ A) ∧ φ.Realize (Sum.elim a b)

variable {p A} {B : Set 𝕄}

/-- A global type that does not fork over a set does not fork over any larger set. -/
theorem NonforkingOver.mono (h : p.NonforkingOver A) (hAB : A ⊆ B) : p.NonforkingOver B :=
  fun _ φ b hφ hf => h φ b hφ (hf.mono hAB)

/-- Let the global type `p` not fork over `A`, and let the tuple `a` realize the restriction of `p`
to a set `B` that contains `A`. Then the type of `a` over `B` does not fork over `A`. -/
theorem NonforkingOver.forkIndep (h : p.NonforkingOver A) (hAB : A ⊆ B) {a : α → 𝕄}
    (ha : p.Realizes B a) : L.ForkIndep A (range a) B := by
  intro n m φ d e hd he hφ hf
  choose f hf' using hd
  obtain rfl : a ∘ f = d := funext hf'
  refine h _ e ((ha.realize_iff (φ.relabel (Sum.map f id)) e fun i => ?_).2 ?_)
    (hf.relabel_left f)
  · exact union_subset hAB Subset.rfl (he i)
  · rwa [Formula.realize_relabel, Sum.elim_comp_map]

end Definitions

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] {n : ℕ}
  {p : L.GlobalType 𝕄 (Fin n)} {A : Set 𝕄}

include κ

/-- A global type does not fork over the small set `A` if and only if it contains no formula that
divides over `A`. -/
theorem nonforkingOver_iff_forall_not_divides [SmallerThan κ A] : p.NonforkingOver A ↔
    ∀ ⦃m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄), p.Contains φ b →
      ¬ φ.Divides b A := by
  classical
  refine ⟨fun h m φ b hφ hd => h φ b hφ hd.forks, fun h m φ b hφ hf => ?_⟩
  obtain ⟨r, K, ψ, d, hd, hφψ⟩ := forks_iff_exists_divides.1 hf
  -- the type contains `φ(x; b)` and the negations of all formulas in the disjunction
  obtain ⟨a, ha⟩ := p.exists_realize
    (insert (φ.relabel (Sum.map id b))
      (Finset.univ.image fun l => (ψ l).not.relabel (Sum.map id (d l)))) (by
    rw [Finset.coe_insert, insert_subset_iff]
    refine ⟨hφ, fun χ hχ => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hχ)
    exact contains_not.2 fun hl => h (ψ l) (d l) hl (hd l))
  obtain ⟨l, hl⟩ := hφψ a ((contains_iff_realize a).1 (ha _ (Finset.mem_insert_self _ _)))
  have := (contains_iff_realize a).1 (ha ((ψ l).not.relabel (Sum.map id (d l)))
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
  exact Formula.realize_not.1 this hl

/-- A global type that is finitely satisfiable in the small set `A` does not fork over `A`. -/
theorem IsFinitelySatisfiable.nonforkingOver [SmallerThan κ A] (h : p.IsFinitelySatisfiable A) :
    p.NonforkingOver A := by
  refine nonforkingOver_iff_forall_not_divides.2 fun m φ b hφ hd => ?_
  obtain ⟨a, ha, haφ⟩ := h φ b hφ
  obtain ⟨k, hk⟩ := Formula.divides_iff_exists_dividesWith.1 hd
  exact hk.not_realize ha haφ

/-- A global type that is invariant over the small set `A` does not fork over `A`. -/
theorem IsInvariant.nonforkingOver [SmallerThan κ A] (h : p.IsInvariant A) :
    p.NonforkingOver A := by
  classical
  refine nonforkingOver_iff_forall_not_divides.2 fun m φ b hφ hd => ?_
  obtain ⟨c, hc, rfl, hno⟩ := divides_iff_exists_isIndiscernibleSeq.1 hd
  refine hno (exists_forall_realize_of_forall_lt fun k => ?_)
  -- the type contains all formulas `φ(x; cᵢ)`
  obtain ⟨a, ha⟩ := p.exists_realize
    ((Finset.range k).image fun i => φ.relabel (Sum.map id (c i))) fun χ hχ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hχ)
      exact (h _ φ (c 0) (c i) (hc.conjOver 0 i).sameTypeOver).1 hφ
  exact ⟨a, fun i hi => (contains_iff_realize a).1
    (ha _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)))⟩

end GlobalType

/-! ### Small elementary substructures -/

/-- **Löwenheim–Skolem.** Let `M` be an elementary substructure, and let `A` be a subset of `M`. If
`ν` is an infinite cardinal that is not smaller than the size of the language and the size of `A`,
then there is an elementary substructure `N ≼ M` of size at most `ν` that contains `A`. -/
theorem ElementarySubstructure.exists_le_of_card_le (M : L.ElementarySubstructure 𝕄) {A : Set 𝕄}
    (hA : A ⊆ M) {ν : Cardinal.{w}} (hν : ℵ₀ ≤ ν)
    (hL : lift.{w} L.card ≤ lift.{max u v} ν) (hAν : #A ≤ ν) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ A ⊆ N ∧ #N ≤ ν := by
  rcases le_total #M ν with hM | hM
  · exact ⟨M, le_rfl, hA, hM⟩
  · obtain ⟨S, hS, hSν⟩ := exists_elementarySubstructure_card_eq (L := L) (M := M)
      (((↑) : M → 𝕄) ⁻¹' A) ν hν (lift_le.2 ((mk_preimage_of_injective _ _
        Subtype.val_injective).trans hAν)) hL (lift_le.2 hM)
    refine ⟨(M.subtype.comp S.subtype).range, ?_, fun x hx => ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact x.1.2
    · exact ⟨⟨⟨x, hA hx⟩, hS hx⟩, rfl⟩
    · have := lift_injective.{w} hSν
      rw [← this]
      exact mk_range_le

end FirstOrder.Language
