module

public import Formalized.P0063.Independence
public import Formalized.P0063.Row
public import Formalized.P0063.Transfer
import Formalized.P0063.Core
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular

/-!
# No type over a set Kim-forks over this set

Let `𝕄` be a monster model of an NSOP₁ theory, and let `A` be a small set. We show that no type over
`A` Kim-forks over `A` (`P0063.not_typeKimForksOver`).

The proof in `Formalized.P0063.Core` needs a model `M` that contains `A` and a small well-ordered
set that is longer than the number of types over `M`. Such a set need not be small in `𝕄`. So we
pass to a monster model `𝕄'` that is an elementary extension of `𝕄` and so large that `𝕄` itself is
small in it, and we take `𝕄` for `M`. A formula that Kim-forks over `A` in `𝕄` also Kim-forks over
`A` in `𝕄'`, by `Formalized.P0063.Transfer`. If it is implied by the type of `a` over `A`, then the
theorem in `𝕄'` gives a contradiction.

* `P0063.isLong_range`: a well-ordered set with more elements than there are sets of formulas over
  `M` is long enough.
* `P0063.isNSOP1In_of_elementaryEmbedding`: an elementary extension of `𝕄` is NSOP₁ as well.
* `P0063.not_typeKimForksOver`: the theorem, for tuples of any length.
-/

@[expose] public section

universe u v w w' u₁ u₂

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0063

/-! ### Long well-ordered sets -/

/-- Each infinite subset of a well-ordered set contains an increasing sequence. -/
theorem exists_strictMono_mem {J : Type u₁} [LinearOrder J] [WellFoundedLT J] {S : Set J}
    (hS : S.Infinite) : ∃ h : ℕ → J, StrictMono h ∧ ∀ i, h i ∈ S := by
  let f := hS.natEmbedding S
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) fun i => (f i : J)
  · exact ⟨fun i => f (g i), fun i j => hg i j, fun i => (f (g i)).2⟩
  · refine (not_strictAnti_of_wellFoundedLT (fun i => (f (g i) : J)) fun i j hij => ?_).elim
    exact lt_of_le_of_ne (not_lt.1 (hg i j hij)) fun h =>
      hij.ne' (g.injective (f.injective (Subtype.ext h)))

section Long

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ]

include κ

/-- A well-ordered set is long for the set of the entries of a small tuple `e` if it has more
elements than there are sets of formulas with parameters from `e`. -/
theorem isLong_range {ι : Type u₁} [SmallerThan κ ι] {γ : Type u₂} [SmallerThan κ γ] (e : ι → 𝕄)
    {J : Type (max u v u₁ u₂)} [LinearOrder J] [WellFoundedLT J] [Infinite J]
    (hJ : #(Set (L.Formula (γ ⊕ ι))) < #J) : IsLong L (range e) γ J := by
  intro z
  let τ : J → Set (L.Formula (γ ⊕ ι)) := fun j => {φ | φ.Realize (Sum.elim (z j) e)}
  obtain ⟨T, hT⟩ := Cardinal.exists_infinite_fiber τ hJ
  obtain ⟨h, hh, hτ⟩ := exists_strictMono_mem (infinite_coe_iff.1 hT)
  refine ⟨h, hh, fun i => conjOver_iff_sameTypeOver.2 (sameTypeOver_range_iff.2 fun φ => ?_)⟩
  have : τ (h 0) = τ (h i) := (show τ (h 0) = T from hτ 0).trans (show τ (h i) = T from hτ i).symm
  exact Set.ext_iff.1 this φ

end Long

/-! ### The theorem in monster models -/

/-- If no formula has the property SOP₁ in the monster model `𝕄`, then no formula has this property
in an elementary extension of `𝕄`. -/
theorem isNSOP1In_of_elementaryEmbedding {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]
    {𝕄' : Type w'} [L.Structure 𝕄'] {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [h : IsNSOP1In L 𝕄] (e : 𝕄 ↪ₑ[L] 𝕄') : IsNSOP1In L 𝕄' := by
  classical
  refine ⟨fun m n φ ⟨b, hb, hno⟩ => h.not_hasSOPOneIn m n φ ?_⟩
  -- the tree of parameters has a copy in `𝕄`
  have hempty : L.SameType (Empty.elim : Empty → 𝕄') (Empty.elim : Empty → 𝕄) := by
    have := (e.sameType (Empty.elim : Empty → 𝕄)).symm
    rwa [Subsingleton.elim (e ∘ Empty.elim) Empty.elim] at this
  obtain ⟨b₀, hb₀⟩ := hempty.exists_sumElim_of_bigMonster (κ := κ)
    fun p : List Bool × Fin n => b p.1 p.2
  let b' : List Bool → Fin n → 𝕄 := fun s k => b₀ (s, k)
  have hs : L.SameType (fun p : List Bool × Fin n => b p.1 p.2)
      fun p : List Bool × Fin n => b' p.1 p.2 := hb₀.comp Sum.inr
  refine ⟨b', fun s => ?_, fun s t hst ⟨a, ha, ha'⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := hb s
    obtain ⟨a', ha'⟩ := SameType.exists_forall_mem_realize (φ := φ) (c := b) (c' := b') hs
      (s := s.inits.toFinset) ⟨a, fun t ht => ha t (by simpa using ht)⟩
    exact ⟨a', fun t ht => ha' t (by simpa using ht)⟩
  · obtain ⟨a', ha''⟩ := SameType.exists_forall_mem_realize (φ := φ) (c := b') (c' := b) hs.symm
      (s := {t, s ++ [true]}) ⟨a, by simpa using ⟨ha, ha'⟩⟩
    exact hno s t hst ⟨a', ha'' t (by simp), ha'' _ (by simp)⟩

/-- The theorem in a monster model, for finite tuples: the type of `a` over a small set `A` does not
Kim-fork over `A`. -/
theorem not_typeKimForksOver_fin {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]
    {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄] {A : Set 𝕄}
    [SmallerThan κ A] {m : ℕ} (a : Fin m → 𝕄) : ¬ L.TypeKimForksOver a A A := by
  rintro ⟨n, φ, b, hb, hab, hφ⟩
  rcases isEmpty_or_nonempty 𝕄 with h𝕄 | h𝕄
  · -- in an empty structure no formula with a solution Kim-divides
    obtain ⟨r, K, ψ, d, hd, himp⟩ := hφ
    obtain ⟨l, hl⟩ := himp a hab
    obtain ⟨s, -, -, hno⟩ := hd l
    exact hno ⟨a, fun i => by rwa [Subsingleton.elim (s i) (d l)]⟩
  -- a monster model `𝕄'` in which `𝕄` and a well-ordered set `J` that is long for `𝕄` are small
  let J : Type (max u v w) := (Order.succ #(Set (L.Formula (ℕ ⊕ 𝕄)) ⊕ ℕ)).ord.ToType
  have hJ : #J = Order.succ #(Set (L.Formula (ℕ ⊕ 𝕄)) ⊕ ℕ) := mk_ord_toType _
  have : Infinite J := infinite_iff.2
    ((infinite_iff.1 inferInstance).trans ((Order.le_succ _).trans hJ.ge))
  have hJ' : #(Set (L.Formula (ℕ ⊕ 𝕄))) < #J :=
    ((mk_le_of_injective Sum.inl_injective).trans_lt (Order.lt_succ _)).trans_eq hJ.symm
  let X : Type (max u v w) := (J ⊕ 𝕄) ⊕ (L.Symbols ⊕ ℕ)
  let κ' : Cardinal.{max u v w} := Order.succ #X
  have hκ' : ℵ₀ ≤ #X := infinite_iff.1 inferInstance
  have : RegularUncountable κ' := ⟨isRegular_succ hκ', hκ'.trans_lt (Order.lt_succ _)⟩
  have hX : SmallerThan κ' X := .of_mk_lt (Order.lt_succ _)
  have : SmallerThan κ' J := .of_injective (δ := X) (fun j => .inl (.inl j))
    (Sum.inl_injective.comp Sum.inl_injective)
  have : SmallerThan κ' 𝕄 := .of_injective (δ := X) (fun x => .inl (.inr x))
    (Sum.inl_injective.comp Sum.inr_injective)
  have hL : SmallerThan κ' L.Symbols := .of_injective (δ := X) (fun x => .inr (.inl x))
    (Sum.inr_injective.comp Sum.inl_injective)
  have : SmallerThan κ' A := .of_injective ((↑) : A → 𝕄) Subtype.val_injective
  obtain ⟨𝕄', _, ⟨e⟩, h𝕄'⟩ := exists_isMonster.{u, v, w, 0} (L := L) 𝕄 κ'
  have : BigMonster L κ' 𝕄' := ⟨h𝕄', hL.lift_mk_lt⟩
  have : IsNSOP1In L 𝕄' := isNSOP1In_of_elementaryEmbedding (κ := κ) e
  have : IsModelSet L (range e) := isModelSet_range_elementaryEmbedding e
  -- the formula Kim-forks in `𝕄'`, too
  have hsame : L.SameType (Sum.elim b ((↑) : A → 𝕄)) (Sum.elim (e ∘ b) (e ∘ (↑))) := by
    have := e.sameType (Sum.elim b ((↑) : A → 𝕄))
    rwa [Sum.comp_elim] at this
  have hφ' : φ.KimForksOver (e ∘ b) (range (e ∘ ((↑) : A → 𝕄))) :=
    Formula.KimForksOver.of_sameType (κ := κ) (κ' := κ') hsame (by rwa [Subtype.range_coe])
  obtain ⟨r, K, ψ, d, hd, himp⟩ := hφ'
  choose I hI hI₀ hno using hd
  obtain ⟨σ, hσ, hσψ⟩ := exists_fixes_forall_not_realize (range_comp_subset_range _ _)
    (isLong_range e hJ') hI hno (e ∘ a)
  have hσb : σ ∘ e ∘ b = e ∘ b := hσ.comp_eq fun i => ⟨⟨b i, hb i⟩, rfl⟩
  have hab' : φ.Realize (Sum.elim (σ.symm ∘ e ∘ a) (e ∘ b)) := by
    rw [Equiv.realize_sumElim_symm, hσb, ← Sum.comp_elim, e.map_formula]
    exact hab
  obtain ⟨l, hl⟩ := himp _ hab'
  refine hσψ l ?_
  rw [hI₀]
  exact (Equiv.realize_sumElim_symm _ _ _).1 hl

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ] [IsNSOP1In L 𝕄]

include κ

/-- In the sense of Kim-forking, every set is independent over a small set `C` from the empty set.
-/
theorem indepOf_kimForkSmall_empty (C : Set 𝕄) [SmallerThan κ C] (X : Set 𝕄) :
    IndepOf (kimForkSmall L 𝕄) C X ∅ := fun _ m φ x y _ hy hφ hf =>
  not_typeKimForksOver_fin x ⟨m, φ, y, fun i => (hy i).resolve_right (notMem_empty _), hφ, hf⟩

/-- **Existence for Kim-forking in NSOP₁ theories**, in a monster model: no complete type over a
small set `A` Kim-forks over `A`. The number of variables is arbitrary. -/
theorem not_typeKimForksOver {A : Set 𝕄} [SmallerThan κ A] {γ : Type u₁} (a : γ → 𝕄) :
    ¬ L.TypeKimForksOver a A A := by
  simpa only [union_empty] using
    indepOf_kimForkSmall_iff.1 (indepOf_kimForkSmall_empty (L := L) A (range a))

end P0063
