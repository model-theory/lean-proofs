module

public import Formalized.Common.NSOP1.KimSets
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Formalized.Common.Monster.Closure

/-!
# Independence relations and the definable closure

In a monster model the definable closure of a small set `A` is the set of all elements that are
fixed by all automorphisms over `A`. The independence relations of `Formalized.Common.NSOP1` do not
change if `A` and `B` are replaced by the definable closures of `C ∪ A` and `C ∪ B`, where `C` is
the base.

* `FirstOrder.Language.Formula.exists_realize_iff_of_mem_dcl`: a formula with parameters from the
  definable closure of a set is equivalent to a formula with parameters from this set.
* `FirstOrder.Language.IndepOf.dcl_right`: so one can pass to the definable closure on the right
  side, for each notion of smallness whose small formulas form an ideal.
* `FirstOrder.Language.CoheirIndep.dcl`, `FirstOrder.Language.ForkIndep.dcl`,
  `FirstOrder.Language.KimIndepModel.dcl`, `FirstOrder.Language.KimIndepSet.dcl`: both sides. On the
  left side we use symmetry for Kim-independence. For nonforking we use that a formula that is
  satisfied by a tuple from the definable closure of a set does not fork over this set. For finitely
  satisfiable types we use that some copy of the definable closure is independent. The automorphism
  that gives this copy maps the definable closure to itself.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C E M : Set 𝕄} {γ : Type u₁}

/-! ### Auxiliary lemmas -/

/-- **Parameters from the definable closure** of `A` can be replaced by parameters from `A`: if all
elements of the tuple `b` are in the definable closure of `A`, then the formula `φ(x; b)` is
equivalent to a formula `ψ(x; d)` with parameters `d` from `A`. The tuple `x` may be infinite. -/
theorem Formula.exists_realize_iff_of_mem_dcl {m : ℕ} (φ : L.Formula (γ ⊕ Fin m)) {b : Fin m → 𝕄}
    (hb : ∀ i, b i ∈ L.dcl 𝕄 A) :
    ∃ (k : ℕ) (ψ : L.Formula (γ ⊕ Fin k)) (d : Fin k → 𝕄), (∀ i, d i ∈ A) ∧
      ∀ a : γ → 𝕄, φ.Realize (Sum.elim a b) ↔ ψ.Realize (Sum.elim a d) := by
  -- the formula `θ i` defines `{b i}`
  choose θ hθ using fun i => definable_iff_exists_formula_sum.1 (hb i)
  have key (i : Fin m) (y : 𝕄) : (θ i).Realize (Sum.elim (↑) fun _ => y) ↔ y = b i :=
    (Set.ext_iff.1 (hθ i) fun _ => y).symm
  -- there is a tuple `y` such that `φ(x; y)` is true and each `y i` satisfies `θ i`
  let χ : L.Formula (γ ⊕ A) := (φ.relabel (Sum.map Sum.inl id) ⊓
    Formula.iInf fun i => (θ i).relabel (Sum.map Sum.inr fun _ => i)).iExs (Fin m)
  have hχ (a : γ → 𝕄) : χ.Realize (Sum.elim a (↑)) ↔ φ.Realize (Sum.elim a b) := by
    simp only [χ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_iInf, Sum.elim_comp_map, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Function.comp_id]
    constructor
    · rintro ⟨y, hy, hy'⟩
      obtain rfl : y = b := funext fun i => (key i _).1 (hy' i)
      exact hy
    · exact fun h => ⟨b, h, fun i => (key i _).2 rfl⟩
  obtain ⟨n, k, f, g, χ', -, -, h'⟩ := χ.exists_fin_sum
  refine ⟨k, χ'.relabel (Sum.map f id), fun i => g i, fun i => (g i).2, fun a => ?_⟩
  rw [← hχ, h', Formula.realize_relabel, Sum.elim_comp_map]
  rfl

/-! ### The definable closure -/

/-- Each set is contained in its definable closure. -/
theorem subset_dcl (A : Set 𝕄) : A ⊆ L.dcl 𝕄 A := (L.dcl 𝕄).le_closure A

/-- An automorphism over `A` fixes the definable closure of `A`. -/
theorem Equiv.Fixes.dcl {σ : 𝕄 ≃[L] 𝕄} (h : σ.Fixes A) : σ.Fixes (L.dcl 𝕄 A) :=
  fun _ hx => σ.dcl_pointwise_fixpoint h hx

/-- The definable closure of a model is this model. -/
theorem IsModelSet.dcl_eq (M : Set 𝕄) [h : IsModelSet L M] : L.dcl 𝕄 M = M := by
  obtain ⟨S, rfl⟩ := h.exists_eq
  exact S.dcl_eq

/-- A tuple that realizes a limit type over `B` realizes it over the definable closure of `B`. -/
theorem RealizesLimit.dcl {𝒰 : Ultrafilter (γ → 𝕄)} {a : γ → 𝕄} (h : L.RealizesLimit 𝒰 B a) :
    L.RealizesLimit 𝒰 (L.dcl 𝕄 B) a := by
  intro m φ b hb
  obtain ⟨k, ψ, d, hd, hψ⟩ := φ.exists_realize_iff_of_mem_dcl hb
  simp only [hψ]
  exact h ψ d hd

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- An element is in the definable closure of the small set `A` if and only if it is fixed by all
automorphisms over `A`. -/
theorem mem_dcl_iff_forall_fixes [SmallerThan κ A] {b : 𝕄} :
    b ∈ L.dcl 𝕄 A ↔ ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A → σ b = b :=
  (BigMonster.isMonster (L := L)).mem_dcl_iff_forall_equiv RegularUncountable.aleph0_lt.le
    (SmallerThan.mk_lt κ A)

/-- The definable closure of a small set is small, since it is contained in a small model. -/
instance SmallerThan.dcl [SmallerThan κ A] : SmallerThan κ (L.dcl 𝕄 A) := by
  obtain ⟨M, _, _, hAM⟩ := exists_isModelSet_superset (L := L) A
  exact .of_subset (((L.dcl 𝕄).monotone hAM).trans (IsModelSet.dcl_eq M).subset)

/-! ### The independence relations -/

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- On the right side one can pass to the definable closure of the base and the right side, for each
notion of smallness whose small formulas form an ideal. -/
theorem IndepOf.dcl_right {J : SmallnessNotion L 𝕄} (hJ : J.IsIdealAt C) (h : IndepOf J C A B) :
    IndepOf J C A (L.dcl 𝕄 (C ∪ B)) := by
  intro n m φ a b ha hb hφ hsmall
  have hb' (i : Fin m) : b i ∈ L.dcl 𝕄 (C ∪ B) :=
    (hb i).elim (fun hi => subset_dcl _ (.inl hi)) id
  obtain ⟨k, ψ, d, hd, hψ⟩ := φ.exists_realize_iff_of_mem_dcl hb'
  -- the formula `ψ(x; d)` is small, because it implies the small formula `φ(x; b)`
  exact h ψ a d ha hd ((hψ a).1 hφ) (hJ ψ d 1 (fun _ => n) (fun _ => m) (fun _ => φ) (fun _ => id)
    (fun _ => b) (fun _ => hsmall) fun x hx => ⟨0, (hψ x).2 hx⟩)

/-- If the type of `A` over `M ∪ B` is finitely satisfiable in the model `M`, then the same is true
for the definable closures of `M ∪ A` and `M ∪ B`. -/
theorem CoheirIndep.dcl [IsModelSet L M] [SmallerThan κ M] [SmallerThan κ A] [SmallerThan κ B]
    (h : L.CoheirIndep M A B) : L.CoheirIndep M (L.dcl 𝕄 (M ∪ A)) (L.dcl 𝕄 (M ∪ B)) := by
  obtain ⟨σ, hσ, hi⟩ := h.exists_fixes_union (L.dcl 𝕄 (M ∪ A))
  rw [hσ.dcl.image_eq] at hi
  exact (hi.mono_left subset_union_left).dcl_right (coheirSmall_isIdealAt M)

/-- If `A` and `B` are independent over `E` in the sense of nonforking, then the same is true for
the definable closures of `E ∪ A` and `E ∪ B`. -/
theorem ForkIndep.dcl [SmallerThan κ E] [SmallerThan κ A] [SmallerThan κ B]
    (h : L.ForkIndep E A B) : L.ForkIndep E (L.dcl 𝕄 (E ∪ A)) (L.dcl 𝕄 (E ∪ B)) := by
  -- a formula that is satisfied by a tuple from `dcl (E ∪ A)` does not fork over `E ∪ A`
  have h' : L.ForkIndep (E ∪ A) (L.dcl 𝕄 (E ∪ A)) B := fun _ _ _ _ _ ha _ hφ =>
    Formula.not_forks_of_mem_acl (fun i => dcl_le_acl _ (ha i)) hφ
  exact ((h.trans_left h').mono_left subset_union_right).dcl_right (forkSmall_isIdealAt E)

/-- If `A` and `B` are Kim-independent over the model `M`, then the same is true for the definable
closures of `M ∪ A` and `M ∪ B`. -/
theorem KimIndepModel.dcl [IsNSOP1In L 𝕄] [IsModelSet L M] [SmallerThan κ M]
    (h : L.KimIndepModel M A B) :
    L.KimIndepModel M (L.dcl 𝕄 (M ∪ A)) (L.dcl 𝕄 (M ∪ B)) := by
  have h' : L.KimIndepModel M (L.dcl 𝕄 (M ∪ A)) B :=
    KimIndepModel.symm (h.symm.dcl_right (kimSmall_isIdealAt M))
  exact h'.dcl_right (kimSmall_isIdealAt M)

/-- If `A` and `B` are Kim-independent over the good base `E`, then the same is true for the
definable closures of `E ∪ A` and `E ∪ B`. -/
theorem KimIndepSet.dcl [IsNSOP1In L 𝕄] [IsGoodBase L E] [SmallerThan κ E] [SmallerThan κ A]
    [SmallerThan κ B] (h : L.KimIndepSet E A B) :
    L.KimIndepSet E (L.dcl 𝕄 (E ∪ A)) (L.dcl 𝕄 (E ∪ B)) := by
  have h' : L.KimIndepSet E (L.dcl 𝕄 (E ∪ A)) B :=
    KimIndepSet.symm (h.symm.dcl_right (kimSmallSet_isIdealAt E))
  exact h'.dcl_right (kimSmallSet_isIdealAt E)

/-- If `A` and `B` are Kim-independent over the good base `E`, then subsets of the definable
closures of `E ∪ A` and `E ∪ B` are Kim-independent over `E`. -/
theorem kimIndepSet_of_subset_dcl [IsNSOP1In L 𝕄] [IsGoodBase L E] {A' B' : Set 𝕄}
    [SmallerThan κ E] [SmallerThan κ A] [SmallerThan κ B] (h : L.KimIndepSet E A B)
    (hA : A' ⊆ L.dcl 𝕄 (E ∪ A)) (hB : B' ⊆ L.dcl 𝕄 (E ∪ B)) : L.KimIndepSet E A' B' :=
  h.dcl.mono hA (hB.trans subset_union_right)

end FirstOrder.Language
