module

public import Formalized.Common.Forking
public import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# One row of a tree

Suppose that a formula `φ(x; y)` has the tree property in a theory `T`. This file extracts from the
tree, in a model of `T`, one sequence `f₀, f₁, …` of tuples such that no tuple satisfies `k` of the
formulas `φ(x; fₗ)`, for some number `k`, together with a solution `a` of `φ(x; f₀)` and a further
tuple `e` with which the types of `a` and of the sequence can be compared. This is a convenient tool
to show that a given theory is simple: one only has to find a common solution of `k` of the formulas
`φ(x; fₗ)`.

* `FirstOrder.Language.Theory.HasTreeProperty.exists_row`: there are `a`, `e` and `f₀, f₁, …` as
  above such that `e` and `f₀` have the same type over `a`, all `fₗ` have the same type over `e`,
  and all pairs `(fₗ, fₘ)` with `l < m` have the same type.

The information about the types is what one usually gets from the local character of dividing in a
monster model. The proof given here only uses Ramsey's theorem for pairs, the pigeonhole principle
and one ultrapower: `FirstOrder.Language.Formula.HasTreePropertyIn.exists_row_finset` is the
statement for finitely many formulas, inside the given model.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Łoś's theorem for a formula whose variables are divided into two groups. -/
theorem Ultraproduct.realize_formula_sumElim_cast {ι : Type*} {M : ι → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] (U : Ultrafilter ι) (ψ : L.Formula (α ⊕ β))
    (p : ∀ i, α → M i) (q : ∀ i, β → M i) :
    ψ.Realize (Sum.elim (fun x => ((fun i => p i x : ∀ i, M i) : (U : Filter ι).Product M))
      fun y => ((fun i => q i y : ∀ i, M i) : (U : Filter ι).Product M)) ↔
        ∀ᶠ i in U, ψ.Realize (Sum.elim (p i) (q i)) := by
  have h := Ultraproduct.realize_formula_cast (u := U) ψ
    (Sum.elim (fun x i => p i x) fun y i => q i y)
  have h' (i : ι) : (fun z => Sum.elim (fun x i => p i x) (fun y i => q i y) z i) =
      Sum.elim (p i) (q i) := funext fun z => by cases z <;> rfl
  simp only [h'] at h
  convert h using 2
  exact funext fun z => by cases z <;> rfl

namespace Formula

variable {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]

/-- The children of a node `s` of a tree of tuples can be thinned out in such a way that all
children, and all pairs of children, look the same as far as a finite set `Δ` of formulas and the
tuples on the path to `s` are concerned. This is Ramsey's theorem for pairs. -/
theorem exists_strictMono_children (b : List ℕ → β → M) (Δ : Finset (L.Formula (β ⊕ β)))
    (s : List ℕ) : ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ ψ ∈ Δ,
      (∀ t, t <+: s → ∀ l, (ψ.Realize (Sum.elim (b (s ++ [g l])) (b t)) ↔
        ψ.Realize (Sum.elim (b (s ++ [g 0])) (b t)))) ∧
      ∀ l l', l < l' → (ψ.Realize (Sum.elim (b (s ++ [g l])) (b (s ++ [g l']))) ↔
        ψ.Realize (Sum.elim (b (s ++ [g 0])) (b (s ++ [g 1])))) := by
  classical
  let c : (Fin 2 → ℕ) → (Δ → Prop) × (Δ → {t // t ∈ s.inits.toFinset} → Prop) := fun v =>
    (fun ψ => ψ.1.Realize (Sum.elim (b (s ++ [v 0])) (b (s ++ [v 1]))),
      fun ψ t => ψ.1.Realize (Sum.elim (b (s ++ [v 0])) (b t)))
  obtain ⟨a, g, hg, hc⟩ := Set.exists_strictMono_tuple_color c
  have key : ∀ l l' : ℕ, l < l' → c ![g l, g l'] = a := by
    intro l l' h
    have hv : StrictMono ![l, l'] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have := hc _ hv
    rwa [show g ∘ ![l, l'] = ![g l, g l'] from by
      funext i; fin_cases i <;> rfl] at this
  refine ⟨g, hg, fun ψ hψ => ⟨fun t ht l => ?_, fun l l' h => ?_⟩⟩
  · exact iff_of_eq (congrFun (congrFun (congrArg Prod.snd ((key l (l + 1) l.lt_succ_self).trans
      (key 0 1 one_pos).symm)) ⟨ψ, hψ⟩) ⟨t, by simpa using ht⟩)
  · exact iff_of_eq
      (congrFun (congrArg Prod.fst ((key l l' h).trans (key 0 1 one_pos).symm)) ⟨ψ, hψ⟩)

/-- One row of a tree, for finitely many formulas. If `φ(x; y)` has the tree property in `M`, then
for all finite sets `Δ₁` and `Δ₂` of formulas there are in `M` tuples `a`, `e` and `f₀, f₁, …` as
in `FirstOrder.Language.Theory.HasTreeProperty.exists_row`, where the types are compared only with
respect to the formulas in `Δ₁` and `Δ₂`. The number `k` does not depend on `Δ₁` and `Δ₂`. -/
theorem HasTreePropertyIn.exists_row_finset (h : φ.HasTreePropertyIn M) :
    ∃ k : ℕ, ∀ (Δ₁ : Finset (L.Formula (α ⊕ β))) (Δ₂ : Finset (L.Formula (β ⊕ β))),
      ∃ (a : α → M) (e : β → M) (f : ℕ → β → M), φ.Realize (Sum.elim a (f 0)) ∧
        (∀ s : Finset ℕ, s.card = k → ¬∃ x : α → M, ∀ l ∈ s, φ.Realize (Sum.elim x (f l))) ∧
        (∀ ψ ∈ Δ₁, (ψ.Realize (Sum.elim a e) ↔ ψ.Realize (Sum.elim a (f 0)))) ∧
        ∀ ψ ∈ Δ₂, (∀ l, (ψ.Realize (Sum.elim (f l) e) ↔ ψ.Realize (Sum.elim (f 0) e))) ∧
          ∀ l l', l < l' →
            (ψ.Realize (Sum.elim (f l) (f l')) ↔ ψ.Realize (Sum.elim (f 0) (f 1))) := by
  classical
  obtain ⟨k, b, hinc, hcons⟩ := h
  refine ⟨k, fun Δ₁ Δ₂ => ?_⟩
  choose g hg hΔ using exists_strictMono_children b Δ₂
  -- the path that always goes to the first one of the chosen children
  let S : ℕ → List ℕ := fun i => Nat.rec [] (fun _ s => s ++ [g s 0]) i
  have hS {i j : ℕ} (hij : i ≤ j) : S i <+: S j := by
    induction hij with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (List.prefix_append _ _)
  obtain ⟨a, ha⟩ := hcons (S (Δ₁.powerset.card + 1))
  -- by the pigeonhole principle, two tuples on this path satisfy the same formulas of `Δ₁` over `a`
  obtain ⟨i, hi, j, hj, hij, hij'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Δ₁.powerset.card + 1)) (t := Δ₁.powerset)
    (f := fun i => Δ₁.filter fun ψ => ψ.Realize (Sum.elim a (b (S (i + 1))))) (by simp)
    fun _ _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm hij'.symm (by omega)
  refine ⟨a, b (S (i + 1)), fun l => b (S j ++ [g (S j) l]),
    ha _ (hS (i := j + 1) (Finset.mem_range.1 hj)) (by simp [S]), fun s hs => ?_, fun ψ hψ => ?_,
    fun ψ hψ => ⟨(hΔ (S j) ψ hψ).1 _ (hS hlt), (hΔ (S j) ψ hψ).2⟩⟩
  · rintro ⟨x, hx⟩
    refine hinc (S j) (s.image (g (S j)))
      (by rw [Finset.card_image_of_injective _ (hg _).injective, hs]) ⟨x, ?_⟩
    simpa using hx
  · have := Finset.ext_iff.1 hij' ψ
    simpa [hψ] using this

end Formula

/-- **One row of a tree.** If `φ(x; y)` has the tree property in `T`, then there are, in a model of
`T`, tuples `a`, `e` and `f₀, f₁, …` and a number `k` such that `a` satisfies `φ(x; f₀)`, no tuple
satisfies `k` of the formulas `φ(x; fₗ)`, and
* `e` and `f₀` have the same type over `a`;
* all `fₗ` have the same type over `e`;
* all pairs `(fₗ, fₗ')` with `l < l'` have the same type. -/
theorem Theory.HasTreeProperty.exists_row {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (h : T.HasTreeProperty φ) :
    ∃ (N : Type (max u v u₁ u₂)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (k : ℕ)
      (a : α → N) (e : β → N) (f : ℕ → β → N), φ.Realize (Sum.elim a (f 0)) ∧
        (∀ s : Finset ℕ, s.card = k → ¬∃ x : α → N, ∀ l ∈ s, φ.Realize (Sum.elim x (f l))) ∧
        L.SameType (Sum.elim a e) (Sum.elim a (f 0)) ∧
        (∀ l, L.SameType (Sum.elim (f l) e) (Sum.elim (f 0) e)) ∧
        ∀ l l', l < l' → L.SameType (Sum.elim (f l) (f l')) (Sum.elim (f 0) (f 1)) := by
  classical
  obtain ⟨M, _, _, hT, hM⟩ := h
  obtain ⟨k, hk⟩ := hM.exists_row_finset
  -- the ultrapower of `M` with respect to the pairs of finite sets of formulas
  let ι := Finset (L.Formula (α ⊕ β)) × Finset (L.Formula (β ⊕ β))
  let U : Ultrafilter ι := Ultrafilter.of Filter.atTop
  choose a e f hφ hinc h₁ h₂ using fun i : ι => hk i.1 i.2
  have hU (i₀ : ι) : ∀ᶠ i in U, i₀ ≤ i :=
    Ultrafilter.of_le Filter.atTop (Filter.eventually_ge_atTop i₀)
  have hU₁ (ψ : L.Formula (α ⊕ β)) : ∀ᶠ i : ι in U, ψ ∈ i.1 :=
    (hU ({ψ}, ∅)).mono fun i hi => hi.1 (Finset.mem_singleton_self ψ)
  have hU₂ (ψ : L.Formula (β ⊕ β)) : ∀ᶠ i : ι in U, ψ ∈ i.2 :=
    (hU (∅, {ψ})).mono fun i hi => hi.2 (Finset.mem_singleton_self ψ)
  refine ⟨(U : Filter ι).Product fun _ => M, inferInstance, inferInstance, ⟨fun σ hσ =>
    (Ultraproduct.sentence_realize σ).2 (.of_forall fun _ => hT.realize_of_mem σ hσ)⟩, k,
    fun x => ((fun i => a i x : ι → M) : _), fun y => ((fun i => e i y : ι → M) : _),
    fun l y => ((fun i => f i l y : ι → M) : _), ?_, fun s hs => ?_, fun ψ => ?_, fun l ψ => ?_,
    fun l l' hl ψ => ?_⟩
  · exact (Ultraproduct.realize_formula_sumElim_cast U φ a fun i => f i 0).2 (.of_forall hφ)
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ : ∃ x' : ι → α → M,
        x = fun y => ((fun i => x' i y : ι → M) : (U : Filter ι).Product fun _ => M) :=
      ⟨fun i y => (x y).out i, (funext fun y => Quotient.out_eq (x y)).symm⟩
    obtain ⟨i, hi⟩ := ((Filter.eventually_all_finset s).2 fun l hl =>
      (Ultraproduct.realize_formula_sumElim_cast U φ x fun i => f i l).1 (hx l hl)).exists
    exact hinc i s hs ⟨_, hi⟩
  · exact (Ultraproduct.realize_formula_sumElim_cast U ψ a e).trans <|
      (Filter.eventually_congr ((hU₁ ψ).mono fun i hi => h₁ i ψ hi)).trans
        (Ultraproduct.realize_formula_sumElim_cast U ψ a fun i => f i 0).symm
  · exact (Ultraproduct.realize_formula_sumElim_cast U ψ (fun i => f i l) e).trans <|
      (Filter.eventually_congr ((hU₂ ψ).mono fun i hi => (h₂ i ψ hi).1 l)).trans
        (Ultraproduct.realize_formula_sumElim_cast U ψ (fun i => f i 0) e).symm
  · exact (Ultraproduct.realize_formula_sumElim_cast U ψ (fun i => f i l) fun i => f i l').trans <|
      (Filter.eventually_congr ((hU₂ ψ).mono fun i hi => (h₂ i ψ hi).2 l l' hl)).trans
        (Ultraproduct.realize_formula_sumElim_cast U ψ (fun i => f i 0) fun i => f i 1).symm

end FirstOrder.Language
