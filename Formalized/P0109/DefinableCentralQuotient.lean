module

public import Formalized.P0109.CentralQuotient
public import Formalized.P0109.DefinableDoubleCover
public import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Definable extensions of a quotient by a finite central subgroup

Let `M` be a structure with a definable linear order. An important example is a real closed field
`F`, where `a < b` means that `b - a` is a square different from `0`. Let `K` be a group that is
definable in `M`, and let `q : K → G` be a surjective homomorphism whose kernel `N` is finite and
definable. In this file we show:

* The group `G` is definable. We can represent an element `g ∈ G` by the least of the finitely many
  elements of `K` over `g`, in a lexicographic order.
* Suppose that `q` lifts to a homomorphism `ℓ : K → E`, for an extension `1 → Γ → E → G → 1` by a
  finite group `Γ`, and that the values of `ℓ` commute with the elements of `Γ`. Then the extension
  is equivalent to a definable extension.

All this holds without additional parameters: if `K` and `N` are definable without parameters, then
so are `G` and its extensions. In the file `Formalized.P0109.Admissible` we apply these results to
groups `K` for which such lifts always exist.

## The proof

Over every `g ∈ G` we choose an element `m(g)` of `K`, namely `m(1) = 1` and the least element for
`g ≠ 1`. The set of these elements is definable. We use the section `σ(g) = ℓ(m(g))` of the
extension. The value of its cocycle at `(g,h)` is `γ` if and only if `m(g) m(h) = z m(gh)` for an
element `z` of `N` with `ℓ(z) = γ`. This condition is definable, because every element of the finite
definable set `N` is definable: it is the first, the second, … element of `N` in the lexicographic
order.

## Main definitions

* `P0109.IsDefinableOrder L A r`: the relation `r` is a linear order that is definable with
  parameters from `A`.
* `P0109.IsDefinableGroup L A κ`: the group `K` with the coordinates `κ` is definable.
* `P0109.IsDefinableQuotient L A q κ ι`: the groups `K` and `G` with the coordinates `κ` and `ι` and
  the surjective homomorphism `q : K → G` are definable, and the kernel of `q` is finite.

## Main results

* `P0109.IsDefinableGroup.exists_isDefinableQuotient`: the group `G` has coordinates such that it is
  a definable quotient of `K`. By `P0109.IsDefinableQuotient.isDefinableSetOver_change` any two such
  systems of coordinates differ by a definable map.
* `P0109.IsDefinableQuotient.hasDefinableCocycle`, `P0109.IsDefinableQuotient.hasDefinableModel`: an
  extension with a lift `ℓ` as above has a definable cocycle, and it is equivalent to a definable
  extension.
* `P0109.isDefinableOrder_isSquare_sub`: the order of a real closed field is definable in the
  language of rings.
* `P0109.IsDefinableDoubleCover.isDefinableQuotient`: the definable double covers of the file
  `Formalized.P0109.DefinableDoubleCover` are a special case.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v

namespace P0109

variable {L : Language.{u, v}} {M : Type*} [L.Structure M] {A : Set M}

/-! ### Definable orders -/

/-- A relation `r` on `X` is a *definable order* over `A` if it is a strict linear order that is
definable with parameters from `A`. -/
structure IsDefinableOrder (L : Language.{u, v}) {M : Type*} [L.Structure M] (A : Set M)
    {X : Type*} [PlotSpace L M X] (r : X → X → Prop) : Prop extends IsStrictTotalOrder X r where
  /-- The relation is definable. -/
  definable : L.IsDefinableSetOver A {p : X × X | r p.1 p.2}

theorem IsDefinableOrder.mono {X : Type*} [PlotSpace L M X] {r : X → X → Prop} {B : Set M}
    (hr : IsDefinableOrder L A r) (h : A ⊆ B) : IsDefinableOrder L B r :=
  { hr with definable := hr.definable.mono h }

/-- The order of an ordered structure is definable. -/
theorem isDefinableOrder_lt [LinearOrder M] [L.IsOrdered] [L.OrderedStructure M] :
    IsDefinableOrder L A fun a b : M => a < b where
  toIsStrictTotalOrder := inferInstance
  definable := by
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop

/-- If `M` has a definable order, then the lexicographic order on a finite power of `M` is
definable. -/
theorem IsDefinableOrder.exists_tuple {r : M → M → Prop} (hr : IsDefinableOrder L A r) (β : Type)
    [Finite β] : ∃ s : (β → M) → (β → M) → Prop, IsDefinableOrder L A s := by
  classical
  obtain ⟨n, ⟨b⟩⟩ := Finite.exists_equiv_fin β
  have h1 : IsStrictTotalOrder M r := hr.toIsStrictTotalOrder
  let _ : LinearOrder M := linearOrderOfSTO r
  let c : (β → M) → Lex (Fin n → M) := fun x => toLex fun i => x (b.symm i)
  have hc : Function.Injective c := fun x y h => funext fun i => by
    have h2 := congrFun (toLex.injective h) (b i)
    rwa [b.symm_apply_apply] at h2
  refine ⟨fun x y => c x < c y,
    { irrefl := fun x => lt_irrefl (c x)
      trans := fun x y z h2 h3 => lt_trans h2 h3
      trichotomous := fun x y h2 h3 => hc (le_antisymm (not_lt.1 h3) (not_lt.1 h2))
      definable := ?_ }⟩
  obtain ⟨R, hR⟩ : ∃ R, R = {p : M × M | r p.1 p.2} := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver A R := hR ▸ hr.definable
  have h2 : {p : (β → M) × (β → M) | c p.1 < c p.2} = {p | ∃ i : Fin n,
      (∀ j : Fin n, j < i → p.1 (b.symm j) = p.2 (b.symm j)) ∧
        (p.1 (b.symm i), p.2 (b.symm i)) ∈ R} := by
    rw [hR]
    rfl
  rw [h2]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- With respect to a strict linear order, every finite nonempty set has exactly one least
element. -/
theorem existsUnique_least {X : Type*} (s : X → X → Prop) [IsStrictTotalOrder X s] {D : Set X}
    (hD : D.Finite) (hne : D.Nonempty) : ∃! x, x ∈ D ∧ ∀ y ∈ D, ¬ s y x := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO s
  obtain ⟨x, hx, h⟩ := exists_min_image D id hD hne
  exact ⟨x, ⟨hx, fun y hy => not_lt.2 (h y hy)⟩, fun y hy =>
    le_antisymm (not_lt.1 (hy.2 x hx)) (h y hy.1)⟩

section Finite

variable {β : Type} [Finite β] {s : (β → M) → (β → M) → Prop}

/-- The elements of a finite definable set are definable, if there is a definable order. -/
theorem IsDefinableOrder.isDefinableSetOver_singleton (hs : IsDefinableOrder L A s)
    {D : Set (β → M)} (hD : D.Finite) (hD' : L.IsDefinableSetOver A D) {d : β → M} (hd : d ∈ D) :
    L.IsDefinableSetOver A {d} := by
  obtain ⟨n, hn⟩ : ∃ n, D.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    have h1 : IsStrictTotalOrder (β → M) s := hs.toIsStrictTotalOrder
    obtain ⟨x, ⟨hx, hx'⟩, h2⟩ := existsUnique_least s hD ⟨d, hd⟩
    obtain ⟨R, hR⟩ : ∃ R, R = {p : (β → M) × (β → M) | s p.1 p.2} := ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver A R := hR ▸ hs.definable
    -- the least element is definable
    have h3 : L.IsDefinableSetOver A {x} := by
      have h4 : {x} = {y | y ∈ D ∧ ∀ z, z ∈ D → (z, y) ∉ R} := by
        ext y
        rw [hR]
        exact ⟨fun h => h ▸ ⟨hx, hx'⟩, fun h => h2 y h⟩
      rw [h4]
      unfold IsDefinableSetOver
      simp only [mem_ofPred_eq]
      fun_prop (disch := assumption)
    by_cases h4 : d = x
    · exact h4 ▸ h3
    · refine ih (D \ {x}).ncard ?_ hD.sdiff ?_ ⟨hd, h4⟩ rfl
      · rw [← hn]
        exact ncard_sdiff_singleton_lt_of_mem hx hD
      · unfold IsDefinableSetOver
        simp only [mem_sdiff]
        fun_prop (disch := assumption)

/-- All subsets of a finite definable set are definable, if there is a definable order. -/
theorem IsDefinableOrder.isDefinableSetOver_of_subset (hs : IsDefinableOrder L A s)
    {D D' : Set (β → M)} (hD : D.Finite) (hD' : L.IsDefinableSetOver A D) (h : D' ⊆ D) :
    L.IsDefinableSetOver A D' :=
  .of_finite (hD.subset h) fun _ hd => hs.isDefinableSetOver_singleton hD hD' (h hd)

end Finite

/-! ### Definable groups -/

/-- Let `K` be a group whose elements are given by tuples from `M`, by a map `κ : K → (β → M)`. The
group is *definable* over `A`, with these coordinates, if an element is determined by its
coordinates and if the graph of the multiplication is definable with parameters from `A`. If `β` is
finite, as it is in all theorems, then the set of all tuples `κ(x)` is definable, too. -/
structure IsDefinableGroup (L : Language.{u, v}) {M : Type*} [L.Structure M] (A : Set M)
    {K : Type*} [Group K] {β : Type} (κ : K → β → M) : Prop where
  /-- An element of the group is determined by its coordinates. -/
  injective : Function.Injective κ
  /-- The multiplication is definable. -/
  definable_mul : L.IsDefinableSetOver A {p : (β ⊕ β) ⊕ β → M |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))}

variable {K G : Type*} [Group K] [Group G] {α β : Type}

namespace IsDefinableGroup

theorem mono {κ : K → β → M} {B : Set M} (hκ : IsDefinableGroup L A κ) (h : A ⊆ B) :
    IsDefinableGroup L B κ :=
  ⟨hκ.injective, hκ.definable_mul.mono h⟩

variable [Finite β] {κ : K → β → M}

/-- The underlying set of a definable group is definable. -/
theorem isDefinableSetOver_range (hκ : IsDefinableGroup L A κ) :
    L.IsDefinableSetOver A (range κ) := by
  obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
  have hP' : L.IsDefinableSetOver A P := hP ▸ hκ.definable_mul
  have h1 : range κ = {p | ∃ w w' : β → M, Sum.elim (Sum.elim p w) w' ∈ P} := by
    ext p
    simp only [mem_ofPred_eq, hP, eq_sumElim_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨κ x, κ (x * x), x, x, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨w, w', x, y, ⟨h2, -⟩, -⟩
      exact ⟨x, h2.symm⟩
  rw [h1]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

omit [Finite β] in
/-- The neutral element of a definable group is definable. -/
theorem isDefinableSetOver_one (hκ : IsDefinableGroup L A κ) : L.IsDefinableSetOver A {κ 1} := by
  obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
  have hP' : L.IsDefinableSetOver A P := hP ▸ hκ.definable_mul
  have h1 : {κ 1} = {p : β → M | Sum.elim (Sum.elim p p) p ∈ P} := by
    ext p
    simp only [mem_ofPred_eq, mem_singleton_iff, hP, eq_sumElim_iff]
    constructor
    · rintro rfl
      exact ⟨1, 1, ⟨rfl, rfl⟩, congrArg κ (mul_one 1).symm⟩
    · rintro ⟨x, y, ⟨h2, h3⟩, h4⟩
      have h5 : x * y = x := hκ.injective (h4.symm.trans h2)
      obtain rfl : y = 1 := mul_eq_left.1 h5
      exact h3
  rw [h1]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- The centre of a definable group is definable. -/
theorem isDefinableSetOver_center (hκ : IsDefinableGroup L A κ) :
    L.IsDefinableSetOver A (κ '' (Subgroup.center K : Set K)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
  have hP' : L.IsDefinableSetOver A P := hP ▸ hκ.definable_mul
  obtain ⟨R, hR⟩ : ∃ R, R = range κ := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver A R := hR ▸ hκ.isDefinableSetOver_range
  have h1 : κ '' (Subgroup.center K : Set K) = {p | p ∈ R ∧ ∀ w : β → M, w ∈ R →
      ∃ w' : β → M, Sum.elim (Sum.elim p w) w' ∈ P ∧ Sum.elim (Sum.elim w p) w' ∈ P} := by
    ext p
    simp only [mem_ofPred_eq, hP, hR, eq_sumElim_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact ⟨κ (x * y), ⟨x, y, ⟨rfl, rfl⟩, rfl⟩,
        ⟨y, x, ⟨rfl, rfl⟩, congrArg κ (Subgroup.mem_center_iff.1 hx y).symm⟩⟩
    · rintro ⟨⟨x, rfl⟩, h⟩
      refine ⟨x, Subgroup.mem_center_iff.2 fun y => ?_, rfl⟩
      obtain ⟨w', ⟨x₁, y₁, ⟨h2, h3⟩, h4⟩, ⟨y₂, x₂, ⟨h5, h6⟩, h7⟩⟩ := h (κ y) ⟨y, rfl⟩
      obtain rfl := hκ.injective h2
      obtain rfl := hκ.injective h3
      obtain rfl := hκ.injective h5
      obtain rfl := hκ.injective h6
      exact hκ.injective (h7.symm.trans h4)
  rw [h1]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- **Definable representatives.** Let `q : K → G` be a surjective homomorphism with a finite
kernel, where the group `K` and the kernel are definable. If `M` has a definable order, then we can
choose an element `m(g)` of `K` over every `g ∈ G` such that the set of the chosen elements is
definable and `m(1) = 1`. For `g ≠ 1`, the element `m(g)` is the least of the finitely many elements
over `g` in a lexicographic order. -/
theorem exists_definable_section (hκ : IsDefinableGroup L A κ) {r : M → M → Prop}
    (hr : IsDefinableOrder L A r) {q : K →* G} (hq : Function.Surjective q) (hN : Finite q.ker)
    (hN' : L.IsDefinableSetOver A (κ '' (q.ker : Set K))) :
    ∃ m : G → K, (∀ g, q (m g) = g) ∧ m 1 = 1 ∧
      L.IsDefinableSetOver A (range fun g => κ (m g)) := by
  classical
  obtain ⟨s, hs⟩ := hr.exists_tuple β
  have h0 : IsStrictTotalOrder (β → M) s := hs.toIsStrictTotalOrder
  have h1 : ∀ g, ∃ x, q x = g ∧ ∀ y, q y = g → ¬ s (κ y) (κ x) := by
    intro g
    obtain ⟨x, rfl⟩ := hq g
    have h2 : {y | q y = q x}.Finite := by
      refine ((toFinite (q.ker : Set K)).image fun z => x * z).subset fun y hy => ?_
      refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact hy.symm
    obtain ⟨_, ⟨⟨y, hy, rfl⟩, h3⟩, -⟩ := existsUnique_least s (h2.image κ) ⟨κ x, x, rfl, rfl⟩
    exact ⟨y, hy, fun z hz => h3 _ ⟨z, hz, rfl⟩⟩
  choose m hm hm' using h1
  refine ⟨fun g => if g = 1 then 1 else m g, fun g => ?_, by simp, ?_⟩
  · by_cases hg : g = 1
    · simp [hg]
    · simp [hg, hm]
  · obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
      ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
    have hP' : L.IsDefinableSetOver A P := hP ▸ hκ.definable_mul
    obtain ⟨R, hR⟩ : ∃ R, R = range κ := ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver A R := hR ▸ hκ.isDefinableSetOver_range
    obtain ⟨N, hN⟩ : ∃ N, N = κ '' (q.ker : Set K) := ⟨_, rfl⟩
    have hN'' : L.IsDefinableSetOver A N := hN ▸ hN'
    obtain ⟨O, hO⟩ : ∃ O : Set (β → M), O = {κ 1} := ⟨_, rfl⟩
    have hO' : L.IsDefinableSetOver A O := hO ▸ hκ.isDefinableSetOver_one
    obtain ⟨T, hT⟩ : ∃ T, T = {p : (β → M) × (β → M) | s p.1 p.2} := ⟨_, rfl⟩
    have hT' : L.IsDefinableSetOver A T := hT ▸ hs.definable
    have h2 : (range fun g => κ (if g = 1 then 1 else m g)) = {p | p ∈ O ∨ (p ∈ R ∧ p ∉ N) ∧
        ∀ w z : β → M, z ∈ N ∧ Sum.elim (Sum.elim z p) w ∈ P → (w, p) ∉ T} := by
      ext p
      simp only [mem_ofPred_eq, hP, hR, hN, hO, hT, eq_sumElim_iff, mem_singleton_iff, Sum.elim_inl,
        Sum.elim_inr]
      constructor
      · rintro ⟨g, rfl⟩
        by_cases hg : g = 1
        · left
          simp [hg]
        · right
          simp only [hg, ite_false]
          refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
          · rintro ⟨z, hz, h3⟩
            obtain rfl := hκ.injective h3
            exact hg ((hm g).symm.trans hz)
          · rintro w z ⟨⟨z, hz, rfl⟩, x, y, ⟨h3, h4⟩, h5⟩
            obtain rfl : w = κ (x * y) := h5
            obtain rfl := hκ.injective h3
            obtain rfl := hκ.injective h4
            exact hm' g _ (by rw [map_mul, hm, (MonoidHom.mem_ker).1 hz, one_mul])
      · rintro (rfl | ⟨⟨⟨x, rfl⟩, h3⟩, h4⟩)
        · exact ⟨1, by simp⟩
        · have h5 : q x ≠ 1 := fun h => h3 ⟨x, h, rfl⟩
          refine ⟨q x, ?_⟩
          simp only [h5, ite_false]
          -- both elements are the least element over `q(x)`
          have h6 : ¬ s (κ (m (q x))) (κ x) := h4 _ (κ (m (q x) * x⁻¹))
            ⟨⟨_, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, hm, map_inv, mul_inv_cancel],
              rfl⟩, m (q x) * x⁻¹, x, ⟨rfl, rfl⟩, by rw [inv_mul_cancel_right]⟩
          exact h0.trichotomous _ _ h6 (hm' (q x) x rfl)
    rw [h2]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

end IsDefinableGroup

/-! ### Definable quotients -/

/-- Let `q : K → G` be a homomorphism, and suppose that the elements of `K` and `G` are given by
tuples from `M`, by maps `κ : K → (β → M)` and `ι : G → (α → M)`. We say that `G` is a *definable
quotient* of `K` over `A` if `K` is a definable group, `q` is surjective and has a finite kernel, an
element of `G` is determined by its coordinates, and the graph of `q` is definable. All this with
parameters from `A`. Then `G` is a definable group, too (`P0109.IsDefinableQuotient.target`). -/
structure IsDefinableQuotient (L : Language.{u, v}) {M : Type*} [L.Structure M] (A : Set M)
    {K G : Type*} [Group K] [Group G] {α β : Type} (q : K →* G) (κ : K → β → M) (ι : G → α → M) :
    Prop where
  /-- The group `K` is definable. -/
  source : IsDefinableGroup L A κ
  /-- The homomorphism is surjective. -/
  surjective : Function.Surjective q
  /-- The kernel is finite. -/
  finite_ker : Finite q.ker
  /-- An element of `G` is determined by its coordinates. -/
  injective_target : Function.Injective ι
  /-- The homomorphism is definable. -/
  definable_map : L.IsDefinableSetOver A {p : β ⊕ α → M | ∃ x : K, p = Sum.elim (κ x) (ι (q x))}

/-- A definable group is a definable quotient of itself. -/
theorem IsDefinableGroup.isDefinableQuotient_id [Finite β] {κ : K → β → M}
    (hκ : IsDefinableGroup L A κ) : IsDefinableQuotient L A (MonoidHom.id K) κ κ where
  source := hκ
  surjective := Function.surjective_id
  finite_ker := by
    rw [MonoidHom.ker_id]
    infer_instance
  injective_target := hκ.injective
  definable_map := by
    obtain ⟨R, hR⟩ : ∃ R, R = range κ := ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver A R := hR ▸ hκ.isDefinableSetOver_range
    have h : {p : β ⊕ β → M | ∃ x : K, p = Sum.elim (κ x) (κ (MonoidHom.id K x))} =
        {p | (fun b => p (.inl b)) ∈ R ∧ (fun b => p (.inl b)) = fun b => p (.inr b)} := by
      ext p
      simp only [mem_ofPred_eq, hR, eq_sumElim_iff]
      constructor
      · rintro ⟨x, h1, h2⟩
        exact ⟨⟨x, h1.symm⟩, h1.trans h2.symm⟩
      · rintro ⟨⟨x, h1⟩, h2⟩
        exact ⟨x, h1.symm, h2.symm.trans h1.symm⟩
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

/-- **Quotients by finite subgroups are definable.** Let `K` be a definable group, and let
`q : K → G` be a surjective homomorphism whose kernel is finite and definable. If `M` has a
definable order, then `G` has coordinates such that `G` and `q` are definable, with the same
parameters. The coordinates of `g ∈ G` are the coordinates of a distinguished element of `K`
over `g`. -/
theorem IsDefinableGroup.exists_isDefinableQuotient [Finite β] {κ : K → β → M}
    (hκ : IsDefinableGroup L A κ) {r : M → M → Prop} (hr : IsDefinableOrder L A r) {q : K →* G}
    (hq : Function.Surjective q) (hN : Finite q.ker)
    (hN' : L.IsDefinableSetOver A (κ '' (q.ker : Set K))) :
    ∃ ι : G → β → M, IsDefinableQuotient L A q κ ι := by
  obtain ⟨m, hm, -, hT⟩ := hκ.exists_definable_section hr hq hN hN'
  refine ⟨fun g => κ (m g), hκ, hq, hN, fun g h hgh => ?_, ?_⟩
  · rw [← hm g, ← hm h, hκ.injective hgh]
  · obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
      ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
    have hP' : L.IsDefinableSetOver A P := hP ▸ hκ.definable_mul
    obtain ⟨N, hN⟩ : ∃ N, N = κ '' (q.ker : Set K) := ⟨_, rfl⟩
    have hN'' : L.IsDefinableSetOver A N := hN ▸ hN'
    obtain ⟨T, hT⟩ : ∃ T, T = range fun g => κ (m g) := ⟨_, rfl⟩
    have hT' : L.IsDefinableSetOver A T := by rwa [hT]
    have h : {p : β ⊕ β → M | ∃ x : K, p = Sum.elim (κ x) (κ (m (q x)))} =
        {p | (fun b => p (.inr b)) ∈ T ∧ ∃ z : β → M, z ∈ N ∧
          Sum.elim (Sum.elim z fun b => p (.inr b)) (fun b => p (.inl b)) ∈ P} := by
      ext p
      simp only [mem_ofPred_eq, hP, hN, hT, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨x, h1, h2⟩
        refine ⟨⟨q x, h2.symm⟩, _, ⟨x * (m (q x))⁻¹, ?_, rfl⟩, x * (m (q x))⁻¹, m (q x),
          ⟨rfl, h2⟩, by rw [inv_mul_cancel_right, h1]⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hm, mul_inv_cancel]
      · rintro ⟨⟨g, h1⟩, z, ⟨z, hz, rfl⟩, x, y, ⟨h2, h3⟩, h4⟩
        obtain rfl := hκ.injective h2
        obtain rfl := hκ.injective (h1.trans h3)
        have h5 : q (z * m g) = g := by rw [map_mul, (MonoidHom.mem_ker).1 hz, one_mul, hm]
        exact ⟨z * m g, h4, by rw [h5, h3]⟩
    rw [h]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

namespace IsDefinableQuotient

variable {q : K →* G} {κ : K → β → M} {ι : G → α → M}

/-- A definable quotient of a definable group is a definable group. -/
theorem target [Finite β] (hq : IsDefinableQuotient L A q κ ι) : IsDefinableGroup L A ι := by
  refine ⟨hq.injective_target, ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → M | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver A R := hR ▸ hq.definable_map
  obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
  have hP' : L.IsDefinableSetOver A P := hP ▸ hq.source.definable_mul
  have h : {p : (α ⊕ α) ⊕ α → M | ∃ g h : G, p = Sum.elim (Sum.elim (ι g) (ι h)) (ι (g * h))} =
      {p | ∃ w w' w'' : β → M, Sum.elim (Sum.elim w w') w'' ∈ P ∧
        Sum.elim w (fun a => p (.inl (.inl a))) ∈ R ∧
        Sum.elim w' (fun a => p (.inl (.inr a))) ∈ R ∧
        Sum.elim w'' (fun a => p (.inr a)) ∈ R} := by
    ext p
    simp only [mem_ofPred_eq, hR, hP, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨g, h, ⟨h1, h2⟩, h3⟩
      obtain ⟨x, rfl⟩ := hq.surjective g
      obtain ⟨y, rfl⟩ := hq.surjective h
      exact ⟨κ x, κ y, κ (x * y), ⟨x, y, ⟨rfl, rfl⟩, rfl⟩, ⟨x, rfl, h1⟩, ⟨y, rfl, h2⟩,
        ⟨x * y, rfl, by rw [h3, map_mul]⟩⟩
    · rintro ⟨w, w', w'', ⟨x, y, ⟨h1, h2⟩, h3⟩, ⟨x', h4, h5⟩, ⟨y', h6, h7⟩, ⟨u, h8, h9⟩⟩
      obtain rfl := hq.source.injective (h1.symm.trans h4)
      obtain rfl := hq.source.injective (h2.symm.trans h6)
      obtain rfl := hq.source.injective (h3.symm.trans h8)
      exact ⟨q x, q y, ⟨h5, h7⟩, by rw [h9, map_mul]⟩
  rw [h]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- The kernel of a definable quotient is definable. -/
theorem isDefinableSetOver_ker [Finite α] [Finite β] (hq : IsDefinableQuotient L A q κ ι) :
    L.IsDefinableSetOver A (κ '' (q.ker : Set K)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → M | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver A R := hR ▸ hq.definable_map
  obtain ⟨O, hO⟩ : ∃ O : Set (β → M), O = {κ 1} := ⟨_, rfl⟩
  have hO' : L.IsDefinableSetOver A O := hO ▸ hq.source.isDefinableSetOver_one
  have h : κ '' (q.ker : Set K) = {p | ∃ (w : β → M) (a : α → M), w ∈ O ∧ Sum.elim w a ∈ R ∧
      Sum.elim p a ∈ R} := by
    ext p
    simp only [mem_ofPred_eq, hR, hO, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr,
      mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨κ 1, ι (q 1), rfl, ⟨1, rfl, rfl⟩, z, rfl, by rw [(MonoidHom.mem_ker).1 hz, map_one]⟩
    · rintro ⟨w, a, rfl, ⟨x, h1, h2⟩, y, h3, h4⟩
      obtain rfl := hq.source.injective h1
      refine ⟨y, ?_, h3.symm⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← map_one q]
      exact hq.injective_target (h4.symm.trans h2)
  rw [h]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- If `G` is a definable quotient of `K` with respect to two systems of coordinates of `G`, then
the change of coordinates is definable. -/
theorem isDefinableSetOver_change [Finite β] {α' : Type} {ι' : G → α' → M}
    (hq : IsDefinableQuotient L A q κ ι) (hq' : IsDefinableQuotient L A q κ ι') :
    L.IsDefinableSetOver A {p : α ⊕ α' → M | ∃ g : G, p = Sum.elim (ι g) (ι' g)} := by
  obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → M | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver A R := hR ▸ hq.definable_map
  obtain ⟨T, hT⟩ : ∃ T, T = {p : β ⊕ α' → M | ∃ x : K, p = Sum.elim (κ x) (ι' (q x))} := ⟨_, rfl⟩
  have hT' : L.IsDefinableSetOver A T := hT ▸ hq'.definable_map
  have h : {p : α ⊕ α' → M | ∃ g : G, p = Sum.elim (ι g) (ι' g)} =
      {p | ∃ w : β → M, Sum.elim w (fun a => p (.inl a)) ∈ R ∧
        Sum.elim w (fun a => p (.inr a)) ∈ T} := by
    ext p
    simp only [mem_ofPred_eq, hR, hT, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨g, h1, h2⟩
      obtain ⟨x, rfl⟩ := hq.surjective g
      exact ⟨κ x, ⟨x, rfl, h1⟩, x, rfl, h2⟩
    · rintro ⟨w, ⟨x, h1, h2⟩, y, h3, h4⟩
      obtain rfl := hq.source.injective (h1.symm.trans h3)
      exact ⟨q x, h2, h4⟩
  rw [h]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

variable {Γ E : Type*} [Group Γ] [Group E] {S : GroupExtension Γ E G}

/-- **Definable cocycles.** Suppose that `M` has a definable order, and let `G` be a definable
quotient of `K`. If the homomorphism `q : K → G` has a lift to an extension of `G` by `Γ`, and if
the values of the lift commute with the elements of `Γ`, then the extension has a definable cocycle,
with the same parameters. -/
theorem hasDefinableCocycle [Finite α] [Finite β] {r : M → M → Prop} (hr : IsDefinableOrder L A r)
    (hq : IsDefinableQuotient L A q κ ι) {ℓ : K →* E} (hℓ : S.rightHom.comp ℓ = q)
    (hℓΓ : ∀ (x : K) (γ : Γ), Commute (ℓ x) (S.inl γ)) : HasDefinableCocycle L A S ι := by
  have hℓ' : ∀ x, S.rightHom (ℓ x) = q x := DFunLike.congr_fun hℓ
  obtain ⟨m, hm, hm1, hmA⟩ := hq.source.exists_definable_section hr hq.surjective hq.finite_ker
    hq.isDefinableSetOver_ker
  refine ⟨⟨fun g => ℓ (m g), fun g => (hℓ' _).trans (hm g)⟩, ?_, fun g => hℓΓ (m g), fun γ => ?_⟩
  · exact (congrArg ℓ hm1).trans (map_one ℓ)
  · -- the value of the cocycle at `(g,h)` is `γ` if and only if `m(g) m(h) = z m(gh)` for an
    -- element `z` of the kernel with `ℓ(z) = γ`
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = κ '' {z : K | z ∈ q.ker ∧ ℓ z = S.inl γ} := ⟨_, rfl⟩
    have hZ' : L.IsDefinableSetOver A Z := by
      obtain ⟨s, hs⟩ := hr.exists_tuple β
      have h1 : Finite q.ker := hq.finite_ker
      rw [hZ]
      exact hs.isDefinableSetOver_of_subset ((toFinite (q.ker : Set K)).image κ)
        hq.isDefinableSetOver_ker (image_mono fun z hz => hz.1)
    obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → M | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver A R := hR ▸ hq.definable_map
    obtain ⟨P, hP⟩ : ∃ P, P = {p : (β ⊕ β) ⊕ β → M |
      ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
    have hP' : L.IsDefinableSetOver A P := hP ▸ hq.source.definable_mul
    obtain ⟨T, hT⟩ : ∃ T, T = range fun g => κ (m g) := ⟨_, rfl⟩
    have hT' : L.IsDefinableSetOver A T := by rwa [hT]
    have h : {p : α ⊕ α → M | ∃ g h : G, p = Sum.elim (ι g) (ι h) ∧
          ℓ (m g) * ℓ (m h) = S.inl γ * ℓ (m (g * h))} =
        {p | ∃ w w' w'' z u : β → M, (w ∈ T ∧ w' ∈ T ∧ w'' ∈ T) ∧ z ∈ Z ∧
          (Sum.elim (Sum.elim w w') u ∈ P ∧ Sum.elim (Sum.elim z w'') u ∈ P) ∧
          Sum.elim w (fun a => p (.inl a)) ∈ R ∧ Sum.elim w' (fun a => p (.inr a)) ∈ R} := by
      ext p
      simp only [mem_ofPred_eq, hR, hP, hT, hZ, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨g, h, ⟨h1, h2⟩, h3⟩
        refine ⟨κ (m g), κ (m h), κ (m (g * h)), κ (m g * m h * (m (g * h))⁻¹), κ (m g * m h),
          ⟨⟨g, rfl⟩, ⟨h, rfl⟩, g * h, rfl⟩, ⟨_, ⟨?_, ?_⟩, rfl⟩,
          ⟨⟨_, _, ⟨rfl, rfl⟩, rfl⟩, _, _, ⟨rfl, rfl⟩, by rw [inv_mul_cancel_right]⟩,
          ⟨m g, rfl, by rw [hm, h1]⟩, m h, rfl, by rw [hm, h2]⟩
        · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hm, hm, hm, mul_inv_cancel]
        · rw [map_mul, map_mul, map_inv, h3, mul_inv_cancel_right]
      · rintro ⟨w, w', w'', z, u, ⟨⟨g, rfl⟩, ⟨h, rfl⟩, ⟨k, rfl⟩⟩, ⟨z, ⟨hz, hz'⟩, rfl⟩,
          ⟨⟨x, y, ⟨h1, h2⟩, h3⟩, z', y', ⟨h4, h5⟩, h6⟩, ⟨x₁, h7, h8⟩, y₁, h9, h10⟩
        obtain rfl := hq.source.injective h1
        obtain rfl := hq.source.injective h2
        obtain rfl := hq.source.injective h4
        obtain rfl := hq.source.injective h5
        obtain rfl := hq.source.injective h7
        obtain rfl := hq.source.injective h9
        have h11 : m g * m h = z * m k := hq.source.injective (h3.symm.trans h6)
        have h12 : k = g * h := by
          have h13 := congrArg q h11
          rwa [map_mul, map_mul, hm, hm, hm, (MonoidHom.mem_ker).1 hz, one_mul, eq_comm] at h13
        refine ⟨g, h, ⟨by rw [h8, hm], by rw [h10, hm]⟩, ?_⟩
        rw [← map_mul, h11, map_mul, hz', h12]
    refine isDefinableSetOver_iff_definable.1 ?_
    refine (congrArg (L.IsDefinableSetOver A) h).mpr ?_
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)

/-- **Definable extensions.** Suppose that `M` has a definable order, and let `G` be a definable
quotient of `K`. If the homomorphism `q : K → G` has a lift to an extension of `G` by a finite group
`Γ`, and if the values of the lift commute with the elements of `Γ`, then the extension is
equivalent to a definable extension, with the same parameters. We assume that `M` contains `|Γ|`
definable elements. -/
theorem hasDefinableModel [Finite α] [Finite β] [Finite Γ] {r : M → M → Prop}
    (hr : IsDefinableOrder L A r) (hq : IsDefinableQuotient L A q κ ι) {ℓ : K →* E}
    (hℓ : S.rightHom.comp ℓ = q) (hℓΓ : ∀ (x : K) (γ : Γ), Commute (ℓ x) (S.inl γ))
    (hM : ∃ t : Γ → M, Function.Injective t ∧ ∀ γ, A.Definable₁ L {t γ}) :
    HasDefinableModel L A S ι :=
  (hq.hasDefinableCocycle hr hℓ hℓΓ).hasDefinableModel hq.injective_target
    (isDefinableSetOver_iff_definable.1 hq.target.isDefinableSetOver_range)
    (isDefinableSetOver_iff_definable.1 hq.target.definable_mul) hM

end IsDefinableQuotient

/-! ### The order of a field -/

section Field

variable {F : Type*} [Field F] [IsSemireal F] [L.Structure F] [DefinableField L F] {A : Set F}

/-- Let `F` be a formally real field such that for every `a ∈ F` one of the elements `a` and `-a` is
a square, for example a real closed field. Then the order of `F` is definable without parameters:
`a < b` means that `b - a` is a square different from `0`. -/
theorem isDefinableOrder_isSquare_sub (hF : ∀ a : F, IsSquare a ∨ IsSquare (-a)) :
    IsDefinableOrder L A fun a b : F => a ≠ b ∧ IsSquare (b - a) := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := F)
  have h : ∀ a b : F, a ≠ b ∧ IsSquare (b - a) ↔ a < b := fun a b => by
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne (sub_nonneg.1 h2.nonneg) h1
    · intro h1
      refine ⟨h1.ne, (hF (b - a)).resolve_right fun h2 => ?_⟩
      have h3 := h2.nonneg
      rw [neg_sub, sub_nonneg] at h3
      exact absurd h1 (not_lt.2 h3)
  refine
    { irrefl := fun a h1 => h1.1 rfl
      trans := fun a b c h1 h2 => (h a c).2 (lt_trans ((h a b).1 h1) ((h b c).1 h2))
      trichotomous := fun a b h1 h2 => le_antisymm (not_lt.1 fun h3 => h2 ((h b a).2 h3))
        (not_lt.1 fun h3 => h1 ((h a b).2 h3))
      definable := ?_ }
  unfold IsDefinableSetOver IsSquare
  simp only [mem_ofPred_eq, ne_eq]
  fun_prop

end Field

/-- The definable double covers of the file `Formalized.P0109.DefinableDoubleCover` are a special
case of definable quotients. -/
theorem IsDefinableDoubleCover.isDefinableQuotient {F : Type*} [Field F] [L.Structure F]
    {K G : Type*} [Group K] [Group G] {α β : Type} {q : K →* G} {ε : K} {κ : K → β → F}
    {ι : G → α → F} (hq : IsDefinableDoubleCover L q ε κ ι) :
    IsDefinableQuotient L (∅ : Set F) q κ ι where
  source := ⟨hq.injective_source, hq.definable_mul⟩
  surjective := hq.surjective
  finite_ker := hq.toIsDoubleCover.finite_ker
  injective_target := hq.injective_target
  definable_map := hq.definable_map

end P0109
