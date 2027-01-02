module

public import Formalized.P0010.LabelGroup
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Finite sets of differences

Let `M` be a strongly minimal structure whose elements are points of `K^d`, where `K` is a saturated
o-minimal field, and let `lab ξ ∈ M` be labels for the elements `ξ` of an infinitesimal
neighbourhood of `0` in the additive group `K^d` (`P0010.BigPair.LabelGroup`). The difference
`x - y` of two infinitesimal elements does not change if the same element is added to `x` and to
`y`. In this file we see the difference in the structure `M`, up to finitely many possibilities.

Fix two generic elements `f₁` and `f₂` of the infinitesimal neighbourhood, and let `A` be the
algebraic closure in `M` of their labels and the finitely many fixed elements of the label group. An
element `x` is represented by the pair `(lab (x + f₁), lab (x + f₂))` of labels (`LabelGroup.pair`).
There is a set `X` of pairs that is definable over `A` in `M` and minimal, and a relation between
two pairs `u`, `v` and an element `z` of `M`, written `z ∈ δ(u, v)`, such that all sets `δ(u, v)`
are finite, and near four generic points the set `δ(u, v)` for the pairs `u` and `v` of `x` and `y`
is nonempty and depends only on `x - y` (`LabelGroup.PreFrame`, `LabelGroup.exists_preFrame`).

## The proof

The label of `x - y` is algebraic over the labels of `x + f₁` and `y + f₁`, and it is algebraic over
the labels of `x + f₂` and `y + f₂`. Let `δ(u, v)` be the set of all `z` that satisfy both of the
corresponding relations with finitely many solutions (`P0010.exists_relation`). The labels of
`x - y`, `y + f₁` and `y + f₂` are independent in the strongly minimal structure `M`. So an element
that is algebraic over the first pair and over the second pair is algebraic over the label of
`x - y`. Hence all elements of `δ(u, v)` are definable over `x - y` in `K`. So for one generic pair
the set `δ(u, v)` is given by a definable function of `x - y`, and this remains true near this pair.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy
open ClosureOperator (mem_closure_trans)

universe u v u' v' w

namespace P0010

/-! ### Algebraic relations between three elements -/

section Relations

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {B : Set M}

/-- Suppose that `a` is algebraic over `B`, `b`, `c`, and that `c` is algebraic over `B`, `a`, `b`.
Then `(a, b, c)` belongs to a relation that is definable over `B`, such that `b` and `c` determine
`a`, and `a` and `b` determine `c`, up to a bounded number of possibilities. -/
theorem exists_relation {a b c : M} (ha : a ∈ L.acl M (B ∪ {b, c}))
    (hc : c ∈ L.acl M (B ∪ {a, b})) :
    ∃ (Z : Set ((M × M) × M)) (N : ℕ), L.IsDefinableSetOver B Z ∧ ((a, b), c) ∈ Z ∧
      (∀ b c, {a | ((a, b), c) ∈ Z}.encard ≤ N) ∧ ∀ a b, {c | ((a, b), c) ∈ Z}.encard ≤ N := by
  rw [← range_vecCons_pair] at ha hc
  obtain ⟨S₁, N₁, hS₁, h₁, hN₁⟩ := exists_definable_of_mem_acl ha
  obtain ⟨S₂, N₂, hS₂, h₂, hN₂⟩ := exists_definable_of_mem_acl hc
  refine ⟨{q | (![q.1.2, q.2], q.1.1) ∈ S₁ ∧ (![q.1.1, q.1.2], q.2) ∈ S₂}, N₁ + N₂, ?_, ⟨h₁, h₂⟩,
    fun b c => ?_, fun a b => ?_⟩
  · change L.DefinableOver B fun q : (M × M) × M => (![q.1.2, q.2], q.1.1) ∈ S₁ ∧
      (![q.1.1, q.1.2], q.2) ∈ S₂
    fun_prop (disch := assumption)
  · refine (encard_le_encard ?_).trans ((hN₁ ![b, c]).trans ?_)
    · exact fun x hx => hx.1
    · exact_mod_cast Nat.le_add_right _ _
  · refine (encard_le_encard ?_).trans ((hN₂ ![a, b]).trans ?_)
    · exact fun x hx => hx.2
    · exact_mod_cast Nat.le_add_left _ _

/-- A version of `exists_relation` for finitely many triples. -/
theorem exists_relation_of_finite {ι : Type*} [Finite ι] {a b c : ι → M}
    (ha : ∀ i, a i ∈ L.acl M (B ∪ {b i, c i})) (hc : ∀ i, c i ∈ L.acl M (B ∪ {a i, b i})) :
    ∃ (Z : Set ((M × M) × M)) (N : ℕ), L.IsDefinableSetOver B Z ∧ (∀ i, ((a i, b i), c i) ∈ Z) ∧
      (∀ b c, {a | ((a, b), c) ∈ Z}.encard ≤ N) ∧ ∀ a b, {c | ((a, b), c) ∈ Z}.encard ≤ N := by
  have _ := Fintype.ofFinite ι
  choose Z N hZ h h₁ h₂ using fun i => exists_relation (ha i) (hc i)
  have key : ∀ S : ι → Set M, (∀ i, (S i).encard ≤ N i) →
      {m | ∃ i, m ∈ S i}.encard ≤ (∑ i, N i : ℕ) := by
    intro S hS
    rw [ofPred_exists]
    refine (encard_iUnion_le_of_fintype _).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => hS i
  refine ⟨{q | ∃ i, q ∈ Z i}, ∑ i, N i, ?_, fun i => ⟨i, h i⟩, fun b c => key _ fun i => h₁ i b c,
    fun a b => key _ fun i => h₂ i a b⟩
  change L.DefinableOver B fun q : (M × M) × M => ∃ i, q ∈ Z i
  exact DefinableOver.exists_finite fun i => hZ i

/-- If `(a, b, c)` belongs to a relation that is definable over `B`, and if there are only finitely
many `a'` such that `(a', b, c)` does, then `a` is algebraic over `B`, `b` and `c`. -/
theorem mem_acl_of_relation {Z : Set ((M × M) × M)} (hZ : L.IsDefinableSetOver B Z) {a b c : M}
    (h : ((a, b), c) ∈ Z) (hf : {a | ((a, b), c) ∈ Z}.Finite) : a ∈ L.acl M (B ∪ {b, c}) := by
  have hb : b ∈ L.dcl M (B ∪ {b, c}) := (L.dcl M).le_closure _ (.inr (.inl rfl))
  have hc : c ∈ L.dcl M (B ∪ {b, c}) := (L.dcl M).le_closure _ (.inr (.inr rfl))
  have hZ' := hZ.mono (subset_union_left (t := {b, c}))
  refine mem_acl_of_finite (S := {a | ((a, b), c) ∈ Z}) ?_ hf h
  change L.DefinableOver (B ∪ {b, c}) fun a => ((a, b), c) ∈ Z
  fun_prop (disch := assumption)

end Relations

namespace BigPair

section Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}
  {BP : BigPair L K κ L' M d}

/-- The pair of the labels of `x + f₁` and `x + f₂`. -/
def LabelGroup.pair (G : BP.LabelGroup) (f : Fin 2 → Fin d → K) (x : Fin d → K) : Fin 2 → M :=
  fun k => G.lab (x + f k)

/-- A minimal set `X` of pairs of elements of `M`, and finite sets `δ(u, v)` for pairs `u`, `v`, all
definable in `M`, such that near four generic points the set `δ(u, v)` for the pairs that represent
`x` and `y` is nonempty and depends only on the difference of `x` and `y`. -/
structure LabelGroup.PreFrame (G : BP.LabelGroup) where
  /-- The two fixed elements `f₁` and `f₂`. -/
  f : Fin 2 → Fin d → K
  f_mem : ∀ k, f k ∈ mon L G.D₀ (0 : Fin d → K)
  /-- A small set over which `f₁` and `f₂` are defined. -/
  D₁ : Set K
  D₀_subset : G.D₀ ⊆ D₁
  f_crd : ∀ k, crd (f k) ⊆ L.dcl K D₁
  /-- The set of parameters in `M`. -/
  A : Set M
  crds_A : BP.crds A ⊆ L.dcl K D₁
  B_subset : G.B ⊆ A
  /-- A definable set of pairs. -/
  X : Set (Fin 2 → M)
  definable_X : L'.IsDefinableSetOver A X
  infinite_X : X.Infinite
  /-- The set `X` is minimal: every definable subset is finite or has a finite complement. -/
  minimal : ∀ S ⊆ X, L'.IsDefinableSetOver (Set.univ : Set M) S → S.Finite ∨ (X \ S).Finite
  /-- A bound for the number of the pairs in `X` with a given first component. -/
  m : ℕ
  fibre : ∀ y, {u ∈ X | u 0 = y}.encard ≤ m
  /-- Four infinitesimal elements. -/
  x : Fin 4 → Fin d → K
  x_mem : ∀ i, x i ∈ mon L G.D₀ (0 : Fin d → K)
  /-- The four elements are generic and independent over `D₁`. -/
  gen_x : IsGen L D₁ fun q : Fin 4 × Fin d => x q.1 q.2
  /-- A small set over which the four elements are defined. -/
  D₂ : Set K
  small : #D₂ < κ
  D₁_subset : D₁ ⊆ D₂
  x_crd : ∀ i, crd (x i) ⊆ L.dcl K D₂
  /-- Near the four elements the pairs of labels belong to `X`. -/
  mem_X : ∀ i, ∀ y ∈ mon L D₂ (x i), G.pair f y ∈ X
  /-- The finite set that represents the difference of two elements. -/
  δ : (Fin 2 → M) → (Fin 2 → M) → Set M
  definable_δ : L'.DefinableOver A fun q : ((Fin 2 → M) × (Fin 2 → M)) × M => q.2 ∈ δ q.1.1 q.1.2
  /-- A bound for the sizes of the following finite sets. -/
  N : ℕ
  δ_le : ∀ u v, (δ u v).encard ≤ N
  fibre_δ : ∀ z u, {v ∈ X | z ∈ δ u v}.encard ≤ N
  δ_nonempty : ∀ i j, i ≠ j → ∀ y ∈ mon L D₂ (x i), ∀ z ∈ mon L D₂ (x j),
    (δ (G.pair f y) (G.pair f z)).Nonempty
  /-- The set that represents the difference does not change if the same infinitesimal element is
  added to both elements. -/
  δ_add : ∀ i j, i ≠ j → ∀ y ∈ mon L D₂ (x i), ∀ z ∈ mon L D₂ (x j),
    ∀ a ∈ mon L D₂ (0 : Fin d → K),
      δ (G.pair f (y + a)) (G.pair f (z + a)) = δ (G.pair f y) (G.pair f z)

end Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}

namespace LabelGroup

variable (G : BP.LabelGroup) {D : Set K} {x y f f₁ f₂ : Fin d → K}

omit [OrderTopology K] in
/-- Let `x` and `y` be infinitesimal, generic and independent over a set `D` over which `f` is
definable. Then each of the labels of `x + f`, `x - y` and `y + f` is algebraic over the other two
and the fixed elements. -/
theorem lab_sub_mem_acl (hD : G.D₀ ⊆ L.dcl K D) (hf : f ∈ mon L G.D₀ (0 : Fin d → K))
    (hfD : crd f ⊆ L.dcl K D) (hx : x ∈ mon L G.D₀ (0 : Fin d → K))
    (hy : y ∈ mon L G.D₀ (0 : Fin d → K)) (h : IsGen L D (y, x)) :
    G.lab (x + f) ∈ L'.acl M (G.B ∪ {G.lab (x - y), G.lab (y + f)}) ∧
    G.lab (x - y) ∈ L'.acl M (G.B ∪ {G.lab (x + f), G.lab (y + f)}) ∧
    G.lab (y + f) ∈ L'.acl M (G.B ∪ {G.lab (x - y), G.lab (x + f)}) := by
  obtain ⟨hy', hx'⟩ := isGen_prod_iff.1 h
  have hyf : y + f ∈ mon L G.D₀ (0 : Fin d → K) := by simpa using add_mem_mon hy hf
  have h₁ : IsGen L G.D₀ (y + f, x - y) := by
    refine isGen_prod_iff.2 ⟨(hy'.add_right hfD).mono hD, ?_⟩
    refine (hx'.sub_right (subset_union_right.trans ((L.dcl K).le_closure _))).mono ?_
    refine union_subset (hD.trans ((L.dcl K).monotone subset_union_left)) ?_
    exact crd_add_subset (subset_union_right.trans ((L.dcl K).le_closure _))
      (hfD.trans ((L.dcl K).monotone subset_union_left))
  have h₂ := G.lab_mem_acl (sub_mem_mon hx hy) hyf (isGen_prod_comm.1 h₁)
  rwa [show x - y + (y + f) = x + f by abel, pair_comm (G.lab (y + f))] at h₂

omit [OrderTopology K] in
/-- Let `f₁` and `f₂` be infinitesimal, generic and independent over `D₀`, and let `x`, `y` be
infinitesimal, generic and independent over `D₀`, `f₁` and `f₂`. An element that is algebraic over
the labels of `x + f₁` and `y + f₁` and also over the labels of `x + f₂` and `y + f₂` is algebraic
over the label of `x - y`. -/
theorem mem_acl_lab_sub (hf₁ : f₁ ∈ mon L G.D₀ (0 : Fin d → K))
    (hf₂ : f₂ ∈ mon L G.D₀ (0 : Fin d → K)) (hf : IsGen L G.D₀ (f₁, f₂))
    (hx : x ∈ mon L G.D₀ (0 : Fin d → K)) (hy : y ∈ mon L G.D₀ (0 : Fin d → K))
    (h : IsGen L (G.D₀ ∪ crd (f₁, f₂)) (y, x)) {c : M}
    (h₁ : c ∈ L'.acl M (G.B ∪ {G.lab (x + f₁), G.lab (y + f₁)}))
    (h₂ : c ∈ L'.acl M (G.B ∪ {G.lab (x + f₂), G.lab (y + f₂)})) :
    c ∈ L'.acl M (G.B ∪ {G.lab (x - y)}) := by
  have hle := (L.dcl K).le_closure
  have hf₁D : crd f₁ ⊆ L.dcl K (G.D₀ ∪ crd (f₁, f₂)) := by
    rw [crd_prodMk]; exact fun z hz => hle _ (.inr (.inl hz))
  have hf₂D : crd f₂ ⊆ L.dcl K (G.D₀ ∪ crd (f₁, f₂)) := by
    rw [crd_prodMk]; exact fun z hz => hle _ (.inr (.inr hz))
  have hD : G.D₀ ⊆ L.dcl K (G.D₀ ∪ crd (f₁, f₂)) := subset_union_left.trans (hle _)
  have hsub : ∀ f, crd f ⊆ L.dcl K (G.D₀ ∪ crd (f₁, f₂)) → f ∈ mon L G.D₀ (0 : Fin d → K) →
      c ∈ L'.acl M (G.B ∪ {G.lab (x + f), G.lab (y + f)}) →
      c ∈ L'.acl M (G.B ∪ {G.lab (x - y)} ∪ {G.lab (y + f)}) := by
    intro f hfD hf' hc
    have h₃ := (G.lab_sub_mem_acl hD hf' hfD hx hy h).1
    have h₄ : G.B ∪ {G.lab (x + f), G.lab (y + f)} ⊆
        L'.acl M (G.B ∪ {G.lab (x - y)} ∪ {G.lab (y + f)}) := by
      have hle' := (L'.acl M).le_closure (G.B ∪ {G.lab (x - y)} ∪ {G.lab (y + f)})
      rintro z (hz | rfl | rfl)
      · exact hle' (.inl (.inl hz))
      · refine (L'.acl M).monotone ?_ h₃
        rintro z (hz | rfl | rfl)
        exacts [.inl (.inl hz), .inl (.inr rfl), .inr rfl]
      · exact hle' (.inr rfl)
    exact mem_closure_trans h₄ hc
  -- the label of `y + f₁` is not algebraic over the labels of `x - y` and `y + f₂`
  have hgen : IsGen L (G.D₀ ∪ crd (f₂, (y, x))) f₁ := by
    refine (isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.2 ⟨(isGen_prod_iff.1 hf).1,
      isGen_prod_iff.2 ⟨(isGen_prod_iff.1 hf).2, ?_⟩⟩))).2
    rwa [union_assoc, ← crd_prodMk]
  have hyD : crd y ⊆ L.dcl K (G.D₀ ∪ crd (f₂, (y, x))) := by
    rw [crd_prodMk, crd_prodMk]; exact fun z hz => hle _ (.inr (.inr (.inl hz)))
  have hxD : crd x ⊆ L.dcl K (G.D₀ ∪ crd (f₂, (y, x))) := by
    rw [crd_prodMk, crd_prodMk]; exact fun z hz => hle _ (.inr (.inr (.inr hz)))
  have hf₂D' : crd f₂ ⊆ L.dcl K (G.D₀ ∪ crd (f₂, (y, x))) := by
    rw [crd_prodMk]; exact fun z hz => hle _ (.inr (.inl hz))
  have hlab : ∀ {ξ : Fin d → K}, crd ξ ⊆ L.dcl K (G.D₀ ∪ crd (f₂, (y, x))) →
      crd (BP.emb (G.lab ξ)) ⊆ L.dcl K (G.D₀ ∪ crd (f₂, (y, x))) := fun hξ =>
    dcl_union_subset hξ ((G.crd_lab_subset _).trans
      ((L.dcl K).monotone (union_subset_union_left _ subset_union_left)))
  have hnot : G.lab (y + f₁) ∉ L'.acl M (G.B ∪ {G.lab (x - y)} ∪ {G.lab (y + f₂)}) := by
    refine G.lab_notMem_acl (D := G.D₀ ∪ crd (f₂, (y, x))) (subset_union_left.trans (hle _)) ?_
      (by simpa using add_mem_mon hy hf₁) (by
        rw [add_comm]; exact hgen.add_right hyD)
    rw [crds_union, crds_union, crds_singleton, crds_singleton]
    refine union_subset (union_subset (G.crds_B.trans ((L.dcl K).monotone subset_union_left)) ?_) ?_
    · exact hlab (crd_sub_subset hxD hyD)
    · exact hlab (crd_add_subset hyD hf₂D')
  by_contra hc
  have h₃ := BP.sm.isPregeometry_acl.hasSteinitzExchange _ ⟨hsub f₁ hf₁D hf₁ h₁, hc⟩
  refine hnot (mem_closure_trans ?_ h₃)
  refine union_subset (subset_union_left.trans ((L'.acl M).le_closure _)) ?_
  exact singleton_subset_iff.2 (hsub f₂ hf₂D hf₂ h₂)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The pair of labels that represents `x` is a definable function of `x` in `K`. -/
theorem definableOver_pair {f : Fin 2 → Fin d → K} (hD : G.D₀ ⊆ L.dcl K D)
    (hf : ∀ k, crd (f k) ⊆ L.dcl K D) :
    L.DefinableOver D fun x k => BP.emb (G.pair f x k) :=
  DefinableOver.pi fun k => (G.definable_lab.mono_dcl hD).comp
    (DefinableOver.id.add_tuple (DefinableOver.const_point (hf k)))

/-- Suppose that the finite sets `δ(u, v)` are given by a definable relation in `M`, and that for
one generic pair `(x, y)` the set `δ(u, v)` for the pairs `u` and `v` that represent `x` and `y` is
finite, nonempty, and algebraic over the label of `x - y`. Then near `x` and `y` the set `δ(u, v)`
is nonempty and depends only on the difference. -/
theorem difference_of_mem_mon {f : Fin 2 → Fin d → K} {D₁ D₂ : Set K} {A : Set M}
    {δ : (Fin 2 → M) → (Fin 2 → M) → Set M} (hA : BP.crds A ⊆ L.dcl K D₁)
    (hδ : L'.DefinableOver A fun q : ((Fin 2 → M) × (Fin 2 → M)) × M => q.2 ∈ δ q.1.1 q.1.2)
    (hD₁ : #D₁ < κ) (hD₀ : G.D₀ ⊆ L.dcl K D₁) (hf : ∀ k, crd (f k) ⊆ L.dcl K D₁)
    (hgen : IsGen L D₁ (x, y)) (hD₂ : D₁ ∪ crd (x, y) ⊆ L.dcl K D₂)
    (hfin : (δ (G.pair f x) (G.pair f y)).Finite)
    (hne : (δ (G.pair f x) (G.pair f y)).Nonempty)
    (hacl : ∀ m ∈ δ (G.pair f x) (G.pair f y), m ∈ L'.acl M (G.B ∪ {G.lab (x - y)}))
    {x' y' : Fin d → K} (hx' : x' ∈ mon L D₂ x) (hy' : y' ∈ mon L D₂ y) :
    (δ (G.pair f x') (G.pair f y')).Nonempty ∧ ∀ a ∈ mon L D₂ (0 : Fin d → K),
      δ (G.pair f (x' + a)) (G.pair f (y' + a)) = δ (G.pair f x') (G.pair f y') := by
  -- all elements of the finite set are values of functions of `x - y` that are definable over `D₀`
  have h₁ : ∀ m : δ (G.pair f x) (G.pair f y), ∃ g : (Fin d → K) → Fin d → K,
      L.DefinableOver G.D₀ g ∧ g (x - y) = BP.emb m := by
    refine fun m => exists_definableOver_eq (crd_subset_of_mem_acl ?_ (hacl m m.2))
    rw [crds_union, crds_singleton]
    exact union_subset (G.crds_B.trans ((L.dcl K).monotone subset_union_left))
      (G.crd_lab_subset _)
  choose g hg hgm using h₁
  have _ : Finite (δ (G.pair f x) (G.pair f y)) := hfin
  have _ : Nonempty (δ (G.pair f x) (G.pair f y)) := hne.to_subtype
  -- the condition that the finite set is given by these functions
  let P : (Fin d → K) × (Fin d → K) → Prop := fun p =>
    (∃ m, m ∈ δ (G.pair f p.1) (G.pair f p.2)) ∧
      ∀ m, m ∈ δ (G.pair f p.1) (G.pair f p.2) ↔ ∃ s, BP.emb m = g s (p.1 - p.2)
  have hP : L.DefinableOver D₁ P := by
    let _ := BP.plotSpace
    have h₂ : L.DefinableOver D₁ fun z : ((Fin d → K) × (Fin d → K)) × M =>
        z.2 ∈ δ (G.pair f z.1.1) (G.pair f z.1.2) := by
      have h₃ : L'.DefinableOver A fun t : Fin 5 → M => t 4 ∈ δ ![t 0, t 1] ![t 2, t 3] :=
        hδ.comp (g := fun t : Fin 5 → M => ((![t 0, t 1], ![t 2, t 3]), t 4)) (by fun_prop)
      have hp := G.definableOver_pair hD₀ hf
      have h₄ := BP.definableOver_comp (X := ((Fin d → K) × (Fin d → K)) × M) hA h₃
        (g := fun z => ![G.pair f z.1.1 0, G.pair f z.1.1 1, G.pair f z.1.2 0, G.pair f z.1.2 1,
          z.2]) (DefinableOver.pi fun i => by
            have h₅ : ∀ k, L.DefinableOver D₁ fun z : ((Fin d → K) × (Fin d → K)) × M =>
                BP.emb (G.pair f z.1.1 k) := fun k =>
              (DefinableOver.apply k).comp (hp.comp (DefinableOver.fst.comp DefinableOver.fst))
            have h₆ : ∀ k, L.DefinableOver D₁ fun z : ((Fin d → K) × (Fin d → K)) × M =>
                BP.emb (G.pair f z.1.2 k) := fun k =>
              (DefinableOver.apply k).comp (hp.comp (DefinableOver.snd.comp DefinableOver.fst))
            fin_cases i
            exacts [h₅ 0, h₅ 1, h₆ 0, h₆ 1, BP.definableOver_emb.comp DefinableOver.snd])
      have h₇ : ∀ u : Fin 2 → M, ![u 0, u 1] = u := fun u => by ext i; fin_cases i <;> rfl
      simpa [h₇] using h₄
    refine DefinableOver.and (BP.definableOver_exists h₂) (BP.definableOver_forall (h₂.iff ?_))
    refine DefinableOver.exists_finite fun s => DefinableOver.eq_tuple
      (BP.definableOver_emb.comp DefinableOver.snd) (((hg s).mono_dcl hD₀).comp ?_)
    exact DefinableOver.sub_tuple (DefinableOver.fst.comp DefinableOver.fst)
      (DefinableOver.snd.comp DefinableOver.fst)
  have hPxy : P (x, y) := by
    refine ⟨hne, fun m => ⟨fun hm => ⟨⟨m, hm⟩, (hgm ⟨m, hm⟩).symm⟩, ?_⟩⟩
    rintro ⟨s, hs⟩
    rw [BP.injective (hs.trans (hgm s))]
    exact s.2
  have key : ∀ {x' y'}, x' ∈ mon L D₂ x → y' ∈ mon L D₂ y → P (x', y') := fun hx' hy' =>
    hgen.of_mem_mon BP.big hD₁ hP hPxy hD₂ (prodMk_mem_mon_iff.2 ⟨hx', hy'⟩)
  refine ⟨(key hx' hy').1, fun a ha => ?_⟩
  have hx'a : x' + a ∈ mon L D₂ x := by simpa using add_mem_mon hx' ha
  have hy'a : y' + a ∈ mon L D₂ y := by simpa using add_mem_mon hy' ha
  ext m
  rw [(key hx'a hy'a).2 m, (key hx' hy').2 m]
  simp only [add_sub_add_right_eq_sub]

omit [OrderTopology K] in
/-- Let `f₁` and `f₂` be infinitesimal, generic and independent over `D₀`, and let `A` be the
algebraic closure in `M` of their labels and the fixed elements. For every infinitesimal `x` that is
generic over `f₁` and `f₂` the label of `x + f₂` is algebraic over `A` and the label of `x + f₁`,
and the label of `x + f₁` does not belong to `A`. -/
theorem lab_add_mem_acl (hf₁ : f₁ ∈ mon L G.D₀ (0 : Fin d → K))
    (hf₂ : f₂ ∈ mon L G.D₀ (0 : Fin d → K)) (hf : IsGen L G.D₀ (f₁, f₂))
    (hx : x ∈ mon L G.D₀ (0 : Fin d → K)) (h : IsGen L (G.D₀ ∪ crd (f₁, f₂)) x) :
    G.lab (x + f₂) ∈ L'.acl M (L'.acl M (G.B ∪ {G.lab f₁, G.lab f₂}) ∪ {G.lab (x + f₁)}) := by
  have hle := (L.dcl K).le_closure
  have hf₁D : crd f₁ ⊆ L.dcl K (G.D₀ ∪ crd (f₁, f₂)) := by
    rw [crd_prodMk]; exact fun z hz => hle _ (.inr (.inl hz))
  have hf₂D : crd f₂ ⊆ L.dcl K (G.D₀ ∪ crd (f₁, f₂)) := by
    rw [crd_prodMk]; exact fun z hz => hle _ (.inr (.inr hz))
  have hf' := isGen_prod_iff.1 hf
  -- the difference of `f₂` and `f₁` has a label in `A`
  have h₁ : IsGen L (G.D₀ ∪ crd f₁) (f₂ - f₁) :=
    hf'.2.sub_right (subset_union_right.trans (hle _))
  have h₂ : G.lab (f₂ - f₁) ∈ L'.acl M (G.B ∪ {G.lab f₁, G.lab f₂}) := by
    simpa using (G.lab_mem_acl hf₁ (sub_mem_mon hf₂ hf₁) (isGen_prod_iff.2 ⟨hf'.1, h₁⟩)).2.2
  have h₃ : IsGen L G.D₀ (f₂ - f₁, x + f₁) := by
    refine isGen_prod_iff.2 ⟨h₁.mono (subset_union_left.trans (hle _)), ?_⟩
    exact (h.add_right hf₁D).mono (union_subset (subset_union_left.trans (hle _))
      (crd_sub_subset hf₂D hf₁D))
  have h₄ := (G.lab_mem_acl (sub_mem_mon hf₂ hf₁) (by simpa using add_mem_mon hx hf₁) h₃).1
  rw [show f₂ - f₁ + (x + f₁) = x + f₂ by abel] at h₄
  refine (L'.acl M).monotone ?_ h₄
  rintro z (hz | rfl | rfl)
  · exact .inl ((L'.acl M).le_closure _ (.inl hz))
  · exact .inl h₂
  · exact .inr rfl

/-- The differences of the elements of a label group are represented by finite sets. -/
theorem exists_preFrame : Nonempty G.PreFrame := by
  have hK := BP.big
  have hle := (L.dcl K).le_closure
  -- the two elements `f₁`, `f₂` and the sets `D₁` and `A`
  obtain ⟨⟨f₁, f₂⟩, hfm, hfg⟩ :=
    hK.exists_mem_mon_isGen G.small G.small (0 : (Fin d → K) × (Fin d → K))
  obtain ⟨hf₁, hf₂⟩ := prodMk_mem_mon_iff.1 hfm
  let D₁ : Set K := G.D₀ ∪ crd (f₁, f₂)
  have hD₁ : #D₁ < κ := hK.mk_union_lt G.small (hK.mk_crd_lt _)
  have hD₀₁ : G.D₀ ⊆ L.dcl K D₁ := subset_union_left.trans (hle _)
  have hf₁D : crd f₁ ⊆ L.dcl K D₁ := fun z hz => hle _ (.inr (by rw [crd_prodMk]; exact .inl hz))
  have hf₂D : crd f₂ ⊆ L.dcl K D₁ := fun z hz => hle _ (.inr (by rw [crd_prodMk]; exact .inr hz))
  let f : Fin 2 → Fin d → K := ![f₁, f₂]
  have hfD : ∀ k, crd (f k) ⊆ L.dcl K D₁ := Fin.forall_fin_two.2 ⟨hf₁D, hf₂D⟩
  have hfM : ∀ k, f k ∈ mon L G.D₀ (0 : Fin d → K) := Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩
  let A₀ : Set M := G.B ∪ {G.lab f₁, G.lab f₂}
  let A : Set M := L'.acl M A₀
  have hBA : G.B ⊆ A := subset_union_left.trans ((L'.acl M).le_closure _)
  have hAA : L'.acl M A = A := (L'.acl M).idempotent _
  have hAinf : A.Infinite := BP.infinite_acl.mono ((L'.acl M).monotone (empty_subset _))
  have hA₀D : BP.crds A₀ ⊆ L.dcl K D₁ := by
    rw [crds_union, crds_insert, crds_singleton]
    exact union_subset (G.crds_B.trans ((L.dcl K).monotone subset_union_left)) (union_subset
      (dcl_union_subset hf₁D ((G.crd_lab_subset _).trans
        ((L.dcl K).monotone (union_subset_union_left _ subset_union_left))))
      (dcl_union_subset hf₂D ((G.crd_lab_subset _).trans
        ((L.dcl K).monotone (union_subset_union_left _ subset_union_left)))))
  have hAD : BP.crds A ⊆ L.dcl K D₁ := by
    refine iUnion₂_subset fun m hm => crd_subset_of_mem_acl hA₀D hm
  -- a generic element `e` and the minimal set `X`
  obtain ⟨e, he, heg⟩ := hK.exists_mem_mon_isGen G.small hD₁ (0 : Fin d → K)
  have he₁ : G.lab (e + f₁) ∉ A := G.lab_notMem_acl hD₀₁ hA₀D
    (by simpa using add_mem_mon he hf₁) (heg.add_right hf₁D)
  have he₂ : G.lab (e + f₂) ∈ L'.acl M (A ∪ range ![G.lab (e + f₁)]) := by
    rw [show range ![G.lab (e + f₁)] = {G.lab (e + f₁)} by simp]
    exact G.lab_add_mem_acl hf₁ hf₂ hfg he heg
  obtain ⟨S, m, hS, hSe, hSm⟩ := exists_definable_of_mem_acl he₂
  let E : Set (Fin 2 → M) := {u | (![u 0], u 1) ∈ S}
  have hE : L'.IsDefinableSetOver A E := by
    change L'.DefinableOver A fun u : Fin 2 → M => (![u 0], u 1) ∈ S
    fun_prop (disch := assumption)
  have hEm : ∀ y, {u ∈ E | u 0 = y}.encard ≤ m := by
    refine fun y => (encard_le_encard_of_injOn (f := fun u : Fin 2 → M => u 1)
      (t := {y' | (![y], y') ∈ S}) ?_ ?_).trans (hSm _)
    · rintro u ⟨hu, rfl⟩
      exact hu
    · rintro u ⟨-, hu⟩ v ⟨-, hv⟩ huv
      ext i
      fin_cases i
      exacts [hu.trans hv.symm, huv]
  obtain ⟨X, hXE, hX, heX, hXinf, hXmin⟩ := BP.sm.exists_minimal hAA hAinf hE hEm
    (e := G.pair f e) hSe fun h => he₁ (h ⟨0, rfl⟩)
  -- the four elements `x i`
  obtain ⟨x', hx', hxg'⟩ := hK.exists_mem_mon_isGen (hK.mk_union_lt hD₁ (hK.mk_crd_lt e))
    (hK.mk_union_lt hD₁ (hK.mk_crd_lt e)) (fun q : Fin 4 × Fin d => e q.2)
  let x : Fin 4 → Fin d → K := fun i j => x' (i, j)
  have hxe : ∀ i, x i ∈ mon L (D₁ ∪ crd e) e := fun i ε hε h₀ j => hx' ε hε h₀ (i, j)
  have hxg : IsGen L D₁ fun q : Fin 4 × Fin d => x q.1 q.2 :=
    hxg'.mono (subset_union_left.trans (hle _))
  have hxM : ∀ i, x i ∈ mon L G.D₀ (0 : Fin d → K) := fun i => by
    have h₁ := mem_mon_iff_sub_mem.1 (mon_subset_mon
      (hD₀₁.trans ((L.dcl K).monotone subset_union_left)) e (hxe i))
    simpa using add_mem_mon he h₁
  let D₂ : Set K := D₁ ∪ crd x'
  have hD₂ : #D₂ < κ := hK.mk_union_lt hD₁ (hK.mk_crd_lt _)
  have hxD : ∀ i, crd (x i) ⊆ L.dcl K D₂ := by
    rintro i _ ⟨j, rfl⟩
    exact hle _ (.inr ⟨(i, j), rfl⟩)
  have hXdef : L.DefinableOver D₁ fun y => G.pair f y ∈ X :=
    BP.definableOver_comp hAD hX (G.definableOver_pair hD₀₁ hfD)
  have hxX : ∀ i, G.pair f (x i) ∈ X := fun i =>
    heg.of_mem_mon hK hD₁ hXdef heX (hle _) (hxe i)
  have hxg₁ : ∀ i, IsGen L D₁ (x i) := fun i => by
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := by
      by_contra h
      push Not at h
      exact absurd ((h 0).symm.trans (h 1)) (by decide)
    exact (isGen_prod_iff.1 (hxg.pair_of_tuple hj)).1
  -- the relation `Z`
  let ι := {p : Fin 4 × Fin 4 // p.1 ≠ p.2} × Fin 2
  have hZ₀ := fun q : ι => G.lab_sub_mem_acl hD₀₁ (hfM q.2) (hfD q.2) (hxM q.1.1.1) (hxM q.1.1.2)
    (hxg.pair_of_tuple q.1.2.symm)
  obtain ⟨Z, N, hZ, hZx, hN₁, hN₂⟩ := exists_relation_of_finite
    (fun q => (hZ₀ q).2.1) (fun q => (hZ₀ q).2.2)
  let δ : (Fin 2 → M) → (Fin 2 → M) → Set M := fun u v =>
    {z | ((z, u 0), v 0) ∈ Z ∧ ((z, u 1), v 1) ∈ Z}
  have hδ : L'.DefinableOver A fun q : ((Fin 2 → M) × (Fin 2 → M)) × M => q.2 ∈ δ q.1.1 q.1.2 := by
    have hZ' := hZ.mono hBA
    change L'.DefinableOver A fun q : ((Fin 2 → M) × (Fin 2 → M)) × M =>
      ((q.2, q.1.1 0), q.1.2 0) ∈ Z ∧ ((q.2, q.1.1 1), q.1.2 1) ∈ Z
    fun_prop (disch := assumption)
  have hδN : ∀ u v, (δ u v).encard ≤ N := fun u v => by
    refine (encard_le_encard ?_).trans (hN₁ (u 0) (v 0))
    exact fun z hz => hz.1
  -- a set of pairs has at most `N * N` elements if there are `N` possibilities for each component
  have hpairs : ∀ S T : Set M, S.encard ≤ N → T.encard ≤ N → ∀ U : Set (Fin 2 → M),
      (∀ u ∈ U, u 0 ∈ S ∧ u 1 ∈ T) → U.encard ≤ (N + N * N : ℕ) := by
    intro S T hS hT U hU
    refine (encard_le_encard_of_injOn (f := fun u : Fin 2 → M => (u 0, u 1)) (t := S ×ˢ T)
      (fun u hu => hU u hu) ?_).trans ?_
    · intro u _ v _ huv
      ext i
      fin_cases i
      exacts [congrArg Prod.fst huv, congrArg Prod.snd huv]
    · rw [encard_prod]
      refine (mul_le_mul' hS hT).trans ?_
      exact_mod_cast Nat.le_add_left _ _
  have key : ∀ i j, i ≠ j → ∀ y ∈ mon L D₂ (x i), ∀ z ∈ mon L D₂ (x j),
      (δ (G.pair f y) (G.pair f z)).Nonempty ∧ ∀ a ∈ mon L D₂ (0 : Fin d → K),
        δ (G.pair f (y + a)) (G.pair f (z + a)) = δ (G.pair f y) (G.pair f z) := by
    intro i j hij y hy z hz
    refine G.difference_of_mem_mon hAD hδ hD₁ hD₀₁ hfD (hxg.pair_of_tuple hij) ?_
      (finite_of_encard_le_coe (hδN _ _)) ?_ ?_ hy hz
    · rw [crd_prodMk]
      exact union_subset (subset_union_left.trans (hle _)) (union_subset (hxD i) (hxD j))
    · exact ⟨G.lab (x i - x j), hZx ⟨⟨(i, j), hij⟩, 0⟩, hZx ⟨⟨(i, j), hij⟩, 1⟩⟩
    · intro m hm
      refine G.mem_acl_lab_sub hf₁ hf₂ hfg (hxM i) (hxM j) (hxg.pair_of_tuple hij.symm)
        (mem_acl_of_relation hZ hm.1 (finite_of_encard_le_coe (hN₁ _ _)))
        (mem_acl_of_relation hZ hm.2 (finite_of_encard_le_coe (hN₁ _ _)))
  exact ⟨{
    f := f
    f_mem := hfM
    D₁ := D₁
    D₀_subset := subset_union_left
    f_crd := hfD
    A := A
    crds_A := hAD
    B_subset := hBA
    X := X
    definable_X := hX
    infinite_X := hXinf
    minimal := hXmin
    m := m
    fibre := fun y => by
      refine (encard_le_encard ?_).trans (hEm y)
      exact fun u hu => ⟨hXE hu.1, hu.2⟩
    x := x
    x_mem := hxM
    gen_x := hxg
    D₂ := D₂
    small := hD₂
    D₁_subset := subset_union_left
    x_crd := hxD
    mem_X := fun i y hy => (hxg₁ i).of_mem_mon hK hD₁ hXdef (hxX i)
      (union_subset (subset_union_left.trans (hle _)) (hxD i)) hy
    δ := δ
    definable_δ := hδ
    N := N + N * N
    δ_le := fun u v => (hδN u v).trans (by exact_mod_cast Nat.le_add_right _ _)
    fibre_δ := fun z u => hpairs _ _ (hN₂ z (u 0)) (hN₂ z (u 1)) _ fun v hv => hv.2
    δ_nonempty := fun i j hij y hy z hz => (key i j hij y hy z hz).1
    δ_add := fun i j hij y hy z hz => (key i j hij y hy z hz).2 }⟩

end LabelGroup

end BigPair

end P0010
