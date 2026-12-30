module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.ModelTheory.Algebra.Group.TermWord

/-!
# First-order properties of groups

A property `P G v` of tuples `v : α → G` in groups `G` is *first-order*
(`FirstOrder.Group.IsFO`) if there is one formula of the language of groups that expresses it in all
groups. No formula is written by hand here. One states a property in the usual language of group
theory and proves that it is first-order with the closure properties below: equations between words,
Boolean combinations, quantification over finite tuples, substitution of words for the variables.

A *definable subgroup* (`FirstOrder.Group.DefSubgroup`) is a function `N` that assigns to every
group `G` a subgroup `N(G)` that is defined by one formula without parameters for all `G`. Such a
subgroup is characteristic, and in particular normal. If `P` is first-order, then so are the
properties `P (G / N(G))` and `P (N(G))` of the group `G`
(`FirstOrder.Group.IsFO.quotient` and `FirstOrder.Group.IsFO.subgroup`). This is proved by induction
on the formula. An equation between two words `a` and `b` holds in `G / N(G)` if and only if the
value of `a⁻¹ b` in `G` belongs to `N(G)`, a quantifier over `G / N(G)` becomes a quantifier over
`G`, and a quantifier over `N(G)` becomes a quantifier over all elements of `G` that belong to
`N(G)`.

Let `𝒦` be a class of groups. A group `G` is *pseudo-`𝒦`* (`FirstOrder.Group.Pseudo`) if it
satisfies every sentence that is true in all members of `𝒦`. For example, `𝒦` can be the class of
all finite groups. The main results are the following ones.

* `FirstOrder.Group.Pseudo.of_isFO`: a first-order property of all members of `𝒦` is a property of
  every pseudo-`𝒦` group.
* `FirstOrder.Group.Pseudo.exists_of_isFO`: if a tuple of a pseudo-`𝒦` group has a first-order
  property, then there is such a tuple in some member of `𝒦`.
* `FirstOrder.Group.Pseudo.quotient` and `FirstOrder.Group.Pseudo.subgroup`: if `G` is pseudo-`𝒦`
  and `N` is a definable subgroup, then `G / N(G)` satisfies every sentence that is true in the
  groups `H / N(H)` for all `H` in `𝒦`, and `N(G)` satisfies every sentence that is true in the
  groups `N(H)`.
* `FirstOrder.Group.exists_defSubgroup`: let a formula define a subset `θ(G)` in every group `G`.
  Then there is a definable subgroup `N` such that `N(G) = θ(G)` for all `G` for which the set
  `θ(G)` is a subgroup. So it does not matter that the formula defines a subgroup only in some
  groups.
-/

@[expose] public section

universe u

open FirstOrder
open scoped commutatorElement

namespace FirstOrder.Group

attribute [local instance] TauCeti.Group.structureOfGroup

variable {α β : Type}

/-! ### Words and first-order properties -/

/-- A function `f` that assigns an element of `G` to every tuple `v : α → G`, for all groups `G`, is
*given by a word* if there is a word in the letters `a : α` and their inverses such that `f G v` is
the value of this word at `v`, for all `G` and `v`. -/
def IsWord (f : ∀ (G : Type u) [Group G], (α → G) → G) : Prop :=
  ∃ w : FreeGroup α, ∀ (G : Type u) [Group G] (v : α → G), f G v = FreeGroup.lift v w

/-- A property of tuples in groups is *first-order* if one formula of the language of groups
expresses it in all groups. -/
def IsFO (P : ∀ (G : Type u) [Group G], (α → G) → Prop) : Prop :=
  ∃ φ : Language.group.Formula α, ∀ (G : Type u) [Group G] (v : α → G), φ.Realize v ↔ P G v

/-- A function `X` that assigns a subset `X G` to every group `G` is *first-order* if one formula
without parameters defines the set `X G` in all groups `G`. -/
def IsFOSet (X : ∀ (G : Type u) [Group G], Set G) : Prop :=
  IsFO fun (G : Type u) [Group G] (v : Unit → G) => v () ∈ X G

namespace IsWord

variable {f g : ∀ (G : Type u) [Group G], (α → G) → G}

/-- Functions that agree in all groups are given by the same words. -/
theorem congr (hf : IsWord f) (hfg : ∀ (G : Type u) [Group G] (v : α → G), f G v = g G v) :
    IsWord g := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨w, fun G _ v => (hfg G v).symm.trans (hw G v)⟩

theorem var (a : α) : IsWord fun (G : Type u) [Group G] (v : α → G) => v a :=
  ⟨.of a, fun _ _ _ => FreeGroup.lift_apply_of.symm⟩

theorem lift (w : FreeGroup α) :
    IsWord fun (G : Type u) [Group G] (v : α → G) => FreeGroup.lift v w :=
  ⟨w, fun _ _ _ => rfl⟩

theorem one : IsWord fun (G : Type u) [Group G] (_ : α → G) => (1 : G) :=
  ⟨1, fun _ _ _ => (map_one _).symm⟩

theorem mul (hf : IsWord f) (hg : IsWord g) :
    IsWord fun (G : Type u) [Group G] (v : α → G) => f G v * g G v := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  exact ⟨w * w', fun G _ v => by simp only [map_mul, hw, hw']⟩

theorem inv (hf : IsWord f) : IsWord fun (G : Type u) [Group G] (v : α → G) => (f G v)⁻¹ := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨w⁻¹, fun G _ v => by simp only [map_inv, hw]⟩

theorem pow (hf : IsWord f) (n : ℕ) :
    IsWord fun (G : Type u) [Group G] (v : α → G) => f G v ^ n := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨w ^ n, fun G _ v => by simp only [map_pow, hw]⟩

theorem commutator (hf : IsWord f) (hg : IsWord g) :
    IsWord fun (G : Type u) [Group G] (v : α → G) => ⁅f G v, g G v⁆ :=
  ((hf.mul hg).mul hf.inv).mul hg.inv

/-- Substitution of words for the letters of a word. -/
theorem subst (hf : IsWord f) {h : α → ∀ (G : Type u) [Group G], (β → G) → G}
    (hh : ∀ a, IsWord (h a)) :
    IsWord fun (G : Type u) [Group G] (v : β → G) => f G fun a => h a G v := by
  obtain ⟨w, hw⟩ := hf
  choose s hs using hh
  refine ⟨FreeGroup.lift s w, fun G _ v => ?_⟩
  simp only [hw, hs]
  exact DFunLike.congr_fun (FreeGroup.ext_hom
    (FreeGroup.lift fun a => FreeGroup.lift v (s a))
    ((FreeGroup.lift v).comp (FreeGroup.lift s)) fun a => by simp) w

/-- An equation between two words. -/
theorem isFO_eq (hf : IsWord f) (hg : IsWord g) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => f G v = g G v := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  exact ⟨(Language.group.wordTerm w).equal (Language.group.wordTerm w'), fun G _ v => by
    simp only [Language.Formula.realize_equal, Language.group.realize_wordTerm, hw, hw']⟩

/-- The values of two words commute. -/
theorem isFO_commute (hf : IsWord f) (hg : IsWord g) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => Commute (f G v) (g G v) :=
  (hf.mul hg).isFO_eq (hg.mul hf)

/-- The value of a term of the language of groups is given by a word. -/
theorem realize_term (t : Language.group.Term α) :
    IsWord fun (G : Type u) [Group G] (v : α → G) => t.realize v := by
  induction t with
  | var a => exact var a
  | func f ts ih =>
    cases f with
    | one => exact one.congr fun G _ v => (TauCeti.Group.funMap_one fun i => (ts i).realize v).symm
    | inv =>
      exact (ih 0).inv.congr fun G _ v => (TauCeti.Group.funMap_inv fun i => (ts i).realize v).symm
    | mul =>
      exact ((ih 0).mul (ih 1)).congr fun G _ v =>
        (TauCeti.Group.funMap_mul fun i => (ts i).realize v).symm

end IsWord

namespace IsFO

variable {P Q : ∀ (G : Type u) [Group G], (α → G) → Prop}

/-- Properties that agree in all groups are first-order together. -/
theorem congr (h : IsFO P) (hPQ : ∀ (G : Type u) [Group G] (v : α → G), P G v ↔ Q G v) :
    IsFO Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun G _ v => (hφ G v).trans (hPQ G v)⟩

/-- A property that depends on nothing. -/
theorem const (p : Prop) : IsFO fun (G : Type u) [Group G] (_ : α → G) => p := by
  by_cases hp : p
  · exact ⟨⊤, fun _ _ _ => by simp [hp]⟩
  · exact ⟨⊥, fun _ _ _ => by simp [hp]⟩

theorem not (h : IsFO P) : IsFO fun (G : Type u) [Group G] (v : α → G) => ¬ P G v := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.not, fun G _ v => by simp only [Language.Formula.realize_not, hφ]⟩

theorem and (h : IsFO P) (h' : IsFO Q) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => P G v ∧ Q G v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊓ ψ, fun G _ v => by simp only [Language.Formula.realize_inf, hφ, hψ]⟩

theorem or (h : IsFO P) (h' : IsFO Q) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => P G v ∨ Q G v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊔ ψ, fun G _ v => by simp only [Language.Formula.realize_sup, hφ, hψ]⟩

theorem imp (h : IsFO P) (h' : IsFO Q) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => P G v → Q G v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.imp ψ, fun G _ v => by simp only [Language.Formula.realize_imp, hφ, hψ]⟩

theorem iff (h : IsFO P) (h' : IsFO Q) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => (P G v ↔ Q G v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.iff ψ, fun G _ v => by simp only [Language.Formula.realize_iff, hφ, hψ]⟩

/-- Finite conjunctions. -/
theorem forall_finite {ι : Type*} [Finite ι] {P : ι → ∀ (G : Type u) [Group G], (α → G) → Prop}
    (h : ∀ i, IsFO (P i)) : IsFO fun (G : Type u) [Group G] (v : α → G) => ∀ i, P i G v := by
  choose φ hφ using h
  exact ⟨Language.Formula.iInf φ, fun G _ v => by simp only [Language.Formula.realize_iInf, hφ]⟩

/-- Finite disjunctions. -/
theorem exists_finite {ι : Type*} [Finite ι] {P : ι → ∀ (G : Type u) [Group G], (α → G) → Prop}
    (h : ∀ i, IsFO (P i)) : IsFO fun (G : Type u) [Group G] (v : α → G) => ∃ i, P i G v := by
  choose φ hφ using h
  exact ⟨Language.Formula.iSup φ, fun G _ v => by simp only [Language.Formula.realize_iSup, hφ]⟩

/-- Substitution of words for the variables. -/
theorem subst (h : IsFO P) {f : α → ∀ (G : Type u) [Group G], (β → G) → G}
    (hf : ∀ a, IsWord (f a)) :
    IsFO fun (G : Type u) [Group G] (v : β → G) => P G fun a => f a G v := by
  obtain ⟨φ, hφ⟩ := h
  choose w hw using hf
  refine ⟨Language.BoundedFormula.subst φ fun a => Language.group.wordTerm (w a), fun G _ v => ?_⟩
  rw [Language.Formula.Realize, Language.BoundedFormula.realize_subst]
  simp only [Language.group.realize_wordTerm, ← hw]
  exact hφ G _

/-- Renaming the variables. -/
theorem relabel (h : IsFO P) (r : α → β) :
    IsFO fun (G : Type u) [Group G] (v : β → G) => P G (v ∘ r) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.relabel r, fun G _ v => by rw [Language.Formula.realize_relabel, hφ]⟩

/-- Existential quantification over a finite tuple. -/
theorem exists_tuple [Finite β] {P : ∀ (G : Type u) [Group G], (α ⊕ β → G) → Prop}
    (h : IsFO P) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => ∃ x : β → G, P G (Sum.elim v x) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iExs β, fun G _ v => by simp only [Language.Formula.realize_iExs, hφ]⟩

/-- Universal quantification over a finite tuple. -/
theorem forall_tuple [Finite β] {P : ∀ (G : Type u) [Group G], (α ⊕ β → G) → Prop}
    (h : IsFO P) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => ∀ x : β → G, P G (Sum.elim v x) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iAlls β, fun G _ v => by simp only [Language.Formula.realize_iAlls, hφ]⟩

/-- Existential quantification over one element. -/
theorem exists_elem {P : ∀ (G : Type u) [Group G], (α → G) → G → Prop}
    (h : IsFO fun (G : Type u) [Group G] (v : α ⊕ Unit → G) =>
      P G (v ∘ Sum.inl) (v (Sum.inr ()))) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => ∃ x, P G v x :=
  h.exists_tuple.congr fun _ _ _ =>
    ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

/-- Universal quantification over one element. -/
theorem forall_elem {P : ∀ (G : Type u) [Group G], (α → G) → G → Prop}
    (h : IsFO fun (G : Type u) [Group G] (v : α ⊕ Unit → G) =>
      P G (v ∘ Sum.inl) (v (Sum.inr ()))) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => ∀ x, P G v x :=
  h.forall_tuple.congr fun _ _ _ => ⟨fun hx x => hx fun _ => x, fun hx x => hx (x ())⟩

/-- First-order properties are invariant under isomorphisms. -/
theorem mulEquiv_iff (h : IsFO P) {G H : Type u} [Group G] [Group H] (e : G ≃* H) (v : α → G) :
    (P H fun a => e (v a)) ↔ P G v := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ, ← hφ, ← Language.StrongHomClass.realize_formula e.groupLanguageEquiv φ,
    e.coe_groupLanguageEquiv]
  rfl

end IsFO

namespace IsFOSet

variable {X Y : ∀ (G : Type u) [Group G], Set G}

/-- The value of a word belongs to a first-order set. -/
theorem isFO_mem (hX : IsFOSet X) {f : ∀ (G : Type u) [Group G], (α → G) → G} (hf : IsWord f) :
    IsFO fun (G : Type u) [Group G] (v : α → G) => f G v ∈ X G :=
  IsFO.subst hX fun _ => hf

/-- An inclusion between two first-order sets is a first-order property of the group. -/
theorem isFO_subset (hX : IsFOSet X) (hY : IsFOSet Y) :
    IsFO fun (G : Type u) [Group G] (_ : Empty → G) => X G ⊆ Y G :=
  IsFO.forall_elem (P := fun G _ (_ : Empty → G) x => x ∈ X G → x ∈ Y G)
    ((hX.isFO_mem (.var _)).imp (hY.isFO_mem (.var _)))

end IsFOSet

/-! ### Definable subgroups -/

/-- A function that assigns a subgroup `N.carrier G` to every group `G`, such that one formula
without parameters defines this subgroup in all groups. -/
structure DefSubgroup where
  /-- The subgroup of the group `G`. -/
  carrier : ∀ (G : Type u) [Group G], Subgroup G
  /-- One formula defines it in all groups. -/
  isFOSet : IsFOSet fun (G : Type u) [Group G] => (carrier G : Set G)

/-- Among any `k + 1` elements of `N` two are congruent modulo `M` if and only if the index of
`M ⊓ N` in `N` is finite and at most `k`. -/
private theorem relIndex_ne_zero_and_le_iff {G : Type*} [Group G] (M N : Subgroup G) (k : ℕ) :
    M.relIndex N ≠ 0 ∧ M.relIndex N ≤ k ↔
      ∀ x : Fin (k + 1) → G, (∀ i, x i ∈ N) → ∃ i j, i ≠ j ∧ (x i)⁻¹ * x j ∈ M := by
  constructor
  · rintro ⟨h0, hk⟩ x hx
    have : Finite (N ⧸ M.subgroupOf N) := Nat.finite_of_card_ne_zero h0
    by_contra! h
    have := Nat.card_le_card_of_injective
      (fun i => ((⟨x i, hx i⟩ : N) : N ⧸ M.subgroupOf N)) fun i j hij => by
        by_contra hne
        exact h i j hne (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hij))
    rw [Nat.card_fin] at this
    exact absurd (this.trans hk) (Nat.not_succ_le_self k)
  · intro h
    -- there is no injective map from `Fin (k + 1)` to the set of cosets
    have key : ¬ Nonempty (Fin (k + 1) ↪ N ⧸ M.subgroupOf N) := by
      rintro ⟨e⟩
      obtain ⟨i, j, hij, h⟩ := h (fun i => ((e i).out : N)) fun i => (e i).out.2
      refine hij (e.injective ?_)
      rw [← QuotientGroup.out_eq' (e i), ← QuotientGroup.out_eq' (e j)]
      exact QuotientGroup.eq.2 h
    have hfin : Finite (N ⧸ M.subgroupOf N) := by
      by_contra hinf
      have := not_finite_iff_infinite.1 hinf
      exact key ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩
    refine ⟨Nat.card_pos.ne', ?_⟩
    by_contra hk
    exact key ⟨(Fin.castLEEmb (n := k + 1) (not_le.1 hk)).trans
      (Finite.equivFin (N ⧸ M.subgroupOf N)).symm.toEmbedding⟩

namespace DefSubgroup

/-- A subgroup that is defined by a formula without parameters is characteristic, and in particular
it is normal. -/
instance characteristic (N : DefSubgroup.{u}) (G : Type u) [Group G] :
    (N.carrier G).Characteristic :=
  ⟨fun e => Subgroup.ext fun x => N.isFOSet.mulEquiv_iff e fun _ => x⟩

/-- The value of a word belongs to a definable subgroup. -/
theorem isFO_mem (N : DefSubgroup.{u}) {f : ∀ (G : Type u) [Group G], (α → G) → G}
    (hf : IsWord f) : IsFO fun (G : Type u) [Group G] (v : α → G) => f G v ∈ N.carrier G :=
  N.isFOSet.isFO_mem hf

/-- An inclusion between two definable subgroups is a first-order property of the group. -/
theorem isFO_le (M N : DefSubgroup.{u}) :
    IsFO fun (G : Type u) [Group G] (_ : Empty → G) => M.carrier G ≤ N.carrier G :=
  M.isFOSet.isFO_subset N.isFOSet

/-- An equation between two definable subgroups is a first-order property of the group. -/
theorem isFO_eq (M N : DefSubgroup.{u}) :
    IsFO fun (G : Type u) [Group G] (_ : Empty → G) => M.carrier G = N.carrier G :=
  ((M.isFO_le N).and (N.isFO_le M)).congr fun _ _ _ => le_antisymm_iff.symm

/-- The index of `M(G) ∩ N(G)` in `N(G)` is finite and at most `k`: this is a first-order property
of the group `G`. (In Mathlib, the index of a subgroup is `0` if there are infinitely many cosets.)
-/
theorem isFO_relIndex_le (M N : DefSubgroup.{u}) (k : ℕ) :
    IsFO fun (G : Type u) [Group G] (_ : Empty → G) =>
      (M.carrier G).relIndex (N.carrier G) ≠ 0 ∧ (M.carrier G).relIndex (N.carrier G) ≤ k := by
  have key : IsFO fun (G : Type u) [Group G] (v : Empty ⊕ Fin (k + 1) → G) =>
      (∀ i, v (.inr i) ∈ N.carrier G) →
        ∃ i j, i ≠ j ∧ (v (.inr i))⁻¹ * v (.inr j) ∈ M.carrier G :=
    (IsFO.forall_finite fun i => N.isFO_mem (.var _)).imp <| .exists_finite fun i =>
      .exists_finite fun j => (IsFO.const _).and (M.isFO_mem ((IsWord.var _).inv.mul (.var _)))
  exact key.forall_tuple.congr fun G _ _ => (relIndex_ne_zero_and_le_iff _ _ k).symm

/-- The whole group is a definable subgroup. -/
protected def top : DefSubgroup.{u} where
  carrier _ _ := ⊤
  isFOSet := (IsFO.const True).congr fun _ _ _ => by simp

/-- The index of `N(G)` in `G` is finite and at most `k`: this is a first-order property of the
group `G`. -/
theorem isFO_index_le (N : DefSubgroup.{u}) (k : ℕ) :
    IsFO fun (G : Type u) [Group G] (_ : Empty → G) =>
      (N.carrier G).index ≠ 0 ∧ (N.carrier G).index ≤ k :=
  (N.isFO_relIndex_le .top k).congr fun G _ _ => by
    simp only [DefSubgroup.top, Subgroup.relIndex_top_right]

end DefSubgroup

/-- Let one formula define a subset `θ G` of every group `G`. Then there is a definable subgroup
that is equal to `θ G` for all groups `G` for which the set `θ G` is a subgroup. (For the other
groups one can take the trivial subgroup.) -/
theorem exists_defSubgroup {θ : ∀ (G : Type u) [Group G], Set G} (hθ : IsFOSet θ) :
    ∃ N : DefSubgroup.{u}, ∀ (G : Type u) [Group G] (M : Subgroup G), (M : Set G) = θ G →
      N.carrier G = M := by
  -- the set `θ G` is closed under products and inverses
  let C (G : Type u) [Group G] : Prop :=
    (∀ a b, a ∈ θ G → b ∈ θ G → a * b ∈ θ G) ∧ ∀ a, a ∈ θ G → a⁻¹ ∈ θ G
  have hC : IsFO fun (G : Type u) [Group G] (_ : Unit → G) => C G := by
    refine .and ?_ ?_
    · refine .forall_elem (P := fun G _ (_ : Unit → G) a => ∀ b, a ∈ θ G → b ∈ θ G → a * b ∈ θ G) ?_
      refine .forall_elem (P := fun G _ (v : Unit ⊕ Unit → G) b =>
        v (.inr ()) ∈ θ G → b ∈ θ G → v (.inr ()) * b ∈ θ G) ?_
      exact (hθ.isFO_mem (.var _)).imp ((hθ.isFO_mem (.var _)).imp
        (hθ.isFO_mem ((IsWord.var _).mul (.var _))))
    · exact .forall_elem (P := fun G _ (_ : Unit → G) a => a ∈ θ G → a⁻¹ ∈ θ G)
        ((hθ.isFO_mem (.var _)).imp (hθ.isFO_mem (IsWord.var _).inv))
  refine ⟨⟨fun G _ =>
    { carrier := {x | x = 1 ∨ C G ∧ x ∈ θ G}
      one_mem' := .inl rfl
      mul_mem' := ?_
      inv_mem' := ?_ }, ((IsWord.var _).isFO_eq .one).or (hC.and hθ)⟩, fun G _ M hM => ?_⟩
  · rintro a b (rfl | ⟨h, ha⟩) (rfl | ⟨h', hb⟩)
    · exact .inl (one_mul 1)
    · exact .inr ⟨h', by rwa [one_mul]⟩
    · exact .inr ⟨h, by rwa [mul_one]⟩
    · exact .inr ⟨h, h.1 a b ha hb⟩
  · rintro a (rfl | ⟨h, ha⟩)
    · exact .inl inv_one
    · exact .inr ⟨h, h.2 a ha⟩
  · have hCG : C G := by
      simp only [C, ← hM, SetLike.mem_coe]
      exact ⟨fun a b => M.mul_mem, fun a => M.inv_mem⟩
    ext x
    change x = 1 ∨ C G ∧ x ∈ θ G ↔ x ∈ M
    rw [← hM, SetLike.mem_coe]
    exact ⟨fun h => h.elim (fun h => h ▸ M.one_mem) fun h => h.2, fun h => .inr ⟨hCG, h⟩⟩

/-- Homomorphisms of groups respect the values of terms. -/
private theorem realize_term_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    (t : Language.group.Term α) (v : α → G) :
    t.realize (fun a => f (v a)) = f (t.realize v) := by
  rw [← MonoidHom.groupLanguageHom_apply, ← Language.HomClass.realize_term f.groupLanguageHom,
    MonoidHom.coe_groupLanguageHom]
  rfl

/-- The variables of a formula with `n + 1` bound variables: the last one becomes a variable of its
own. -/
private def splitLast {n : ℕ} : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Unit :=
  Sum.elim (fun a => .inl (.inl a)) (Fin.snoc (fun i => .inl (.inr i)) (.inr ()))

private theorem splitLast_castSucc {n : ℕ} (i : Fin n) :
    splitLast (α := α) (.inr i.castSucc) = .inl (.inr i) := by
  simp [splitLast]

private theorem splitLast_last {n : ℕ} :
    splitLast (α := α) (.inr (Fin.last n)) = .inr () := by
  simp [splitLast]

/-- If `P` is first-order, then so is the property of a tuple in `G` that its image in the quotient
of `G` by a definable subgroup has the property `P`. -/
theorem IsFO.quotient {P : ∀ (G : Type u) [Group G], (α → G) → Prop} (h : IsFO P)
    (N : DefSubgroup.{u}) :
    IsFO fun (G : Type u) [Group G] (v : α → G) =>
      P (G ⧸ N.carrier G) fun a => (v a : G ⧸ N.carrier G) := by
  obtain ⟨φ, hφ⟩ := h
  -- induction on the formula, with the bound variables as further members of the tuple
  have key : ∀ {n : ℕ} (φ : Language.group.BoundedFormula α n),
      IsFO fun (G : Type u) [Group G] (v : α ⊕ Fin n → G) =>
        φ.Realize (fun a => (v (.inl a) : G ⧸ N.carrier G))
          fun i => (v (.inr i) : G ⧸ N.carrier G) := by
    intro n φ
    induction φ with
    | falsum => exact .const False
    | @equal n t₁ t₂ =>
      refine (N.isFO_mem ((IsWord.realize_term t₁).inv.mul (.realize_term t₂))).congr
        fun G _ v => ?_
      have ht (t : Language.group.Term (α ⊕ Fin n)) :
          t.realize (Sum.elim (fun a => (v (.inl a) : G ⧸ N.carrier G))
            fun i => (v (.inr i) : G ⧸ N.carrier G)) = ((t.realize v : G) : G ⧸ N.carrier G) := by
        rw [← QuotientGroup.mk'_apply, ← realize_term_map]
        congr 1
        ext (a | i) <;> rfl
      rw [← QuotientGroup.eq, ← ht, ← ht]
      rfl
    | rel R => exact nomatch R
    | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
    | @all n φ ih =>
      refine (IsFO.forall_elem (P := fun G _ (v : α ⊕ Fin n → G) x =>
        φ.Realize (fun a => (v (.inl a) : G ⧸ N.carrier G))
          (Fin.snoc (fun i => (v (.inr i) : G ⧸ N.carrier G)) (x : G ⧸ N.carrier G)))
        ((ih.relabel splitLast).congr fun G _ v => ?_)).congr fun G _ v => ?_
      · refine iff_of_eq (congrArg _ (funext (Fin.lastCases ?_ fun i => ?_)))
        · simp only [Function.comp_apply, splitLast_last, Fin.snoc_last]
        · simp only [Function.comp_apply, splitLast_castSucc, Fin.snoc_castSucc]
      · exact ⟨fun h x => QuotientGroup.induction_on x h, fun h x => h x⟩
  exact ((key φ).relabel (β := α) (Sum.elim id Fin.elim0)).congr fun G _ v =>
    (Language.Formula.boundedFormula_realize_eq_realize φ _ _).trans (hφ _ _)

/-- If `P` is first-order, then so is the property of a tuple in `G` that it is a tuple of elements
of a definable subgroup and has the property `P` in this subgroup. -/
theorem IsFO.subgroup [Finite α] {P : ∀ (G : Type u) [Group G], (α → G) → Prop} (h : IsFO P)
    (N : DefSubgroup.{u}) :
    IsFO fun (G : Type u) [Group G] (v : α → G) =>
      ∃ hv : ∀ a, v a ∈ N.carrier G, P (N.carrier G) fun a => ⟨v a, hv a⟩ := by
  obtain ⟨φ, hφ⟩ := h
  -- induction on the formula, with the bound variables as further members of the tuple
  have key : ∀ {n : ℕ} (φ : Language.group.BoundedFormula α n),
      IsFO fun (G : Type u) [Group G] (v : α ⊕ Fin n → G) =>
        ∀ hv : ∀ a, v a ∈ N.carrier G,
          φ.Realize (fun a => (⟨v (.inl a), hv _⟩ : N.carrier G))
            fun i => (⟨v (.inr i), hv _⟩ : N.carrier G) := by
    intro n φ
    have hN (n : ℕ) : IsFO fun (G : Type u) [Group G] (v : α ⊕ Fin n → G) =>
        ∀ a, v a ∈ N.carrier G := .forall_finite fun a => N.isFO_mem (.var a)
    induction φ with
    | falsum => exact ((hN _).imp (.const False)).congr fun G _ v => Iff.rfl
    | @equal n t₁ t₂ =>
      refine ((hN _).imp ((IsWord.realize_term t₁).isFO_eq (.realize_term t₂))).congr
        fun G _ v => forall_congr' fun hv => ?_
      have ht (t : Language.group.Term (α ⊕ Fin n)) :
          ((t.realize (Sum.elim (fun a => (⟨v (.inl a), hv _⟩ : N.carrier G))
            fun i => (⟨v (.inr i), hv _⟩ : N.carrier G)) : N.carrier G) : G) = t.realize v := by
        rw [← Subgroup.subtype_apply, ← realize_term_map]
        congr 1
        ext (a | i) <;> rfl
      rw [← ht, ← ht, Subtype.coe_inj]
      rfl
    | rel R => exact nomatch R
    | imp _ _ ih₁ ih₂ =>
      exact (ih₁.imp ih₂).congr fun G _ v => ⟨fun h hv h' => h (fun _ => h') hv,
        fun h h' hv => h hv (h' hv)⟩
    | @all n φ ih =>
      refine (IsFO.forall_tuple (ih.relabel splitLast)).congr fun G _ v => ?_
      have hx (x : Unit → G) (hv : ∀ a, v a ∈ N.carrier G) (hx : x () ∈ N.carrier G)
          (hv' : ∀ a, (Sum.elim v x ∘ splitLast) a ∈ N.carrier G) :
          (fun i => (⟨(Sum.elim v x ∘ splitLast) (.inr i), hv' _⟩ : N.carrier G)) =
            Fin.snoc (fun i => ⟨v (.inr i), hv _⟩) ⟨x (), hx⟩ := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Function.comp_apply, splitLast_last, Fin.snoc_last, Sum.elim_inr]
        · simp only [Function.comp_apply, splitLast_castSucc, Fin.snoc_castSucc, Sum.elim_inl]
      constructor
      · intro h hv y
        have hv' : ∀ a, (Sum.elim v (fun _ => (y : G)) ∘ splitLast) a ∈ N.carrier G := by
          rintro (a | i)
          · exact hv _
          · refine Fin.lastCases ?_ (fun i => ?_) i
            · simp only [Function.comp_apply, splitLast_last, Sum.elim_inr, y.2]
            · simp only [Function.comp_apply, splitLast_castSucc, Sum.elim_inl, hv]
        have := h (fun _ => y) hv'
        rwa [hx _ hv y.2] at this
      · intro h x hv'
        have h0 : x () ∈ N.carrier G := by
          simpa only [Function.comp_apply, splitLast_last, Sum.elim_inr] using
            hv' (.inr (Fin.last n))
        have hv : ∀ a, v a ∈ N.carrier G := by
          rintro (a | i)
          · exact hv' (.inl a)
          · simpa only [Function.comp_apply, splitLast_castSucc, Sum.elim_inl] using
              hv' (.inr i.castSucc)
        rw [hx _ hv h0]
        exact h hv ⟨x (), h0⟩
  have hN : IsFO fun (G : Type u) [Group G] (v : α → G) => ∀ a, v a ∈ N.carrier G :=
    .forall_finite fun a => N.isFO_mem (.var a)
  refine (hN.and ((key φ).relabel (β := α) (Sum.elim id Fin.elim0))).congr fun G _ v => ?_
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, (hφ _ _).1 ((Language.Formula.boundedFormula_realize_eq_realize φ _ _).1
      (h (Sum.rec hv fun i => i.elim0)))⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun _ =>
      (Language.Formula.boundedFormula_realize_eq_realize φ _ _).2 ((hφ _ _).2 h)⟩

/-! ### Groups that satisfy all sentences that are true in a class of groups -/

/-- Let `𝒦` be a class of groups. A group `G` is *pseudo-`𝒦`* if it satisfies every first-order
sentence that is true in all groups with the property `𝒦`. -/
def Pseudo (𝒦 : ∀ (H : Type u) [Group H], Prop) (G : Type u) [Group G] : Prop :=
  ∀ φ : Language.group.Sentence, (∀ (H : Type u) [Group H], 𝒦 H → H ⊨ φ) → G ⊨ φ

namespace Pseudo

variable {𝒦 𝒦' : ∀ (H : Type u) [Group H], Prop} {G G' : Type u} [Group G] [Group G']

/-- The members of the class `𝒦` are pseudo-`𝒦`. -/
theorem of_mem (h : 𝒦 G) : Pseudo 𝒦 G :=
  fun _ hφ => hφ G h

theorem mono (h : Pseudo 𝒦 G) (h𝒦 : ∀ (H : Type u) [Group H], 𝒦 H → 𝒦' H) : Pseudo 𝒦' G :=
  fun φ hφ => h φ fun H _ hH => hφ H (h𝒦 H hH)

theorem of_mulEquiv (h : Pseudo 𝒦 G) (e : G ≃* G') : Pseudo 𝒦 G' :=
  fun φ hφ => (e.realize_sentence_iff φ).1 (h φ hφ)

/-- A first-order property of all members of `𝒦` is a property of every pseudo-`𝒦` group. -/
theorem of_isFO (h : Pseudo 𝒦 G) {P : ∀ (G : Type u) [Group G], Prop}
    (hP : IsFO fun (G : Type u) [Group G] (_ : Empty → G) => P G)
    (h𝒦 : ∀ (H : Type u) [Group H], 𝒦 H → P H) : P G := by
  obtain ⟨φ, hφ⟩ := hP
  exact (hφ G default).1 (h φ fun H _ hH => (hφ H default).2 (h𝒦 H hH))

/-- If a finite tuple of a pseudo-`𝒦` group has a first-order property, then some tuple of some
member of `𝒦` has this property. -/
theorem exists_of_isFO (h : Pseudo 𝒦 G) [Finite α]
    {P : ∀ (G : Type u) [Group G], (α → G) → Prop} (hP : IsFO P) {v : α → G} (hv : P G v) :
    ∃ (H : Type u) (_ : Group H) (w : α → H), 𝒦 H ∧ P H w := by
  by_contra! hno
  have hQ : IsFO fun (G : Type u) [Group G] (_ : Empty → G) => ∀ w : α → G, ¬ P G w :=
    (hP.not.relabel (β := Empty ⊕ α) Sum.inr).forall_tuple
  exact h.of_isFO hQ (fun H _ hH w => hno H _ w hH) v hv

/-- If a pseudo-`𝒦` group `G` has a first-order property `P`, then `G` satisfies all sentences that
are true in the members of `𝒦` with the property `P`. -/
theorem and (h : Pseudo 𝒦 G) {P : ∀ (G : Type u) [Group G], Prop}
    (hP : IsFO fun (G : Type u) [Group G] (_ : Empty → G) => P G) (hG : P G) :
    Pseudo (fun (H : Type u) [Group H] => 𝒦 H ∧ P H) G := by
  intro ψ hψ
  obtain ⟨φ, hφ⟩ := hP
  exact (Language.Sentence.realize_imp G).1
    (h (φ.imp ψ) fun H _ hH => (Language.Sentence.realize_imp H).2 fun h =>
      hψ H ⟨hH, (hφ H default).1 h⟩) ((hφ G default).2 hG)

/-- The quotient of a pseudo-`𝒦` group by a definable subgroup satisfies all sentences that are true
in the corresponding quotients of the members of `𝒦`. -/
theorem quotient (h : Pseudo 𝒦 G) (N : DefSubgroup.{u}) :
    Pseudo (fun (Q : Type u) [Group Q] => ∃ (H : Type u) (_ : Group H),
      𝒦 H ∧ Nonempty (Q ≃* H ⧸ N.carrier H)) (G ⧸ N.carrier G) := by
  intro φ hφ
  have hP : IsFO fun (G : Type u) [Group G] (_ : Empty → G) => G ⊨ φ :=
    ⟨φ, fun G _ v => by rw [Subsingleton.elim v default]; rfl⟩
  exact h.of_isFO (P := fun G _ => (G ⧸ N.carrier G) ⊨ φ) (hP.quotient N)
    fun H _ hH => hφ _ ⟨H, _, hH, ⟨.refl _⟩⟩

/-- A definable subgroup of a pseudo-`𝒦` group satisfies all sentences that are true in the
corresponding subgroups of the members of `𝒦`. -/
theorem subgroup (h : Pseudo 𝒦 G) (N : DefSubgroup.{u}) :
    Pseudo (fun (K : Type u) [Group K] => ∃ (H : Type u) (_ : Group H),
      𝒦 H ∧ Nonempty (K ≃* N.carrier H)) (N.carrier G) := by
  intro φ hφ
  have hP : IsFO fun (G : Type u) [Group G] (_ : Empty → G) => G ⊨ φ :=
    ⟨φ, fun G _ v => by rw [Subsingleton.elim v default]; rfl⟩
  exact h.of_isFO (P := fun G _ => N.carrier G ⊨ φ)
    ((hP.subgroup N).congr fun G _ v => ⟨fun ⟨_, h⟩ => h, fun h => ⟨isEmptyElim, h⟩⟩)
    fun H _ hH => hφ _ ⟨H, _, hH, ⟨.refl _⟩⟩

end Pseudo

end FirstOrder.Group
