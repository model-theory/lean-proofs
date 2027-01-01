module

public import Formalized.P0060.IndexCosets
import Formalized.Common.SaturatedDefinable
import Formalized.P0060.ModelCase

/-!
# P0060: Kim-stabilizers of bounded index

Let `𝕄` be a monster model of an NSOP₁ theory, let `E` be a small set, and let `G` be a group that
is type-definable over `E`. Suppose that the theory satisfies the existence axiom, or that `E` is an
elementary substructure. A subgroup of `G` has *bounded index* if its index is small, that is, less
than the cardinal `κ` of the monster model. Let `G⁰⁰_E` be the intersection of all subgroups of `G`
that are type-definable over `E` and have bounded index.

Bossut asks whether there is always a complete type `p` over `E` in `G` whose Kim-stabilizer
`Stab_K(p)` has bounded index in `G` (Y. Bossut, *Looking for stabilizers in NSOP₁*, Model Theory 5
(2026), Section 2.2.4, Question (2)). The paper shows that the answer is yes, and that
`Stab_K(p) = G⁰⁰_E` for every such type `p` if `E` is an elementary substructure. Here are both
statements.

* `P0060.TypeDefinableGroup.exists_kimStab_index_le`: there is a type `p` over `E` in `G` such that
  the index of `Stab_K(p)` in `G` is at most `2 ^ (|L| + |E| + ℵ₀)`. As in the paper, `κ` must be
  sufficiently large: this cardinal has to be less than `κ`. This is the case if `κ` is an
  uncountable strong limit cardinal. So the index is bounded
  (`P0060.TypeDefinableGroup.exists_hasBoundedIndex_kimStab`).
* `P0060.TypeDefinableGroup.kimStab_eq_boundedComponent`: if `E` is an elementary substructure and
  `Stab_K(p)` has bounded index, then `Stab_K(p) = G⁰⁰_E`.

The proofs are the ones of the paper. The index is small because any two elements of `G` with the
same type over a small elementary substructure that contains `E` belong to the same left coset of
`Stab_K(p)`. This is proved in `Formalized.P0060.IndexCosets`.
-/

@[expose] public section

universe u v w w'

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0060

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E : Set 𝕄} {Γ : Type w'} [Group Γ]

/-- A subgroup has **bounded index** if its index is less than `κ`. Here `κ` is the cardinal of the
monster model, and a set is small if it has fewer than `κ` elements. -/
def HasBoundedIndex (κ : Cardinal.{w}) (H : Subgroup Γ) : Prop :=
  lift.{w} #(Γ ⧸ H) < lift.{w'} κ

/-- If a structure is a monster model for an uncountable cardinal `κ` that is larger than the
language, and if `c < κ`, then it is a monster model for a regular uncountable cardinal that is
larger than the language and larger than `c`. -/
private theorem exists_bigMonster_of_lt {κ c : Cardinal.{w}} (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hc : c < κ) :
    ∃ κ' : Cardinal.{w}, κ' ≤ κ ∧ RegularUncountable κ' ∧ BigMonster L κ' 𝕄 ∧ c < κ' := by
  obtain ⟨d, hd⟩ := mem_range_lift_of_le hL.le
  have hdκ : d < κ := lift_lt.1 (hd.trans_lt hL)
  have hμ : max (max ℵ₀ d) c < κ := max_lt (max_lt hκ hdκ) hc
  have h₁ : ℵ₀ ≤ max (max ℵ₀ d) c := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨Order.succ (max (max ℵ₀ d) c), Order.succ_le_of_lt hμ,
    ⟨isRegular_succ h₁, h₁.trans_lt (Order.lt_succ _)⟩, ⟨h𝕄.mono (Order.succ_le_of_lt hμ), ?_⟩,
    (le_max_right _ _).trans_lt (Order.lt_succ _)⟩
  rw [← hd, lift_lt]
  exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)

namespace TypeDefinableGroup

/-- The group **`G⁰⁰_E`**: the intersection of all subgroups of `G` that are type-definable over `E`
and have bounded index. -/
def boundedComponent (G : TypeDefinableGroup L E Γ) (κ : Cardinal.{w}) : Subgroup Γ :=
  sInf {H | E.TypeDefinable L (G.coord '' (H : Set Γ)) ∧ HasBoundedIndex κ H}

/-! ### Counting types -/

section Count

variable (G : TypeDefinableGroup L E Γ) {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- If two tuples belong to the same sets that are definable over a small set `N`, then they are
conjugate over `N`. -/
private theorem conjOver_of_forall_mem_iff {N : Set 𝕄} [SmallerThan κ N] {g g' : Γ}
    (h : {X : {X : Set (Fin G.n → 𝕄) // N.Definable L X} | G.coord g ∈ X.1} =
      {X | G.coord g' ∈ X.1}) : L.ConjOver N (G.coord g) (G.coord g') :=
  conjOver_iff_sameTypeOver.2 (sameTypeOver_iff_forall_definable.2 fun X hX =>
    Set.ext_iff.1 h ⟨X, hX⟩)

/-- If there are only few types over `E`, then there is a small set of elements that realize all
types over `E` in the group. -/
private theorem exists_representatives [SmallerThan κ E]
    [SmallerThan κ (Set {X : Set (Fin G.n → 𝕄) // E.Definable L X})] :
    ∃ R : Set Γ, SmallerThan κ R ∧ ∀ g, ∃ r ∈ R, L.ConjOver E (G.coord g) (G.coord r) := by
  classical
  let t (g : Γ) : Set {X : Set (Fin G.n → 𝕄) // E.Definable L X} := {X | G.coord g ∈ X.1}
  let r (s : Set {X : Set (Fin G.n → 𝕄) // E.Definable L X}) : Γ :=
    if h : ∃ g, t g = s then h.choose else 1
  refine ⟨range r, inferInstance, fun g => ⟨r (t g), mem_range_self _, ?_⟩⟩
  have h : ∃ g', t g' = t g := ⟨g, rfl⟩
  refine G.conjOver_of_forall_mem_iff (h.choose_spec.symm.trans ?_)
  simp only [r, dite_eq_left h, t]

/-- Let `H` be a subgroup such that elements with the same Lascar strong type over `E` belong to the
same left coset of `H`. Then the index of `H` is at most the number of sets of types over `N`, for
every small elementary substructure `N` that contains `E`. -/
private theorem mk_quotient_le {H : Subgroup Γ}
    (hH : ∀ g g' : Γ, L.SameLascarType E (G.coord g) (G.coord g') → g⁻¹ * g' ∈ H) {N : Set 𝕄}
    [hN : IsModelSet L N] [SmallerThan κ N] (hEN : E ⊆ N) :
    lift.{w} #(Γ ⧸ H) ≤ lift.{w'} (2 ^ #{X : Set (Fin G.n → 𝕄) // N.Definable L X}) := by
  let t (q : Γ ⧸ H) : Set {X : Set (Fin G.n → 𝕄) // N.Definable L X} := {X | G.coord q.out ∈ X.1}
  have ht : Function.Injective t := by
    intro q q' h
    obtain ⟨S, rfl⟩ := hN.exists_eq
    have := hH _ _ (.rel _ _ ⟨S, hEN, (G.conjOver_of_forall_mem_iff h).sameTypeOver⟩)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 this
  rw [← mk_set]
  exact lift_mk_le_lift_mk_of_injective ht

end Count

variable {κ : Cardinal.{w}}

/-! ### The theorem -/

/-- **There is a Kim-stabilizer of bounded index.** This is
`P0060.TypeDefinableGroup.exists_kimStab_index_le` with hypotheses that speak only about the monster
model `𝕄` and the set `E`. -/
theorem exists_kimStab_index_le_of_isGoodBase [IsNSOP1In L 𝕄] [IsGoodBase L E]
    (hκ : 2 ^ (lift.{w} L.card + lift.{max u v} #E + ℵ₀) < lift.{max u v} κ)
    (h𝕄 : L.IsMonster κ 𝕄) (G : TypeDefinableGroup L E Γ) :
    ∃ b : Γ, lift.{max u v w} #(Γ ⧸ G.kimStab b) ≤
      lift.{w'} (2 ^ (lift.{w} L.card + lift.{max u v} #E + ℵ₀)) := by
  -- the cardinal `μ = |L| + |E| + ℵ₀` in the universe of `κ`
  have hL₀ : lift.{w} L.card < lift.{max u v} κ :=
    ((self_le_add_right _ _).trans (self_le_add_right _ _)).trans_lt ((cantor _).trans hκ)
  obtain ⟨d, hd⟩ := mem_range_lift_of_le hL₀.le
  let μ : Cardinal.{w} := d + #E + ℵ₀
  have hμ : lift.{max u v} μ = lift.{w} L.card + lift.{max u v} #E + ℵ₀ := by
    simp only [μ, lift_add, hd, lift_aleph0]
  have hμκ : 2 ^ μ < κ := by
    rw [← lift_lt.{w, max u v}, lift_power, lift_two, hμ]
    exact hκ
  have hμ₀ : ℵ₀ ≤ μ := self_le_add_left _ _
  have hdμ : d ≤ μ := (self_le_add_right _ _).trans (self_le_add_right _ _)
  have hEμ : #E ≤ μ := (self_le_add_left _ _).trans (self_le_add_right _ _)
  have hμκ' : μ < κ := (cantor μ).trans hμκ
  have hκ₀ : ℵ₀ < κ := hμ₀.trans_lt hμκ'
  -- a model `N` with at most `μ` elements; there are at most `μ` definable sets over it
  have hL₁ : lift.{w} L.card < lift.{max u v} (Order.succ μ) := by
    rw [← hd, lift_lt]
    exact hdμ.trans_lt (Order.lt_succ μ)
  have hcount {A : Set 𝕄} (hA : #A ≤ μ) :
      #{X : Set (Fin G.n → 𝕄) // A.Definable L X} ≤ μ :=
    Order.lt_succ_iff.1 (mk_definable_lt (hμ₀.trans_lt (Order.lt_succ μ)) hL₁
      (Order.lt_succ_of_le hA) G.n)
  obtain ⟨N, hN, hNμ, hEN⟩ : ∃ N : Set 𝕄, IsModelSet L N ∧ #N ≤ μ ∧ E ⊆ N := by
    have : RegularUncountable (Order.succ μ) :=
      ⟨isRegular_succ hμ₀, hμ₀.trans_lt (Order.lt_succ μ)⟩
    have : BigMonster L (Order.succ μ) 𝕄 := ⟨h𝕄.mono (Order.succ_le_of_lt hμκ'), hL₁⟩
    have : SmallerThan (Order.succ μ) E := .of_mk_lt (Order.lt_succ_of_le hEμ)
    obtain ⟨N, hN, hNs, hEN⟩ := exists_isModelSet_superset (L := L) E
    exact ⟨N, hN, Order.lt_succ_iff.1 (SmallerThan.mk_lt (Order.succ μ) N), hEN⟩
  -- a regular cardinal that is larger than the number of the types over `E` and over `N`
  obtain ⟨κ', -, _, _, hκ'⟩ := exists_bigMonster_of_lt h𝕄 hκ₀ hL₀ hμκ
  have hμκ₁ : μ < κ' := (cantor μ).trans hκ'
  have : SmallerThan κ' E := .of_mk_lt (hEμ.trans_lt hμκ₁)
  have : SmallerThan κ' N := .of_mk_lt (hNμ.trans_lt hμκ₁)
  have : SmallerThan κ' (Set {X : Set (Fin G.n → 𝕄) // E.Definable L X}) := .of_mk_lt (by
    rw [mk_set]
    exact (power_le_power_left two_ne_zero (hcount hEμ)).trans_lt hκ')
  obtain ⟨R, _, hR⟩ := G.exists_representatives
  obtain ⟨b, hb⟩ := G.exists_forall_exists_mul_mem_kimStab hR
  refine ⟨b, ?_⟩
  have h := (G.mk_quotient_le (H := G.kimStab b)
    (fun g g' h => G.inv_mul_mem_kimStab_of_sameLascarType hb h) hEN).trans
      (lift_le.{w'}.2 (power_le_power_left two_ne_zero (hcount hNμ)))
  have h' := lift_le.{max u v}.2 h
  rw [← hμ, ← lift_two.{max u v}, ← lift_power]
  simpa only [lift_lift] using h'

variable {T : L.Theory} [Nonempty 𝕄] [𝕄 ⊨ T]

/-- **There is a Kim-stabilizer of bounded index.** Let `T` be an NSOP₁ theory, let `𝕄` be a
`κ`-monster model of `T`, let `E` be a subset of `𝕄`, and suppose that `T` satisfies the existence
axiom or that `E` is an elementary substructure. Let `κ` be larger than `2 ^ (|L| + |E| + ℵ₀)`. Let
`G` be a group that is type-definable over `E`. Then there is a type `p` over `E` in `G`, the type
of an element `b` of `G`, such that the index of `Stab_K(p)` in `G` is at most
`2 ^ (|L| + |E| + ℵ₀)`. -/
theorem exists_kimStab_index_le (hT : T.IsNSOP1)
    (hTE : T.HasExistence ∨ ∃ S : L.ElementarySubstructure 𝕄, (S : Set 𝕄) = E)
    (hκ : 2 ^ (lift.{w} L.card + lift.{max u v} #E + ℵ₀) < lift.{max u v} κ)
    (h𝕄 : L.IsMonster κ 𝕄) (G : TypeDefinableGroup L E Γ) :
    ∃ b : Γ, lift.{max u v w} #(Γ ⧸ G.kimStab b) ≤
      lift.{w'} (2 ^ (lift.{w} L.card + lift.{max u v} #E + ℵ₀)) := by
  have : IsNSOP1In L 𝕄 := hT.isNSOP1In
  have : IsGoodBase L E := ⟨hTE.imp (·.hasExistenceIn) fun h => ⟨h⟩⟩
  exact G.exists_kimStab_index_le_of_isGoodBase hκ h𝕄

/-- The index of the Kim-stabilizer in `P0060.TypeDefinableGroup.exists_kimStab_index_le` is
bounded. -/
theorem exists_hasBoundedIndex_kimStab (hT : T.IsNSOP1)
    (hTE : T.HasExistence ∨ ∃ S : L.ElementarySubstructure 𝕄, (S : Set 𝕄) = E)
    (hκ : 2 ^ (lift.{w} L.card + lift.{max u v} #E + ℵ₀) < lift.{max u v} κ)
    (h𝕄 : L.IsMonster κ 𝕄) (G : TypeDefinableGroup L E Γ) :
    ∃ b : Γ, HasBoundedIndex κ (G.kimStab b) := by
  obtain ⟨b, hb⟩ := G.exists_kimStab_index_le hT hTE hκ h𝕄
  refine ⟨b, ?_⟩
  have := hb.trans_lt (lift_lt.{_, w'}.2 hκ)
  rw [HasBoundedIndex, ← lift_lt.{max w w', max u v}]
  simpa only [lift_lift] using this

omit [Nonempty 𝕄] [𝕄 ⊨ T] in
/-- Let `𝕄` be a `κ`-monster model, where `κ` is uncountable and larger than the language, let `S`
be an elementary substructure of `𝕄` with fewer than `κ` elements, and let `G` be a group that is
type-definable over `S`. Let `p` be the type over `S` of an element `b` of `G`. If `Stab_K(p)` is
type-definable over `S` and has bounded index in `G`, then it is equal to `G⁰⁰_S`. In NSOP₁ theories
the first condition is always satisfied. -/
theorem kimStab_eq_boundedComponent_of_typeDefinable (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (h𝕄 : L.IsMonster κ 𝕄)
    {S : L.ElementarySubstructure 𝕄} (hS : #S < κ) (G : TypeDefinableGroup L (S : Set 𝕄) Γ) {b : Γ}
    (h : (S : Set 𝕄).TypeDefinable L (G.coord '' (G.kimStab b : Set Γ)))
    (hb : HasBoundedIndex κ (G.kimStab b)) : G.kimStab b = G.boundedComponent κ := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · -- `S_K(p)` is contained in each subgroup `H` of bounded index that is type-definable over `S`
    rintro g ⟨a, ha, hga, -, -⟩
    refine Subgroup.mem_sInf.2 fun H ⟨hH, hHκ⟩ => ?_
    obtain ⟨i, hi⟩ := mem_range_lift_of_le hHκ.le
    have hiκ : i < κ := lift_lt.1 (hi.trans_lt hHκ)
    obtain ⟨κ', -, _, _, hκ'⟩ := exists_bigMonster_of_lt h𝕄 hκ hL (max_lt hiκ hS)
    have : SmallerThan κ' (S : Set 𝕄) := .of_mk_lt ((le_max_right _ _).trans_lt hκ')
    have : SmallerThan κ' (Γ ⧸ H) :=
      ⟨hi.symm.trans_lt (lift_lt.2 ((le_max_left _ _).trans_lt hκ'))⟩
    have : IsModelSet L (S : Set 𝕄) := ⟨S, rfl⟩
    have := G.mul_inv_mem_of_conjOver hH
      (conjOver_iff_sameTypeOver.2 (hga.trans ha.symm))
    rwa [mul_inv_cancel_right] at this
  · -- `Stab_K(p)` is one of the subgroups in the intersection
    exact sInf_le ⟨h, hb⟩

/-- **Kim-stabilizers of bounded index over models.** Let `T` be an NSOP₁ theory, let `𝕄` be a
`κ`-monster model of `T`, where `κ` is uncountable and larger than the language, let `S` be an
elementary substructure of `𝕄` with fewer than `κ` elements, and let `G` be a group that is
type-definable over `S`. Let `p` be the type over `S` of an element `b` of `G`. If `Stab_K(p)` has
bounded index in `G`, then it is equal to `G⁰⁰_S`, the intersection of all subgroups of `G` that are
type-definable over `S` and have bounded index. -/
theorem kimStab_eq_boundedComponent (hT : T.IsNSOP1) (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (h𝕄 : L.IsMonster κ 𝕄)
    {S : L.ElementarySubstructure 𝕄} (hS : #S < κ) (G : TypeDefinableGroup L (S : Set 𝕄) Γ) {b : Γ}
    (hb : HasBoundedIndex κ (G.kimStab b)) : G.kimStab b = G.boundedComponent κ :=
  G.kimStab_eq_boundedComponent_of_typeDefinable hκ hL h𝕄 hS
    (G.kimStab_eq_and_typeDefinable_over_model hT hκ hL h𝕄 hS b).2 hb

end TypeDefinableGroup

end P0060
