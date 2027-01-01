module

public import Formalized.Common.DefinableGroupFinite
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Interval.Set.OrdConnected
public import TauCeti.LinearAlgebra.FiniteDimensional.Extension
public import TauCeti.ModelTheory.Algebra.Group.Basic

/-!
# Infinite definable groups

`Formalized.Common.DefinableGroupFinite` tests the definitions in `Formalized.Common.DefinableGroup`
with finite groups. This file does the same with infinite groups. Let `Γ` be a group that is
definable in a structure `U`, or in `U^eq`. There is no condition on `U`. In particular, `U` can be
a monster model.

* `FirstOrder.Language.InterpGroup.isDfg_of_filter`: a criterion for dfg groups. If a filter on `Γ`
  is invariant under left translation and contains every definable subset or its complement, then
  the definable sets in the filter form a global type. If this type is definable with finitely many
  parameters, then `Γ` is a dfg group.
* `FirstOrder.Language.InterpGroup.isDfg_of_minimal`,
  `FirstOrder.Language.InterpGroup.isFsg_of_minimal`: if `Γ` is infinite and every definable subset
  of `Γ` is finite or has a finite complement, then `Γ` is both a dfg group and an fsg group. The
  type consists of the definable sets with a finite complement.
* `FirstOrder.Language.InterpGroup.isDfg_of_weaklyOMinimal`: if `Γ` is an ordered abelian group with
  a definable order, and if every definable subset of `Γ` is a finite union of convex sets, then `Γ`
  is a dfg group. The type consists of the definable sets that contain all sufficiently large
  elements. For example, `Γ` can be the additive group of a real closed field.
* `FirstOrder.Language.InterpGroup.ofGroup`: every group `Γ` is a definable group in the structure
  `Γ`, in the language of groups.
* `FirstOrder.Language.InterpGroup.isDfg_ofGroup`, `FirstOrder.Language.InterpGroup.isFsg_ofGroup`:
  if this group is infinite and abelian and satisfies `x ^ p = 1` for all `x`, where `p` is a prime
  number, then it is both a dfg group and an fsg group. It has so many automorphisms that every
  definable subset is finite or has a finite complement. So there are infinite dfg groups and
  infinite fsg groups in the sense of the definitions.
-/

@[expose] public section

universe u v w w'

open Cardinal Filter Set

/-- Let `W` be a subspace of finite dimension of a vector space `V`. If `x` and `y` do not belong to
`W`, then there is an automorphism of `V` that fixes every element of `W` and maps `x` to `y`. -/
theorem Submodule.exists_linearEquiv_apply_eq {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (W : Submodule K V) [FiniteDimensional K W] {x y : V} (hx : x ∉ W) (hy : y ∉ W) :
    ∃ σ : V ≃ₗ[K] V, (∀ w ∈ W, σ w = w) ∧ σ x = y := by
  have h (z : V) (hz : z ∉ W) :
      Function.Injective (W.subtype.coprod (LinearMap.toSpanSingleton K V z)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨w, c⟩ h => ?_
    replace h : (w : V) + c • z = 0 := h
    have hc : c = 0 := by
      by_contra hc
      exact hz ((W.smul_mem_iff hc).1 (eq_neg_of_add_eq_zero_right h ▸ W.neg_mem w.2))
    simpa [hc] using h
  obtain ⟨σ, hσ⟩ := TauCeti.exists_linearEquiv_comp_eq_of_injective (h x hx) (h y hy)
  exact ⟨σ, fun w hw => by simpa using LinearMap.congr_fun hσ (⟨w, hw⟩, 0),
    by simpa using LinearMap.congr_fun hσ (0, 1)⟩

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}}

/-- The set that a formula `φ(x, b)` with parameters `b` defines is definable. -/
theorem definable_realize_elim {α β : Type*} (φ : L.Formula (α ⊕ β)) (b : β → U) :
    (univ : Set U).Definable L {x : α → U | φ.Realize (Sum.elim x b)} := by
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim Sum.inr fun i => Sum.inl ⟨b i, mem_univ _⟩), ?_⟩
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with i | i <;> rfl

namespace InterpGroup

section Criterion

variable {Γ : Type w'} [Group Γ] (D : L.InterpGroup U Γ)

/-- A set that consists of one element of the group is definable. -/
theorem isDefinable_singleton (g : Γ) : D.IsDefinable {g} := by
  obtain ⟨a, ha, rfl⟩ := D.surjOn (mem_univ g)
  have hF : (univ : Set U).DefinableMap L fun z : Fin D.n → U =>
      (Sum.elim z a : Fin D.n ⊕ Fin D.n → U) := by
    rintro (i | i)
    · exact DefinableFun.proj L
    · exact L.definableFun_const _ (mem_univ _)
  unfold IsDefinable
  convert D.definable_eq.preimage_map hF using 1
  ext x
  exact ⟨fun h => ⟨⟨h.1, ha⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

variable {D} in
/-- The sets `φ(Γ, b)` form a definable family. This needs only the parameters that are used in the
definition of the group. -/
theorem definable_family {A : Set U} (hA : A.Definable L {z : Fin D.n ⊕ Fin D.n → U |
      (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
        D.proj (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)})
    {m : ℕ} (φ : L.Formula (Fin D.n ⊕ Fin m)) {α : Type*} (x : Fin D.n → α) (b : Fin m → α) :
    A.Definable L {z : α → U | z ∘ x ∈ D.carrier ∧
      D.proj (z ∘ x) ∈ D.proj '' {y | y ∈ D.carrier ∧ φ.Realize (Sum.elim y (z ∘ b))}} := by
  have hφ : A.Definable L {z : α ⊕ Fin D.n → U |
      φ.Realize (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ b))} := by
    refine (empty_definable_iff.2 ⟨φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ b)), ?_⟩).mono
      (empty_subset _)
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.comp_elim]
  convert ((hA.preimage_comp (Sum.elim (Sum.inl ∘ x) Sum.inr)).inter hφ).exists_of_finite using 1
  ext z
  constructor
  · rintro ⟨hx, y, ⟨hy, hyφ⟩, h⟩
    exact ⟨y, ⟨⟨hx, hy⟩, h.symm⟩, hyφ⟩
  · rintro ⟨y, ⟨⟨hx, hy⟩, h⟩, hyφ⟩
    exact ⟨hx, y, ⟨hy, hyφ⟩, h.symm⟩

/-- If a filter contains every definable subset of the group or the complement of this set, then the
definable sets in the filter form a global type. -/
def GlobalType.ofFilter (F : Filter Γ) [F.NeBot] (h : ∀ S, D.IsDefinable S → S ∈ F ∨ Sᶜ ∈ F) :
    D.GlobalType where
  sets := {S | S ∈ F ∧ D.IsDefinable S}
  isDefinable h := h.2
  empty_notMem h := F.empty_notMem h.1
  inter_mem h h' := ⟨Filter.inter_mem h.1 h'.1, h.2.inter h'.2⟩
  mem_of_superset h hS hS' := ⟨Filter.mem_of_superset h.1 hS, hS'⟩
  mem_or_compl_mem {S} hS := (h S hS).imp (fun h => ⟨h, hS⟩) fun h => ⟨h, hS.compl⟩

/-- Let `F` be a filter on the group that is invariant under left translation and contains every
definable subset or the complement of this set. If for every formula `φ(x, y)` the set of all `b`
such that `φ(Γ, b)` belongs to `F` is definable with parameters from a fixed finite set `A`, then
the group is a dfg group. -/
theorem isDfg_of_filter (F : Filter Γ) [F.NeBot] (h : ∀ S, D.IsDefinable S → S ∈ F ∨ Sᶜ ∈ F)
    (hF : ∀ (g : Γ) (S : Set Γ), (g * ·) ⁻¹' S ∈ F ↔ S ∈ F) {A : Set U} (hA : A.Finite)
    (hdef : ∀ (m : ℕ) (φ : L.Formula (Fin D.n ⊕ Fin m)), A.Definable L {b : Fin m → U |
      D.proj '' {x | x ∈ D.carrier ∧ φ.Realize (Sum.elim x b)} ∈ F})
    (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) : D.IsDfg κ := by
  obtain ⟨M₀, hM₀, hsub⟩ := exists_elementarySubstructure_lt (L := L) hκ hL
    (hA.mk_lt_aleph0.trans hκ)
  refine ⟨.ofFilter D F h, M₀, hM₀, fun g m φ => ?_⟩
  convert (hdef m φ).mono hsub using 1
  ext b
  have hd := (D.isDefinable_image (definable_realize_elim φ b)).preimage_mul_left g
  exact (and_iff_left hd).trans (hF g _)

end Criterion

/-! ### Groups without infinite definable subsets that have an infinite complement -/

section Minimal

variable {Γ : Type w'}

theorem mem_cofinite_or_compl_mem {S : Set Γ} (h : S.Finite ∨ Sᶜ.Finite) :
    S ∈ cofinite ∨ Sᶜ ∈ cofinite :=
  h.symm.imp id fun h => by rwa [mem_cofinite, compl_compl]

variable [Group Γ]

theorem preimage_mul_left_mem_cofinite (g : Γ) (S : Set Γ) :
    (g * ·) ⁻¹' S ∈ cofinite ↔ S ∈ cofinite :=
  ⟨fun h => Set.Finite.of_preimage h (mul_left_surjective g),
    fun h => Set.Finite.preimage (mul_right_injective g).injOn h⟩

variable [Infinite Γ] (D : L.InterpGroup U Γ) (h : ∀ S, D.IsDefinable S → S.Finite ∨ Sᶜ.Finite)
  (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ)
include h hκ hL

/-- An infinite definable group is an fsg group if each of its definable subsets is finite or has a
finite complement. -/
theorem isFsg_of_minimal : D.IsFsg κ := by
  -- Every set with a finite complement contains one of the elements `f i`.
  let f := Infinite.natEmbedding Γ
  choose x hx hxf using fun i => D.surjOn (mem_univ (f i))
  obtain ⟨M₀, hM₀, hsub⟩ := exists_elementarySubstructure_lt (L := L) hκ hL
    ((countable_iUnion fun i => countable_range (x i)).le_aleph0.trans_lt hκ)
  refine ⟨.ofFilter D cofinite fun S hS => mem_cofinite_or_compl_mem (h S hS), M₀, hM₀,
    fun g S _ hS => ?_⟩
  have hfin : Sᶜ.Finite := (preimage_mul_left_mem_cofinite g S).1 hS.1
  obtain ⟨i, hi⟩ : ∃ i, f i ∈ S := by
    by_contra! hi
    exact infinite_univ ((hfin.preimage f.injective.injOn).subset fun i _ => hi i)
  exact ⟨x i, hx i, fun j => hsub (mem_iUnion.2 ⟨i, mem_range_self j⟩), (hxf i).symm ▸ hi⟩

/-- An infinite definable group is a dfg group if each of its definable subsets is finite or has a
finite complement. -/
theorem isDfg_of_minimal : D.IsDfg κ := by
  -- A definable set has a finite complement if and only if the group is the union of this set and
  -- of one of its translates.
  have key (S : Set Γ) (hS : D.IsDefinable S) :
      S ∈ cofinite ↔ ∃ g : Γ, ∀ x y : Γ, g * x = y → x ∈ S ∨ y ∈ S := by
    constructor
    · intro (hfin : Sᶜ.Finite)
      obtain ⟨g, hg⟩ := ((hfin.prod hfin).image fun p => p.2 * p.1⁻¹).exists_notMem
      refine ⟨g, fun x y hxy => ?_⟩
      by_contra! hc
      exact hg ⟨(x, y), hc, by simp [← hxy]⟩
    · rintro ⟨g, hg⟩
      refine (h S hS).resolve_left fun hfin => infinite_univ (α := Γ) ?_
      exact (hfin.union (hfin.preimage (mul_right_injective g).injOn)).subset
        fun x _ => hg x _ rfl
  obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 D.definable_eq
  obtain ⟨B, -, hB⟩ := definable_iff_finitely_definable.1 D.definable_mul
  refine D.isDfg_of_filter cofinite (fun S hS => mem_cofinite_or_compl_mem (h S hS))
    preimage_mul_left_mem_cofinite (A.finite_toSet.union B.finite_toSet) (fun m φ => ?_) hκ hL
  replace hA := hA.mono (subset_union_left (t := (B : Set U)))
  replace hB := hB.mono (subset_union_right (s := (A : Set U)))
  -- The variables are the tuple `b` and representatives of `g`, `x` and `y`.
  let α := (Fin m ⊕ Fin D.n) ⊕ (Fin D.n ⊕ Fin D.n)
  have h₁ := (hB.preimage_comp (Sum.elim
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr) : _ → α)).compl
  have h₂ := definable_family hA φ (Sum.inr ∘ Sum.inl : _ → α) (Sum.inl ∘ Sum.inl)
  have h₃ := definable_family hA φ (Sum.inr ∘ Sum.inr : _ → α) (Sum.inl ∘ Sum.inl)
  convert ((hA.preimage_comp (Sum.elim Sum.inr Sum.inr)).inter
    (h₁.union (h₂.union h₃)).forall_of_finite).exists_of_finite using 1
  ext b
  refine (key _ (D.isDefinable_image (definable_realize_elim φ b))).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha, rfl⟩ := D.surjOn (mem_univ g)
    refine ⟨a, ⟨⟨ha, ha⟩, rfl⟩, fun z => or_iff_not_imp_left.2 fun hz => ?_⟩
    obtain ⟨⟨-, hx, hy⟩, hxy⟩ := not_not.1 hz
    exact (hg _ _ hxy).imp (fun h => ⟨hx, h⟩) fun h => ⟨hy, h⟩
  · rintro ⟨a, ⟨⟨ha, -⟩, -⟩, hg⟩
    refine ⟨D.proj a, fun x y hxy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := D.surjOn (mem_univ x)
    obtain ⟨y, hy, rfl⟩ := D.surjOn (mem_univ y)
    exact ((hg (Sum.elim x y)).resolve_left (not_not.2 ⟨⟨ha, hx, hy⟩, hxy⟩)).imp
      And.right And.right

end Minimal

/-! ### Ordered groups -/

/-- Let `Γ` be a nontrivial ordered abelian group that is definable together with its order. If
every definable subset of `Γ` is a finite union of convex sets, then `Γ` is a dfg group. -/
theorem isDfg_of_weaklyOMinimal {Γ : Type w'} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    [Nontrivial Γ] (D : L.InterpGroup U Γ)
    (hlt : (univ : Set U).Definable L {z : Fin D.n ⊕ Fin D.n → U |
      (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
        D.proj (z ∘ Sum.inl) < D.proj (z ∘ Sum.inr)})
    (h : ∀ S, D.IsDefinable S →
      ∃ 𝒞 : Set (Set Γ), 𝒞.Finite ∧ (∀ C ∈ 𝒞, C.OrdConnected) ∧ S = ⋃₀ 𝒞)
    (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) : D.IsDfg κ := by
  -- A definable set contains all sufficiently large elements, or its complement does.
  have h' (S : Set Γ) (hS : D.IsDefinable S) : S ∈ atTop ∨ Sᶜ ∈ atTop := by
    obtain ⟨𝒞, hfin, hconv, rfl⟩ := h S hS
    by_cases hex : ∃ C ∈ 𝒞, ¬ BddAbove C
    · obtain ⟨C, hC, hb⟩ := hex
      obtain ⟨c, hc⟩ := nonempty_of_not_bddAbove hb
      refine Or.inl (mem_of_superset (Ici_mem_atTop c) fun x hx => ⟨C, hC, ?_⟩)
      obtain ⟨d, hd, hxd⟩ := not_bddAbove_iff.1 hb x
      exact (hconv C hC).out hc hd ⟨hx, hxd.le⟩
    · push Not at hex
      refine Or.inr ?_
      rw [compl_sUnion, sInter_image, biInter_mem hfin]
      intro C hC
      obtain ⟨b, hb⟩ := hex C hC
      exact mem_of_superset (Ioi_mem_atTop b) fun x hx hxC => (hb hxC).not_gt hx
  have hinv (g : Γ) (S : Set Γ) : (g * ·) ⁻¹' S ∈ atTop ↔ S ∈ atTop := by
    conv_rhs => rw [← (OrderIso.mulLeft g).map_atTop]
    exact Iff.rfl
  obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 D.definable_eq
  obtain ⟨B, -, hB⟩ := definable_iff_finitely_definable.1 hlt
  refine D.isDfg_of_filter atTop h' hinv (A.finite_toSet.union B.finite_toSet) (fun m φ => ?_) hκ hL
  replace hA := hA.mono (subset_union_left (t := (B : Set U)))
  replace hB := hB.mono (subset_union_right (s := (A : Set U)))
  -- The condition on `b`: there is an `a` such that every `x` satisfies `x < a` or `φ(x, b)`. The
  -- variables are the tuple `b` and representatives of `a` and `x`.
  let α := (Fin m ⊕ Fin D.n) ⊕ Fin D.n
  have h₁ := (hA.preimage_comp (Sum.elim Sum.inr Sum.inr : _ → α)).compl
  have h₂ := hB.preimage_comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) : _ → α)
  have h₃ := definable_family hA φ (Sum.inr : _ → α) (Sum.inl ∘ Sum.inl)
  convert ((hA.preimage_comp (Sum.elim Sum.inr Sum.inr)).inter
    (h₁.union (h₂.union h₃)).forall_of_finite).exists_of_finite using 1
  ext b
  refine mem_atTop_sets.trans ⟨?_, ?_⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, rfl⟩ := D.surjOn (mem_univ γ)
    refine ⟨a, ⟨⟨ha, ha⟩, rfl⟩, fun x => or_iff_not_imp_left.2 fun hx =>
      or_iff_not_imp_left.2 fun hxa => ?_⟩
    obtain ⟨⟨hx, -⟩, -⟩ := not_not.1 hx
    exact ⟨hx, hγ _ (not_lt.1 fun h => hxa ⟨⟨hx, ha⟩, h⟩)⟩
  · rintro ⟨a, ⟨⟨ha, -⟩, -⟩, h⟩
    refine ⟨D.proj a, fun γ hγ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := D.surjOn (mem_univ γ)
    exact (((h x).resolve_left (not_not.2 ⟨⟨hx, hx⟩, rfl⟩)).resolve_left
      fun h => not_lt.2 hγ h.2).2

/-! ### Infinite groups in the language of groups -/

section OfGroup

attribute [local instance] TauCeti.Group.structureOfGroup

variable (Γ : Type w)

/-- The group `Γ` as a definable group in the structure `Γ`, in the language of groups. Every
element represents itself. -/
def ofGroup [Group Γ] : Language.group.InterpGroup Γ Γ where
  n := 1
  carrier := univ
  proj x := x 0
  surjOn g _ := ⟨fun _ => g, mem_univ _, rfl⟩
  definable_carrier := definable_univ
  definable_eq := by
    refine (empty_definable_iff.2
      ⟨(Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0)), ?_⟩).mono (empty_subset _)
    ext z
    simp
  definable_mul := by
    refine (empty_definable_iff.2 ⟨Term.equal (.var (Sum.inl (Sum.inl 0)) *
      .var (Sum.inl (Sum.inr 0)) : Language.group.Term _) (.var (Sum.inr 0)), ?_⟩).mono
      (empty_subset _)
    ext z
    simp

theorem isDefinableGroup_ofGroup [Group Γ] : (ofGroup Γ).IsDefinableGroup :=
  fun (x : Fin 1 → Γ) _ (y : Fin 1 → Γ) _ (h : x 0 = y 0) =>
    funext fun i => by rw [Subsingleton.elim i 0, h]

/-- The language of groups is countable. -/
theorem card_group_lt (hκ : ℵ₀ < κ) : lift.{w} Language.group.card < lift.{0} κ := by
  have (n : ℕ) : Countable (Language.group.Functions n) :=
    ⟨fun _ => n, fun f g _ => by cases f <;> cases g <;> rfl⟩
  have : Countable Language.group.Symbols := inferInstance
  rw [lift_uzero]
  exact (lift_le_aleph0.2 (mk_le_aleph0 (α := Language.group.Symbols))).trans_lt hκ

variable {Γ} [CommGroup Γ] {p : ℕ} [Fact p.Prime] (h : ∀ x : Γ, x ^ p = 1)
include h

/-- Let `p` be a prime number such that `x ^ p = 1` for all `x` in the abelian group `Γ`. Then every
definable subset of `Γ` is finite or has a finite complement. -/
theorem finite_or_finite_compl_of_isDefinable_ofGroup {S : Set Γ} (hS : (ofGroup Γ).IsDefinable S) :
    S.Finite ∨ Sᶜ.Finite := by
  let : Module (ZMod p) (Additive Γ) := AddCommGroup.zmodModule (n := p) (G := Additive Γ) h
  obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 hS
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hA
  have key (x : Γ) : x ∈ S ↔ φ.Realize (Sum.elim (fun a : (A : Set Γ) => (a : Γ)) fun _ => x) :=
    (and_iff_right (mem_univ _)).symm.trans (Set.ext_iff.1 hφ fun _ => x)
  -- The set `A` generates a finite subspace `W`. For any two elements outside of `W` there is an
  -- automorphism that fixes `A` and maps one of them to the other.
  let W := Submodule.span (ZMod p) (Additive.ofMul '' (A : Set Γ))
  have : FiniteDimensional (ZMod p) W := .span_of_finite _ (A.finite_toSet.image _)
  have : Finite W := Module.finite_of_finite (ZMod p)
  have hW : {x : Γ | Additive.ofMul x ∈ W}.Finite :=
    (toFinite (W : Set (Additive Γ))).preimage Additive.ofMul.injective.injOn
  by_cases hex : ∃ x ∈ S, Additive.ofMul x ∉ W
  · obtain ⟨x, hxS, hx⟩ := hex
    refine Or.inr (hW.subset fun y hy => ?_)
    by_contra hyW
    obtain ⟨σ, hσ, hσx⟩ := W.exists_linearEquiv_apply_eq hx hyW
    let τ : Γ ≃* Γ := MulEquiv.toAdditive.symm σ.toAddEquiv
    have hφ' := (StrongHomClass.realize_formula τ.groupLanguageEquiv φ).2 ((key x).1 hxS)
    rw [MulEquiv.coe_groupLanguageEquiv, Sum.comp_elim] at hφ'
    refine hy ((key y).2 ?_)
    convert hφ' using 2
    · funext a
      exact (hσ _ (Submodule.subset_span ⟨a, a.2, rfl⟩)).symm
    · funext _
      exact hσx.symm
  · push Not at hex
    exact Or.inl (hW.subset hex)

/-- An infinite abelian group `Γ` such that `x ^ p = 1` for all `x`, where `p` is a prime number, is
a dfg group, as a definable group in the structure `Γ`. -/
theorem isDfg_ofGroup [Infinite Γ] (hκ : ℵ₀ < κ) : (ofGroup Γ).IsDfg κ :=
  isDfg_of_minimal _ (fun _ => finite_or_finite_compl_of_isDefinable_ofGroup h) hκ
    (card_group_lt hκ)

/-- An infinite abelian group `Γ` such that `x ^ p = 1` for all `x`, where `p` is a prime number, is
an fsg group, as a definable group in the structure `Γ`. -/
theorem isFsg_ofGroup [Infinite Γ] (hκ : ℵ₀ < κ) : (ofGroup Γ).IsFsg κ :=
  isFsg_of_minimal _ (fun _ => finite_or_finite_compl_of_isDefinable_ofGroup h) hκ
    (card_group_lt hκ)

end OfGroup

end InterpGroup

end FirstOrder.Language
