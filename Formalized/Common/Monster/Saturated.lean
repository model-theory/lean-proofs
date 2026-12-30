module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.Definability
public import TauCeti.ModelTheory.Saturation.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn
import TauCeti.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Saturation.FiniteTypes

/-!
# Small families of variables in saturated structures

By definition a `κ`-saturated structure realizes the types in one variable over fewer than `κ`
parameters. For an infinite cardinal `κ` the same is true for types in fewer than `κ` variables.
Here a family is called small if its index type has fewer than `κ` elements. The index type may lie
in any universe, so the condition reads `lift.{w} #ι < lift.{u₁} κ`. It holds for finite types
(`Cardinal.lift_mk_lt_of_finite`) and, if `κ` is uncountable, for countable types
(`Cardinal.lift_mk_lt_of_countable`). For `ι : Type w` the condition is `Cardinal.lift_lt.2 h`,
where `h : #ι < κ`.

* `FirstOrder.Language.IsSaturated.exists_sameType_sumElim`: if `a` and `b` are small families with
  the same type and `c` is a further small family in the structure of `a`, then there is a family
  `d` such that `a, c` and `b, d` have the same type.
* `FirstOrder.Language.IsSaturated.exists_elementaryEmbedding`: small elementarily equivalent
  structures can be embedded elementarily.
* `FirstOrder.Language.IsSaturated.exists_realize_of_small`: a finitely satisfiable set of formulas
  in a small family of variables with a small family of parameters is realized.
* `FirstOrder.Language.IsSaturated.exists_realize_withConstants`: the same for formulas with
  parameters from a small set.
* `FirstOrder.Language.IsSaturated.iInter_nonempty`,
  `FirstOrder.Language.IsSaturated.sInter_nonempty`: the same in terms of definable sets. If any
  finitely many members of a family of sets that are definable over one small set have a common
  element, then all of them have a common element.
-/

public section

universe u v w u₁ u₂

open Cardinal

namespace Cardinal

variable {κ : Cardinal.{w}} {ι : Type u₁} {J : Type u₂}

theorem lift_mk_lt_of_finite [Finite ι] (hκ : ℵ₀ ≤ κ) : lift.{w} #ι < lift.{u₁} κ :=
  (lift_lt_aleph0.2 (mk_lt_aleph0 ι)).trans_le (aleph0_le_lift.2 hκ)

theorem lift_mk_lt_of_countable [Countable ι] (hκ : ℵ₀ < κ) : lift.{w} #ι < lift.{u₁} κ :=
  (lift_le_aleph0.2 mk_le_aleph0).trans_lt (aleph0_lt_lift.2 hκ)

theorem lift_mk_sum_lt (hκ : ℵ₀ ≤ κ) (hι : lift.{w} #ι < lift.{u₁} κ)
    (hJ : lift.{w} #J < lift.{u₂} κ) : lift.{w} #(ι ⊕ J) < lift.{max u₁ u₂} κ := by
  rw [mk_sum, lift_add, lift_lift, lift_lift]
  refine add_lt_of_lt (aleph0_le_lift.2 hκ) ?_ ?_
  · simpa using lift_lt.{_, u₂}.2 hι
  · simpa using lift_lt.{_, u₁}.2 hJ

/-- A type with fewer than `κ` elements, in any universe, is equivalent to a type in the universe of
`κ`. -/
theorem exists_equiv_of_lift_mk_lt (h : lift.{w} #ι < lift.{u₁} κ) :
    ∃ (ι' : Type w) (_ : ι ≃ ι'), #ι' < κ := by
  obtain ⟨c, hc⟩ := mem_range_lift_of_le h.le
  obtain ⟨e⟩ := lift_mk_eq'.1 (hc.symm.trans (congrArg _ (mk_out c).symm))
  exact ⟨c.out, e, by rw [mk_out]; exact lift_lt.1 (hc.trans_lt h)⟩

end Cardinal

namespace FirstOrder.Language.IsSaturated

variable {L : Language.{u, v}} {κ : Cardinal.{w}} {M : Type w} [L.Structure M] {N : Type*}
  [L.Structure N]

/-- The next theorem for index types in the universe of `M`. The proof applies Zorn's lemma to the
sets `G` of pairs `(j, m)` such that `a, c j` and `b, m`, where `(j, m)` runs through `G`, have the
same type. -/
private theorem exists_sameType_sumElim_aux (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {ι J : Type w}
    (hι : #ι < κ) (hJ : #J < κ) {a : ι → N} {b : ι → M} (hab : L.SameType a b) (c : J → N) :
    ∃ d : J → M, L.SameType (Sum.elim a c) (Sum.elim b d) := by
  classical
  let l (G : Set (J × M)) : ι ⊕ G → N := Sum.elim a fun p => c p.1.1
  let r (G : Set (J × M)) : ι ⊕ G → M := Sum.elim b fun p => p.1.2
  have hempty : L.SameType (l ∅) (r ∅) := by
    have (i : ι ⊕ (∅ : Set (J × M))) : ∃ i', i = Sum.inl i' := by
      rcases i with i | p
      · exact ⟨i, rfl⟩
      · exact p.2.elim
    choose f hf using this
    convert hab.comp f using 1
    · exact funext fun i => (congrArg (l ∅) (hf i)).trans rfl
    · exact funext fun i => (congrArg (r ∅) (hf i)).trans rfl
  obtain ⟨G, -, hG⟩ := zorn_subset_nonempty {G | L.SameType (l G) (r G)} (fun 𝒞 h𝒞 hc hne => by
    refine ⟨⋃₀ 𝒞, SameType.of_finset fun s => ?_, fun _ => Set.subset_sUnion_of_mem⟩
    -- the pairs that occur in `s` lie in one member of the chain
    obtain ⟨G, hG, hsG⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
      hc.directedOn (s := {p | ∃ hp, Sum.inr ⟨p, hp⟩ ∈ s})
      ((s.finite_toSet.preimage (Sum.inr_injective.injOn)).image Subtype.val |>.subset
        fun p ⟨hp, hps⟩ => ⟨⟨p, hp⟩, Set.mem_preimage.2 (Finset.mem_coe.2 hps), rfl⟩)
      fun p ⟨hp, _⟩ => hp
    let f : s → ι ⊕ G := fun i => match i with
      | ⟨.inl i, _⟩ => .inl i
      | ⟨.inr p, hp⟩ => .inr ⟨p.1, hsG ⟨p.2, hp⟩⟩
    convert (h𝒞 hG).comp f using 1
    · funext ⟨i, hi⟩
      rcases i with i | p <;> rfl
    · funext ⟨i, hi⟩
      rcases i with i | p <;> rfl) ∅ hempty
  have hG' : L.SameType (l G) (r G) := hG.prop
  -- each `j` occurs in at most one pair, so that `G` is small
  have hcard : #(ι ⊕ G) < κ := by
    rw [mk_sum, lift_id, lift_id]
    refine add_lt_of_lt hκ hι ((mk_le_of_injective (f := fun p : G => p.1.1) ?_).trans_lt hJ)
    intro p q hpq
    have := hG'.eq_iff (i := .inr p) (j := .inr q) |>.1 (congrArg c hpq)
    exact Subtype.ext (Prod.ext hpq this)
  -- by maximality each `j` occurs in a pair
  have hdom (j : J) : ∃ m, (j, m) ∈ G := by
    obtain ⟨y, hy⟩ := h.exists_realize_formula_iff_sum_unit hcard hG' (c j)
    refine ⟨y, hG.le_of_ge (y := insert (j, y) G) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
    have key (i : ι ⊕ ↥(insert (j, y) G)) : ∃ i' : (ι ⊕ G) ⊕ Unit,
        l _ i = Sum.elim (l G) (fun _ => c j) i' ∧ r _ i = Sum.elim (r G) (fun _ => y) i' := by
      rcases i with i | ⟨p, rfl | hp⟩
      · exact ⟨.inl (.inl i), rfl, rfl⟩
      · exact ⟨.inr (), rfl, rfl⟩
      · exact ⟨.inl (.inr ⟨p, hp⟩), rfl, rfl⟩
    choose f hl hr using key
    have := SameType.comp hy f
    rwa [show Sum.elim (l G) (fun _ => c j) ∘ f = l _ from (funext hl).symm,
      show Sum.elim (r G) (fun _ => y) ∘ f = r _ from (funext hr).symm] at this
  choose d hd using hdom
  refine ⟨d, ?_⟩
  convert hG'.comp (Sum.map id fun j => ⟨(j, d j), hd j⟩) using 1
  · funext i
    rcases i with i | j <;> rfl
  · funext i
    rcases i with i | j <;> rfl

/-- Let `M` be `κ`-saturated. If the small families `a` in `N` and `b` in `M` have the same type and
`c` is a further small family in `N`, then there is a family `d` in `M` such that `a, c` and `b, d`
have the same type. -/
theorem exists_sameType_sumElim (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {ι : Type u₁} {J : Type u₂}
    (hι : lift.{w} #ι < lift.{u₁} κ) (hJ : lift.{w} #J < lift.{u₂} κ) {a : ι → N} {b : ι → M}
    (hab : L.SameType a b) (c : J → N) :
    ∃ d : J → M, L.SameType (Sum.elim a c) (Sum.elim b d) := by
  obtain ⟨ι', e, hι'⟩ := exists_equiv_of_lift_mk_lt hι
  obtain ⟨J', f, hJ'⟩ := exists_equiv_of_lift_mk_lt hJ
  obtain ⟨d, hd⟩ := h.exists_sameType_sumElim_aux hκ hι' hJ' (hab.comp e.symm) (c ∘ f.symm)
  refine ⟨d ∘ f, ?_⟩
  convert hd.comp (Sum.map e f) using 1
  · funext i
    rcases i with i | j <;> simp
  · funext i
    rcases i with i | j <;> simp

/-- A `κ`-saturated structure is **universal** for small structures: every elementarily equivalent
structure with fewer than `κ` elements can be embedded elementarily. -/
theorem exists_elementaryEmbedding (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {N : Type u₁}
    [L.Structure N] (hN : lift.{w} #N < lift.{u₁} κ) (hNM : N ≅[L] M) : Nonempty (N ↪ₑ[L] M) := by
  have hempty : L.SameType (Empty.elim : Empty → N) (Empty.elim : Empty → M) := fun φ => by
    have := hNM.realize_sentence φ
    rwa [Sentence.Realize, Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
      Subsingleton.elim (default : Empty → M) Empty.elim] at this
  obtain ⟨d, hd⟩ := h.exists_sameType_sumElim hκ (lift_mk_lt_of_finite hκ) hN hempty id
  have hd' : L.SameType id d := hd.comp Sum.inr
  exact ⟨⟨d, fun n φ x => (hd'.comp x φ).symm⟩⟩

/-- **Realization of types.** In a `κ`-saturated structure, a finitely satisfiable set of formulas
`φ(a, x)` with a family `a` of fewer than `κ` parameters, in a family `x` of fewer than `κ`
variables, is realized. -/
theorem exists_realize_of_small (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {ι : Type u₁} {J : Type u₂}
    (hι : lift.{w} #ι < lift.{u₁} κ) (hJ : lift.{w} #J < lift.{u₂} κ) (a : ι → M)
    (Φ : Set (L.Formula (ι ⊕ J)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ J)), ↑s ⊆ Φ →
      ∃ x : J → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    ∃ x : J → M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a x) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨x, -⟩ := hΦ ∅ (by simp)
    have := Function.isEmpty x
    refine ⟨x, fun φ hφ => ?_⟩
    obtain ⟨y, hy⟩ := hΦ {φ} (by simpa using hφ)
    exact Subsingleton.elim y x ▸ hy φ (Finset.mem_singleton_self φ)
  -- the formulas are realized in some structure, together with a family of the same type as `a`
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_forall_realize_of_finset (T := (∅ : L.Theory))
    ({ψ | ∃ φ : L.Formula ι, φ.Realize a ∧ φ.relabel Sum.inl = ψ} ∪ Φ) fun s hs => by
      obtain ⟨x, hx⟩ := hΦ (s.filter (· ∈ Φ)) fun φ hφ => (Finset.mem_filter.1 hφ).2
      refine ⟨Theory.ModelType.of ∅ M, Sum.elim a x, fun ψ hψ => ?_⟩
      have : ψ.Realize (Sum.elim a x) := by
        rcases hs hψ with ⟨φ, hφ, rfl⟩ | hψΦ
        · exact Formula.realize_relabel.2 hφ
        · exact hx ψ (Finset.mem_filter.2 ⟨hψ, hψΦ⟩)
      exact this
  have hab : L.SameType (v ∘ Sum.inl) a :=
    (SameType.of_forall_imp fun φ hφ => Formula.realize_relabel.1 (hv _ (.inl ⟨φ, hφ, rfl⟩))).symm
  obtain ⟨d, hd⟩ := h.exists_sameType_sumElim hκ hι hJ hab (v ∘ Sum.inr)
  refine ⟨d, fun φ hφ => (hd φ).1 ?_⟩
  rw [Sum.elim_comp_inl_inr]
  exact hv φ (.inr hφ)

/-- In a `κ`-saturated structure, a finitely satisfiable set of formulas with parameters from a set
`A` with fewer than `κ` elements, in a family of fewer than `κ` variables, is realized. -/
theorem exists_realize_withConstants (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ)
    {J : Type u₂} (hJ : lift.{w} #J < lift.{u₂} κ) (Φ : Set (L[[A]].Formula J))
    (hΦ : ∀ s : Finset (L[[A]].Formula J), ↑s ⊆ Φ → ∃ x : J → M, ∀ φ ∈ s, φ.Realize x) :
    ∃ x : J → M, ∀ φ ∈ Φ, φ.Realize x := by
  classical
  have key (φ : L[[A]].Formula J) (x : J → M) :
      (show L.Formula (A ⊕ J) from BoundedFormula.constantsVarsEquiv φ).Realize (Sum.elim (↑) x) ↔
        φ.Realize x :=
    BoundedFormula.realize_constantsVarsEquiv
  obtain ⟨x, hx⟩ := h.exists_realize_of_small hκ (lift_lt.2 hA) hJ (Subtype.val : A → M)
    (BoundedFormula.constantsVarsEquiv '' Φ) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := hΦ t ht
      refine ⟨x, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      exact (key φ x).2 (hx φ hφ)
  exact ⟨x, fun φ hφ => (key φ x).1 (hx _ ⟨φ, hφ, rfl⟩)⟩

/-- **Compactness for definable sets.** Let `M` be `κ`-saturated and let `X i` be sets of `J`-tuples
that are definable over one set `A` with fewer than `κ` elements, where `J` has fewer than `κ`
elements. If any finitely many of the sets `X i` have a common element, then all of them have a
common element. The number of the sets is arbitrary. -/
theorem iInter_nonempty (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ)
    {J : Type u₂} (hJ : lift.{w} #J < lift.{u₂} κ) {γ : Type*} {X : γ → Set (J → M)}
    (hX : ∀ i, A.Definable L (X i)) (hfin : ∀ s : Finset γ, (⋂ i ∈ s, X i).Nonempty) :
    (⋂ i, X i).Nonempty := by
  classical
  choose φ hφ using fun i => Set.definable_iff_exists_formula_sum.1 (hX i)
  have key (i : γ) (x : J → M) : (φ i).Realize (Sum.elim (↑) x) ↔ x ∈ X i :=
    (Set.ext_iff.1 (hφ i) x).symm
  obtain ⟨x, hx⟩ := h.exists_realize_of_small hκ (lift_lt.2 hA) hJ (Subtype.val : A → M)
    (Set.range φ) fun s hs => by
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
      obtain ⟨x, hx⟩ := hfin t
      refine ⟨x, fun ψ hψ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      exact (key i x).2 (Set.mem_iInter₂.1 hx i hi)
  exact ⟨x, Set.mem_iInter.2 fun i => (key i x).1 (hx _ ⟨i, rfl⟩)⟩

/-- **Compactness for definable sets**, for a set `𝓕` of definable sets. If any finitely many
members of `𝓕` have a common element, then all members of `𝓕` have a common element. -/
theorem sInter_nonempty (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ)
    {J : Type u₂} (hJ : lift.{w} #J < lift.{u₂} κ) {𝓕 : Set (Set (J → M))}
    (h𝓕 : ∀ X ∈ 𝓕, A.Definable L X)
    (hfin : ∀ s : Finset (Set (J → M)), ↑s ⊆ 𝓕 → (⋂₀ (s : Set (Set (J → M)))).Nonempty) :
    (⋂₀ 𝓕).Nonempty := by
  classical
  rw [Set.sInter_eq_iInter]
  refine h.iInter_nonempty hκ hA hJ (fun X : 𝓕 => h𝓕 X X.2) fun s => ?_
  obtain ⟨x, hx⟩ := hfin (s.image (↑)) fun X hX => by
    obtain ⟨Y, -, rfl⟩ := Finset.mem_image.1 hX
    exact Y.2
  exact ⟨x, Set.mem_iInter₂.2 fun X hX => hx _ (Finset.mem_image_of_mem _ hX)⟩

end FirstOrder.Language.IsSaturated
