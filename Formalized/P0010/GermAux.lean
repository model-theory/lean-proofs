module

public import Formalized.P0010.FrameQuotient
import Formalized.Common.Generic.Nhds
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal
import Mathlib.Topology.Algebra.Order.Group

/-!
# Infinitesimal elements of `K^d` as elements of the group of the generic isometries

Let `Y` be the strongly minimal sort with a finite invariant that is constructed from labels for the
elements of an infinitesimal neighbourhood of `0` in `K^d` (`P0010.BigPair.Frame`), and let `Γ` be
the group of the generic isometries of `Y` (`P0010.BigPair.IsoGroup`). In this file we find an
injective homomorphism `γ` from the group of the infinitesimal elements of `K^d` to `Γ`, such that
`γ n` maps the class of a generic `x` to the class of `x + n`, and we show that the graph of `γ` is
definable in `K`. The next file, `Formalized.P0010.Germ`, replaces `Γ` by a strongly minimal
subgroup of finite index.

## The construction

* `Frame.pt x` is the class that represents the point `x` near the fixed point `x₃`. A property that
  is definable in `M` over a set `E` and holds for almost all elements of `Y` holds for `pt x`, if
  `x` is generic over the coordinates of the elements of `E` (`Frame.of_eventually`). Let
  `Frame.gen` be the filter of the sets that contain all points near `x₃` that are generic over some
  small set. Then a definable property holds for almost all elements of `Y` if and only if it holds
  eventually for `pt x` along this filter.
* An element `g` of `Γ` *represents* the infinitesimal element `n` if `g` maps `pt x` to
  `pt (x + n)` for all generic `x` (`IsoGroup.Rep`). Then `n` determines `g`. If `g` represents `n`
  and `g'` represents `n'`, then `g * g'` represents `n + n'`. Every generic `n` is represented by
  the translation by `n`, and every `n` is the sum of two generic elements. So there is a
  homomorphism `γ` such that `γ n` represents `n` (`IsoGroup.γ`, `IsoGroup.rep_γ`,
  `IsoGroup.γ_add`).
* The homomorphism is injective (`IsoGroup.injOn_γ`), because the classes are finite of bounded size
  and `K^d` has no elements of finite order.
* In the definition of `Rep` the small set may depend on `g` and `n`. But `γ n` maps `pt x` to
  `pt (x + n)` for every `x` near `x₃` that is generic over `n` (`IsoGroup.act_γ_and_rel`). For let
  `n₁` be generic over `n` and `x`. The product of `γ n` and the translation by `n₁` is the
  translation by `n₁ + n`. So `γ n` has a representative that is algebraic over the parameters of
  these two translations, and `x` and `x - n₁` are generic over these parameters.
* For infinitesimal `n`, an element `g` of `Γ` is equal to `γ n` if and only if there is a box near
  `x₃` such that `g` maps `pt x` to `pt (x + n)` for all `x` in this box (`IsoGroup.graph_iff`).
  This is a definable condition in `K` (`IsoGroup.definableOver_graph`).
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w w'

namespace P0010

namespace BigPair

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}
  {G : BP.LabelGroup}

namespace Frame

variable (F : Frame G) {D : Set K} {x n : Fin d → K}

/-- The element of the sort `Y` that represents the point `x` near `x₃`. -/
def pt (x : Fin d → K) : F.Y := F.cls (G.pair F.f x)

omit [OrderTopology K] in
/-- A property that is definable over `E` in `M` and holds for almost all elements of the sort `Y`
holds for all points near `x₃` that are generic over the coordinates of the elements of `E`. -/
theorem of_eventually {E : Set M} {P : F.Y → Prop} (hA : F.A ⊆ E) (hE : BP.crds E ⊆ L.dcl K D)
    (hD : F.D₂ ⊆ L.dcl K D) (hP : letI := F.sort.plotSpace; L'.DefinableOver E P)
    (h : ∀ᶠ y in cofinite, P y) (hx : x ∈ mon L F.D₂ F.x₃) (hg : IsGen L D x) : P (F.pt x) := by
  let _ := F.sort.plotSpace
  by_contra hn
  -- the set of the exceptions in `X` is finite, so its elements are algebraic over `E`
  refine G.not_range_pair_subset_acl ((F.D₀_subset.trans hD)) hE (F.f_mem 0)
    ((F.f_crd 0).trans (dcl_subset_dcl hD)) (F.mem_mon_zero hx) hg
    (range_subset_acl (S := {u | u ∈ F.X ∧ ¬ P (F.cls u)}) ?_ (F.finite_cls h) ⟨F.mem_X x hx, hn⟩)
  exact DefinableOver.and (F.definable_X.mono hA) (hP.comp (F.definableOver_cls.mono hA)).not

/-! ### Generic points near `x₃` -/

/-- The filter of the sets that contain all points near `x₃` that are generic over some small set of
parameters. -/
def gen : Filter (Fin d → K) where
  sets := {S | ∃ D : Set K, #D < κ ∧ ∀ x ∈ mon L F.D₂ F.x₃, IsGen L D x → x ∈ S}
  univ_sets := ⟨F.D₂, F.small, fun _ _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨D, hD, h⟩ hS => ⟨D, hD, fun x hx hg => hS (h x hx hg)⟩
  inter_sets := fun ⟨D, hD, h⟩ ⟨D', hD', h'⟩ => ⟨D ∪ D', BP.big.mk_union_lt hD hD', fun x hx hg =>
    ⟨h x hx (hg.mono (subset_union_left.trans ((L.dcl K).le_closure _))),
      h' x hx (hg.mono (subset_union_right.trans ((L.dcl K).le_closure _)))⟩⟩

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- A property holds eventually if it holds for the points near `x₃` that are generic over some
small set of parameters. -/
theorem eventually_gen {P : (Fin d → K) → Prop} (hD : #D < κ)
    (h : ∀ x ∈ mon L F.D₂ F.x₃, IsGen L D x → P x) : ∀ᶠ x in F.gen, P x := ⟨D, hD, h⟩

/-- There are points near `x₃` that are generic over a given small set. -/
instance neBot_gen : F.gen.NeBot := by
  refine neBot_iff.2 fun h => ?_
  obtain ⟨D, hD, hD'⟩ : (∅ : Set (Fin d → K)) ∈ F.gen := h ▸ mem_bot
  obtain ⟨x, hx, hg⟩ := BP.big.exists_mem_mon_isGen F.small hD F.x₃
  exact hD' x hx hg

omit [OrderTopology K] in
/-- The translation by an infinitesimal element preserves the generic points near `x₃`. -/
theorem tendsto_add (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) :
    Tendsto (fun x => x + n) F.gen F.gen := by
  rintro S ⟨D, hD, h⟩
  refine ⟨D ∪ crd n, BP.big.mk_union_lt hD (BP.big.mk_crd_lt n), fun x hx hg => h _ ?_ ?_⟩
  · simpa using add_mem_mon hx hn
  · exact (hg.add_right (subset_union_right.trans ((L.dcl K).le_closure _))).mono
      (subset_union_left.trans ((L.dcl K).le_closure _))

omit [OrderTopology K] in
/-- The class of a generic point near `x₃` is different from every given element of `Y`. -/
theorem tendsto_pt : Tendsto F.pt F.gen cofinite := by
  let _ := F.sort.plotSpace
  refine le_cofinite_iff_eventually_ne.2 fun y => ?_
  obtain ⟨u, rfl⟩ := F.sort.surjective y
  refine F.eventually_gen (D := F.D₂ ∪ BP.crds (range u)) (BP.big.mk_union_lt F.small
    (BP.big.mk_lt_of_finite (finite_crds (finite_range u)))) fun x hx hg => ?_
  refine F.of_eventually (E := F.A ∪ range u) (P := fun y => y ≠ F.sort.proj u) subset_union_left ?_
    (subset_union_left.trans ((L.dcl K).le_closure _)) ?_ ?_ hx hg
  · rw [crds_union]
    exact union_subset (F.crds_A.trans ((L.dcl K).monotone subset_union_left))
      (subset_union_right.trans ((L.dcl K).le_closure _))
  · refine (F.sort.definableOver_eq DefinableOver.id
      ((F.sort.definableOver_proj subset_union_left).comp
        (DefinableOver.const_tuple fun i => ?_))).not
    exact (L'.dcl M).le_closure _ (.inr ⟨i, rfl⟩)
  · exact (finite_singleton (F.sort.proj u)).subset fun y hy => not_not.1 hy

/-- A definable property holds for the classes of the generic points near `x₃` only if it holds for
almost all elements of `Y`. -/
theorem eventually_of_gen {P : F.Y → Prop}
    (hP : letI := F.sort.plotSpace; L'.DefinableOver (univ : Set M) P)
    (h : ∀ᶠ x in F.gen, P (F.pt x)) : ∀ᶠ y in cofinite, P y := by
  refine (F.stronglyMinimal.eventually_or hP).resolve_right fun h₁ => ?_
  obtain ⟨x, hx, hx'⟩ := (h.and (F.tendsto_pt.eventually h₁)).exists
  exact hx' hx

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- The coordinates of the parameters of the translation by `a` are definable over the coordinates
of `a`. -/
theorem crds_range_code_subset {a : Fin d → K} (hD : F.D₂ ⊆ L.dcl K D) (ha : crd a ⊆ L.dcl K D) :
    BP.crds (range (F.code a)) ⊆ L.dcl K D := by
  refine iUnion₂_subset ?_
  rintro _ ⟨i, rfl⟩
  exact (((DefinableOver.apply i).comp F.definable_code).crd_subset a).trans
    (dcl_subset_dcl (union_subset hD ha))

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- The translation by `a` is definable over its parameters. -/
theorem definableOver_trans {E : Set M} {a : Fin d → K} (hA : F.A ⊆ E)
    (ha : range (F.code a) ⊆ L'.dcl M E) :
    letI := F.sort.plotSpace; L'.DefinableOver E (F.trans a) := by
  let _ := F.sort.plotSpace
  obtain ⟨T, hT, h⟩ := F.definable_trans
  rw [h a]
  exact (hT.mono hA).comp ((DefinableOver.const_tuple fun i => ha ⟨i, rfl⟩).prodMk DefinableOver.id)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- The translation by a generic infinitesimal element `n` maps the class of a point `x` near `x₃`
that is generic over `n` to the class of `x + n`. -/
theorem trans_pt (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) (hg : IsGen L F.D₂ n)
    (hx : x ∈ mon L F.D₂ F.x₃) (hgx : IsGen L (F.D₂ ∪ crd n) x) :
    F.trans n (F.pt x) = F.pt (x + n) :=
  F.trans_apply n hn hg x hx hgx

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- The translation by a generic infinitesimal element `n` maps the classes of the generic points
`x` near `x₃` to the classes of `x + n`. -/
theorem eventually_trans (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) (hg : IsGen L F.D₂ n) :
    ∀ᶠ x in F.gen, F.trans n (F.pt x) = F.pt (x + n) :=
  F.eventually_gen (BP.big.mk_union_lt F.small (BP.big.mk_crd_lt n)) fun _ => F.trans_pt hn hg

end Frame

/-! ### The group of the generic isometries -/

/-- The group of the generic isometries of the sort `Y` of a frame, with its action on `Y`. These
are the data that are given by `FirstOrder.Language.FiniteInvariant.exists_interpGroup`. -/
structure IsoGroup (F : Frame G) where
  /-- The group. -/
  Γ : Type w
  [group : Group Γ]
  /-- The interpretation of the group in `M`. -/
  interp : L'.InterpGroup M Γ
  isOver : interp.IsOver F.A
  /-- The action of the group on `Y`. -/
  act : Γ → F.Y → F.Y
  isIso : ∀ g, F.inv.IsIso (act g)
  exists_act : ∀ τ, F.inv.IsIso τ → ∃ g, ∀ᶠ y in cofinite, act g y = τ y
  eq_of_act : ∀ g h, (∀ᶠ y in cofinite, act g y = act h y) → g = h
  act_mul : ∀ g h, ∀ᶠ y in cofinite, act (g * h) y = act g (act h y)
  definable_act : letI := F.sort.plotSpace
    L'.DefinableOver F.A fun p : ((Fin interp.n → M) × F.Y) × F.Y =>
      p.1.1 ∈ interp.carrier ∧ act (interp.proj p.1.1) p.1.2 = p.2
  /-- The relation between the elements of the group and pairs of elements of `Y`. -/
  rel : Γ → F.Y → F.Y → Prop
  definable_rel : letI := F.sort.plotSpace
    L'.DefinableOver F.A fun p : ((Fin interp.n → M) × F.Y) × F.Y =>
      p.1.1 ∈ interp.carrier ∧ rel (interp.proj p.1.1) p.1.2 p.2
  /-- A bound for the number of the elements that are not related to any element. -/
  k₀ : ℕ
  rel_act : ∀ g, ∀ᶠ y in cofinite, rel g y (act g y)
  rel_total : ∀ g, {y | ¬ ∃ y', rel g y y'}.encard ≤ k₀
  rel_finite : ∀ᶠ y in cofinite, (∀ g, {y' | rel g y y'}.encard ≤ F.inv.m₀) ∧
    ∀ y', {g | rel g y y'}.encard ≤ F.inv.m₀

attribute [instance] IsoGroup.group

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- The group of the generic isometries exists. -/
theorem Frame.exists_isoGroup (F : Frame G) : Nonempty (IsoGroup F) := by
  obtain ⟨Γ, _, D, act, rel, k₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    F.inv.exists_interpGroup F.stronglyMinimal
  exact ⟨⟨Γ, D, h₁, act, h₂, h₃, h₄, h₅, h₆, rel, h₇, k₀, h₈, h₉, h₁₀⟩⟩

namespace IsoGroup

variable {F : Frame G} (I : IsoGroup F) {D : Set K} {x m n : Fin d → K} {g h : I.Γ}

/-- The element `g` of the group of the generic isometries represents the infinitesimal element `n`
of `K^d` if it maps the class of a generic point `x` near `x₃` to the class of `x + n`. -/
def Rep (g : I.Γ) (n : Fin d → K) : Prop := ∀ᶠ x in F.gen, I.act g (F.pt x) = F.pt (x + n)

variable {I}

/-- An infinitesimal element is represented by at most one element of the group. -/
theorem Rep.unique (hg : I.Rep g n) (hh : I.Rep h n) : g = h := by
  let _ := F.sort.plotSpace
  refine I.eq_of_act g h (F.eventually_of_gen
    (F.sort.definableOver_eq (I.isIso g).1 (I.isIso h).1) ?_)
  filter_upwards [hg, hh] with x h₁ h₂
  rw [h₁, h₂]

omit [OrderTopology K] in
/-- The product of elements that represent `m` and `n` represents `m + n`. -/
theorem Rep.mul (hg : I.Rep g m) (hh : I.Rep h n) (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) :
    I.Rep (g * h) (m + n) := by
  filter_upwards [F.tendsto_pt.eventually (I.act_mul g h), hh, (F.tendsto_add hn).eventually hg]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, add_assoc, add_comm n m]

variable (I)

omit [OrderTopology K] in
/-- Every generic infinitesimal element is represented by the translation. -/
theorem exists_rep_of_isGen (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) (hg : IsGen L F.D₂ n) :
    ∃ g, I.Rep g n := by
  obtain ⟨g, hg'⟩ := I.exists_act _ (F.isIso n hn hg)
  refine ⟨g, ?_⟩
  filter_upwards [F.tendsto_pt.eventually hg', F.eventually_trans hn hg] with x h₁ h₂
  rw [h₁, h₂]

/-- Every infinitesimal element is the sum of two generic infinitesimal elements. So it is
represented by an element of the group. -/
theorem exists_rep (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) : ∃ g, I.Rep g n := by
  have hle := (L.dcl K).le_closure
  obtain ⟨n₁, hn₁, hg₁⟩ := BP.big.exists_mem_mon_isGen F.small
    (BP.big.mk_union_lt F.small (BP.big.mk_crd_lt n)) (0 : Fin d → K)
  have hn₂ : n - n₁ ∈ mon L F.D₂ (0 : Fin d → K) := sub_mem_mon hn hn₁
  have hg₂ : IsGen L (F.D₂ ∪ crd n) (n - n₁) := by
    refine IsGen.of_map (f := fun y => n - y) (by simpa using hg₁) ?_ rfl
    exact (DefinableOver.const_point (subset_union_right.trans (hle _))).sub_tuple DefinableOver.id
  obtain ⟨g, hg⟩ := I.exists_rep_of_isGen hn₁ (hg₁.mono (subset_union_left.trans (hle _)))
  obtain ⟨h, hh⟩ := I.exists_rep_of_isGen hn₂ (hg₂.mono (subset_union_left.trans (hle _)))
  exact ⟨g * h, by simpa using hg.mul hh hn₂⟩

open Classical in
/-- The element of the group that represents an infinitesimal element of `K^d`. -/
noncomputable def γ (n : Fin d → K) : I.Γ := if h : ∃ g, I.Rep g n then h.choose else 1

/-- The element `γ n` represents `n`. -/
theorem rep_γ (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) : I.Rep (I.γ n) n := by
  rw [γ, dite_eq_left (I.exists_rep hn)]
  exact (I.exists_rep hn).choose_spec

/-- The map `γ` is a homomorphism. -/
theorem γ_add (hm : m ∈ mon L F.D₂ (0 : Fin d → K)) (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) :
    I.γ (m + n) = I.γ m * I.γ n :=
  (I.rep_γ (by simpa using add_mem_mon hm hn)).unique ((I.rep_γ hm).mul (I.rep_γ hn) hn)

/-- The map `γ` is injective: if the classes of `x` and `x + k` are equal for all generic `x`, then
the classes of `x`, `x + k`, `x + 2 k`, ... are equal, but the classes are finite. -/
theorem injOn_γ : InjOn I.γ (mon L F.D₂ (0 : Fin d → K)) := by
  intro m hm n hn h
  have hk : n - m ∈ mon L F.D₂ (0 : Fin d → K) := sub_mem_mon hn hm
  have h₁ : ∀ᶠ x in F.gen, F.pt (x + (n - m)) = F.pt x := by
    have h₂ : ∀ᶠ x in F.gen, F.pt (x + n) = F.pt (x + m) := by
      filter_upwards [I.rep_γ hm, I.rep_γ hn] with x h₁ h₂
      rw [← h₁, ← h₂, h]
    filter_upwards [(F.tendsto_add (neg_mem_mon hm)).eventually h₂] with x hx
    rwa [neg_add_cancel_right, add_assoc, neg_add_eq_sub] at hx
  have h₂ : ∀ j : ℕ, ∀ᶠ x in F.gen, F.pt (x + j • (n - m)) = F.pt x := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      filter_upwards [ih, (F.tendsto_add (nsmul_mem_mon hk j)).eventually h₁] with x h₂ h₃
      rw [succ_nsmul, ← add_assoc, h₃, h₂]
  obtain ⟨x, hx, hx', -⟩ := ((eventually_all.2 fun j : Fin (F.r + 1) => h₂ j).and
    (F.eventually_gen (P := fun x => x ∈ mon L F.D₂ F.x₃ ∧ IsGen L F.D₂ x) F.small
      fun x hx hg => ⟨hx, hg⟩)).exists
  -- if `n ≠ m`, then the class of `x` has more than `r` elements
  by_contra hne
  have hk₀ : n - m ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hinj : Function.Injective fun j : Fin (F.r + 1) => G.pair F.f (x + (j : ℕ) • (n - m)) := by
    intro i j hij
    have h₃ : ∀ j : ℕ, x + j • (n - m) ∈ mon L G.D₀ (0 : Fin d → K) := fun j =>
      F.mem_mon_zero (by simpa using add_mem_mon hx' (nsmul_mem_mon hk j))
    have h₄ : (i : ℕ) • (n - m) = (j : ℕ) • (n - m) :=
      add_left_cancel (G.injOn_pair (F.f_mem 0) (h₃ i) (h₃ j) hij)
    rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at h₄
    exact Fin.ext (Nat.cast_injective (smul_left_injective K hk₀ h₄))
  have h₃ : (range fun j : Fin (F.r + 1) => G.pair F.f (x + (j : ℕ) • (n - m))).encard ≤ F.r :=
    (encard_le_encard (range_subset_iff.2 hx)).trans (F.cls_le _ (F.mem_X x hx'))
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h₃
  exact absurd h₃ (by exact_mod_cast Nat.not_succ_le_self F.r)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- The function `act g` is definable over the parameters of a tuple that represents `g`. -/
theorem definableOver_act {E : Set M} {c : Fin I.interp.n → M} (hA : F.A ⊆ E)
    (hc : c ∈ I.interp.carrier) (hcE : range c ⊆ L'.dcl M E) :
    letI := F.sort.plotSpace; L'.DefinableOver E (I.act (I.interp.proj c)) := by
  let _ := F.sort.plotSpace
  refine F.sort.definableOver_of_graph hA ((congrArg (L'.DefinableOver E) ?_).mp
    ((I.definable_act.mono hA).comp (g := fun p : F.Y × F.Y => ((c, p.1), p.2))
      (((DefinableOver.const_tuple fun i => hcE ⟨i, rfl⟩).prodMk DefinableOver.fst).prodMk
        DefinableOver.snd)))
  ext p
  exact and_iff_right hc

/-- The element `γ n` maps the class of `x` to the class of `x + n`, for every point `x` near `x₃`
that is generic over `n`. -/
theorem act_γ_and_rel (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) (hx : x ∈ mon L F.D₂ F.x₃)
    (hg : IsGen L (F.D₂ ∪ crd n) x) :
    I.act (I.γ n) (F.pt x) = F.pt (x + n) ∧ I.rel (I.γ n) (F.pt x) (F.pt (x + n)) := by
  let _ := F.sort.plotSpace
  have hle := (L.dcl K).le_closure
  -- let `n₁` be generic over `n` and `x`; then `x` and `x - n₁` are generic over `n` and `n₁`
  obtain ⟨n₁, hn₁, hg₁⟩ := BP.big.exists_mem_mon_isGen F.small (BP.big.mk_union_lt
    (BP.big.mk_union_lt F.small (BP.big.mk_crd_lt n)) (BP.big.mk_crd_lt x)) (0 : Fin d → K)
  obtain ⟨hg₁', hg'⟩ := isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.2 ⟨hg, hg₁⟩))
  set D' := F.D₂ ∪ crd n ∪ crd n₁
  have hD' : F.D₂ ⊆ L.dcl K D' :=
    (subset_union_left.trans subset_union_left).trans (hle _)
  have hnD' : crd n ⊆ L.dcl K D' := (subset_union_right.trans subset_union_left).trans (hle _)
  have hn₁D' : crd n₁ ⊆ L.dcl K D' := subset_union_right.trans (hle _)
  have hn₂ : n₁ + n ∈ mon L F.D₂ (0 : Fin d → K) := by simpa using add_mem_mon hn₁ hn
  have hn₂D' : crd (n₁ + n) ⊆ L.dcl K D' := crd_add_subset hn₁D' hnD'
  have hg₂ : IsGen L F.D₂ (n₁ + n) :=
    (hg₁'.add_right (subset_union_right.trans (hle _))).mono (subset_union_left.trans (hle _))
  have hz : x - n₁ ∈ mon L F.D₂ F.x₃ := by
    simpa [sub_eq_add_neg] using add_mem_mon hx (neg_mem_mon hn₁)
  have hgz : IsGen L D' (x - n₁) := hg'.sub_right hn₁D'
  have hg₁'' : IsGen L F.D₂ n₁ := hg₁'.mono (subset_union_left.trans (hle _))
  have h₁ := F.eventually_trans hn₁ hg₁''
  have h₂ := F.eventually_trans hn₂ hg₂
  -- the algebraic closure `E` of the parameters of the translations by `n₁` and `n₁ + n` contains a
  -- tuple that represents `γ n`
  set E := L'.acl M (F.A ∪ (range (F.code n₁) ∪ range (F.code (n₁ + n))))
  have hAE : F.A ∪ (range (F.code n₁) ∪ range (F.code (n₁ + n))) ⊆ E := (L'.acl M).le_closure _
  have hEE : E ⊆ L'.dcl M E := (L'.dcl M).le_closure _
  have hA : F.A ⊆ E := subset_union_left.trans hAE
  have hE : BP.crds E ⊆ L.dcl K D' := by
    refine iUnion₂_subset fun m hm => crd_subset_of_mem_acl ?_ hm
    rw [crds_union, crds_union]
    exact union_subset (F.crds_A.trans (dcl_subset_dcl hD')) (union_subset
      (F.crds_range_code_subset hD' hn₁D') (F.crds_range_code_subset hD' hn₂D'))
  have ht₁ := F.definableOver_trans hA (((subset_union_left.trans subset_union_right).trans
    hAE).trans hEE)
  have ht₂ := F.definableOver_trans hA (((subset_union_right.trans subset_union_right).trans
    hAE).trans hEE)
  obtain ⟨c, ⟨hc, hc'⟩, hcE⟩ : ∃ c ∈ {c | c ∈ I.interp.carrier ∧ ∀ᶠ y in cofinite,
      I.act (I.interp.proj c) (F.trans n₁ y) = F.trans (n₁ + n) y}, range c ⊆ E := by
    refine BP.sm.exists_mem_of_acl_eq ((L'.acl M).idempotent _)
      (BP.infinite_acl.mono ((L'.acl M).monotone (empty_subset _))) ?_ ?_
    · have h₁ : L'.DefinableOver E fun c : Fin I.interp.n → M => c ∈ I.interp.carrier :=
        I.isOver.definableOver_mem.mono hA
      have h₂ : L'.DefinableOver E fun c : Fin I.interp.n → M => ∀ᶠ y in cofinite,
          c ∈ I.interp.carrier ∧ I.act (I.interp.proj c) (F.trans n₁ y) = F.trans (n₁ + n) y :=
        F.stronglyMinimal.definableOver_eventually hA ((I.definable_act.mono hA).comp
          ((DefinableOver.fst.prodMk (ht₁.comp DefinableOver.snd)).prodMk
            (ht₂.comp DefinableOver.snd)))
      refine (congrArg (L'.DefinableOver E) ?_).mp (h₁.and h₂)
      ext c
      exact and_congr_right fun hc => eventually_congr (.of_forall fun y => and_iff_right hc)
    · obtain ⟨c, hc, h⟩ := I.interp.surjOn (mem_univ (I.γ n))
      refine ⟨c, hc, F.eventually_of_gen (F.sort.definableOver_eq
        ((h ▸ (I.isIso (I.γ n)).1 : L'.DefinableOver _ _).comp (ht₁.mono (subset_univ _)))
          (ht₂.mono (subset_univ _))) ?_⟩
      filter_upwards [h₁, h₂, (F.tendsto_add hn₁).eventually (I.rep_γ hn)] with x h₁ h₂ h₃
      rw [h, h₁, h₂, h₃, add_assoc]
  have hγ : I.interp.proj c = I.γ n := by
    refine Rep.unique ?_ (I.rep_γ hn)
    have h₃ : ∀ᶠ x in F.gen, I.act (I.interp.proj c) (F.pt (x + n₁)) = F.pt (x + n₁ + n) := by
      filter_upwards [h₁, h₂, F.tendsto_pt.eventually hc'] with x h₁ h₂ h₃
      rw [← h₁, h₃, h₂, add_assoc]
    filter_upwards [(F.tendsto_add (neg_mem_mon hn₁)).eventually h₃] with x hx
    rwa [neg_add_cancel_right] at hx
  -- the conditions are definable over `E`, so they hold for `x - n₁` and for `x`
  have hact := I.definableOver_act hA hc (hcE.trans hEE)
  have h₃ : I.act (I.γ n) (F.pt x) = F.pt (x + n) := by
    have h₃ := F.of_eventually hA hE hD' (F.sort.definableOver_eq (hact.comp ht₁) ht₂) hc' hz hgz
    rwa [F.trans_pt hn₁ hg₁'' hz (hgz.mono (union_subset hD' hn₁D')),
      F.trans_pt hn₂ hg₂ hz (hgz.mono (union_subset hD' hn₂D')), hγ, sub_add_cancel,
      ← add_assoc, sub_add_cancel] at h₃
  refine ⟨h₃, ?_⟩
  have h₄ : L'.DefinableOver E fun y => c ∈ I.interp.carrier ∧
      I.rel (I.interp.proj c) y (I.act (I.interp.proj c) y) :=
    (I.definable_rel.mono hA).comp (((DefinableOver.const_tuple fun i =>
      hEE (hcE ⟨i, rfl⟩)).prodMk DefinableOver.id).prodMk hact)
  have h₅ := F.of_eventually hA hE hD' h₄ ((I.rel_act (I.interp.proj c)).mono fun y hy => ⟨hc, hy⟩)
    hx hg'
  rw [hγ, h₃] at h₅
  exact h₅.2

/-! ### The graph of the homomorphism -/

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  in
/-- In `K` it is a definable condition on `c`, `x` and `n` that the element of the group with the
tuple `c` maps the class of `x` to the class of `x + n`. -/
theorem definableOver_act_pt {X : Type*} [PlotSpace L K X] (hD : F.D₂ ⊆ L.dcl K D)
    {c : X → Fin I.interp.n → M} {x n : X → Fin d → K}
    (hc : L.DefinableOver D fun q i => BP.emb (c q i)) (hx : L.DefinableOver D x)
    (hn : L.DefinableOver D n) :
    L.DefinableOver D fun q => c q ∈ I.interp.carrier ∧
      I.act (I.interp.proj (c q)) (F.pt (x q)) = F.pt (x q + n q) := by
  let _ := F.sort.plotSpace
  -- the condition in `M`
  have h₁ : L'.DefinableOver F.A fun w : Fin (I.interp.n + 4) → M =>
      (fun i => w (Fin.castAdd 4 i)) ∈ I.interp.carrier ∧
        I.act (I.interp.proj fun i => w (Fin.castAdd 4 i))
          (F.cls ![w (Fin.natAdd _ 0), w (Fin.natAdd _ 1)]) =
            F.cls ![w (Fin.natAdd _ 2), w (Fin.natAdd _ 3)] :=
    I.definable_act.comp (((by fun_prop : L'.DefinableOver F.A
      fun (w : Fin (I.interp.n + 4) → M) (i : Fin I.interp.n) => w (Fin.castAdd 4 i)).prodMk
        (F.definableOver_cls.comp (by fun_prop))).prodMk (F.definableOver_cls.comp (by fun_prop)))
  have hp : ∀ {y : X → Fin d → K}, L.DefinableOver D y → ∀ k,
      L.DefinableOver D fun q => BP.emb (G.pair F.f (y q) k) := fun hy k =>
    (DefinableOver.apply k).comp ((G.definableOver_pair (F.D₀_subset.trans hD)
      fun k => (F.f_crd k).trans (dcl_subset_dcl hD)).comp hy)
  have h₂ := BP.definableOver_comp (g := fun q => Fin.append (c q) ![G.pair F.f (x q) 0,
    G.pair F.f (x q) 1, G.pair F.f (x q + n q) 0, G.pair F.f (x q + n q) 1])
    (F.crds_A.trans (dcl_subset_dcl hD)) h₁ (DefinableOver.pi fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa only [Fin.append_left] using (DefinableOver.apply i).comp hc
      · simp only [Fin.append_right]
        fin_cases i
        exacts [hp hx 0, hp hx 1, hp (hx.add_tuple hn) 0, hp (hx.add_tuple hn) 1])
  have h₃ : ∀ u : Fin 2 → M, ![u 0, u 1] = u := fun u => by ext i; fin_cases i <;> rfl
  refine (congrArg (L.DefinableOver D) ?_).mp h₂
  ext q
  simp only [Fin.append_left, Fin.append_right]
  change c q ∈ I.interp.carrier ∧ I.act (I.interp.proj (c q))
    (F.cls ![G.pair F.f (x q) 0, G.pair F.f (x q) 1]) =
      F.cls ![G.pair F.f (x q + n q) 0, G.pair F.f (x q + n q) 1] ↔ _
  rw [h₃, h₃]
  rfl

/-- The graph of the homomorphism `γ` as a relation in `K`: the element of the group with the
coordinates `z` maps the class of `x` to the class of `x + n`, for all `x` in some box whose centre
is in the box with radius `ρ` around `x₃`. -/
def graph (ρ : K) (n : Fin d → K) (z : Fin I.interp.n → Fin d → K) : Prop :=
  ∃ c : Fin I.interp.n → M, (∀ i, BP.emb (c i) = z i) ∧ ∃ y : Fin d → K,
    (∀ i, |y i - F.x₃ i| < ρ) ∧ ∃ ε : K, 0 < ε ∧ ∀ x : Fin d → K, (∀ i, |x i - y i| < ε) →
      c ∈ I.interp.carrier ∧ I.act (I.interp.proj c) (F.pt x) = F.pt (x + n)

omit [L.IsOMinimal K] [OrderTopology K] in
/-- The relation `graph` is definable in `K`. -/
theorem definableOver_graph (hD : F.D₂ ⊆ L.dcl K D) {ρ : K} (hρ : ρ ∈ L.dcl K D) :
    L.DefinableOver D fun z : (Fin d → K) × (Fin I.interp.n → Fin d → K) => I.graph ρ z.1 z.2 := by
  let _ := BP.plotSpace
  have hx₃ : ∀ i, F.x₃ i ∈ L.dcl K D := fun i => dcl_subset_dcl hD (F.x₃_crd ⟨i, rfl⟩)
  have hemb : L.DefinableOver D BP.emb := BP.definableOver_emb
  refine BP.definableOver_exists_tuple (DefinableOver.and ?_ (DefinableOver.exists_tuple
    (DefinableOver.and ?_ (DefinableOver.exists_elem (DefinableOver.and ?_
      (DefinableOver.forall_tuple (DefinableOver.imp ?_ ?_)))))))
  · refine DefinableOver.forall_finite fun i => DefinableOver.eq_tuple (hemb.comp ?_) ?_ <;>
      fun_prop
  · fun_prop (disch := first | assumption | exact hx₃ _)
  · fun_prop
  · fun_prop
  · exact I.definableOver_act_pt hD (DefinableOver.pi fun i => hemb.comp (by fun_prop))
      (by fun_prop) (by fun_prop)

/-- For infinitesimal `n` the relation `graph` is the graph of `γ`, if the box with radius `ρ`
around `x₃` consists of points near `x₃`. -/
theorem graph_iff {ρ : K} (hρ : 0 < ρ)
    (hρ' : ∀ y : Fin d → K, (∀ i, |y i - F.x₃ i| < ρ) → y ∈ mon L F.D₂ F.x₃)
    (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) {c : Fin I.interp.n → M} (hc : c ∈ I.interp.carrier) :
    I.graph ρ n (fun i => BP.emb (c i)) ↔ I.γ n = I.interp.proj c := by
  let _ := F.sort.plotSpace
  have hle := (L.dcl K).le_closure
  have hopen : ∀ (y : Fin d → K) (ε : K), IsOpen {x : Fin d → K | ∀ i, |x i - y i| < ε} := by
    intro y ε
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hsmall : ∀ c : Fin I.interp.n → M, #(BP.crds (range c)) < κ := fun c =>
    BP.big.mk_lt_of_finite (finite_crds (finite_range c))
  have hD : #(F.D₂ ∪ crd n ∪ BP.crds (range c) : Set K) < κ :=
    BP.big.mk_union_lt (BP.big.mk_union_lt F.small (BP.big.mk_crd_lt n)) (hsmall c)
  constructor
  · rintro ⟨c', hc', y, hy, ε, hε, h⟩
    obtain rfl : c' = c := funext fun i => BP.injective (hc' i)
    by_contra hne
    obtain ⟨c₁, hc₁, hγ⟩ := I.interp.surjOn (mem_univ (I.γ n))
    -- the two elements of the group map the class of a generic point of a box to the same class
    obtain ⟨x, ⟨hx, hx'⟩, hg⟩ := BP.big.exists_isGen (BP.big.mk_union_lt hD (hsmall c₁))
      ((hopen y ε).inter (hopen F.x₃ ρ)) ⟨y, fun i => by simpa using hε, hy⟩
    have h₁ := (I.act_γ_and_rel hn (hρ' x hx') (hg.mono ((subset_union_left.trans
      subset_union_left).trans (hle _)))).1
    set E := F.A ∪ (range c' ∪ range c₁)
    have hEE : E ⊆ L'.dcl M E := (L'.dcl M).le_closure _
    have hact := I.definableOver_act (E := E) subset_union_left hc
      ((subset_union_left.trans subset_union_right).trans hEE)
    have hact₁ := I.definableOver_act (E := E) subset_union_left hc₁
      ((subset_union_right.trans subset_union_right).trans hEE)
    rw [hγ] at hact₁
    have hE : BP.crds E ⊆ L.dcl K (F.D₂ ∪ crd n ∪ BP.crds (range c') ∪ BP.crds (range c₁)) := by
      rw [crds_union, crds_union]
      refine union_subset (F.crds_A.trans ((L.dcl K).monotone ?_))
        ((union_subset_union_left _ subset_union_right).trans (hle _))
      exact (subset_union_left.trans subset_union_left).trans subset_union_left
    refine F.of_eventually subset_union_left hE (((subset_union_left.trans
      subset_union_left).trans subset_union_left).trans (hle _))
      (F.sort.definableOver_eq hact₁ hact).not ?_ (hρ' x hx') hg (h₁.trans (h x hx).2.symm)
    exact F.stronglyMinimal.eventually_not ((F.sort.definableOver_eq hact₁ hact).mono
      (subset_univ _)) fun h₂ => hne (I.eq_of_act _ _ h₂)
  · intro h
    -- the condition holds at a generic point of the box around `x₃`, hence in a neighbourhood
    obtain ⟨y, hy, hg⟩ := BP.big.exists_isGen hD (hopen F.x₃ ρ) ⟨F.x₃, fun i => by simpa using hρ⟩
    have h₁ := (I.act_γ_and_rel hn (hρ' y hy) (hg.mono (subset_union_left.trans (hle _)))).1
    rw [h] at h₁
    have hdef : L.DefinableOver (F.D₂ ∪ crd n ∪ BP.crds (range c)) fun x : Fin d → K =>
        c ∈ I.interp.carrier ∧ I.act (I.interp.proj c) (F.pt x) = F.pt (x + n) := by
      refine I.definableOver_act_pt (c := fun _ => c) (n := fun _ => n)
        ((subset_union_left.trans subset_union_left).trans (hle _)) (DefinableOver.pi fun i =>
          DefinableOver.const_point ((crd_subset_crds (mem_range_self i)).trans
            (subset_union_right.trans (hle _)))) DefinableOver.id (DefinableOver.const_point
              ((subset_union_right.trans subset_union_left).trans (hle _)))
    obtain ⟨ε, hε, h₂⟩ := (eventually_nhds_iff_exists_box (K := K)).1
      (hg.eventually BP.big hD hdef ⟨hc, h₁⟩)
    exact ⟨c, fun _ => rfl, y, hy, ε, hε, fun x hx => h₂ x fun i => hx i⟩

end IsoGroup

end BigPair

end P0010
