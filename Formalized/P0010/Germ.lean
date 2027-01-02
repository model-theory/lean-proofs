module

public import Formalized.P0010.GermAux
import Formalized.Common.MinimalSubgroup
import Mathlib.Topology.Algebra.Order.Field

/-!
# An infinitesimal piece of `K^d` in a strongly minimal group

Let `Y` be the strongly minimal sort with a finite invariant that is constructed from labels for the
elements of an infinitesimal neighbourhood of `0` in `K^d` (`P0010.BigPair.Frame`). The group of the
generic isometries of `Y` has a strongly minimal subgroup `V` of finite index. In this file we find
an injective homomorphism `γ` from an infinitesimal neighbourhood of `0` in the additive group `K^d`
to `V` (`P0010.BigPair.GermGroup`, `P0010.BigPair.Frame.exists_germGroup`). It follows that the
group `V` is commutative. The homomorphism `γ` is definable in `K`, and `γ n` maps the class of a
generic `x` to the class of `x + n`.

## The construction

The homomorphism `γ` to the group `Γ` of all generic isometries, and its graph, are constructed in
`Formalized.P0010.GermAux`.

* The group `Γ` has a strongly minimal definable subgroup `V` of finite index
  (`IsoGroup.exists_subgroup`). This follows from the general theorems in
  `Formalized.Common.MinimalSubgroup`, since `Γ` acts on the strongly minimal sort `Y`.
* The image of `γ` is contained in `V`: if `N` is the index of the largest normal subgroup of `Γ`
  that is contained in `V`, then `γ n` is the `N`-th power of `γ (n / N)` (`IsoGroup.γ_mem`).
* So the strongly minimal group `V` has infinitely many elements that commute with each other. The
  centralizer of an element is a definable subgroup, and an infinite definable subgroup of `V` is
  equal to `V`. So `V` is commutative (`InterpGroup.IsStronglyMinimal.mul_comm_of_infinite`).

The last part of the file has some rules for the homomorphism `γ`. In particular, a relation between
elements of `V` that is definable in `M` is, for the elements of the form `γ n`, a relation between
the elements `n` of `K^d` that is definable in `K` (`GermGroup.exists_definableOver_γ`).
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v u' v' w

namespace P0010

namespace BigPair

/-- A commutative strongly minimal group `V` that is interpretable in `M`, and an injective
homomorphism `γ` from an infinitesimal neighbourhood of `0` in the additive group `K^d` to `V`. The
group is written multiplicatively. It is related to the sort `Y` of the frame `F` by a relation
`rel g y y'`, which can be read as "`g` maps `y` to `y'`", up to finitely many possibilities. -/
structure GermGroup {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K]
    [TopologicalSpace K] [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w}
    [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d} {G : BP.LabelGroup} (F : Frame G) where
  /-- The strongly minimal group. -/
  V : Type w
  [group : CommGroup V]
  /-- The interpretation of `V` in `M`. -/
  interp : L'.InterpGroup M V
  stronglyMinimal : interp.IsStronglyMinimal
  /-- The set of parameters in `K`. -/
  D₃ : Set K
  small : #D₃ < κ
  D₂_subset : F.D₂ ⊆ D₃
  /-- The set of parameters in `M`, over which `V` and `rel` are definable. -/
  A₃ : Set M
  A_subset : F.A ⊆ A₃
  crds_A₃ : BP.crds A₃ ⊆ L.dcl K D₃
  isOver : interp.IsOver A₃
  /-- The homomorphism from an infinitesimal neighbourhood of `0` in `K^d` to `V`. -/
  γ : (Fin d → K) → V
  γ_add : ∀ m ∈ mon L D₃ (0 : Fin d → K), ∀ n ∈ mon L D₃ (0 : Fin d → K), γ (m + n) = γ m * γ n
  γ_inj : InjOn γ (mon L D₃ (0 : Fin d → K))
  /-- The graph of `γ`, as a relation between `n` and the coordinates of a tuple that represents
  `γ n`. -/
  graph : (Fin d → K) → (Fin interp.n → Fin d → K) → Prop
  definable_graph : L.DefinableOver D₃ fun z : (Fin d → K) × (Fin interp.n → Fin d → K) =>
    graph z.1 z.2
  graph_iff : ∀ n ∈ mon L D₃ (0 : Fin d → K), ∀ c ∈ interp.carrier,
    graph n (fun i => BP.emb (c i)) ↔ γ n = interp.proj c
  /-- The relation between the elements of `V` and pairs of elements of the sort `Y`. -/
  rel : V → F.Y → F.Y → Prop
  definable_rel : letI := F.sort.plotSpace
    L'.DefinableOver A₃ fun z : ((Fin interp.n → M) × F.Y) × F.Y =>
      z.1.1 ∈ interp.carrier ∧ rel (interp.proj z.1.1) z.1.2 z.2
  /-- The number of the exceptions in the next condition. -/
  k₀ : ℕ
  /-- Every `g` relates all elements of `Y`, with at most `k₀` exceptions, to some element. -/
  rel_total : ∀ g, {y | ¬ ∃ y', rel g y y'}.encard ≤ k₀
  /-- For almost all `y`, every `g` relates `y` to a bounded number of elements, and for every `y'`
  there is a bounded number of elements `g` that relate `y` to `y'`. -/
  rel_finite : ∀ᶠ y in cofinite, (∀ g, {y' | rel g y y'}.encard ≤ F.inv.m₀) ∧
    ∀ y', {g | rel g y y'}.encard ≤ F.inv.m₀
  /-- The element `γ n` relates the class of a generic `x` to the class of `x + n`. -/
  rel_γ : ∀ n ∈ mon L D₃ (0 : Fin d → K), ∀ x ∈ mon L F.D₂ F.x₃, IsGen L (F.D₂ ∪ crd n) x →
    rel (γ n) (F.cls (G.pair F.f x)) (F.cls (G.pair F.f (x + n)))

attribute [instance] GermGroup.group

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}

omit [DefinableField L K] in
/-- An infinitesimal neighbourhood of `0` over a small set of parameters is infinite. -/
theorem infinite_mon (BP : BigPair L K κ L' M d) {D : Set K} (hD : #D < κ) :
    (mon L D (0 : Fin d → K)).Infinite := by
  refine Infinite.mono ?_ (BP.big.infinite_mon_isGen hD hD BP.d_pos (0 : Fin d → K))
  exact fun _ hx => hx.1

namespace IsoGroup

variable {G : BP.LabelGroup} {F : Frame G} (I : IsoGroup F)

/-- The group of the generic isometries has a strongly minimal definable subgroup of finite index.
-/
theorem exists_subgroup : ∃ (H : Subgroup I.Γ) (hH : I.interp.IsDefinable (H : Set I.Γ)),
    H.FiniteIndex ∧ (I.interp.subgroup H hH).IsStronglyMinimal := by
  let _ := F.sort.plotSpace
  have _ : Infinite F.Y := F.stronglyMinimal.1
  have _ : Infinite I.Γ :=
    infinite_univ_iff.1 (((infinite_mon BP F.small).image I.injOn_γ).mono (subset_univ _))
  -- the elements `y` for which the relation `rel g y y'` is finite in both directions
  let J := {y | (∀ g, {y' | I.rel g y y'}.encard ≤ F.inv.m₀) ∧
    ∀ y', {g | I.rel g y y'}.encard ≤ F.inv.m₀}
  have _ : Infinite J := (frequently_cofinite_iff_infinite.1 I.rel_finite.frequently).to_subtype
  obtain ⟨h₁, h₂⟩ := I.interp.exists_bounds_of_correspondence F.stronglyMinimal
    (R := fun (y : J) g y' => I.rel g y y') (k₀ := I.k₀) (m₁ := F.inv.m₀) (m₂ := F.inv.m₀)
    (fun y => (I.definable_rel.mono (subset_univ _)).comp ((DefinableOver.fst.prodMk
      (F.sort.definableOver_const y.1)).prodMk DefinableOver.snd))
    (fun g => by
      rw [← Subtype.val_injective.encard_image]
      refine (encard_le_encard ?_).trans (I.rel_total g)
      rintro _ ⟨y, hy, rfl⟩
      exact hy) (fun y => y.2.1) fun y => y.2.2
  exact I.interp.exists_isStronglyMinimal_subgroup _ h₁ h₂

/-- Every subgroup of finite index contains all the elements `γ n`, since `n` is divisible in the
group of the infinitesimal elements. -/
theorem γ_mem {H : Subgroup I.Γ} [H.FiniteIndex] {n : Fin d → K}
    (hn : n ∈ mon L F.D₂ (0 : Fin d → K)) : I.γ n ∈ H := by
  obtain ⟨m, hm, rfl⟩ := exists_nsmul_eq hn (Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore))
  have h₀ : I.γ 0 = 1 := by
    have h := I.γ_add (mem_mon_self 0) (mem_mon_self 0)
    rwa [add_zero, left_eq_mul] at h
  have h₁ : ∀ j : ℕ, I.γ (j • m) = I.γ m ^ j := fun j => by
    induction j with
    | zero => simpa using h₀
    | succ j ih => rw [succ_nsmul, I.γ_add (nsmul_mem_mon hm j) hm, ih, pow_succ]
  rw [h₁]
  exact H.normalCore_le (H.normalCore.pow_index_mem _)

end IsoGroup

/-- There is a commutative strongly minimal group that is interpretable in `M` and contains an
infinitesimal neighbourhood of `0` in the additive group `K^d`. -/
theorem Frame.exists_germGroup {G : BP.LabelGroup} (F : Frame G) : Nonempty (GermGroup F) := by
  classical
  let _ := F.sort.plotSpace
  have hle := (L.dcl K).le_closure
  obtain ⟨I⟩ := F.exists_isoGroup
  obtain ⟨H, hH, _, hsm⟩ := I.exists_subgroup
  -- the homomorphism as a map to the subgroup
  let γ : (Fin d → K) → H := fun n => if h : I.γ n ∈ H then ⟨I.γ n, h⟩ else 1
  have hγ : ∀ n ∈ mon L F.D₂ (0 : Fin d → K), (γ n : I.Γ) = I.γ n := fun n hn => by
    rw [show γ n = ⟨I.γ n, I.γ_mem hn⟩ from dite_eq_left (I.γ_mem hn)]
  have hinj : InjOn γ (mon L F.D₂ (0 : Fin d → K)) := fun m hm n hn h =>
    I.injOn_γ hm hn (by rw [← hγ m hm, ← hγ n hn, h])
  have hadd : ∀ m ∈ mon L F.D₂ (0 : Fin d → K), ∀ n ∈ mon L F.D₂ (0 : Fin d → K),
      γ (m + n) = γ m * γ n := fun m hm n hn => Subtype.ext (by
    rw [Subgroup.coe_mul, hγ m hm, hγ n hn, hγ _ (by simpa using add_mem_mon hm hn),
      I.γ_add hm hn])
  -- the group is commutative, since it has infinitely many elements that commute
  have hcomm : ∀ a b : H, a * b = b * a := by
    refine hsm.mul_comm_of_infinite ((infinite_mon BP F.small).image hinj) ?_
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    rw [← hadd m hm n hn, ← hadd n hn m hm, add_comm]
  -- a finite set of parameters for the subgroup
  obtain ⟨s, c, E, -, hE, hEc⟩ := IsDefinableSetOver.exists_family (L := L')
    (isDefinableSetOver_iff_definable.2 hH)
  have hH' : L'.IsDefinableSetOver (range c) {x | x ∈ I.interp.carrier ∧
      I.interp.proj x ∈ (H : Set I.Γ)} := by
    rw [← hEc]
    exact (hE.mono (empty_subset _)).isDefinableSetOver
      (DefinableOver.const_tuple fun i => (L'.dcl M).le_closure _ ⟨i, rfl⟩)
  -- a box around `x₃` that consists of points near `x₃`
  obtain ⟨ρ, hρ, hρ'⟩ := (mem_nhds_iff_exists_box (K := K)).1
    ((BP.big.isOpen_mon F.small F.x₃).mem_nhds (mem_mon_self F.x₃))
  set D₃ := F.D₂ ∪ ({ρ} ∪ BP.crds (range c)) with hD₃
  have hD₂ : F.D₂ ⊆ D₃ := subset_union_left
  have hmon : ∀ {n}, n ∈ mon L D₃ (0 : Fin d → K) → n ∈ mon L F.D₂ (0 : Fin d → K) := fun hn =>
    mon_subset_mon (hD₂.trans (hle _)) _ hn
  let grp : CommGroup H := { H.toGroup with mul_comm := hcomm }
  exact ⟨{
    V := H
    group := grp
    interp := I.interp.subgroup H hH
    stronglyMinimal := hsm
    D₃ := D₃
    small := BP.big.mk_union_lt F.small (BP.big.mk_lt_of_finite
      ((finite_singleton ρ).union (finite_crds (finite_range c))))
    D₂_subset := hD₂
    A₃ := F.A ∪ range c
    A_subset := subset_union_left
    crds_A₃ := by
      rw [crds_union]
      exact union_subset (F.crds_A.trans ((L.dcl K).monotone hD₂))
        ((subset_union_right.trans subset_union_right).trans (hle _))
    isOver := (I.isOver.mono subset_union_left).subgroup hH
      (isDefinableSetOver_iff_definable.1 (hH'.mono subset_union_right))
    γ := γ
    γ_add := fun m hm n hn => hadd m (hmon hm) n (hmon hn)
    γ_inj := hinj.mono fun n hn => hmon hn
    graph := I.graph ρ
    definable_graph := I.definableOver_graph (hD₂.trans (hle _)) (hle _ (.inr (.inl rfl)))
    graph_iff := fun n hn c hc => by
      refine (I.graph_iff hρ (fun y hy => hρ' y fun i => hy i) (hmon hn) hc.1).trans ?_
      rw [Subtype.ext_iff, InterpGroup.coe_proj_subgroup hH hc.2, hγ n (hmon hn)]
    rel := fun g => I.rel g
    definable_rel := by
      refine (congrArg (L'.DefinableOver _) ?_).mp ((I.definable_rel.mono subset_union_left).and
        ((DefinableOver.mono hH' subset_union_right).comp
          (DefinableOver.fst.comp DefinableOver.fst)))
      ext z
      constructor
      · rintro ⟨⟨h₁, h₂⟩, -, h₃⟩
        exact ⟨⟨h₁, h₃⟩, by rwa [InterpGroup.coe_proj_subgroup hH h₃]⟩
      · rintro ⟨⟨h₁, h₃⟩, h₂⟩
        rw [InterpGroup.coe_proj_subgroup hH h₃] at h₂
        exact ⟨⟨h₁, h₂⟩, h₁, h₃⟩
    k₀ := I.k₀
    rel_total := fun g => I.rel_total g
    rel_finite := by
      filter_upwards [I.rel_finite] with y hy
      refine ⟨fun g => hy.1 g, fun y' => ?_⟩
      rw [← Subtype.val_injective.encard_image]
      refine (encard_le_encard ?_).trans (hy.2 y')
      rintro _ ⟨g, hg, rfl⟩
      exact hg
    rel_γ := fun n hn x hx hg => by
      rw [hγ n (hmon hn)]
      exact (I.act_γ_and_rel (hmon hn) hx hg).2 }⟩

/-! ### Rules for the homomorphism `γ` -/

namespace GermGroup

variable {G : BP.LabelGroup} {F : Frame G} (Γ : GermGroup F) {D : Set K} {n : Fin d → K}

omit [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- The homomorphism `γ` sends `0` to `1`. -/
theorem γ_zero : Γ.γ 0 = 1 := by
  have h := Γ.γ_add 0 (mem_mon_self _) 0 (mem_mon_self _)
  rwa [add_zero, left_eq_mul] at h

omit [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] in
/-- The values of `γ` at the multiples of `n` are the powers of `γ n`. -/
theorem γ_nsmul (hn : n ∈ mon L Γ.D₃ (0 : Fin d → K)) (j : ℕ) : Γ.γ (j • n) = Γ.γ n ^ j := by
  induction j with
  | zero => simpa using Γ.γ_zero
  | succ j ih => rw [succ_nsmul, Γ.γ_add _ (nsmul_mem_mon hn j) _ hn, ih, pow_succ]

omit [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- The homomorphism `γ` sends negatives to inverses. -/
theorem γ_neg (hn : n ∈ mon L Γ.D₃ (0 : Fin d → K)) : Γ.γ (-n) = (Γ.γ n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Γ.γ_add _ (neg_mem_mon hn) _ hn, neg_add_cancel, Γ.γ_zero]

omit [L.IsOMinimal K] [DefinableField L K] in
/-- All sufficiently small multiples of a vector are infinitesimal. -/
theorem eventually_smul_mem_mon (ξ : Fin d → K) :
    ∀ᶠ s in 𝓝[>] (0 : K), s • ξ ∈ mon L Γ.D₃ (0 : Fin d → K) := by
  have h : ContinuousAt (fun s : K => s • ξ) 0 := by fun_prop
  refine (h.eventually_mem ?_).filter_mono nhdsWithin_le_nhds
  rw [zero_smul]
  exact (BP.big.isOpen_mon Γ.small 0).mem_nhds (mem_mon_self _)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] in
/-- The relation between the elements of `V` and the pairs of elements of the sort `Y`, as a
relation on sorts. -/
theorem definableOver_rel : letI := F.sort.plotSpace
    letI := (Γ.interp.toSort Γ.isOver).plotSpace
    L'.DefinableOver Γ.A₃ fun z : (F.Y × F.Y) × Γ.V => Γ.rel z.2 z.1.1 z.1.2 := by
  let _ := F.sort.plotSpace
  refine (Γ.isOver.definableOver_iff (P := fun (y : F.Y × F.Y) g => Γ.rel g y.1 y.2)
    subset_rfl).2 ?_
  exact Γ.definable_rel.comp (g := fun x : (F.Y × F.Y) × (Fin Γ.interp.n → M) =>
    ((x.2, x.1.1), x.1.2)) (by fun_prop)

omit [L.IsOMinimal K] [DefinableField L K] [IsStrictOrderedRing K] [OrderTopology K] in
/-- A relation between elements of `V` that is definable in `M` is, for the elements of the form
`γ n`, a relation between the elements `n` of `K^d` that is definable in `K`. -/
theorem exists_definableOver_γ {A : Set M} {E : Set (Γ.V × Γ.V)} (hA : Γ.A₃ ⊆ A)
    (hAD : BP.crds A ⊆ L.dcl K D) (hD : Γ.D₃ ⊆ L.dcl K D)
    (hE : letI := (Γ.interp.toSort Γ.isOver).plotSpace; L'.IsDefinableSetOver A E) :
    ∃ P : (Fin d → K) × (Fin d → K) → Prop, L.DefinableOver D P ∧
      ∀ m ∈ mon L Γ.D₃ (0 : Fin d → K), ∀ n ∈ mon L Γ.D₃ (0 : Fin d → K),
        P (m, n) ↔ (Γ.γ m, Γ.γ n) ∈ E := by
  let _ := (Γ.interp.toSort Γ.isOver).plotSpace
  let _ := BP.plotSpace
  -- the condition on two tuples that they represent the elements of a pair in `E`
  have h₁ : L'.DefinableOver A fun w : Fin Γ.interp.n ⊕ Fin Γ.interp.n → M =>
      (w ∘ Sum.inl ∈ Γ.interp.carrier ∧ w ∘ Sum.inr ∈ Γ.interp.carrier) ∧
        (Γ.interp.proj (w ∘ Sum.inl), Γ.interp.proj (w ∘ Sum.inr)) ∈ E :=
    ((Γ.isOver.definableOver_iff₂ (X := Fin 0 → M) (P := fun _ g h => (g, h) ∈ E) hA).1
      (DefinableOver.comp hE (by fun_prop))).comp
        (g := fun w => ((![], w ∘ Sum.inl), w ∘ Sum.inr)) (by fun_prop)
  have h₂ : L.DefinableOver D _ := BP.definableOver_of_definableOver hAD h₁
  refine ⟨fun p => ∃ c c' : Fin Γ.interp.n → M, (Γ.graph p.1 (fun i => BP.emb (c i)) ∧
    Γ.graph p.2 fun i => BP.emb (c' i)) ∧ (c ∈ Γ.interp.carrier ∧ c' ∈ Γ.interp.carrier) ∧
      (Γ.interp.proj c, Γ.interp.proj c') ∈ E, ?_, fun m hm n hn => ⟨?_, fun h => ?_⟩⟩
  · have hemb : L.DefinableOver D BP.emb := BP.definableOver_emb
    have hg := Γ.definable_graph.mono_dcl hD
    refine BP.definableOver_exists_tuple (BP.definableOver_exists_tuple (.and (.and ?_ ?_) ?_))
    · exact hg.comp (g := fun z : (((Fin d → K) × (Fin d → K)) × (Fin Γ.interp.n → M)) ×
        (Fin Γ.interp.n → M) => (z.1.1.1, fun i => BP.emb (z.1.2 i))) (by fun_prop)
    · exact hg.comp (g := fun z : (((Fin d → K) × (Fin d → K)) × (Fin Γ.interp.n → M)) ×
        (Fin Γ.interp.n → M) => (z.1.1.2, fun i => BP.emb (z.2 i))) (by fun_prop)
    · exact h₂.comp (g := fun z : (((Fin d → K) × (Fin d → K)) × (Fin Γ.interp.n → M)) ×
        (Fin Γ.interp.n → M) => Sum.elim z.1.2 z.2) (by fun_prop)
  · rintro ⟨c, c', ⟨h, h'⟩, ⟨hc, hc'⟩, hE⟩
    rwa [(Γ.graph_iff m hm c hc).1 h, (Γ.graph_iff n hn c' hc').1 h']
  · obtain ⟨c, hc, h₁⟩ := Γ.interp.surjOn (mem_univ (Γ.γ m))
    obtain ⟨c', hc', h₂⟩ := Γ.interp.surjOn (mem_univ (Γ.γ n))
    exact ⟨c, c', ⟨(Γ.graph_iff m hm c hc).2 h₁.symm, (Γ.graph_iff n hn c' hc').2 h₂.symm⟩,
      ⟨hc, hc'⟩, by rwa [h₁, h₂]⟩

end GermGroup

end BigPair

end P0010
