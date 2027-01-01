module

public import Formalized.Common.OMinimalFiniteFibers
public import Formalized.P0109.General.OMinimal.Components

/-!
# The dimension of an interpretable group

Let `M` be an o-minimal expansion of a nonempty dense linear order without endpoints. The dimension
of an interpretable group `Q` is defined by definable maps with finite fibres from open boxes to `Q`
(`P0109.General.dim`). We compare it with the dimension of definable sets.

* `le_dim_of_finite_fibers`: if there is a definable map with finite fibres from a definable set `A`
  to `Q`, then `dim A ≤ dim Q`.
* `exists_box_dim`: there is a definable map with finite fibres from an open box of dimension
  `dim Q` to `Q`.
* `dim_add_eq_dimension`: if a definable map from a definable set `A` to `Q` is surjective, and if
  all its fibres have dimension `k`, then `dim Q + k = dim A`. In particular, the dimension of a
  definable group is the dimension of the underlying definable set (`dim_eq_dimension`).
* `dim_le_of_finite_fibers`, `dim_quotient_le'`: the dimension of subgroups and of quotients.
* `dim_add_eq_dimension_of_cosets`: the same for the images of a definable group.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w w'

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] [Nonempty M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}

/-- The graph of a definable map from a box to an interpretable group. -/
theorem definable_box_graph_iff {d : ℕ} {a b : Fin d → M} {f : (Fin d → M) → Q} :
    (univ : Set M).Definable L {z : Fin d ⊕ Fin D.n → M |
      (z ∘ Sum.inl ∈ box a b ∧ z ∘ Sum.inr ∈ D.carrier) ∧ f (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)} ↔
    letI := plots D
    L.DefinableOver (univ : Set M) fun p : (Fin d → M) × Q => p.1 ∈ box a b ∧ f p.1 = p.2 := by
  let := plots D
  rw [definableOver_proj_iff (P := fun x q => x ∈ box a b ∧ f x = q)]
  constructor
  · intro h
    refine (congrArg _ (funext fun p => propext ?_)).mp ((definableOver_iff_definable.2 h).comp
      (g := fun p : (Fin d → M) × (Fin D.n → M) => Sum.elim p.1 p.2) (by fun_prop))
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  · intro h
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp (h.comp
      (g := fun z : Fin d ⊕ Fin D.n → M => (z ∘ Sum.inl, z ∘ Sum.inr)) (by fun_prop)))
    exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩

theorem isDefinableSetOver_box {d : ℕ} {a b : Fin d → M} :
    L.IsDefinableSetOver (univ : Set M) (box a b) :=
  .forall_finite fun i => by fun_prop

/-- If there is a definable map with finite fibres from a nonempty open box in `M ^ d` to the group,
then `d` is at most the length of the tuples that represent the elements of the group. -/
theorem le_n_of_box {d : ℕ} {a b : Fin d → M} {f : (Fin d → M) → Q} (hab : ∀ i, a i < b i)
    (hf : letI := plots D; L.DefinableOver (univ : Set M) fun p : (Fin d → M) × Q =>
      p.1 ∈ box a b ∧ f p.1 = p.2) (hfin : ∀ q, {x | x ∈ box a b ∧ f x = q}.Finite) :
    d ≤ D.n := by
  let := plots D
  have hΓ : L.DefinableOver (univ : Set M) fun p : (Fin d → M) × (Fin D.n → M) =>
      p.2 ∈ D.carrier ∧ p.1 ∈ box a b ∧ f p.1 = D.proj p.2 :=
    (definableOver_proj_iff (P := fun x q => x ∈ box a b ∧ f x = q)).1 hf
  have h := dimension_add_le_dimension_add (L := L) (M := M)
    (Γ := fun (x : Fin d → M) (u : Fin D.n → M) => u ∈ D.carrier ∧ x ∈ box a b ∧ f x = D.proj u)
    hΓ (A := box a b) (B := univ) (e := 0) (e' := 0)
    (fun _ _ _ => mem_univ _) (fun x hx => ?_) fun u _ => ?_
  · have h₁ := h.trans (add_le_add (dimension_le_natCast isDefinableSetOver_univ) le_rfl)
    have h₂ : L.dimension M (box a b) = d := dimension_box hab
    rw [h₂] at h₁
    exact_mod_cast h₁
  · obtain ⟨u, hu, hux⟩ := D.surjOn (mem_univ (f x))
    have h₁ : {u | u ∈ D.carrier ∧ x ∈ box a b ∧ f x = D.proj u}.Nonempty := ⟨u, hu, hx, hux.symm⟩
    exact_mod_cast dimension_nonneg h₁
  · have h₁ : {x | u ∈ D.carrier ∧ x ∈ box a b ∧ f x = D.proj u}.Finite :=
      (hfin (D.proj u)).subset fun x hx => hx.2
    exact_mod_cast dimension_le_zero_of_finite h₁

theorem bddAbove_dim : BddAbove {d | ∃ (a b : Fin d → M) (f : (Fin d → M) → Q), (∀ i, a i < b i) ∧
    (univ : Set M).Definable L {z : Fin d ⊕ Fin D.n → M |
      (z ∘ Sum.inl ∈ box a b ∧ z ∘ Sum.inr ∈ D.carrier) ∧
        f (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)} ∧
    ∀ q, {x | x ∈ box a b ∧ f x = q}.Finite} := by
  refine ⟨D.n, ?_⟩
  rintro d ⟨a, b, f, hab, hf, hfin⟩
  exact le_n_of_box hab (definable_box_graph_iff.1 hf) hfin

/-- There is a definable map with finite fibres from an open box of dimension `dim D` to the group.
-/
theorem exists_box_dim (D : L.InterpGroup M Q) :
    ∃ (a b : Fin (dim D) → M) (f : (Fin (dim D) → M) → Q), (∀ i, a i < b i) ∧
      (letI := plots D; L.DefinableOver (univ : Set M) f) ∧
        ∀ q, {x | x ∈ box a b ∧ f x = q}.Finite := by
  classical
  let := plots D
  have := isSort_plots D
  have hne : {d | ∃ (a b : Fin d → M) (f : (Fin d → M) → Q), (∀ i, a i < b i) ∧
      (univ : Set M).Definable L {z : Fin d ⊕ Fin D.n → M |
        (z ∘ Sum.inl ∈ box a b ∧ z ∘ Sum.inr ∈ D.carrier) ∧
          f (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)} ∧
      ∀ q, {x | x ∈ box a b ∧ f x = q}.Finite}.Nonempty := by
    refine ⟨0, Fin.elim0, Fin.elim0, fun _ => 1, fun i => i.elim0, ?_, fun _ => Set.toFinite _⟩
    have h₁ : L.DefinableOver (univ : Set M) fun p : (Fin 0 → M) × Q => 1 = p.2 :=
      .eq_sort (.const_sort (1 : Q)) .snd
    exact (definable_box_graph_iff (f := fun _ => (1 : Q))).2
      ((isDefinableSetOver_box.comp .fst).and h₁)
  -- Outside of the box we give the map the value `1`.
  have h (d : ℕ) (a b : Fin d → M) (f : (Fin d → M) → Q)
      (hf : L.DefinableOver (univ : Set M) fun p : (Fin d → M) × Q => p.1 ∈ box a b ∧ f p.1 = p.2)
      (hfin : ∀ q, {x | x ∈ box a b ∧ f x = q}.Finite) : ∃ f' : (Fin d → M) → Q,
        L.DefinableOver (univ : Set M) f' ∧ ∀ q, {x | x ∈ box a b ∧ f' x = q}.Finite := by
    refine ⟨fun x => if x ∈ box a b then f x else 1, .of_graph_sort ?_, fun q => ?_⟩
    · have h₁ : L.DefinableOver (univ : Set M) fun p : (Fin d → M) × Q =>
          ¬ p.1 ∈ box a b ∧ 1 = p.2 := by
        refine .and (.not (isDefinableSetOver_box.comp .fst)) ?_
        exact .eq_sort (.const_sort (1 : Q)) .snd
      refine (congrArg (L.DefinableOver (univ : Set M)) (funext fun p => propext ?_)).mp (hf.or h₁)
      by_cases h : p.1 ∈ box a b <;> simp [h]
    · refine (hfin q).subset fun x hx => ⟨hx.1, ?_⟩
      have h : (if x ∈ box a b then f x else 1) = q := hx.2
      rwa [ite_eq_left hx.1] at h
  obtain ⟨a, b, f, hab, hf, hfin⟩ := Nat.sSup_mem hne bddAbove_dim
  obtain ⟨f', hf', hfin'⟩ := h _ a b f (definable_box_graph_iff.1 hf) hfin
  exact ⟨a, b, f', hab, hf', hfin'⟩

variable {X : Type w'} [PlotSpace L M X] [IsSort L M X] [HasCoordinates L M X]

/-- If there is a definable map with finite fibres from a definable set to the group, then the
dimension of the definable set is at most the dimension of the group. -/
theorem le_dim_of_finite_fibers {f : X → Q} (hf : letI := plots D; L.DefinableOver (univ : Set M) f)
    {A : Set X} (hfin : ∀ q, {x | x ∈ A ∧ f x = q}.Finite) : L.dimension M A ≤ dim D := by
  let := plots D
  have := isSort_plots D
  obtain hem | hne := A.eq_empty_or_nonempty
  · rw [dimension_eq_bot_iff.2 hem]
    exact bot_le
  obtain ⟨_, hdim⟩ := exists_dimension_eq L M X
  obtain ⟨d, -, hd⟩ := hdim A hne
  obtain ⟨a, b, g, hab, hg, hgA, hinj⟩ := exists_box_injOn hd
  rw [hd]
  refine Nat.cast_le.2 (le_csSup bddAbove_dim ⟨a, b, f ∘ g, hab, ?_, fun q => ?_⟩)
  · exact definable_box_graph_iff.2 (.and (isDefinableSetOver_box.comp .fst)
      (.eq_sort ((hf.comp hg).comp .fst) .snd))
  · refine Finite.of_finite_image ((hfin q).subset ?_) (hinj.mono fun x hx => hx.1)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hgA hx.1, hx.2⟩

/-- If a definable map from a definable set to the group is surjective, and all its fibres have
dimension `k`, then the dimension of the definable set is the dimension of the group plus `k`. -/
theorem dim_add_eq_dimension {f : X → Q} (hf : letI := plots D; L.DefinableOver (univ : Set M) f)
    {A : Set X} (hA : L.IsDefinableSetOver (univ : Set M) A) {k : ℕ}
    (hk : ∀ q, L.dimension M {x | x ∈ A ∧ f x = q} = k) : (dim D + k : ℕ) = L.dimension M A := by
  let := plots D
  have := isSort_plots D
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, g, hab, hg, hfin⟩ := exists_box_dim D
    have h := dimension_add_le_dimension_add (L := L) (M := M)
      (Γ := fun (x : Fin (dim D) → M) (y : X) => (x ∈ box a b ∧ y ∈ A) ∧ g x = f y)
      (.and (.and (isDefinableSetOver_box.comp .fst) (hA.comp .snd))
        (.eq_sort (hg.comp .fst) (hf.comp .snd))) (A := box a b) (B := A) (e := k) (e' := 0)
      (fun _ _ h => h.1.2) (fun x hx => ?_) fun y _ => ?_
    · have h₂ : L.dimension M (box a b) = dim D := dimension_box hab
      rw [h₂, Nat.cast_zero, add_zero] at h
      exact_mod_cast h
    · rw [← hk (g x)]
      exact dimension_mono fun y hy => ⟨⟨hx, hy.1⟩, hy.2.symm⟩
    · have h₁ : {x | (x ∈ box a b ∧ y ∈ A) ∧ g x = f y}.Finite :=
        (hfin (f y)).subset fun x hx => ⟨hx.1.1, hx.2⟩
      exact_mod_cast dimension_le_zero_of_finite h₁
  · obtain ⟨A', -, -, hfin, h⟩ := exists_finite_fibers hf k hA fun q => (hk q).le
    refine h.trans ((add_le_add (le_dim_of_finite_fibers hf hfin) le_rfl).trans_eq ?_)
    exact_mod_cast rfl

/-- The dimension of a definable group is the dimension of the underlying definable set. -/
theorem dim_eq_dimension (hD : D.IsDefinableGroup) :
    letI := plots D; letI := hasCoordinates_plots hD
    (dim D : WithBot ℕ∞) = L.dimension M (univ : Set Q) := by
  let := plots D
  have := isSort_plots D
  have := hasCoordinates_plots hD
  refine dim_add_eq_dimension (k := 0) .id isDefinableSetOver_univ fun q => ?_
  rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) q]
  exact congrArg _ (Set.ext fun x => ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩)

/-! ### Subgroups and quotients -/

variable {Q' : Type w} [Group Q'] {D' : L.InterpGroup M Q'}

/-- If there is a definable map with finite fibres from `Q` to `Q'`, then `dim Q ≤ dim Q'`. -/
theorem dim_le_of_finite_fibers {φ : Q → Q'}
    (hφ : letI := plots D; letI := plots D'; L.DefinableOver (univ : Set M) φ)
    (hfin : ∀ q, {x | φ x = q}.Finite) : dim D ≤ dim D' := by
  let := plots D
  let := plots D'
  obtain ⟨a, b, f, hab, hf, hf'⟩ := exists_box_dim D
  have h := le_dim_of_finite_fibers (D := D') (hφ.comp hf) (A := box a b) fun q => ?_
  · have h₁ : L.dimension M (box a b) = dim D := dimension_box hab
    rw [h₁] at h
    exact_mod_cast h
  · refine ((hfin q).biUnion fun x _ => hf' x).subset fun x hx => ?_
    exact mem_iUnion₂.2 ⟨f x, hx.2, hx.1, rfl⟩

/-- A map to a definable subgroup is definable if it is definable as a map to the group. -/
theorem definableOver_subgroup_iff {H : Subgroup Q} (hH : D.IsDefinable (H : Set Q)) {X : Type*}
    [PlotSpace L M X] {F : X → H} :
    (letI := plots (D.subgroup H hH); L.DefinableOver (univ : Set M) F) ↔
      letI := plots D; L.DefinableOver (univ : Set M) fun x => (F x : Q) := by
  let := plots D
  let := plots (D.subgroup H hH)
  have := isSort_plots D
  have := isSort_plots (D.subgroup H hH)
  have hval : L.DefinableOver (univ : Set M) (Subtype.val : H → Q) :=
    isDefinableHom_iff_plots.1 (isDefinableHom_subtype hH)
  refine ⟨fun h => hval.comp h, fun h => .of_graph_sort ?_⟩
  refine (congrArg (L.DefinableOver (univ : Set M)) (funext fun p => propext ?_)).mp
    (.eq_sort (h.comp .fst) (hval.comp .snd))
  exact Subtype.ext_iff.symm

/-- The dimension of a quotient is at most the dimension of the group. -/
theorem dim_quotient_le' {H : Subgroup Q} [H.Normal] (hH : D.IsDefinable (H : Set Q)) :
    dim (D.quotient H hH) ≤ dim D := by
  let := plots D
  let := plots (D.quotient H hH)
  have := isSort_plots D
  have := isSort_plots (D.quotient H hH)
  have hmk : L.DefinableOver (univ : Set M) (QuotientGroup.mk' H) :=
    isDefinableHom_iff_plots.1 (isDefinableHom_mk hH)
  obtain ⟨a, b, g, hab, hg, hfin⟩ := exists_box_dim (D.quotient H hH)
  have hd : L.dimension M (box a b) = dim (D.quotient H hH) := dimension_box hab
  let π := D.toSort D.isOver_univ
  have hπ : L.DefinableOver (univ : Set M) π.proj := π.definableOver_proj subset_rfl
  -- We consider the pairs `(x, u)` such that the tuple `u` represents an element of the coset
  -- `g x`.
  let Γ : Set ((Fin (dim (D.quotient H hH)) → M) × (Fin D.n → M)) :=
    {p | p.1 ∈ box a b ∧ g p.1 = QuotientGroup.mk' H (π.proj p.2)}
  have hΓ : L.IsDefinableSetOver (univ : Set M) Γ :=
    .and (isDefinableSetOver_box.comp .fst) (.eq_sort (hg.comp .fst) (hmk.comp (hπ.comp .snd)))
  -- For a suitable number `k` the points `x` with a fibre of dimension `k` form a set of full
  -- dimension.
  let B (k : ℕ) : Set (Fin (dim (D.quotient H hH)) → M) :=
    {x | x ∈ box a b ∧ L.dimension M {u | (x, u) ∈ Γ} = k}
  have hB (k : ℕ) : L.IsDefinableSetOver (univ : Set M) (B k) :=
    .and isDefinableSetOver_box (definableOver_dimension_eq (Γ := fun x u => (x, u) ∈ Γ) hΓ k)
  obtain ⟨k, hk⟩ : ∃ k, L.dimension M (box a b) ≤ L.dimension M (B k) := by
    by_contra! h
    have h₁ := dimension_biUnion_lt hB (bot_le.trans_lt (h 0)) (Finset.range (D.n + 1))
      fun k _ => h k
    refine h₁.2.not_ge (dimension_mono fun x hx => ?_)
    have hne : {u | (x, u) ∈ Γ}.Nonempty := by
      obtain ⟨q, hq⟩ := QuotientGroup.mk'_surjective H (g x)
      obtain ⟨u, rfl⟩ := π.surjective q
      exact ⟨u, hx, hq.symm⟩
    obtain ⟨_, hdim⟩ := exists_dimension_eq L M (Fin D.n → M)
    obtain ⟨k, -, hk⟩ := hdim _ hne
    have h₂ := dimension_mono (L := L) (M := M) (subset_univ {u | (x, u) ∈ Γ})
    have h₃ := h₂.trans (dimension_le_natCast isDefinableSetOver_univ)
    rw [hk] at h₃
    have h₄ : k ≤ D.n := by exact_mod_cast h₃
    exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), hx, hk⟩
  let Γ' : Set ((Fin (dim (D.quotient H hH)) → M) × (Fin D.n → M)) := {p | p ∈ Γ ∧ p.1 ∈ B k}
  have hΓ' : L.IsDefinableSetOver (univ : Set M) Γ' := .and hΓ ((hB k).comp .fst)
  have hfib (x) (hx : x ∈ B k) : L.dimension M {p | p ∈ Γ' ∧ p.1 = x} = k := by
    have h₁ : L.IsDefinableSetOver (univ : Set M) {u | (x, u) ∈ Γ} :=
      hΓ.comp (.prodMk (.const_sort x) .id)
    rw [← hx.2, ← dimension_image_of_injOn (f := fun u : Fin D.n → M => (x, u))
      (.prodMk (.const_sort x) .id) h₁ fun u _ u' _ h => congrArg Prod.snd h]
    refine congrArg _ (Set.ext fun p => ⟨?_, ?_⟩)
    · rintro ⟨hp, rfl⟩
      exact ⟨p.2, hp.1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨hu, hx⟩, rfl⟩
  have hfib' (x) : L.dimension M {p | p ∈ Γ' ∧ p.1 = x} ≤ k := by
    obtain hem | ⟨p, hp, rfl⟩ := {p | p ∈ Γ' ∧ p.1 = x}.eq_empty_or_nonempty
    · rw [dimension_eq_bot_iff.2 hem]
      exact bot_le
    · exact (hfib _ hp.2).le
  have hfst (p : (Fin (dim (D.quotient H hH)) → M) × (Fin D.n → M)) :
      L.dimension M {x | p ∈ Γ' ∧ p.1 = x} ≤ (0 : ℕ) := by
    rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) p.1]
    exact dimension_mono fun x hx => hx.2.symm
  have h₁ := dimension_add_le_dimension_add (L := L) (M := M)
    (Γ := fun x (p : (Fin (dim (D.quotient H hH)) → M) × (Fin D.n → M)) => p ∈ Γ' ∧ p.1 = x)
    (.and (hΓ'.comp .snd) (.eq_sort (.comp .fst .snd) .fst)) (A := B k) (B := Γ')
    (fun _ _ h => h.1) (fun x hx => (hfib x hx).ge) fun p _ => hfst p
  obtain ⟨A', hA', -, hA'fin, h₂⟩ := exists_finite_fibers (f := Prod.fst) .fst k hΓ' hfib'
  have hπ' : L.DefinableOver (univ : Set M)
      fun p : (Fin (dim (D.quotient H hH)) → M) × (Fin D.n → M) => π.proj p.2 := hπ.comp .snd
  have h₃ : L.dimension M A' ≤ dim D := by
    refine le_dim_of_finite_fibers (D := D) hπ' fun q => ?_
    refine ((hfin (QuotientGroup.mk' H q)).biUnion fun x _ => hA'fin x).subset fun p hp => ?_
    obtain ⟨hp, rfl⟩ := hp
    exact mem_iUnion₂.2 ⟨p.1, (hA' hp).1, hp, rfl⟩
  -- Now `dim (Q / H) + k ≤ dim Γ' ≤ dim A' + k ≤ dim Q + k`.
  rw [hd] at hk
  have h₄ := ((add_le_add hk le_rfl).trans h₁).trans
    (add_le_add (h₂.trans (add_le_add h₃ le_rfl)) le_rfl)
  have h₅ : dim (D.quotient H hH) + k ≤ dim D + k + 0 := by exact_mod_cast h₄
  omega

section Cosets

variable {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G]

/-- Let `K ≤ H` be definable subgroups of a definable group `G`, and let `F` be a definable map from
`G` to a group `Q` whose fibres on `H` are cosets of `K`. Then `dim Q + dim K = dim H`. -/
theorem dim_add_eq_dimension_of_cosets {F : G → Q}
    (hF : letI := plots D; L.DefinableOver (univ : Set M) F) {H K : Subgroup G}
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G))
    (hK : L.IsDefinableSetOver (univ : Set M) (K : Set G))
    (h : ∀ q, ∃ g, {x | x ∈ (H : Set G) ∧ F x = q} = (g * ·) '' (K : Set G)) {k : ℕ}
    (hk : L.dimension M (K : Set G) = k) : (dim D + k : ℕ) = L.dimension M (H : Set G) := by
  refine dim_add_eq_dimension hF hH fun q => ?_
  obtain ⟨g, hg⟩ := h q
  rw [hg, dimension_smul hK, hk]

end Cosets

/-- **The dimension of the groups below a definable group.** Let `Q` be a tame group, and let
`f : G → Q` be the homomorphism from the definition. For a subgroup `H` of `Q` let `d H` be the
dimension of the definable set `f⁻¹(H)`, and let `k` be the dimension of the kernel of `f`. Then
`dim H + k = d H` and `dim (Q / H) + d H = d Q`. If `d H = d Q`, then `H` has finite index. -/
theorem IsTame.exists_dim_eq (hD : IsTame D) : ∃ (d : Subgroup Q → ℕ) (k : ℕ),
    (∀ (H : Subgroup Q) (hH : D.IsDefinable (H : Set Q)), dim (D.subgroup H hH) + k = d H) ∧
    dim D + k = d ⊤ ∧
    (∀ (H : Subgroup Q) [H.Normal] (hH : D.IsDefinable (H : Set Q)),
      dim (D.quotient H hH) + d H = d ⊤) ∧
    ∀ H : Subgroup Q, D.IsDefinable (H : Set Q) → d H = d ⊤ → H.index ≠ 0 := by
  classical
  obtain ⟨G, _, DG, f, hG, hf, hfD, -⟩ := hD
  let := plots D
  let := plots DG
  have := isSort_plots D
  have := isSort_plots DG
  have := definableMul_plots DG
  have := hasCoordinates_plots hG
  have hfD' : L.DefinableOver (univ : Set M) f := isDefinableHom_iff_plots.1 hfD
  obtain ⟨_, hdim⟩ := exists_dimension_eq L M G
  choose d _ hd using fun H : Subgroup G => hdim (H : Set G) ⟨1, H.one_mem⟩
  have hpre {H : Subgroup Q} (hH : D.IsDefinable (H : Set Q)) :
      L.IsDefinableSetOver (univ : Set M) (H.comap f : Set G) := by
    have h : L.IsDefinableSetOver (univ : Set M) (H : Set Q) := isDefinable_iff_plots.1 hH
    exact h.comp hfD'
  have hker := isDefinable_iff_plots.1 hfD.ker
  -- The fibres of a homomorphism are cosets of the kernel.
  have hcoset {R : Type w} [Group R] (φ : G →* R) (g : G) :
      {x | φ x = φ g} = (g * ·) '' (φ.ker : Set G) := by
    ext x
    constructor
    · intro hx
      refine ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩
      change φ (g⁻¹ * x) = 1
      rw [map_mul, map_inv, show φ x = φ g from hx, inv_mul_cancel]
    · rintro ⟨y, hy, rfl⟩
      change φ (g * y) = φ g
      rw [map_mul, show φ y = 1 from hy, mul_one]
  have htop : (dim D + d f.ker : ℕ) = L.dimension M ((⊤ : Subgroup G) : Set G) := by
    refine dim_add_eq_dimension_of_cosets hfD' isDefinableSetOver_univ hker (fun q => ?_) (hd _)
    obtain ⟨g, rfl⟩ := hf q
    exact ⟨g, (hcoset f g) ▸ Set.ext fun x => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩⟩
  refine ⟨fun H => d (H.comap f), d f.ker, fun H hH => ?_, ?_, fun H _ hH => ?_, fun H hH h => ?_⟩
  · let F (x : G) : H := if h : f x ∈ H then ⟨f x, h⟩ else 1
    have hF : letI := plots (D.subgroup H hH); L.DefinableOver (univ : Set M) F := by
      refine (definableOver_subgroup_iff hH).2 (.of_graph_sort ?_)
      have h₁ := hpre hH
      refine (congrArg (L.DefinableOver (univ : Set M)) (funext fun p => propext ?_)).mp
        (.or (.and (h₁.comp .fst) (.eq_sort (hfD'.comp .fst) .snd))
          (.and (.not (h₁.comp .fst)) (.eq_sort (.const_sort (1 : Q)) .snd)))
      by_cases h : f p.1 ∈ H <;> simp [F, h]
    have h₁ : (dim (D.subgroup H hH) + d f.ker : ℕ) = L.dimension M (H.comap f : Set G) := by
      refine dim_add_eq_dimension_of_cosets hF (hpre hH) hker (fun q => ?_) (hd _)
      obtain ⟨g, hg⟩ := hf q
      refine ⟨g, (hcoset f g) ▸ Set.ext fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have h₂ : f x ∈ H := h.1
        have h₃ := congrArg Subtype.val h.2
        rw [show F x = ⟨f x, h₂⟩ from dite_eq_left h₂] at h₃
        exact h₃.trans hg.symm
      · have h₂ : f x = q := (show f x = f g from h).trans hg
        have h₃ : f x ∈ H := h₂ ▸ q.2
        exact ⟨h₃, (dite_eq_left h₃).trans (Subtype.ext h₂)⟩
    rw [hd] at h₁
    exact_mod_cast h₁
  · rw [hd] at htop
    exact_mod_cast htop
  · let := plots (D.quotient H hH)
    have hmk : L.DefinableOver (univ : Set M) (QuotientGroup.mk' H) :=
      isDefinableHom_iff_plots.1 (isDefinableHom_mk hH)
    have h₁ : (dim (D.quotient H hH) + d (H.comap f) : ℕ) =
        L.dimension M ((⊤ : Subgroup G) : Set G) := by
      refine dim_add_eq_dimension_of_cosets (hmk.comp hfD') isDefinableSetOver_univ (hpre hH)
        (fun q => ?_) (hd _)
      obtain ⟨g, rfl⟩ := ((QuotientGroup.mk'_surjective H).comp hf) q
      refine ⟨g, ?_⟩
      have h₂ := hcoset ((QuotientGroup.mk' H).comp f) g
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk'] at h₂
      exact h₂ ▸ Set.ext fun x => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [hd] at h₁
    exact_mod_cast h₁
  · obtain ⟨_, hk⟩ := exists_index_le L M G
    rw [← Subgroup.index_comap_of_surjective H hf]
    refine (hk _ (hpre hH) ?_).1
    have h₁ : d (H.comap f) = d ⊤ := h
    rw [hd, h₁, ← hd]
    rfl

end P0109.General
