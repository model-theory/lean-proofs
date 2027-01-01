module

public import Formalized.Common.OMinimalTopologySort

/-!
# Families of subsets of a power of an interval

Let `U` be an infinite definable subset of an o-minimal structure `M`, and let `X z` be a definable
family of subsets of `U ^ k`, where `z` runs through an arbitrary sort of `M`. We show that all
these sets belong to a definable family whose parameters are tuples from `U` (`exists_parameters`).
In the language of model theory, `U` is stably embedded.

The proof is by induction on the number of parameters. Let `c` be one element of `M`, and consider
the sets `X c`. Let `E x` be the finite set of the boundary points of `{c | x ∈ X c}`. If `c` lies
in `E x` for some tuple `x` from `U`, then `c` can be defined from `x`. Otherwise `X c` depends only
on the definably connected component of `c` in the complement of the union of the sets `E x`.

In the file `Internal` the set `U` is the universe of a definable field, and the elements of a group
correspond to subsets of `U ^ k`. So the elements of the group have coordinates in the field.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

/-- Let `F` be a finite subset of a linear order. If `c < c'` and the same number of elements of `F`
lies below `c` and below `c'`, then no element `e` of `F` satisfies `c ≤ e < c'`. -/
theorem disjoint_Ico_of_encard_inter_Iio_eq {α : Type*} [LinearOrder α] {F : Set α}
    (hF : F.Finite) {c c' : α} (h : c < c') (heq : (F ∩ Iio c).encard = (F ∩ Iio c').encard) :
    Disjoint F (Ico c c') := by
  rw [disjoint_left]
  intro e heF he
  have h₁ : F ∩ Iio c = F ∩ Iio c' :=
    (hF.subset inter_subset_left).eq_of_subset_of_encard_le
      (inter_subset_inter_right _ (Iio_subset_Iio h.le)) heq.ge
  have h₂ : e ∈ F ∩ Iio c := h₁ ▸ ⟨heF, he.2⟩
  exact (h₂.2.trans_le he.1).false

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

section Line

variable [TopologicalSpace M] [OrderTopology M] {Z : Type*} [PlotSpace L M Z] {A : Z → Set M}

omit [DenselyOrdered M] [Nonempty M] [L.IsOMinimal M] in
/-- The boundary points of the members of a definable family form a definable family. -/
theorem definableOver_frontier (hA : L.DefinableOver (univ : Set M) A) :
    L.DefinableOver (univ : Set M) fun z => frontier (A z) := by
  have h₁ (z : Z) (y : M) : y ∈ frontier (A z) ↔ ∀ a b, a < y ∧ y < b →
      (∃ t, (a < t ∧ t < b) ∧ t ∈ A z) ∧ ∃ t, (a < t ∧ t < b) ∧ ¬ t ∈ A z := by
    rw [frontier_eq_closure_inter_closure, mem_inter_iff,
      mem_closure_iff_nhds_basis (nhds_basis_Ioo y), mem_closure_iff_nhds_basis (nhds_basis_Ioo y)]
    constructor
    · intro h a b hab
      obtain ⟨t, ht, ht'⟩ := h.1 (a, b) hab
      obtain ⟨s, hs, hs'⟩ := h.2 (a, b) hab
      exact ⟨⟨t, ht', ht⟩, s, hs', hs⟩
    · intro h
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨t, ht, ht'⟩ := (h p.1 p.2 hp).1
        exact ⟨t, ht', ht⟩
      · obtain ⟨t, ht, ht'⟩ := (h p.1 p.2 hp).2
        exact ⟨t, ht', ht⟩
  refine DefinableOver.set_iff.2 ?_
  simp only [h₁]
  fun_prop

omit [NoMinOrder M] [NoMaxOrder M] [Nonempty M] in
/-- A definable subset of the line that has no boundary points in an interval contains all points of
the interval or none of them. -/
theorem mem_iff_mem_of_disjoint_frontier {S I : Set M} (hS : L.IsDefinableSetOver (univ : Set M) S)
    (hI : I.OrdConnected) (h : Disjoint (frontier S) I) {c c' : M} (hc : c ∈ I) (hc' : c' ∈ I) :
    c ∈ S ↔ c' ∈ S := by
  have h₁ : (L.oMinimalStructure M).Definable 1 {x | x 0 ∈ S} :=
    DefinableOver.definable_oMinimalStructure (P := fun x : Fin 1 → M => x 0 ∈ S)
      (hS.comp (.apply 0))
  obtain h₂ | h₂ := h₁.subset_or_disjoint_of_disjoint_frontier hI h
  · exact iff_of_true (h₂ hc) (h₂ hc')
  · exact iff_of_false (disjoint_left.1 h₂ hc) (disjoint_left.1 h₂ hc')

omit [Nonempty M] in
/-- The members of a definable family of subsets of the line have a bounded number of boundary
points. -/
theorem exists_encard_frontier_le [IsSort L M Z] (hA : L.DefinableOver (univ : Set M) A) :
    ∃ N : ℕ, ∀ z, (frontier (A z)).encard ≤ N := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param L M Z
  have h₁ : (L.oMinimalStructure M).Definable (n + 1)
      {x | x 0 ∈ frontier (A (π (Fin.tail x)))} := by
    have h₂ : L.DefinableOver (univ : Set M) fun x : Fin (n + 1) → M => (Fin.tail x : Fin n → M) :=
      .pi fun i => .apply i.succ
    exact (((definableOver_frontier hA).comp (hπ'.comp h₂)).mem (.apply 0)
      ).definable_oMinimalStructure
  obtain ⟨N, hN⟩ := (L.oMinimalStructure M).exists_ncard_le h₁
  refine ⟨N, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := hπ z
  have h₂ : (frontier (A (π x))).Finite := by
    have h₃ : (L.oMinimalStructure M).Definable 1 {y | y 0 ∈ A (π x)} :=
      DefinableOver.definable_oMinimalStructure (P := fun y : Fin 1 → M => y 0 ∈ A (π x))
        ((hA.isDefinableSetOver (.const_sort _)).comp (.apply 0))
    exact h₃.finite_frontier
  have h₄ := hN x
  rw [← h₂.cast_ncard_eq]
  exact_mod_cast h₄

end Line

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- For a definable family of subsets of the line, the condition that the set has exactly `n`
elements is definable. -/
theorem definableOver_encard_eq {Z : Type*} [PlotSpace L M Z] {S : Z → Set M} (n : ℕ)
    (hS : L.DefinableOver (univ : Set M) S) :
    L.DefinableOver (univ : Set M) fun z => (S z).encard = n := by
  have h₁ (z : Z) : (S z).encard = n ↔
      (S z).encard ≤ n ∧ ∀ i : Fin n, ¬ (S z).encard ≤ (i : ℕ) := by
    constructor
    · intro h
      refine ⟨h.le, fun i hi => ?_⟩
      rw [h, Nat.cast_le] at hi
      exact absurd hi (not_le.2 i.2)
    · rintro ⟨h, h'⟩
      obtain ⟨m, hm, hmn⟩ := ENat.le_natCast_iff.1 h
      obtain hlt | rfl := hmn.lt_or_eq
      · exact absurd hm.le (h' ⟨m, hlt⟩)
      · exact hm
  simp only [h₁]
  exact .and (.encard_le hS) (.forall_finite fun i => .not (.encard_le hS))

omit [Nonempty M] in
/-- **One parameter.** Let `X (z, c)` be a definable family of subsets of a power of `U`, where `c`
is an element of `M`. Then the elements `c` can be described by finitely many definable conditions
`R j z a c` with a tuple `a` from `U`: every `c` satisfies one of them, and if `c` and `c'` satisfy
the same condition with the same `a`, then `X (z, c) = X (z, c')`. -/
theorem exists_relations {U : Set M} (hU : L.IsDefinableSetOver (univ : Set M) U)
    (hne : U.Nonempty) {Z : Type*} [PlotSpace L M Z] [IsSort L M Z] {ι : Type} [Finite ι]
    {X : Z × M → Set (ι → M)} (hX : L.DefinableOver (univ : Set M) X)
    (hXU : ∀ p, ∀ x ∈ X p, ∀ i, x i ∈ U) :
    ∃ (J : Type) (_ : Finite J) (R : J → Z → (ι → M) → M → Prop),
      (∀ j, L.DefinableOver (univ : Set M) fun q : (Z × (ι → M)) × M => R j q.1.1 q.1.2 q.2) ∧
      (∀ z c, ∃ j a, (∀ i, a i ∈ U) ∧ R j z a c) ∧
      ∀ j z a c c', R j z a c → R j z a c' → X (z, c) = X (z, c') := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  -- The sets `{c | x ∈ X (z, c)}`, and the union `E z` of the sets of their boundary points.
  let A (p : Z × (ι → M)) : Set M := {c | p.2 ∈ X (p.1, c)}
  let E (z : Z) : Set M := {c | ∃ a : ι → M, (∀ i, a i ∈ U) ∧ c ∈ frontier (A (z, a))}
  have hA : L.DefinableOver (univ : Set M) A :=
    .ofPred (hX.comp (g := fun q : (Z × (ι → M)) × M => (q.1.1, q.2)) (by fun_prop) |>.mem
      (by fun_prop))
  have hfA := definableOver_frontier hA
  have hE : L.DefinableOver (univ : Set M) E := by
    refine .ofPred (.exists_sort (.and (.forall_finite fun i => ?_) ?_))
    · exact hU.comp (g := fun q : (Z × M) × (ι → M) => q.2 i) (by fun_prop)
    · exact (hfA.comp (g := fun q : (Z × M) × (ι → M) => (q.1.1, q.2)) (by fun_prop)).mem
        (by fun_prop)
  have hfE := definableOver_frontier hE
  obtain ⟨N₁, hN₁⟩ := exists_encard_frontier_le hA
  obtain ⟨N₂, hN₂⟩ := exists_encard_frontier_le hE
  have hcount {F : Set M} {N : ℕ} (hF : F.encard ≤ N) (c : M) :
      ∃ j : Fin (N + 1), (F ∩ Iio c).encard = (j : ℕ) := by
    obtain ⟨k, hk, hkN⟩ := ENat.le_natCast_iff.1 ((encard_le_encard inter_subset_left).trans hF)
    exact ⟨⟨k, Nat.lt_succ_of_le hkN⟩, hk⟩
  -- The conditions: `c` is the element number `j` of `frontier (A (z, a))`, or it does not lie in
  -- `E z` and there are `j` boundary points of `E z` below `c`.
  let R : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → Z → (ι → M) → M → Prop
    | .inl j, z, a, c => c ∈ frontier (A (z, a)) ∧ (frontier (A (z, a)) ∩ Iio c).encard = (j : ℕ)
    | .inr j, z, _, c => c ∉ E z ∧ (frontier (E z) ∩ Iio c).encard = (j : ℕ)
  have key (j z a) {c c' : M} (h : c < c') (hc : R j z a c) (hc' : R j z a c') :
      X (z, c) = X (z, c') := by
    obtain j | j := j
    · have h₁ := disjoint_Ico_of_encard_inter_Iio_eq
        (encard_lt_top_iff.1 ((hN₁ (z, a)).trans_lt (ENat.natCast_lt_top _))) h
        (hc.2.trans hc'.2.symm)
      exact absurd hc.1 (disjoint_right.1 h₁ (left_mem_Ico.2 h))
    · have h₁ := disjoint_Ico_of_encard_inter_Iio_eq
        (encard_lt_top_iff.1 ((hN₂ z).trans_lt (ENat.natCast_lt_top _))) h
        (hc.2.trans hc'.2.symm)
      -- There are no points of `E z` between `c` and `c'`.
      have h₂ : ∀ e ∈ Icc c c', e ∉ E z := by
        intro e he
        obtain rfl | hlt := he.2.eq_or_lt
        · exact hc'.1
        · exact fun h₃ => hc.1 ((mem_iff_mem_of_disjoint_frontier
            (hE.isDefinableSetOver (.const_sort z)) ordConnected_Ico h₁ (left_mem_Ico.2 h)
            ⟨he.1, hlt⟩).2 h₃)
      have h₃ (x : ι → M) (hx : ∀ i, x i ∈ U) : x ∈ X (z, c) ↔ x ∈ X (z, c') :=
        mem_iff_mem_of_disjoint_frontier (S := A (z, x))
          (hA.isDefinableSetOver (.const_sort (z, x))) ordConnected_Icc
          (disjoint_left.2 fun e he he' => h₂ e he' ⟨x, hx, he⟩) (left_mem_Icc.2 h.le)
          (right_mem_Icc.2 h.le)
      ext x
      exact ⟨fun hx => (h₃ x (hXU _ x hx)).1 hx, fun hx => (h₃ x (hXU _ x hx)).2 hx⟩
  refine ⟨_, inferInstance, R, fun j => ?_, fun z c => ?_, fun j z a c c' hc hc' => ?_⟩
  · obtain j | j := j
    · refine .and ((hfA.comp .fst).mem .snd) (definableOver_encard_eq _ (.ofPred (.and ?_ ?_)))
      · exact (hfA.comp (.comp .fst .fst)).mem .snd
      · exact .lt .snd (.comp .snd .fst)
    · refine .and (.not ((hE.comp (.comp .fst .fst)).mem .snd))
        (definableOver_encard_eq _ (.ofPred (.and ?_ ?_)))
      · exact (hfE.comp (.comp .fst (.comp .fst .fst))).mem .snd
      · exact .lt .snd (.comp .snd .fst)
  · by_cases hc : c ∈ E z
    · obtain ⟨a, ha, hca⟩ := hc
      obtain ⟨j, hj⟩ := hcount (hN₁ (z, a)) c
      exact ⟨.inl j, a, ha, hca, hj⟩
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨j, hj⟩ := hcount (hN₂ z) c
      exact ⟨.inr j, fun _ => u, fun _ => hu, hc, hj⟩
  · obtain h | rfl | h := lt_trichotomy c c'
    · exact key j z a h hc hc'
    · rfl
    · exact (key j z a h hc' hc).symm

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] [LinearOrder M] in
/-- The step of the induction for `exists_parameters`. -/
theorem exists_parameters_of_relations {U : Set M} (hU : L.IsDefinableSetOver (univ : Set M) U)
    (hinf : U.Infinite) {Z : Type*} [PlotSpace L M Z] [IsSort L M Z] {ι : Type} [Finite ι]
    {X : Z × M → Set (ι → M)} (hX : L.DefinableOver (univ : Set M) X)
    (hXU : ∀ p, ∀ x ∈ X p, ∀ i, x i ∈ U) {J : Type} [Finite J] {R : J → Z → (ι → M) → M → Prop}
    (hR : ∀ j, L.DefinableOver (univ : Set M) fun q : (Z × (ι → M)) × M => R j q.1.1 q.1.2 q.2)
    (h₁ : ∀ z c, ∃ j a, (∀ i, a i ∈ U) ∧ R j z a c)
    (h₂ : ∀ j z a c c', R j z a c → R j z a c' → X (z, c) = X (z, c'))
    (ih : ∀ {κ : Type} [Finite κ] {W : Z → Set (κ → M)}, L.DefinableOver (univ : Set M) W →
      (∀ z, ∀ x ∈ W z, ∀ i, x i ∈ U) → ∃ (m : ℕ) (Y : (Fin m → M) → Set (κ → M)),
        L.DefinableOver (univ : Set M) Y ∧ ∀ z, ∃ t, (∀ i, t i ∈ U) ∧ W z = Y t) :
    ∃ (m : ℕ) (Y : (Fin m → M) → Set (ι → M)), L.DefinableOver (univ : Set M) Y ∧
      ∀ p, ∃ t, (∀ i, t i ∈ U) ∧ X p = Y t := by
  -- The elements of the finite type `J` are coded by elements of `U`.
  obtain ⟨code, hcode, hcodeU⟩ : ∃ code : J → M, Function.Injective code ∧ ∀ j, code j ∈ U := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
    exact ⟨fun j => hinf.natEmbedding U (e j),
      Subtype.val_injective.comp ((hinf.natEmbedding U).injective.comp
        (Fin.val_injective.comp e.injective)), fun j => (hinf.natEmbedding U (e j)).2⟩
  -- The set `W z` contains the points `(code j, a, x)` with `x ∈ X (z, c)` for some `c` with
  -- `R j z a c`.
  let W (z : Z) : Set (Option ι ⊕ ι → M) := {w | (∀ i, w i ∈ U) ∧ ∃ j, w (.inl none) = code j ∧
    ∃ c, R j z (fun i => w (.inl (some i))) c ∧ (fun i => w (.inr i)) ∈ X (z, c)}
  have hW : L.DefinableOver (univ : Set M) W := by
    refine .ofPred (.and (.forall_finite fun i => ?_) (.exists_finite fun j => .and ?_
      (.exists_elem (.and ?_ ?_))))
    · exact hU.comp (g := fun q : Z × (Option ι ⊕ ι → M) => q.2 i) (by fun_prop)
    · exact .eq (by fun_prop) (.const_sort _)
    · exact (hR j).comp (g := fun q : (Z × (Option ι ⊕ ι → M)) × M =>
        ((q.1.1, fun i => q.1.2 (.inl (some i))), q.2)) (by fun_prop)
    · exact (hX.comp (g := fun q : (Z × (Option ι ⊕ ι → M)) × M => (q.1.1, q.2))
        (by fun_prop)).mem (by fun_prop)
  obtain ⟨m, Y, hY, hWY⟩ := ih hW fun z w hw => hw.1
  obtain ⟨m', ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin m ⊕ Option ι)
  refine ⟨m', fun t => {x | Sum.elim (fun o => t (e (.inr o))) x ∈ Y fun i => t (e (.inl i))},
    .ofPred ((hY.comp (g := fun q : (Fin m' → M) × (ι → M) => fun i => q.1 (e (.inl i)))
      (by fun_prop)).mem (.sumElim (by fun_prop) .snd)), fun p => ?_⟩
  obtain ⟨j, a, ha, hja⟩ := h₁ p.1 p.2
  obtain ⟨t, ht, hWt⟩ := hWY p.1
  refine ⟨fun i => Sum.elim t (fun o => o.elim (code j) a) (e.symm i), fun i => ?_, ?_⟩
  · beta_reduce
    obtain i | _ | i := e.symm i
    · exact ht i
    · exact hcodeU j
    · exact ha i
  · ext x
    simp only [mem_ofPred_eq, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]
    rw [← hWt]
    constructor
    · intro hx
      refine ⟨?_, j, rfl, p.2, hja, hx⟩
      rintro ((_ | i) | i)
      · exact hcodeU j
      · exact ha i
      · exact hXU _ x hx i
    · rintro ⟨-, j', hj', c, hc, hx⟩
      obtain rfl : j = j' := hcode hj'
      exact (h₂ j p.1 a p.2 c hja hc).symm ▸ hx

omit [Nonempty M] in
/-- **Families of subsets of a power of `U` have parameters in `U`.** Here the parameters of the
given family are elements of an arbitrary sort. -/
theorem exists_parameters {U : Set M} (hU : L.IsDefinableSetOver (univ : Set M) U)
    (hinf : U.Infinite) {Z : Type*} [PlotSpace L M Z] [IsSort L M Z] {ι : Type} [Finite ι]
    {X : Z → Set (ι → M)} (hX : L.DefinableOver (univ : Set M) X)
    (hXU : ∀ z, ∀ x ∈ X z, ∀ i, x i ∈ U) :
    ∃ (m : ℕ) (Y : (Fin m → M) → Set (ι → M)), L.DefinableOver (univ : Set M) Y ∧
      ∀ z, ∃ t, (∀ i, t i ∈ U) ∧ X z = Y t := by
  suffices h : ∀ (n : ℕ) {κ : Type} [Finite κ] {W : (Fin n → M) → Set (κ → M)},
      L.DefinableOver (univ : Set M) W → (∀ s, ∀ x ∈ W s, ∀ i, x i ∈ U) →
        ∃ (m : ℕ) (Y : (Fin m → M) → Set (κ → M)), L.DefinableOver (univ : Set M) Y ∧
          ∀ s, ∃ t, (∀ i, t i ∈ U) ∧ W s = Y t by
    obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param L M Z
    obtain ⟨m, Y, hY, h'⟩ := h n (hX.comp hπ') fun s => hXU (π s)
    refine ⟨m, Y, hY, fun z => ?_⟩
    obtain ⟨s, rfl⟩ := hπ z
    exact h' s
  intro n
  induction n with
  | zero =>
    intro κ _ W hW hWU
    refine ⟨0, fun _ => W default, .const_set (hW.isDefinableSetOver (.const_sort default)),
      fun s => ⟨default, fun i => i.elim0, congrArg W (Subsingleton.elim _ _)⟩⟩
  | succ n ih =>
    intro κ _ W hW hWU
    obtain ⟨J, _, R, hR, h₁, h₂⟩ := exists_relations (Z := Fin n → M)
      (X := fun p => W (Fin.cons p.2 p.1)) hU hinf.nonempty (hW.comp (.finCons .snd .fst))
      fun p => hWU _
    obtain ⟨m, Y, hY, h'⟩ := exists_parameters_of_relations hU hinf
      (X := fun p : (Fin n → M) × M => W (Fin.cons p.2 p.1)) (hW.comp (.finCons .snd .fst))
      (fun p => hWU _) hR h₁ h₂ ih
    refine ⟨m, Y, hY, fun s => ?_⟩
    obtain ⟨t, ht, h₃⟩ := h' (Fin.tail s, s 0)
    exact ⟨t, ht, (congrArg W (Fin.cons_self_tail s).symm).trans h₃⟩

end P0109.General
