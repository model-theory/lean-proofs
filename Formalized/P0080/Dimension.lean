module

public import Formalized.P0080.Box
public import Formalized.P0080.Union
public import Mathlib.Data.Nat.WithBot

/-!
# The topological dimension is a dimension function

Let `M` be a tame structure (`P0080.Tame`) that expands an ordered group. We show that the
topological dimension `P0080.dimTop` satisfies the axioms of van den Dries for a dimension function
(`P0080.Tame.isDimensionFunction`).

Instead of the projection of a set `X` of `n`-tuples to the coordinates in a set `I`, we consider
the cylinder over it (`P0080.cyl`), because this is again a set of `n`-tuples. The projection has
nonempty interior if and only if the cylinder contains a box
(`P0080.interior_restrict_nonempty_iff`). So the axiom about unions follows from
`P0080.Tame.hasBox_union`.

The main point is the last axiom. Let `Z` be a definable set of `(n + 1)`-tuples, and let `A` be its
projection to the first `n` coordinates.

* If all fibres of `Z` over the points of `A` contain an interval, then `dim Z = dim A + 1`
  (`P0080.Tame.dimTop_image_init_add_one`).
* If no fibre of `Z` contains an interval, then `dim Z = dim A` (`P0080.Tame.dimTop_image_init`).
  Here we have to show that `dim Z ≤ dim A`. So suppose that the projection of `Z` to the last
  coordinate and the coordinates in a set `I` has nonempty interior. Then there is a coordinate `k`
  outside of `I` such that the projection of `A` to the coordinates in `I` and `k` has nonempty
  interior (`P0080.Tame.exists_hasBox_cyl_insert`).
-/

@[expose] public section

open Set

namespace P0080

open FirstOrder FirstOrder.Language

/-! ### Cylinders -/

/-- For a set `X` of `n`-tuples and a set `I` of coordinates, this is the set of all `n`-tuples that
agree with an element of `X` in the coordinates from `I`. It is the preimage of the projection of
`X` to these coordinates. -/
def cyl {M : Type*} {n : ℕ} (I : Finset (Fin n)) (X : Set (Fin n → M)) : Set (Fin n → M) :=
  {y | ∃ x ∈ X, ∀ i ∈ I, x i = y i}

section Cylinder

variable {M : Type*} {n : ℕ} {X Y : Set (Fin n → M)} {I : Finset (Fin n)}

theorem cyl_union : cyl I (X ∪ Y) = cyl I X ∪ cyl I Y := by
  ext y
  simp only [cyl, mem_ofPred_eq, mem_union, or_and_right, exists_or]

theorem isDefinableSet_cyl {L : Language} [L.Structure M] (hX : L.IsDefinableSet M X)
    (I : Finset (Fin n)) : L.IsDefinableSet M (cyl I X) := by
  unfold IsDefinableSet cyl
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

variable [LinearOrder M] [TopologicalSpace M] [OrderTopology M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M]

/-- The projection of `X` to the coordinates in `I` has nonempty interior if and only if the
cylinder over it contains a box. -/
theorem interior_restrict_nonempty_iff :
    (interior (I.restrict '' X)).Nonempty ↔ HasBox (cyl I X) := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu, hX⟩ := isOpen_pi_iff'.1 isOpen_interior z hz
    choose a b h hab using fun i => mem_nhds_iff_exists_Ioo_subset.1 ((hu i).1.mem_nhds (hu i).2)
    obtain ⟨x, hx, -⟩ := interior_subset hz
    choose a' ha' using fun i => exists_lt (x i)
    choose b' hb' using fun i => exists_gt (x i)
    refine ⟨fun i => if hi : i ∈ I then a ⟨i, hi⟩ else a' i,
      fun i => if hi : i ∈ I then b ⟨i, hi⟩ else b' i, fun i => ?_, fun y hy => ?_⟩
    · dsimp only
      split_ifs with hi
      exacts [(h _).1.trans (h _).2, (ha' i).trans (hb' i)]
    · have hy' : I.restrict y ∈ interior (I.restrict '' X) :=
        hX fun i _ => hab i (by simpa using hy i)
      obtain ⟨x', hx', hxy⟩ := interior_subset hy'
      exact ⟨x', hx', fun i hi => congrFun hxy ⟨i, hi⟩⟩
  · rintro ⟨a, b, hab, h⟩
    choose x hx using fun i => exists_between (hab i)
    refine ⟨I.restrict x, mem_interior.2 ⟨univ.pi fun i : I => Ioo (a i) (b i), fun z hz => ?_,
      isOpen_set_pi finite_univ fun i _ => isOpen_Ioo, fun i _ => hx i⟩⟩
    obtain ⟨x', hx', hxy⟩ := h (fun i => if hi : i ∈ I then z ⟨i, hi⟩ else x i) fun i => by
      split_ifs with hi
      exacts [hz ⟨i, hi⟩ trivial, hx i]
    exact ⟨x', hx', funext fun i => by simpa using hxy i i.2⟩

/-! ### The topological dimension -/

theorem le_dimTop_iff {d : ℕ} :
    (d : WithBot ℕ) ≤ dimTop X ↔ ∃ I : Finset (Fin n), d ≤ I.card ∧ HasBox (cyl I X) := by
  classical
  have hd : (⊥ : WithBot ℕ) < d := WithBot.bot_lt_coe d
  rw [dimTop, Finset.le_sup_iff hd]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, interior_restrict_nonempty_iff,
    Nat.cast_le]
  exact exists_congr fun I => and_comm

theorem zero_le_dimTop_iff : 0 ≤ dimTop X ↔ X.Nonempty := by
  have key := le_dimTop_iff (X := X) (d := 0)
  rw [Nat.cast_zero] at key
  refine key.trans ⟨fun ⟨I, _, h⟩ => ?_, fun ⟨x, hx⟩ => ⟨∅, Nat.zero_le _, ?_⟩⟩
  · obtain ⟨_, x, hx, -⟩ := h.nonempty
    exact ⟨x, hx⟩
  · choose b hb using fun i => exists_gt (x i)
    exact ⟨x, b, hb, fun y _ => ⟨x, hx, by simp⟩⟩

theorem dimTop_eq_bot_iff : dimTop X = ⊥ ↔ X = ∅ := by
  rw [← Nat.WithBot.lt_zero_iff, ← not_le, zero_le_dimTop_iff, not_nonempty_iff_eq_empty]

/-! ### Sets in one variable -/

theorem one_le_dimTop_iff {S : Set (Fin 1 → M)} : 1 ≤ dimTop S ↔ HasBox S := by
  have key := le_dimTop_iff (X := S) (d := 1)
  rw [Nat.cast_one] at key
  have h : cyl Finset.univ S = S := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← funext fun i => hxy i (Finset.mem_univ i)],
      fun hy => ⟨y, hy, fun _ _ => rfl⟩⟩
  refine key.trans ⟨fun ⟨I, hI, hS⟩ => ?_, fun hS => ⟨Finset.univ, by simp, by rwa [h]⟩⟩
  rwa [Finset.eq_univ_of_card I (le_antisymm (card_finset_fin_le I) hI), h] at hS

theorem dimTop_eq_one_iff {S : Set (Fin 1 → M)} : dimTop S = 1 ↔ HasBox S := by
  classical
  have : dimTop S ≤ 1 := Finset.sup_le fun I _ => by exact_mod_cast card_finset_fin_le I
  rw [← one_le_dimTop_iff]
  exact ⟨fun h => h.ge, this.antisymm⟩

theorem dimTop_eq_zero_iff {S : Set (Fin 1 → M)} : dimTop S = 0 ↔ S.Nonempty ∧ ¬ HasBox S := by
  rw [le_antisymm_iff, ← Nat.WithBot.lt_one_iff_le_zero, ← not_le, one_le_dimTop_iff,
    zero_le_dimTop_iff, and_comm]

theorem hasBox_one_iff {S : Set M} :
    HasBox {y : Fin 1 → M | y 0 ∈ S} ↔ (interior S).Nonempty := by
  rw [interior_nonempty_iff]
  exact ⟨fun ⟨a, b, hab, h⟩ => ⟨a 0, b 0, hab 0, fun t hu hv => h (fun _ => t) (by simp [hu, hv])⟩,
    fun ⟨u, v, huv, h⟩ => ⟨fun _ => u, fun _ => v, fun _ => huv, fun y hy =>
      h _ (hy 0).1 (hy 0).2⟩⟩

theorem mem_fiberDimEq_one {X : Set (Fin (n + 1) → M)} {a : Fin n → M} :
    a ∈ fiberDimEq dimTop X 1 ↔
      (interior {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X}).Nonempty := by
  have : dimTop (fiber X a) = ((1 : ℕ) : WithBot ℕ) ↔ _ :=
    dimTop_eq_one_iff.trans (hasBox_one_iff (S := {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X}))
  rw [fiberDimEq, mem_ofPred_eq, this, and_iff_right_iff_imp]
  rintro ⟨t, ht⟩
  have ht' := interior_subset ht
  exact ⟨_, ht', Fin.init_snoc (α := fun _ => M) _ _⟩

theorem mem_fiberDimEq_zero {X : Set (Fin (n + 1) → M)} {a : Fin n → M} :
    a ∈ fiberDimEq dimTop X 0 ↔ (∃ t, (Fin.snoc a t : Fin (n + 1) → M) ∈ X) ∧
      interior {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X} = ∅ := by
  have : dimTop (fiber X a) = ((0 : ℕ) : WithBot ℕ) ↔ _ := dimTop_eq_zero_iff
  rw [fiberDimEq, mem_ofPred_eq, this, ← not_nonempty_iff_eq_empty,
    ← hasBox_one_iff (S := {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X}), ← and_assoc]
  refine and_congr_left fun _ => ⟨fun ⟨_, y, hy⟩ => ⟨y 0, hy⟩, fun ⟨t, ht⟩ => ?_⟩
  exact ⟨⟨_, ht, Fin.init_snoc (α := fun _ => M) _ _⟩, fun _ => t, ht⟩

theorem isDefinableSet_fiberDimEq {L : Language} [L.IsOrdered] [L.Structure M]
    [L.OrderedStructure M] {X : Set (Fin (n + 1) → M)} (hX : L.IsDefinableSet M X) {i : ℕ}
    (hi : i ≤ 1) : L.IsDefinableSet M (fiberDimEq dimTop X i) := by
  have hi' : i = 0 ∨ i = 1 := by omega
  unfold IsDefinableSet
  obtain rfl | rfl := hi'
  · simp only [mem_fiberDimEq_zero]
    fun_prop (disch := assumption)
  · simp only [mem_fiberDimEq_one]
    fun_prop (disch := assumption)

/-! ### Permutations of the coordinates -/

/-- To compare two elements of `ℕ ∪ {-∞}`, it suffices to compare them with natural numbers. -/
theorem le_of_forall_coe_le {a b : WithBot ℕ}
    (h : ∀ d : ℕ, (d : WithBot ℕ) ≤ a → (d : WithBot ℕ) ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | coe a => exact h a le_rfl

theorem eq_of_forall_coe_le_iff {a b : WithBot ℕ}
    (h : ∀ d : ℕ, (d : WithBot ℕ) ≤ a ↔ (d : WithBot ℕ) ≤ b) : a = b :=
  (le_of_forall_coe_le fun d => (h d).1).antisymm (le_of_forall_coe_le fun d => (h d).2)

private theorem dimTop_image_perm_le (X : Set (Fin n → M)) (σ : Equiv.Perm (Fin n)) :
    dimTop ((fun x => x ∘ σ) '' X) ≤ dimTop X := by
  refine le_of_forall_coe_le fun d hd => ?_
  obtain ⟨I, hI, a, b, hab, h⟩ := le_dimTop_iff.1 hd
  refine le_dimTop_iff.2 ⟨I.map σ.toEmbedding, by rwa [Finset.card_map], a ∘ σ.symm, b ∘ σ.symm,
    fun i => hab _, fun y hy => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := h (y ∘ σ) fun i => by simpa using hy (σ i)
  refine ⟨x, hx, fun i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  exact hxy j hj

/-- The topological dimension does not change under permutations of the coordinates. -/
theorem dimTop_image_perm (X : Set (Fin n → M)) (σ : Equiv.Perm (Fin n)) :
    dimTop ((fun x => x ∘ σ) '' X) = dimTop X := by
  refine (dimTop_image_perm_le X σ).antisymm ?_
  have := dimTop_image_perm_le ((fun x => x ∘ σ) '' X) σ⁻¹
  rwa [image_image, show (fun x : Fin n → M => (x ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin n))) = id by
    ext; simp, image_id] at this

end Cylinder

/-! ### Cylinders over sets of `(n + 1)`-tuples -/

section Lift

variable {M : Type*} {n : ℕ} {Z : Set (Fin (n + 1) → M)} {I : Finset (Fin n)}

/-- A set of coordinates of `n`-tuples, regarded as a set of coordinates of `(n + 1)`-tuples. -/
def lift (I : Finset (Fin n)) : Finset (Fin (n + 1)) := I.map Fin.castSuccEmb

theorem card_lift : (lift I).card = I.card := Finset.card_map _

theorem card_insert_lift : (insert (Fin.last n) (lift I)).card = I.card + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [lift, Fin.castSucc_ne_last]), card_lift]

/-- A set of coordinates of `(n + 1)`-tuples contains the last coordinate or not. -/
theorem exists_eq_lift (J : Finset (Fin (n + 1))) :
    ∃ I : Finset (Fin n), J = lift I ∨ J = insert (Fin.last n) (lift I) := by
  classical
  refine ⟨Finset.univ.filter fun i => i.castSucc ∈ J, ?_⟩
  by_cases h : Fin.last n ∈ J
  · refine .inr (Finset.ext (Fin.lastCases (by simp [h]) fun i => ?_))
    simp [lift, Fin.castSucc_ne_last]
  · refine .inl (Finset.ext (Fin.lastCases (by simp [lift, h, Fin.castSucc_ne_last]) fun i => ?_))
    simp [lift]

theorem snoc_mem_cyl_lift {z : Fin n → M} {t : M} :
    (Fin.snoc z t : Fin (n + 1) → M) ∈ cyl (lift I) Z ↔ z ∈ cyl I (Fin.init '' Z) := by
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨_, mem_image_of_mem _ hx, fun i hi => ?_⟩
    simpa [Fin.init] using hxz _ (Finset.mem_map_of_mem _ hi)
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxz⟩
    refine ⟨x, hx, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    simpa [Fin.init] using hxz j hj

theorem snoc_mem_cyl_insert_lift {z : Fin n → M} {t : M} :
    (Fin.snoc z t : Fin (n + 1) → M) ∈ cyl (insert (Fin.last n) (lift I)) Z ↔
      ∃ a : Fin n → M, (∀ i ∈ I, a i = z i) ∧ (Fin.snoc a t : Fin (n + 1) → M) ∈ Z := by
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨Fin.init x, fun i hi => ?_, ?_⟩
    · simpa [Fin.init] using hxz _ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))
    · have ht := hxz _ (Finset.mem_insert_self _ _)
      rw [Fin.snoc_last] at ht
      rwa [← ht, Fin.snoc_init_self]
  · rintro ⟨a, ha, hZ⟩
    refine ⟨_, hZ, fun i hi => ?_⟩
    obtain rfl | hi := Finset.mem_insert.1 hi
    · simp
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      simpa using ha j hj

theorem hasBox_cyl_lift_iff [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M] [Nonempty M] :
    HasBox (cyl (lift I) Z) ↔ HasBox (cyl I (Fin.init '' Z)) := by
  simp only [hasBox_iff_exists_interval, snoc_mem_cyl_lift]
  refine ⟨fun ⟨u, v, huv, h⟩ => h.mono fun z hz => ?_, fun h => ?_⟩
  · obtain ⟨t, hu, hv⟩ := exists_between huv
    exact hz t hu hv
  · obtain ⟨u⟩ := ‹Nonempty M›
    obtain ⟨v, huv⟩ := exists_gt u
    exact ⟨u, v, huv, h.mono fun z hz t _ _ => hz⟩

end Lift

/-! ### The dimension of a set and the dimension of its projection -/

section Projection

variable {L : Language} [L.IsOrdered] {M : Type*} [LinearOrder M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [AddGroup M] [AddLeftMono M] [AddRightMono M] {n : ℕ}

/-- If a union of finitely many definable sets contains a box, then so does one of them. -/
theorem Tame.exists_hasBox_of_iUnion (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {ι : Type*} [Finite ι]
    {X : ι → Set (Fin n → M)} (hX : ∀ i, L.IsDefinableSet M (X i)) (hb : HasBox (⋃ i, X i)) :
    ∃ i, HasBox (X i) := by
  classical
  have := Fintype.ofFinite ι
  have key (s : Finset ι) : HasBox (⋃ i ∈ s, X i) → ∃ i, HasBox (X i) := by
    induction s using Finset.induction with
    | empty => simpa using fun h => (not_nonempty_empty (HasBox.nonempty h)).elim
    | insert i s _ ih =>
      intro hs
      rw [Finset.set_biUnion_insert] at hs
      refine (h.hasBox_union hadd (hX i) ?_ hs).elim (fun hi => ⟨i, hi⟩) ih
      unfold IsDefinableSet
      simp only [mem_iUnion, exists_prop]
      fun_prop (disch := exact hX _)
  exact key Finset.univ (by simpa using hb)

/-- Let `Z` be a definable set of `(n + 1)`-tuples such that its fibres over `M ^ n` do not contain
an interval, and let `I` be a set of coordinates of `n`-tuples. If the projection of `Z` to the
last coordinate and the coordinates in `I` has nonempty interior, then there is a coordinate `k`
outside of `I` such that the projection of `Z` to the coordinates in `I` and `k` has nonempty
interior. -/
theorem Tame.exists_hasBox_cyl_insert (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {Z : Set (Fin (n + 1) → M)}
    (hZ : L.IsDefinableSet M Z)
    (hZ' : ∀ a : Fin n → M, interior {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ Z} = ∅)
    {I : Finset (Fin n)} (hI : HasBox (cyl (insert (Fin.last n) (lift I)) Z)) :
    ∃ k ∉ I, HasBox (cyl (insert k I) (Fin.init '' Z)) := by
  simp only [h.hasBox_iff hadd (isDefinableSet_cyl hZ _), snoc_mem_cyl_insert_lift] at hI
  -- the set of all `k`-th coordinates of the points in the projection of `Z` that agree with `z`
  -- in the coordinates from `I`
  let G (k : Fin n) (z : Fin n → M) : Set M :=
    {t | ∃ a : Fin n → M, a k = t ∧ (∀ i ∈ I, a i = z i) ∧
      ∃ s, (Fin.snoc a s : Fin (n + 1) → M) ∈ Z}
  have hG (k : Fin n) : L.DefinableMap M (G k) := by fun_prop (disch := assumption)
  have hsub : {z : Fin n → M | (interior {t | ∃ a : Fin n → M, (∀ i ∈ I, a i = z i) ∧
      (Fin.snoc a t : Fin (n + 1) → M) ∈ Z}).Nonempty} ⊆
        ⋃ k, {z | (interior (G k z)).Nonempty} := by
    intro z hz
    by_contra hz'
    simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_nonempty_iff_eq_empty] at hz'
    have := h.interior_iUnion_tuple
      (R := fun a => {t | (∀ i ∈ I, a i = z i) ∧ (Fin.snoc a t : Fin (n + 1) → M) ∈ Z})
      (by fun_prop (disch := assumption))
      (fun a => subset_empty_iff.1 (hZ' a ▸ interior_mono fun t ht => ht.2))
      (fun k => subset_empty_iff.1 (hz' k ▸ interior_mono fun t ⟨a, hat, s, hs⟩ =>
        ⟨a, hat, hs.1, s, hs.2⟩))
    rw [← ofPred_exists] at this
    exact hz.ne_empty this
  obtain ⟨k, hk⟩ := h.exists_hasBox_of_iUnion hadd (fun k => by
    unfold IsDefinableSet
    have := hG k
    simp only [mem_ofPred_eq]
    fun_prop) (hI.mono hsub)
  obtain ⟨u, v, huv, a, b, hab, hk'⟩ := h.exists_hasBox_forall_mem hadd (hG k) hk
  refine ⟨k, fun hkI => ?_, ?_⟩
  · -- if `k` belongs to `I`, then `G k z` has at most one element
    choose z hz using fun i => exists_between (hab i)
    obtain ⟨s, hus, hsv⟩ := exists_between huv
    obtain ⟨t, hst, htv⟩ := exists_between hsv
    obtain ⟨a₁, h₁, h₁', -⟩ := hk' z hz s hus hsv
    obtain ⟨a₂, h₂, h₂', -⟩ := hk' z hz t (hus.trans hst) htv
    exact hst.ne (h₁.symm.trans ((h₁' k hkI).trans ((h₂' k hkI).symm.trans h₂)))
  · -- we replace the `k`-th side of the box by the interval from `u` to `v`
    obtain ⟨m, hm⟩ := exists_between (hab k)
    refine ⟨Function.update a k u, Function.update b k v, fun i => ?_, fun y hy => ?_⟩
    · obtain rfl | hi := eq_or_ne i k
      · simpa
      · simpa [hi] using hab i
    · have hyk := hy k
      simp only [Function.update_self] at hyk
      obtain ⟨a₀, h₀, h₀', s, hs⟩ := hk' (Function.update y k m) (fun i => by
        obtain rfl | hi := eq_or_ne i k
        · simpa
        · simpa [hi] using hy i) (y k) hyk.1 hyk.2
      refine ⟨a₀, ⟨_, hs, Fin.init_snoc (α := fun _ => M) _ _⟩, fun i hi => ?_⟩
      obtain rfl | hik := eq_or_ne i k
      · exact h₀
      · simpa [hik] using h₀' i (Finset.mem_of_mem_insert_of_ne hi hik)

/-- If the fibres of `Z` over `M ^ n` do not contain an interval, then `Z` has the same dimension as
its projection to `M ^ n`. -/
theorem Tame.dimTop_image_init (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {Z : Set (Fin (n + 1) → M)}
    (hZ : L.IsDefinableSet M Z)
    (hZ' : ∀ a : Fin n → M, interior {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ Z} = ∅) :
    dimTop Z = dimTop (Fin.init '' Z : Set (Fin n → M)) := by
  refine eq_of_forall_coe_le_iff fun d => ?_
  rw [le_dimTop_iff, le_dimTop_iff]
  constructor
  · rintro ⟨J, hd, hJ⟩
    obtain ⟨I, rfl | rfl⟩ := exists_eq_lift J
    · exact ⟨I, by rwa [card_lift] at hd, hasBox_cyl_lift_iff.1 hJ⟩
    · obtain ⟨k, hk, hk'⟩ := h.exists_hasBox_cyl_insert hadd hZ hZ' hJ
      exact ⟨_, by rwa [Finset.card_insert_of_notMem hk, ← card_insert_lift], hk'⟩
  · rintro ⟨I, hd, hI⟩
    exact ⟨lift I, by rwa [card_lift], hasBox_cyl_lift_iff.2 hI⟩

/-- If all nonempty fibres of `Z` over `M ^ n` contain an interval, then the dimension of `Z` is
larger by `1` than the dimension of its projection to `M ^ n`. -/
theorem Tame.dimTop_image_init_add_one (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {Z : Set (Fin (n + 1) → M)}
    (hZ : L.IsDefinableSet M Z)
    (hZ' : ∀ z ∈ Z, (interior {t | (Fin.snoc (Fin.init z) t : Fin (n + 1) → M) ∈ Z}).Nonempty) :
    dimTop Z = dimTop (Fin.init '' Z : Set (Fin n → M)) + 1 := by
  refine eq_of_forall_coe_le_iff fun d => ?_
  cases d with
  | zero =>
    have (a : WithBot ℕ) : 0 ≤ a + 1 ↔ 0 ≤ a := by
      cases a with
      | bot => simp
      | coe a => exact iff_of_true (Nat.WithBot.coe_nonneg (n := a + 1)) Nat.WithBot.coe_nonneg
    rw [Nat.cast_zero, this, zero_le_dimTop_iff, zero_le_dimTop_iff, image_nonempty]
  | succ d =>
    rw [Nat.cast_succ, WithBot.add_le_add_iff_right WithBot.one_ne_bot, ← Nat.cast_succ,
      le_dimTop_iff, le_dimTop_iff]
    constructor
    · rintro ⟨J, hd, hJ⟩
      obtain ⟨I, rfl | rfl⟩ := exists_eq_lift J
      · exact ⟨I, by rw [card_lift] at hd; omega, hasBox_cyl_lift_iff.1 hJ⟩
      · refine ⟨I, by rw [card_insert_lift] at hd; omega, hasBox_cyl_lift_iff.1 (hJ.mono ?_)⟩
        rintro y ⟨x, hx, hxy⟩
        exact ⟨x, hx, fun i hi => hxy i (Finset.mem_insert_of_mem hi)⟩
    · rintro ⟨I, hd, hI⟩
      refine ⟨insert (Fin.last n) (lift I), by rw [card_insert_lift]; omega, ?_⟩
      simp only [h.hasBox_iff hadd (isDefinableSet_cyl hZ _), snoc_mem_cyl_insert_lift]
      refine hI.mono ?_
      rintro y ⟨_, ⟨z, hz, rfl⟩, hzy⟩
      exact (hZ' z hz).mono (interior_mono fun t ht => ⟨_, hzy, ht⟩)

/-! ### The result -/

/-- The dimension of a union is the maximum of the dimensions. -/
theorem Tame.dimTop_union (h : Tame L M) (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2)
    {X Y : Set (Fin n → M)} (hX : L.IsDefinableSet M X) (hY : L.IsDefinableSet M Y) :
    dimTop (X ∪ Y) = max (dimTop X) (dimTop Y) := by
  refine eq_of_forall_coe_le_iff fun d => ?_
  rw [le_max_iff, le_dimTop_iff, le_dimTop_iff, le_dimTop_iff]
  constructor
  · rintro ⟨I, hd, hI⟩
    rw [cyl_union] at hI
    exact (h.hasBox_union hadd (isDefinableSet_cyl hX I) (isDefinableSet_cyl hY I) hI).imp
      (fun hI => ⟨I, hd, hI⟩) fun hI => ⟨I, hd, hI⟩
  · rintro (⟨I, hd, hI⟩ | ⟨I, hd, hI⟩)
    · exact ⟨I, hd, hI.mono (cyl_union ▸ subset_union_left)⟩
    · exact ⟨I, hd, hI.mono (cyl_union ▸ subset_union_right)⟩

/-- **The topological dimension is a dimension function** on a tame structure that expands an
ordered group. -/
theorem Tame.isDimensionFunction (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) :
    IsDimensionFunction L M (dimTop (M := M)) where
  empty n := dimTop_eq_bot_iff.2 rfl
  univ := by
    obtain ⟨v, hv⟩ := exists_gt (0 : M)
    exact dimTop_eq_one_iff.2 ⟨fun _ => 0, fun _ => v, fun _ => hv, fun _ _ => trivial⟩
  singleton a := by
    refine dimTop_eq_zero_iff.2 ⟨singleton_nonempty a, ?_⟩
    rintro ⟨u, v, huv, hu⟩
    obtain ⟨s, hus, hsv⟩ := exists_between (huv 0)
    obtain ⟨t, hst, htv⟩ := exists_between hsv
    have h₁ := hu (fun _ => s) (by simp [hus, hsv])
    have h₂ := hu (fun _ => t) (by simp [hus.trans hst, htv])
    exact hst.ne (congrFun (h₁.trans h₂.symm) 0)
  union hX hY := h.dimTop_union hadd (isDefinableSet_iff_definable.2 hX)
    (isDefinableSet_iff_definable.2 hY)
  perm _ σ := dimTop_image_perm _ σ
  definable_fiberDimEq hX _ hi := isDefinableSet_iff_definable.1
    (isDefinableSet_fiberDimEq (isDefinableSet_iff_definable.2 hX) hi)
  fiber {n X} hX i hi := by
    have hX := isDefinableSet_iff_definable.2 hX
    have hA := isDefinableSet_fiberDimEq hX hi
    have hZ : L.IsDefinableSet M (X ∩ Fin.init ⁻¹' fiberDimEq dimTop X i) := by
      unfold IsDefinableSet at hA ⊢
      simp only [mem_inter_iff, mem_preimage]
      fun_prop (disch := assumption)
    have himg : Fin.init '' (X ∩ Fin.init ⁻¹' fiberDimEq dimTop X i) = fiberDimEq dimTop X i := by
      rw [image_inter_preimage]
      exact inter_eq_right.2 fun a ha => ha.1
    have hfib {a : Fin n → M} (ha : a ∈ fiberDimEq dimTop X i) :
        {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X ∩ Fin.init ⁻¹' fiberDimEq dimTop X i} =
          {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X} := by
      simp only [mem_inter_iff, mem_preimage, Fin.init_snoc, ha, and_true]
    have hi' : i = 0 ∨ i = 1 := by omega
    obtain rfl | rfl := hi'
    · rw [h.dimTop_image_init hadd hZ, himg, Nat.cast_zero, add_zero]
      intro a
      by_cases ha : a ∈ fiberDimEq dimTop X 0
      · rw [hfib ha]
        exact (mem_fiberDimEq_zero.1 ha).2
      · simp only [mem_inter_iff, mem_preimage, Fin.init_snoc, ha, and_false, ofPred_false,
          interior_empty]
    · rw [h.dimTop_image_init_add_one hadd hZ, himg, Nat.cast_one]
      intro z hz
      rw [hfib hz.2]
      exact mem_fiberDimEq_one.1 hz.2

end Projection

end P0080
