module

public import Formalized.P0080.Chain

/-!
# Boxes in higher dimensions

Let `M` be a tame structure (`P0080.Tame`) that expands an ordered group. We show, for all `n`, that
the definable subsets of `M ^ n` have the following properties. A box is a product of `n` nonempty
open intervals.

* `P0080.Tame.hasBox_union`: if the union of two definable sets contains a box, then one of the two
  sets contains a box.
* `P0080.Tame.exists_hasBox_of_chain`: if the union of a definable chain of sets contains a box,
  then a member of the chain contains a box. Here the chain is indexed by the elements of `M`.
* `P0080.Tame.exists_hasBox_forall_mem`: let `E x` be a definable family of subsets of `M` that is
  indexed by the points `x` of `M ^ n`, and suppose that `E x` contains an interval for all points
  `x` of a box. Then there are some box and one interval that is contained in `E x` for all points
  `x` of this box.
* `P0080.Tame.hasBox_iff`: a definable subset of `M ^ (n + 1)` contains a box if and only if its
  fibre over `a` contains an interval for all points `a` of a box in `M ^ n`.

The proof is by induction on `n`. The first two statements for `n` imply the third one for `n`
(`P0080.BoxUnion.exists_hasBox_forall_mem`), and the three statements for `n` imply the first two
for `n + 1` (`P0080.BoxUnion.succ`). The step from `n` to `n + 1` uses the first two statements for
sets in one variable, `P0080.Tame.interior_union_eq_empty` and
`P0080.Tame.interior_iUnion_of_chain`.
-/

@[expose] public section

open Set

namespace P0080

open FirstOrder FirstOrder.Language

/-! ### Elementary properties of boxes -/

section Order

variable {M : Type*} [LinearOrder M] {n : ℕ}

/-- A box is not empty. -/
theorem HasBox.nonempty [DenselyOrdered M] {X : Set (Fin n → M)} (hX : HasBox X) :
    X.Nonempty := by
  obtain ⟨a, b, hab, hX⟩ := hX
  choose x hx using fun i => exists_between (hab i)
  exact ⟨x, hX x hx⟩

/-- The space of `0`-tuples has only one point, and this point is a box. -/
theorem hasBox_zero_iff {X : Set (Fin 0 → M)} : HasBox X ↔ X.Nonempty :=
  ⟨fun ⟨a, _, _, h⟩ => ⟨a, h a fun i => i.elim0⟩, fun ⟨x, hx⟩ =>
    ⟨x, x, fun i => i.elim0, fun y _ => by rwa [Subsingleton.elim y x]⟩⟩

/-- A box in `M ^ (n + 1)` is the product of a box in `M ^ n` and an interval. -/
theorem hasBox_iff_exists_interval {X : Set (Fin (n + 1) → M)} : HasBox X ↔ ∃ u v, u < v ∧
    HasBox {a : Fin n → M | ∀ t, u < t → t < v → (Fin.snoc a t : Fin (n + 1) → M) ∈ X} := by
  constructor
  · rintro ⟨a, b, hab, hX⟩
    refine ⟨a (Fin.last n), b (Fin.last n), hab _, Fin.init a, Fin.init b, fun i => hab _,
      fun x hx t hu hv => hX _ (Fin.lastCases ?_ fun i => ?_)⟩
    · simpa using ⟨hu, hv⟩
    · simpa [Fin.init] using hx i
  · rintro ⟨u, v, huv, a, b, hab, hX⟩
    refine ⟨Fin.snoc a u, Fin.snoc b v, Fin.lastCases (by simpa) fun i => by simpa using hab i,
      fun x hx => ?_⟩
    have h₁ := hx (Fin.last n)
    simp only [Fin.snoc_last] at h₁
    have := hX (Fin.init x) (fun i => by simpa [Fin.init] using hx i.castSucc) (x (Fin.last n))
      h₁.1 h₁.2
    rwa [Fin.snoc_init_self] at this

end Order

section Tame

variable {L : Language} {M : Type*} [L.Structure M] [LinearOrder M] [TopologicalSpace M]
  [OrderTopology M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] {n : ℕ}

/-! ### The induction -/

variable (L M n) in
/-- The two statements about definable sets of `n`-tuples that we prove by induction on `n`: if the
union of two definable sets contains a box, then one of them contains a box, and if the union of a
definable chain contains a box, then a member of the chain contains a box. The chains are indexed by
the elements of `M`. -/
structure BoxUnion : Prop where
  union {X Y : Set (Fin n → M)} (hX : L.IsDefinableSet M X) (hY : L.IsDefinableSet M Y)
    (hXY : HasBox (X ∪ Y)) : HasBox X ∨ HasBox Y
  chain {X : M → Set (Fin n → M)} (hX : L.DefinableMap M X) (hc : ∀ s t, X s ⊆ X t ∨ X t ⊆ X s)
    (hX' : HasBox (⋃ t, X t)) : ∃ t, HasBox (X t)

variable [L.IsOrdered] [L.OrderedStructure M] [AddGroup M] [AddLeftMono M] [AddRightMono M]

/-- **One interval for all points of a box.** Suppose that the two statements of `P0080.BoxUnion`
hold for `n`. If the sets `E x` form a definable family and contain an interval for all points `x`
of a box in `M ^ n`, then a single interval is contained in `E x` for all points `x` of some box. -/
theorem BoxUnion.exists_hasBox_forall_mem (hn : BoxUnion L M n) (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {E : (Fin n → M) → Set M}
    (hE : L.DefinableMap M E) (hE' : HasBox {x | (interior (E x)).Nonempty}) :
    ∃ u v, u < v ∧ HasBox {x | ∀ t, u < t → t < v → t ∈ E x} := by
  -- For all points `x` of some box, `E x` contains an interval of a fixed length `r`.
  obtain ⟨r, hr⟩ : ∃ r, HasBox {x | 0 < r ∧ ∃ c, ∀ t, c < t → t < c + r → t ∈ E x} := by
    refine hn.chain (by fun_prop) (fun s t => ?_) (hE'.mono fun x hx => ?_)
    · wlog hst : s ≤ t generalizing s t
      · exact (this t s (le_of_not_ge hst)).symm
      by_cases hs : 0 < s
      · exact .inr fun x ⟨_, c, hc⟩ => ⟨hs, c, fun t' h₁ h₂ => hc t' h₁ (h₂.trans_le (by gcongr))⟩
      · exact .inl fun x hx => absurd hx.1 hs
    · obtain ⟨a, b, hab, hx⟩ := interior_nonempty_iff.1 hx
      exact mem_iUnion.2 ⟨-a + b, by simpa using hab, a, by simpa using hx⟩
  have hr₀ : 0 < r := hr.nonempty.some_mem.1
  -- For all points `x` of some box, there is such an interval to the right of a fixed point `p`.
  obtain ⟨p, hp⟩ : ∃ p, HasBox {x | ∃ c, p < c ∧ ∀ t, c < t → t < c + r → t ∈ E x} := by
    refine hn.chain (by fun_prop) (fun s t => ?_) (hr.mono fun x hx => ?_)
    · wlog hst : s ≤ t generalizing s t
      · exact (this t s (le_of_not_ge hst)).symm
      · exact .inr fun x ⟨c, hc, hx⟩ => ⟨c, hst.trans_lt hc, hx⟩
    · obtain ⟨-, c, hc⟩ := hx
      obtain ⟨p, hp⟩ := exists_lt c
      exact mem_iUnion.2 ⟨p, c, hp, hc⟩
  -- The set `A t` consists of the points `x` for which such an interval starts between `p` and `t`.
  let A : M → Set (Fin n → M) :=
    fun t => {x | ∃ c, p < c ∧ c < t ∧ ∀ t', c < t' → t' < c + r → t' ∈ E x}
  have hA : L.DefinableMap M A := by fun_prop
  have hA' : Monotone A := fun s t hst x ⟨c, h₁, h₂, hx⟩ => ⟨c, h₁, h₂.trans_le hst, hx⟩
  obtain ⟨s, hs⟩ : ∃ s, HasBox (A s) := by
    refine hn.chain hA (fun s t => (le_total s t).imp (@hA' s t) (@hA' t s))
      (hp.mono fun x hx => ?_)
    obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨t, ht⟩ := exists_gt c
    exact mem_iUnion.2 ⟨t, c, hc, ht, hx⟩
  -- Let `τ` be the infimum of the points `t` for which `A t` contains a box.
  obtain ⟨τ, hτ⟩ := h.exists_isGLB (S := {t | HasBox (A t)})
    (show L.DefinableMap M fun t => HasBox (A t) by fun_prop) ⟨s, hs⟩ ⟨p, fun t ht => by
      obtain ⟨x, c, h₁, h₂, -⟩ := HasBox.nonempty ht
      exact (h₁.trans h₂).le⟩
  obtain ⟨t₁, h₁, h₁'⟩ := exists_between (lt_add_of_pos_right τ hr₀)
  obtain ⟨t₀, h₀, h₀'⟩ := exists_between (sub_right_lt_of_lt_add h₁')
  have ht₁ : HasBox (A t₁) := by
    obtain ⟨t, ht, -, htt⟩ := hτ.exists_between h₁
    exact HasBox.mono (hA' htt.le) ht
  have ht₀ : ¬ HasBox (A t₀) := fun H => (hτ.1 H).not_gt h₀'
  -- For the points `x` in the difference, the interval starts between `t₀` and `t₁`.
  have hd : HasBox (A t₁ \ A t₀) := by
    refine (hn.union (X := A t₀) (Y := A t₁ \ A t₀) ?_ ?_ (ht₁.mono (by simp))).resolve_left ht₀
    · unfold IsDefinableSet
      fun_prop
    · unfold IsDefinableSet
      simp only [mem_sdiff]
      fun_prop
  refine ⟨t₁, t₀ + r, lt_add_of_sub_right_lt h₀, hd.mono fun x hx t htu htv => ?_⟩
  obtain ⟨⟨c, hpc, hct, hc⟩, hx⟩ := hx
  have hc₀ : t₀ ≤ c := le_of_not_gt fun H => hx ⟨c, hpc, H, hc⟩
  exact hc t (hct.trans htu) (htv.trans_le (by gcongr))

/-- Suppose that the two statements of `P0080.BoxUnion` hold for `n`. Then a definable subset of
`M ^ (n + 1)` contains a box if and only if its fibre over `a` contains an interval for all points
`a` of a box in `M ^ n`. -/
theorem BoxUnion.hasBox_iff (hn : BoxUnion L M n) (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {X : Set (Fin (n + 1) → M)}
    (hX : L.IsDefinableSet M X) : HasBox X ↔
      HasBox {a : Fin n → M | (interior {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X}).Nonempty} := by
  refine ⟨fun H => ?_, fun H => hasBox_iff_exists_interval.2 ?_⟩
  · obtain ⟨u, v, huv, H⟩ := hasBox_iff_exists_interval.1 H
    exact H.mono fun a ha => interior_nonempty_iff.2 ⟨u, v, huv, ha⟩
  · exact hn.exists_hasBox_forall_mem h hadd (by fun_prop (disch := assumption)) H

/-- The step of the induction. -/
theorem BoxUnion.succ (hn : BoxUnion L M n) (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) : BoxUnion L M (n + 1) where
  union {X Y} hX hY hXY := by
    have hXY' : L.IsDefinableSet M (X ∪ Y) := hX.or hY
    rw [hn.hasBox_iff h hadd hX, hn.hasBox_iff h hadd hY]
    refine hn.union ?_ ?_ (((hn.hasBox_iff h hadd hXY').1 hXY).mono fun a ha => ?_)
    on_goal 3 =>
      by_contra H
      obtain ⟨H₁, H₂⟩ := not_or.1 H
      refine Set.Nonempty.ne_empty ha (h.interior_union_eq_empty
        (A := {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X})
        (B := {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ Y}) ?_ ?_
        (not_nonempty_iff_eq_empty.1 H₁) (not_nonempty_iff_eq_empty.1 H₂))
    all_goals
      unfold IsDefinableSet
      fun_prop (disch := assumption)
  chain {X} hX hc hX' := by
    have hXt t : L.IsDefinableSet M (X t) := by
      unfold IsDefinableSet
      fun_prop
    have hXU : L.IsDefinableSet M (⋃ t, X t) := by
      unfold IsDefinableSet
      fun_prop
    simp only [hn.hasBox_iff h hadd (hXt _)]
    refine hn.chain (by fun_prop) (fun s t => ?_)
      (((hn.hasBox_iff h hadd hXU).1 hX').mono fun a ha => ?_)
    · exact (hc s t).imp (fun H a ha => ha.mono (interior_mono fun _ ht => H ht))
        fun H a ha => ha.mono (interior_mono fun _ ht => H ht)
    · by_contra H
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_nonempty_iff_eq_empty] at H ha
      refine ha.ne_empty ?_
      simpa [ofPred_exists] using h.interior_iUnion_of_chain (by fun_prop)
        (fun s t => (hc s t).imp (fun H _ ht => H ht) fun H _ ht => H ht) H

/-- The two statements of `P0080.BoxUnion` hold for all `n`. -/
theorem Tame.boxUnion (h : Tame L M) (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) :
    ∀ n, BoxUnion L M n
  | 0 => by
    refine ⟨fun _ _ hXY => ?_, fun _ _ hX' => ?_⟩
    · simpa only [hasBox_zero_iff, union_nonempty] using hXY
    · simpa only [hasBox_zero_iff, nonempty_iUnion] using hX'
  | n + 1 => (h.boxUnion hadd n).succ h hadd

/-! ### The results -/

/-- If the union of two definable sets of `n`-tuples contains a box, then one of the two sets
contains a box. -/
theorem Tame.hasBox_union (h : Tame L M) (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2)
    {n : ℕ} {X Y : Set (Fin n → M)} (hX : L.IsDefinableSet M X) (hY : L.IsDefinableSet M Y)
    (hXY : HasBox (X ∪ Y)) : HasBox X ∨ HasBox Y :=
  (h.boxUnion hadd n).union hX hY hXY

/-- Let `X` be a definable chain of sets of `n`-tuples that is indexed by the elements of `M`. If
the union of the chain contains a box, then a member of the chain contains a box. -/
theorem Tame.exists_hasBox_of_chain (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {n : ℕ} {X : M → Set (Fin n → M)}
    (hX : L.DefinableMap M X) (hc : ∀ s t, X s ⊆ X t ∨ X t ⊆ X s) (hX' : HasBox (⋃ t, X t)) :
    ∃ t, HasBox (X t) :=
  (h.boxUnion hadd n).chain hX hc hX'

/-- Let `E x` be a definable family of subsets of `M`. If `E x` contains an interval for all points
`x` of a box, then a single interval is contained in `E x` for all points `x` of some box. -/
theorem Tame.exists_hasBox_forall_mem (h : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {n : ℕ} {E : (Fin n → M) → Set M}
    (hE : L.DefinableMap M E) (hE' : HasBox {x | (interior (E x)).Nonempty}) :
    ∃ u v, u < v ∧ HasBox {x | ∀ t, u < t → t < v → t ∈ E x} :=
  (h.boxUnion hadd n).exists_hasBox_forall_mem h hadd hE hE'

/-- A definable subset of `M ^ (n + 1)` contains a box if and only if its fibre over `a` contains an
interval for all points `a` of a box in `M ^ n`. -/
theorem Tame.hasBox_iff (h : Tame L M) (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {n : ℕ}
    {X : Set (Fin (n + 1) → M)} (hX : L.IsDefinableSet M X) : HasBox X ↔
      HasBox {a : Fin n → M | (interior {t | (Fin.snoc a t : Fin (n + 1) → M) ∈ X}).Nonempty} :=
  (h.boxUnion hadd n).hasBox_iff h hadd hX

end Tame

end P0080
