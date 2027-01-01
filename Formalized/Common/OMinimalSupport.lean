module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.MonotoneContinuity
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Topology.Order.NeighborhoodBasis
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite

/-!
# Elementary lemmas on orders, graphs and bands for o-minimal structures

The files on cells and dimension in `Formalized.Vendor.TauCeti.ModelTheory.OMinimal` use some
elementary facts that are not in the libraries used here. They are proved in this file.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

/-- A set in a linear order has at least `k + 1` elements if and only if it has an element `t` such
that at least `k` elements of the set are larger than `t`. -/
theorem _root_.Set.natCast_add_one_le_encard_iff_exists_mem {α : Type*} [LinearOrder α] {s : Set α}
    {k : ℕ} : ((k + 1 : ℕ) : ℕ∞) ≤ s.encard ↔ ∃ t ∈ s, (k : ℕ∞) ≤ (s ∩ Ioi t).encard := by
  constructor
  · intro h
    obtain ⟨u, hus, hu⟩ := exists_subset_encard_eq h
    have hfin : u.Finite := finite_of_encard_eq_coe hu
    have hne : u.Nonempty := by
      rw [← encard_ne_zero, hu]
      exact_mod_cast k.succ_ne_zero
    obtain ⟨t, ht, hmin⟩ := exists_min_image u id hfin hne
    refine ⟨t, hus ht, ?_⟩
    have h₁ : (u \ {t}).encard = k := by
      have h₂ := encard_sdiff_singleton_add_one ht
      rw [hu, Nat.cast_add, Nat.cast_one] at h₂
      exact WithTop.add_right_cancel ENat.one_ne_top h₂
    rw [← h₁]
    refine encard_le_encard fun x hx => ⟨hus hx.1, ?_⟩
    exact lt_of_le_of_ne (hmin x hx.1) fun h => hx.2 h.symm
  · rintro ⟨t, ht, h⟩
    have h₁ : t ∉ s ∩ Ioi t := fun h => lt_irrefl t h.2
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (s ∩ Ioi t).encard + 1 := by gcongr
      _ = (insert t (s ∩ Ioi t)).encard := (encard_insert_of_notMem h₁).symm
      _ ≤ s.encard := encard_le_encard (insert_subset ht inter_subset_left)

/-- If an algebra of sets contains the sets `{x | f x = a}`, `{x | a < f x}` and `{x | f x < a}` for
all `a`, then it contains the preimages under `f` of the finite unions of points and open
intervals. -/
theorem _root_.MeasureTheory.IsSetAlgebra.setOf_mem_or_exists_lt_lt_mem {α R : Type*} [LT R]
    {𝒜 : Set (Set α)} (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {f : α → R}
    (heq : ∀ a, {x | f x = a} ∈ 𝒜) (hgt : ∀ a, {x | a < f x} ∈ 𝒜) (hlt : ∀ a, {x | f x < a} ∈ 𝒜)
    (F : Finset R) (J : Finset (WithBot R × WithTop R)) :
    {x | f x ∈ F ∨ ∃ p ∈ J, p.1 < (f x : WithBot R) ∧ (f x : WithTop R) < p.2} ∈ 𝒜 := by
  have h₁ : (⋃ a ∈ F, {x | f x = a}) ∈ 𝒜 := h𝒜.biUnion_mem F fun a _ => heq a
  have h₂ : (⋃ p ∈ J, ({x | p.1 < (f x : WithBot R)} ∩ {x | (f x : WithTop R) < p.2})) ∈ 𝒜 := by
    refine h𝒜.biUnion_mem J fun p _ => h𝒜.inter_mem ?_ ?_
    · obtain ⟨a, b⟩ := p
      induction a using WithBot.recBotCoe with
      | bot => simpa using h𝒜.univ_mem
      | coe a => simpa using hgt a
    · obtain ⟨a, b⟩ := p
      induction b using WithTop.recTopCoe with
      | top => simpa using h𝒜.univ_mem
      | coe b => simpa using hlt b
  convert h𝒜.union_mem h₁ h₂ using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, exists_prop, exists_eq_right']

/-- The boxes with optional bounds around a point of a finite product of order topologies form a
basis of its neighbourhoods. -/
theorem nhds_basis_orderBox {ι R : Type*} [Finite ι] [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] (x : ι → R) :
    (𝓝 x).HasBasis (fun _ : ι → R × R => True) (orderBox x) := by
  have hb := Filter.HasBasis.iInf_of_finite fun i : ι =>
    (nhds_basis_Ioo_imp (x i)).comap (fun y : ι → R => y i)
  rw [← Filter.pi, ← nhds_pi] at hb
  refine hb.to_hasBasis (fun p _ => ⟨p, trivial, fun y hy => ?_⟩)
    fun p _ => ⟨p, fun _ => trivial, fun y hy => ?_⟩
  · exact mem_iInter.2 fun i => mem_orderBox.1 hy i
  · exact mem_orderBox.2 fun i => mem_iInter.1 hy i

/-- Exchanging the two blocks of a tuple. -/
theorem _root_.Fin.append_comp_finAddFlip {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    Fin.append x y ∘ finAddFlip = Fin.append y x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-! ### Neighbourhoods in a linear order -/

section Order

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]

/-- A point has an order-connected neighbourhood that contains no other point of a given finite
set. -/
theorem _root_.Set.Finite.exists_ordConnected_mem_nhds {F : Set R} (hF : F.Finite) (x : R) :
    ∃ N ∈ 𝓝 x, N.OrdConnected ∧ N ∩ F ⊆ {x} := by
  have h₁ : (F \ {x})ᶜ ∈ 𝓝 x :=
    (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨p, -, hp⟩ := (nhds_basis_Ioo_imp x).mem_iff.1 h₁
  refine ⟨{y | (p.1 < x → p.1 < y) ∧ (x < p.2 → y < p.2)},
    (nhds_basis_Ioo_imp x).mem_of_mem (i := p) trivial, ⟨fun a ha b hb c hc => ?_⟩, fun y hy => ?_⟩
  · exact ⟨fun h => (ha.1 h).trans_le hc.1, fun h => hc.2.trans_lt (hb.2 h)⟩
  · by_contra hyx
    exact hp hy.1 ⟨hy.2, hyx⟩

/-- A property that holds near `b` on the left holds at a point between `a` and `b`. -/
theorem _root_.Filter.Eventually.exists_mem_Ioo_left [DenselyOrdered R] {P : R → Prop} {a b : R}
    (h : ∀ᶠ y in 𝓝[<] b, P y) (hab : a < b) : ∃ t ∈ Ioo a b, P t := by
  have := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  obtain ⟨t, ht, ht'⟩ := (h.and (Ioo_mem_nhdsLT hab)).exists
  exact ⟨t, ht', ht⟩

/-- A property that holds near `a` on the right holds at a point between `a` and `b`. -/
theorem _root_.Filter.Eventually.exists_mem_Ioo_right [DenselyOrdered R] {P : R → Prop} {a b : R}
    (h : ∀ᶠ y in 𝓝[>] a, P y) (hab : a < b) : ∃ t ∈ Ioo a b, P t := by
  have := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
  obtain ⟨t, ht, ht'⟩ := (h.and (Ioo_mem_nhdsGT hab)).exists
  exact ⟨t, ht', ht⟩

end Order

/-- The trace of a set `A` on a set `I` that avoids the frontier of `A` is open and closed
in `I`. -/
theorem isClopen_preimage_val_of_disjoint_frontier {X : Type*} [TopologicalSpace X] {A I : Set X}
    (h : Disjoint (frontier A) I) : IsClopen (Subtype.val ⁻¹' A : Set I) := by
  have h₁ : (Subtype.val ⁻¹' A : Set I) = Subtype.val ⁻¹' interior A := by
    ext x
    refine ⟨fun hx => ?_, fun hx => interior_subset (s := A) hx⟩
    by_contra hx'
    exact disjoint_left.1 h ⟨subset_closure hx, hx'⟩ x.2
  have h₂ : (Subtype.val ⁻¹' A : Set I) = Subtype.val ⁻¹' closure A := by
    ext x
    refine ⟨fun hx => subset_closure hx, fun hx => ?_⟩
    by_contra hx'
    exact disjoint_left.1 h ⟨hx, fun h => hx' (interior_subset (s := A) h)⟩ x.2
  exact ⟨h₂ ▸ isClosed_closure.preimage continuous_subtypeVal,
    h₁ ▸ isOpen_interior.preimage continuous_subtypeVal⟩

/-- A strictly monotone function on a set `J` is discontinuous at only finitely many points of `J`
if `J` and its image have only finitely many points that are not interior points. -/
theorem _root_.StrictMonoOn.finite_setOf_not_continuousAt {R Y : Type*} [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    [DenselyOrdered Y] {f : R → Y} {J : Set R} (h : StrictMonoOn f J)
    (h₁ : (J \ interior J).Finite) (h₂ : (f '' J \ interior (f '' J)).Finite) :
    (J ∩ {x | ¬ ContinuousAt f x}).Finite := by
  have h₃ : (J ∩ f ⁻¹' (f '' J \ interior (f '' J))).Finite :=
    Finite.of_finite_image (h₂.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
      (h.injOn.mono inter_subset_left)
  refine (h₁.union h₃).subset fun x ⟨hx, hxc⟩ => ?_
  by_contra hx'
  simp only [mem_union, not_or, Set.mem_sdiff, not_and, not_not, mem_inter_iff, mem_preimage]
    at hx'
  exact hxc (h.continuousAt_of_image_mem_nhds (mem_interior_iff_mem_nhds.1 (hx'.1 hx))
    (mem_interior_iff_mem_nhds.1 (hx'.2 hx (mem_image_of_mem f hx))))

/-- A nonempty open set is not contained in a nowhere dense set. -/
theorem _root_.IsNowhereDense.exists_mem_notMem {X : Type*} [TopologicalSpace X] {N U : Set X}
    (hN : IsNowhereDense N) (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, x ∉ N := by
  by_contra! h
  obtain ⟨x, hx⟩ := hne
  have h₁ : x ∈ interior (closure N) := interior_maximal (fun y hy => subset_closure (h y hy)) hU hx
  rw [hN] at h₁
  exact h₁

/-! ### Frontiers and nowhere dense sets -/

section Frontier

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

/-- A point does not belong to the frontier of `s` if and only if near this point the condition
`x ∈ s` does not change. -/
theorem notMem_frontier_iff_eventually {a : X} :
    a ∉ frontier s ↔ ∀ᶠ x in 𝓝 a, (x ∈ s ↔ a ∈ s) := by
  by_cases ha : a ∈ s
  · rw [mem_frontier_iff_notMem_interior ha, not_not, mem_interior_iff_mem_nhds]
    simp only [ha, iff_true]
    exact Iff.rfl
  · rw [← frontier_compl, mem_frontier_iff_notMem_interior (mem_compl ha), not_not,
      mem_interior_iff_mem_nhds]
    simp only [ha, iff_false]
    exact Iff.rfl

/-- The frontier of an open set is nowhere dense. -/
theorem _root_.IsOpen.isNowhereDense_frontier (h : IsOpen s) : IsNowhereDense (frontier s) := by
  rw [IsNowhereDense, isClosed_frontier.closure_eq]
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨y, hy, hys⟩ := mem_closure_iff.1 (interior_subset hx).1 _ isOpen_interior hx
  have h₁ := (interior_subset hy).2
  rw [h.interior_eq] at h₁
  exact h₁ hys

/-- If the frontiers of two sets are nowhere dense, then the frontier of the union is nowhere
dense. -/
theorem _root_.IsNowhereDense.frontier_union (hs : IsNowhereDense (frontier s))
    (ht : IsNowhereDense (frontier t)) : IsNowhereDense (frontier (s ∪ t)) :=
  (hs.union ht).mono ((frontier_union_subset s t).trans
    (union_subset_union inter_subset_left inter_subset_right))

/-- If the frontier of a set is nowhere dense, then the set is nowhere dense if and only if its
interior is empty. -/
theorem _root_.IsNowhereDense.isNowhereDense_iff_of_frontier (h : IsNowhereDense (frontier s)) :
    IsNowhereDense s ↔ interior s = ∅ := by
  refine ⟨fun hs => ?_, fun hs => h.mono (?_ : s ⊆ frontier s)⟩
  · rw [IsNowhereDense] at hs
    exact subset_empty_iff.1 (hs ▸ interior_mono subset_closure)
  · exact fun x hx => ⟨subset_closure hx, by simp [hs]⟩

end Frontier

/-! ### Counting the points of a family of sets in a linear order -/

/-- Let `F x` be subsets of a dense linear order, and let `F a` be finite. Suppose that, for almost
all `t`, if no point of `F a` lies above `t`, then the same holds for `F x` for all `x` near `a`.
Suppose also that, for almost all `t` and `s`, if `F a` has exactly one point in `(t, s]`, then the
same holds for `F x` for all `x` near `a`. Then, for almost all `t`, the number of points of `F x`
above `t` is constant for `x` near `a`. -/
theorem eventually_encard_inter_Ioi_eq {X R : Type*} [LinearOrder R] [DenselyOrdered R]
    [NoMaxOrder R] {l : Filter X} {F : X → Set R} {a : X} (hfin : (F a).Finite)
    (h₀ : ∀ᶠ t in cofinite, F a ∩ Ioi t = ∅ → ∀ᶠ x in l, F x ∩ Ioi t = ∅)
    (h₁ : ∀ᶠ t in cofinite, ∀ᶠ s in cofinite, (F a ∩ Ioc t s).encard = 1 →
      ∀ᶠ x in l, (F x ∩ Ioc t s).encard = 1) :
    ∀ᶠ t in cofinite, ∀ᶠ x in l, (F x ∩ Ioi t).encard = (F a ∩ Ioi t).encard := by
  have key : ∀ (k : ℕ) (t : R), (F a ∩ Ioi t = ∅ → ∀ᶠ x in l, F x ∩ Ioi t = ∅) →
      (∀ᶠ s in cofinite, (F a ∩ Ioc t s).encard = 1 → ∀ᶠ x in l, (F x ∩ Ioc t s).encard = 1) →
      (F a ∩ Ioi t).ncard = k → ∀ᶠ x in l, (F x ∩ Ioi t).encard = (F a ∩ Ioi t).encard := by
    intro k
    induction k with
    | zero =>
      intro t ht _ hk
      have h : F a ∩ Ioi t = ∅ := (ncard_eq_zero (hfin.subset inter_subset_left)).1 hk
      filter_upwards [ht h] with x hx
      rw [hx, h]
    | succ k ih =>
      intro t ht ht' hk
      have hfin' : (F a ∩ Ioi t).Finite := hfin.subset inter_subset_left
      have hne : (F a ∩ Ioi t).Nonempty := by
        rw [← ncard_pos hfin', hk]
        exact k.succ_pos
      -- The least point `p` of `F a` above `t`, and a point `q` below the next one.
      obtain ⟨p, hp, hmin⟩ := exists_min_image _ id hfin' hne
      obtain ⟨q, hpq, hq⟩ : ∃ q, p < q ∧ ∀ r ∈ F a, p < r → q ≤ r := by
        by_cases h : (F a ∩ Ioi p).Nonempty
        · obtain ⟨q, hq, hmin'⟩ := exists_min_image _ id (hfin.subset inter_subset_left) h
          exact ⟨q, hq.2, fun r hr hpr => hmin' r ⟨hr, hpr⟩⟩
        · obtain ⟨q, hq⟩ := exists_gt p
          exact ⟨q, hq, fun r hr hpr => (h ⟨r, hr, hpr⟩).elim⟩
      obtain ⟨s, hs, hs'⟩ := (Ioo_infinite hpq).exists_notMem_finite
        (((eventually_cofinite.1 h₀).union (eventually_cofinite.1 h₁)).union
          (eventually_cofinite.1 ht'))
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hs'
      have h₂ (r : R) (hr : r ∈ F a) (hr' : t < r) : r = p ∨ s < r := by
        obtain h | h := (hmin r ⟨hr, hr'⟩ : p ≤ r).eq_or_lt
        · exact .inl h.symm
        · exact .inr (hs.2.trans_le (hq r hr h))
      have h₃ : F a ∩ Ioc t s = {p} := by
        ext r
        constructor
        · rintro ⟨hr, hr', hr''⟩
          exact (h₂ r hr hr').resolve_right hr''.not_gt
        · rintro rfl
          exact ⟨hp.1, hp.2, hs.1.le⟩
      have hts : t < s := lt_trans hp.2 hs.1
      have h₄ (x : X) : (F x ∩ Ioi t).encard =
          (F x ∩ Ioc t s).encard + (F x ∩ Ioi s).encard := by
        have hd : Disjoint (F x ∩ Ioc t s) (F x ∩ Ioi s) :=
          disjoint_left.2 fun r hr hr' => hr.2.2.not_gt hr'.2
        rw [← encard_union_eq hd, ← inter_union_distrib_left, Ioc_union_Ioi_eq_Ioi hts.le]
      have h₅ : (F a ∩ Ioi s).ncard = k := by
        have h := h₄ a
        rw [h₃, encard_singleton, ← hfin'.cast_ncard_eq,
          ← (hfin.subset inter_subset_left).cast_ncard_eq, hk] at h
        have h' : k + 1 = 1 + (F a ∩ Ioi s).ncard := by exact_mod_cast h
        omega
      filter_upwards [hs'.2 (by rw [h₃, encard_singleton]), ih s hs'.1.1 hs'.1.2 h₅] with x hx hx'
      rw [h₄ x, h₄ a, hx, hx', h₃, encard_singleton]
  filter_upwards [h₀, h₁] with t ht ht'
  exact key _ t ht ht' rfl

/-! ### Joint continuity -/

/-- A function `g t x` that is monotone in `t` is continuous at `(t₀, a)` if it is continuous in `t`
at `t₀` for `x = a`, and continuous in `x` at `a` for values of `t` arbitrarily near `t₀` on both
sides. -/
theorem continuousAt_uncurry_of_monotoneOn {R X Y : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] [TopologicalSpace X] [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {g : R → X → Y} {t₀ : R} {a : X} {I : Set R} (hI : I ∈ 𝓝 t₀)
    (hmono : ∀ᶠ x in 𝓝 a, MonotoneOn (fun t => g t x) I)
    (hc : ContinuousAt (fun t => g t a) t₀) (hlt : ∃ᶠ t in 𝓝[<] t₀, ContinuousAt (g t) a)
    (hgt : ∃ᶠ t in 𝓝[>] t₀, ContinuousAt (g t) a) : ContinuousAt (Function.uncurry g) (t₀, a) := by
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h₁ : ∀ᶠ t in 𝓝[<] t₀, y < g t a ∧ t ∈ I ∧ t < t₀ :=
      ((hc.eventually_const_lt hy).filter_mono nhdsWithin_le_nhds).and
        (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hI) self_mem_nhdsWithin)
    obtain ⟨t₁, h₂, h₃, h₄, h₅⟩ := (hlt.and_eventually h₁).exists
    rw [nhds_prod_eq]
    filter_upwards [((eventually_gt_nhds h₅).and hI).prod_mk
      ((h₂.eventually_const_lt h₃).and hmono)] with p hp
    exact hp.2.1.trans_le (hp.2.2 h₄ hp.1.2 (le_of_lt hp.1.1))
  · have h₁ : ∀ᶠ t in 𝓝[>] t₀, g t a < y ∧ t ∈ I ∧ t₀ < t :=
      ((hc.eventually_lt_const hy).filter_mono nhdsWithin_le_nhds).and
        (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hI) self_mem_nhdsWithin)
    obtain ⟨t₁, h₂, h₃, h₄, h₅⟩ := (hgt.and_eventually h₁).exists
    rw [nhds_prod_eq]
    filter_upwards [((eventually_lt_nhds h₅).and hI).prod_mk
      ((h₂.eventually_lt_const h₃).and hmono)] with p hp
    exact (hp.2.2 hp.1.2 h₄ (le_of_lt hp.1.1)).trans_lt hp.2.1

/-- The version of `continuousAt_uncurry_of_monotoneOn` for functions that are antitone in the first
variable. -/
theorem continuousAt_uncurry_of_antitoneOn {R X Y : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] [TopologicalSpace X] [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {g : R → X → Y} {t₀ : R} {a : X} {I : Set R} (hI : I ∈ 𝓝 t₀)
    (hmono : ∀ᶠ x in 𝓝 a, AntitoneOn (fun t => g t x) I)
    (hc : ContinuousAt (fun t => g t a) t₀) (hlt : ∃ᶠ t in 𝓝[<] t₀, ContinuousAt (g t) a)
    (hgt : ∃ᶠ t in 𝓝[>] t₀, ContinuousAt (g t) a) : ContinuousAt (Function.uncurry g) (t₀, a) :=
  continuousAt_uncurry_of_monotoneOn (Y := Yᵒᵈ) (g := g) hI hmono hc hlt hgt

/-! ### Finite families of functions and of sets -/

/-- Finitely many functions such that any two of them are ordered in the same way at every point can
be listed in increasing order. -/
theorem _root_.Set.Finite.exists_strictMono_range_eq_of_pairwise {X α : Type*} [LinearOrder α]
    {s : Set (X → α)} (hs : s.Finite)
    (h : s.Pairwise fun f g => (∀ x, f x < g x) ∨ ∀ x, g x < f x) :
    ∃ (k : ℕ) (θ : Fin k → X → α), range θ = s ∧ ∀ x, StrictMono fun i => θ i x := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX =>
    obtain rfl | ⟨f, hf⟩ := s.eq_empty_or_nonempty
    · exact ⟨0, Fin.elim0, by simp, fun x => (hX.false x).elim⟩
    · refine ⟨1, fun _ => f, ?_, fun x => (hX.false x).elim⟩
      ext g
      simp only [mem_range, exists_const]
      exact ⟨fun hg => hg ▸ hf, fun _ => Subsingleton.elim _ _⟩
  | inr hX =>
    obtain ⟨x₀⟩ := hX
    have hinj : InjOn (fun f : X → α => f x₀) s := fun f hf g hg hfg => by
      by_contra hne
      obtain h | h := h hf hg hne
      · exact (h x₀).ne hfg
      · exact (h x₀).ne' hfg
    let T : Finset α := hs.toFinset.image fun f => f x₀
    have hT (i : Fin T.card) : ∃ f ∈ s, f x₀ = T.orderEmbOfFin rfl i := by
      obtain ⟨f, hf, hf'⟩ := Finset.mem_image.1 (T.orderEmbOfFin_mem rfl i)
      exact ⟨f, hs.mem_toFinset.1 hf, hf'⟩
    choose θ hθ hθ' using hT
    refine ⟨T.card, θ, Subset.antisymm (range_subset_iff.2 hθ) fun f hf => ?_, fun x i j hij => ?_⟩
    · have h₁ : f x₀ ∈ range (T.orderEmbOfFin rfl) := by
        rw [T.range_orderEmbOfFin rfl]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hs.mem_toFinset.2 hf))
      obtain ⟨i, hi⟩ := h₁
      exact ⟨i, hinj (hθ i) hf ((hθ' i).trans hi)⟩
    · have h₁ : θ i x₀ < θ j x₀ := by
        rw [hθ', hθ']
        exact (T.orderEmbOfFin rfl).strictMono hij
      obtain h | h := h (hθ i) (hθ j) fun h => h₁.ne (congrFun h x₀)
      · exact h x
      · exact (h₁.asymm (h x₀)).elim

/-- If two families of sets refine each other, and the members of the first family are nonempty and
pairwise disjoint, then the first family is contained in the second. -/
theorem _root_.Set.PairwiseDisjoint.subset_of_forall_exists_le {α : Type*} {s t : Set (Set α)}
    (hs : s.PairwiseDisjoint id) (h₀ : ∅ ∉ s) (hst : ∀ E ∈ s, ∃ B ∈ t, E ⊆ B)
    (hts : ∀ B ∈ t, ∃ E ∈ s, B ⊆ E) : s ⊆ t := by
  intro E hE
  obtain ⟨B, hB, hEB⟩ := hst E hE
  obtain ⟨E', hE', hBE⟩ := hts B hB
  obtain ⟨x, hx⟩ : E.Nonempty := ne_empty_iff_nonempty.1 fun h => h₀ (h ▸ hE)
  obtain rfl := hs.elim_set hE hE' x hx (hBE (hEB hx))
  exact hEB.antisymm hBE ▸ hB

/-! ### Graphs and bands -/

section Band

variable {α : Type*} {n k : ℕ}

theorem sectionSet_eq_graph {X : Type*} (θ : Fin k → X → α) (i : Fin k) :
    sectionSet θ i = (θ i).graph := by
  ext z
  rw [mem_sectionSet]
  exact Iff.rfl

/-- A section of the restrictions of functions on `Rⁿ` to a set `C`, as a subset of `Rⁿ⁺¹`. -/
theorem image_cylinder_sectionSet_domRestrict (C : Set (Fin n → α))
    (θ : Fin k → (Fin n → α) → α) (i : Fin k) :
    cylinder C '' sectionSet (fun i => C.domRestrict (θ i)) i =
      {x : Fin (n + 1) → α | Fin.tail x ∈ C ∧ x 0 = θ i (Fin.tail x)} := by
  ext x
  rw [mem_image_cylinder]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, (mem_sectionSet.1 hx).symm⟩
  · rintro ⟨h, hx⟩
    exact ⟨h, mem_sectionSet.2 hx.symm⟩

/-- The projection of a graph is the domain of the function. -/
theorem _root_.Set.image_tail_graph (D : Set (Fin n → α)) (f : (Fin n → α) → α) :
    Fin.tail '' {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ x 0 = f (Fin.tail x)} = D := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · intro hy
    exact ⟨Fin.cons (f y) y, by simpa using hy, by simp⟩

/-- Forgetting the first `n + 1` coordinates can be done in two steps. -/
theorem image_comp_addNat_succ {m : ℕ} (C : Set (Fin (m + (n + 1)) → α)) :
    (fun x => x ∘ (Fin.addNat · (n + 1))) '' C =
      (fun x : Fin (m + n) → α => x ∘ (Fin.addNat · n)) '' (Fin.tail '' C) := by
  rw [image_image]
  rfl

/-- The projection of a graph to coordinates of the base. -/
theorem image_comp_succ_graph {d : ℕ} (D : Set (Fin n → α)) (f : (Fin n → α) → α)
    (ι : Fin d → Fin n) :
    (fun x => x ∘ (Fin.succ ∘ ι)) '' {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧
      x 0 = f (Fin.tail x)} = (fun x => x ∘ ι) '' D := by
  conv_rhs => rw [← image_tail_graph D f, image_image]
  rfl

variable [LinearOrder α]

/-- The band between two functions on a set `D`, each of which may be absent. -/
theorem exists_setOf_band_eq_image_cylinder_sectorSet (D : Set (Fin n → α))
    {l u : Option ((Fin n → α) → α)} (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    ∃ (k : ℕ) (θ : Fin k → D → α) (j : Fin (k + 1)), (∀ x, StrictMono fun i => θ i x) ∧
      (∀ i, (∃ f ∈ l, θ i = D.domRestrict f) ∨ ∃ g ∈ u, θ i = D.domRestrict g) ∧
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ g ∈ u, x 0 < g (Fin.tail x)} = cylinder D '' sectorSet θ j := by
  cases l with
  | none =>
    cases u with
    | none =>
      refine ⟨0, Fin.elim0, 0, fun _ i => i.elim0, fun i => i.elim0, ?_⟩
      ext x
      rw [mem_image_cylinder]
      simp [sectorSet_fin_zero]
    | some g =>
      refine ⟨1, fun _ => D.domRestrict g, 0, fun _ => Subsingleton.strictMono _,
        fun i => .inr ⟨g, rfl, rfl⟩, ?_⟩
      ext x
      rw [mem_image_cylinder]
      simp [mem_sectorSet]
  | some f =>
    cases u with
    | none =>
      refine ⟨1, fun _ => D.domRestrict f, 1, fun _ => Subsingleton.strictMono _,
        fun i => .inl ⟨f, rfl, rfl⟩, ?_⟩
      ext x
      rw [mem_image_cylinder]
      simp [mem_sectorSet]
    | some g =>
      refine ⟨2, ![D.domRestrict f, D.domRestrict g], 1, fun x => ?_, fun i => ?_, ?_⟩
      · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        exact hlu f rfl g rfl x x.2
      · fin_cases i
        · exact .inl ⟨f, rfl, rfl⟩
        · exact .inr ⟨g, rfl, rfl⟩
      · ext x
        rw [mem_image_cylinder]
        simp only [mem_ofPred_eq, Option.mem_some_iff, forall_eq', mem_sectorSet,
          Fin.forall_fin_two]
        simp
        tauto

/-- The projection of a band is the set over which it is defined. -/
theorem _root_.Set.image_tail_band [Nonempty α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (D : Set (Fin n → α)) {l u : Option ((Fin n → α) → α)}
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    Fin.tail '' {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
      ∀ g ∈ u, x 0 < g (Fin.tail x)} = D := by
  obtain ⟨k, θ, j, hθ, -, h⟩ := exists_setOf_band_eq_image_cylinder_sectorSet D hlu
  rw [h]
  exact image_tail_of_mem_stackCells hθ (image_cylinder_sectorSet_mem_stackCells j)

/-- The projection of a band to coordinates of the base and the new coordinate `0`. -/
theorem image_comp_cons_band {d : ℕ} (D : Set (Fin n → α)) (l u : Option ((Fin n → α) → α))
    {ι : Fin d → Fin n} {g : (Fin d → α) → Fin n → α}
    (hg : LeftInvOn g (fun x => x ∘ ι) D) :
    (fun x => x ∘ (Fin.cons 0 (Fin.succ ∘ ι) : Fin (d + 1) → Fin (n + 1))) ''
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ f ∈ u, x 0 < f (Fin.tail x)} =
      {x : Fin (d + 1) → α | Fin.tail x ∈ (fun x => x ∘ ι) '' D ∧
        (∀ f ∈ l.map (· ∘ g), f (Fin.tail x) < x 0) ∧
          ∀ f ∈ u.map (· ∘ g), x 0 < f (Fin.tail x)} := by
  ext y
  simp only [Option.forall_mem_map]
  constructor
  · rintro ⟨x, ⟨hx, h₁, h₂⟩, rfl⟩
    have h₃ : Fin.tail (x ∘ (Fin.cons 0 (Fin.succ ∘ ι) : Fin (d + 1) → Fin (n + 1))) =
        Fin.tail x ∘ ι := by
      ext i
      simp [Fin.tail]
    have h₄ : g (Fin.tail x ∘ ι) = Fin.tail x := hg hx
    simp only [mem_ofPred_eq, h₃, Function.comp_apply, h₄, Fin.cons_zero]
    exact ⟨mem_image_of_mem (fun x => x ∘ ι) hx, h₁, h₂⟩
  · rintro ⟨⟨z, hz, hzy⟩, h₁, h₂⟩
    have h₄ : g (z ∘ ι) = z := hg hz
    simp only at hzy
    simp only [← hzy, Function.comp_apply, h₄] at h₁ h₂
    refine ⟨Fin.cons (y 0) z, ⟨by simpa using hz, by simpa using h₁, by simpa using h₂⟩, ?_⟩
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa [Fin.tail] using congrFun hzy i

/-- The stacks over the members of a partition of `Rⁿ` form a partition of `Rⁿ⁺¹`. -/
theorem isPartition_biUnion_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] {𝒟 : Set (Set (Fin n → α))} {k : Set (Fin n → α) → ℕ}
    {θ : ∀ C : Set (Fin n → α), Fin (k C) → C → α} (h : Setoid.IsPartition 𝒟)
    (hθ : ∀ C ∈ 𝒟, ∀ x, StrictMono fun i => θ C i x) :
    Setoid.IsPartition (⋃ C ∈ 𝒟, stackCells C (θ C)) := by
  have h₁ : ∅ ∉ ⋃ C ∈ 𝒟, stackCells C (θ C) := by
    intro h₀
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 h₀
    have h₂ := image_tail_of_mem_stackCells (hθ C hC) hE
    rw [image_empty] at h₂
    exact h.1 (h₂ ▸ hC)
  have h₂ := pairwiseDisjoint_biUnion_stackCells h.pairwiseDisjoint
    fun C hC x => (hθ C hC x).injective
  have h₃ : ⋃₀ (⋃ C ∈ 𝒟, stackCells C (θ C)) = univ := by
    rw [sUnion_biUnion_stackCells fun C hC x => (hθ C hC x).monotone, h.sUnion_eq_univ,
      preimage_univ]
  refine ⟨h₁, fun x => ?_⟩
  obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 (h₃ ▸ mem_univ x)
  refine ⟨E, ⟨hE, hxE⟩, fun E' hE' => ?_⟩
  exact h₂.elim_set hE'.1 hE x hE'.2 hxE

variable [TopologicalSpace α]

/-- The set in `exists_setOf_band_eq_image_cylinder_sectorSet` is a sector of continuous functions
if the bounds are continuous. -/
theorem exists_continuous_setOf_band_eq_image_cylinder_sectorSet (D : Set (Fin n → α))
    {l u : Option ((Fin n → α) → α)} (hl : ∀ f ∈ l, ContinuousOn f D)
    (hu : ∀ g ∈ u, ContinuousOn g D) (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    ∃ (k : ℕ) (θ : Fin k → D → α) (j : Fin (k + 1)), (∀ i, Continuous (θ i)) ∧
      (∀ x, StrictMono fun i => θ i x) ∧
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ g ∈ u, x 0 < g (Fin.tail x)} = cylinder D '' sectorSet θ j := by
  obtain ⟨k, θ, j, h₁, h₂, h₃⟩ := exists_setOf_band_eq_image_cylinder_sectorSet D hlu
  refine ⟨k, θ, j, fun i => ?_, h₁, h₃⟩
  obtain ⟨f, hf, h⟩ | ⟨g, hg, h⟩ := h₂ i
  · exact h ▸ (hl f hf).domRestrict
  · exact h ▸ (hu g hg).domRestrict

omit [LinearOrder α] in
/-- The trace of the image of an open subset of `C × R` on a set that lies over `C` is open. -/
theorem _root_.IsOpen.preimage_val_image_cylinder {C : Set (Fin n → α)} {A : Set (C × α)}
    (hA : IsOpen A) {B : Set (Fin (n + 1) → α)} (hB : B ⊆ Fin.tail ⁻¹' C) :
    IsOpen (Subtype.val ⁻¹' (cylinder C '' A) : Set B) := by
  let e : B → C × α := fun x => (⟨Fin.tail x.1, hB x.2⟩, x.1 0)
  have he : Continuous e := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ((continuous_apply 0).comp
      continuous_subtypeVal)
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtypeVal
  have h : (Subtype.val ⁻¹' (cylinder C '' A) : Set B) = e ⁻¹' A := by
    ext x
    rw [mem_preimage, mem_image_cylinder, mem_preimage]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hB x.2, h⟩⟩
  exact h ▸ hA.preimage he

/-- The members of a stack of continuous functions over a locally closed set are locally closed. -/
theorem _root_.IsLocallyClosed.of_mem_stackCells [OrderClosedTopology α] {C : Set (Fin n → α)}
    {θ : Fin k → C → α} {E : Set (Fin (n + 1) → α)} (hC : IsLocallyClosed C)
    (hθ : ∀ i, Continuous (θ i)) (hE : E ∈ stackCells C θ) : IsLocallyClosed E := by
  have h₁ : IsLocallyClosed (range (cylinder C)) := by
    rw [range_cylinder]
    exact hC.preimage (f := fun x : Fin (n + 1) → α => Fin.tail x) (by fun_prop)
  have h₂ {A : Set (C × α)} (hA : IsLocallyClosed A) : IsLocallyClosed (cylinder C '' A) := by
    obtain ⟨B, hB, rfl⟩ := isEmbedding_cylinder.isInducing.isLocallyClosed_iff.1 hA
    rw [image_preimage_eq_inter_range]
    exact hB.inter h₁
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := mem_stackCells.1 hE
  · exact h₂ (isClosed_sectionSet (hθ i)).isLocallyClosed
  · exact h₂ (isOpen_sectorSet hθ j).isLocallyClosed

end Band

end TauCeti
