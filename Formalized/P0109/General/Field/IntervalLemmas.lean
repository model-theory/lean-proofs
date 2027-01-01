module

public import Formalized.P0109.General.Field.Boxes
import Formalized.P0109.General.Field.Lines

/-!
# Definable functions and relations on an interval

Let `M` be an o-minimal expansion of a dense linear order. The first part is about definable
functions of one variable.

* `exists_Ioo_injOn`: a definable map with finite fibres on an interval is injective on a smaller
  interval.
* `exists_Ioo_injOn_of_ne`: a definable function that is continuous on an interval, but not
  constant, is injective on a smaller interval.
* `exists_eq_and_forall_lt`: if two continuous definable functions change their order between two
  points, then there is a last point where they are equal.

The second part has two consequences of the theorems on boxes in the file `Boxes`.

* `exists_interval_of_total`: on a smaller interval, all elements are equivalent for a definable
  total relation, or the relation is strictly increasing, or it is strictly decreasing.
* `exists_interval_forall_not`: let `Q a c d` be a definable property of a point `a` and an interval
  `(c, d)` that passes to smaller intervals `(c, d)`. If `Q` does not hold on any box, then it fails
  for all `a` in a smaller interval and all `c < d`.

These facts are used in several files of this folder.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

/-! ### Injective functions on an interval -/

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- An infinite definable subset of `M` contains an open interval. -/
theorem exists_Ioo_subset_of_infinite {A : Set M} (hA : L.IsDefinableSetOver (univ : Set M) A)
    (hinf : A.Infinite) : ∃ p q, p < q ∧ Ioo p q ⊆ A :=
  (infinite_iff_exists_Ioo_subset_of_definable₁ (isDefinableSetOver_iff_definable₁.1 hA)).1 hinf

/-- Let `f` be a definable map on an interval. If infinitely many points of the interval are the
last points of their fibres, then `f` is injective on a smaller interval. -/
theorem exists_Ioo_injOn_of_infinite {Y : Type*} [PlotSpace L M Y] [IsSort L M Y] {f : M → Y}
    (hf : L.DefinableOver (univ : Set M) f) {p q : M}
    (hinf : {t | t ∈ Ioo p q ∧ ∀ s, s ∈ Ioo p q → t < s → f s ≠ f t}.Infinite) :
    ∃ p' q', p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ InjOn f (Ioo p' q') := by
  have hD : L.IsDefinableSetOver (univ : Set M)
      {t | t ∈ Ioo p q ∧ ∀ s, s ∈ Ioo p q → t < s → f s ≠ f t} :=
    .and (isDefinableSetOver_Ioo p q) (.forall_elem
      (P := fun t s => s ∈ Ioo p q → t < s → f s ≠ f t) (.imp (definableOver_mem_Ioo .snd p q)
        (.imp (.lt .fst .snd) (.not (.eq_sort (hf.comp .snd) (hf.comp .fst))))))
  obtain ⟨p', q', hpq, hsub⟩ := exists_Ioo_subset_of_infinite hD hinf
  have h := (Ioo_subset_Ioo_iff hpq).1 (hsub.trans fun t ht => ht.1)
  refine ⟨p', q', h.1, hpq, h.2, fun s hs t ht hst => ?_⟩
  rcases lt_trichotomy s t with h₁ | h₁ | h₁
  · exact absurd hst.symm ((hsub hs).2 t (hsub ht).1 h₁)
  · exact h₁
  · exact absurd hst ((hsub ht).2 s (hsub hs).1 h₁)

/-- A definable map with finite fibres on an interval is injective on a smaller interval. -/
theorem exists_Ioo_injOn {Y : Type*} [PlotSpace L M Y] [IsSort L M Y] {f : M → Y}
    (hf : L.DefinableOver (univ : Set M) f) {p q : M} (hpq : p < q)
    (hfin : ∀ y, {t | t ∈ Ioo p q ∧ f t = y}.Finite) :
    ∃ p' q', p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ InjOn f (Ioo p' q') := by
  refine exists_Ioo_injOn_of_infinite hf fun h => Ioo_infinite hpq
    ((h.biUnion (t := fun s => {t | t ∈ Ioo p q ∧ f t = f s}) fun s _ => hfin (f s)).subset
      fun t ht => ?_)
  obtain ⟨s, hs, hmax⟩ := exists_max_image _ id (hfin (f t)) ⟨t, ht, rfl⟩
  exact mem_biUnion (x := s) ⟨hs.1, fun r hr hsr h => (hmax r ⟨hr, h.trans hs.2⟩).not_gt hsr⟩
    ⟨ht, hs.2.symm⟩

section Topology

variable [TopologicalSpace M] [OrderTopology M]

/-- If two continuous definable functions change their order between `p` and `q`, then there is a
last point where they are equal. -/
theorem exists_eq_and_forall_lt {f g : M → M}
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) {p q : M}
    (hpq : p ≤ q) (hfc : ContinuousOn f (Icc p q)) (hgc : ContinuousOn g (Icc p q))
    (hp : f p < g p) (hq : g q < f q) : ∃ t ∈ Ioo p q, f t = g t ∧ ∀ x ∈ Ioc t q, g x < f x := by
  have hW : L.DefinableOver (univ : Set M) fun x => x ∈ Icc p q ∧ f x ≤ g x :=
    .and (.and (.le (.const_sort p) .id) (.le .id (.const_sort q))) (.le hf hg)
  obtain ⟨t, ht⟩ := exists_isLUB_of_definable₁ (definableOver_iff_definable₁.1 hW)
    ⟨p, left_mem_Icc.2 hpq, hp.le⟩ ⟨q, fun x hx => hx.1.2⟩
  have htW : t ∈ Icc p q ∧ f t ≤ g t := ht.mem_of_isClosed ⟨p, left_mem_Icc.2 hpq, hp.le⟩
    (isClosed_Icc.isClosed_le hfc hgc)
  have hlt : ∀ x ∈ Ioc t q, g x < f x := fun x hx => by
    by_contra h
    exact (ht.1 ⟨⟨htW.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h⟩).not_gt hx.1
  have htq : t < q := htW.1.2.lt_of_ne fun h => (h ▸ htW.2).not_gt hq
  have hsub : Ioc t q ⊆ Icc p q := fun x hx => ⟨htW.1.1.trans hx.1.le, hx.2⟩
  have hge : g t ≤ f t := ContinuousWithinAt.closure_le (s := Ioc t q)
    (by rw [closure_Ioc htq.ne]; exact left_mem_Icc.2 htq.le) ((hgc t htW.1).mono hsub)
    ((hfc t htW.1).mono hsub) fun x hx => (hlt x hx).le
  have heq := le_antisymm htW.2 hge
  exact ⟨t, ⟨htW.1.1.lt_of_ne fun h => hp.ne (h ▸ heq), htq⟩, heq, hlt⟩

/-- A definable function that is continuous on an open interval, but not constant, is injective on a
smaller open interval. -/
theorem exists_Ioo_injOn_of_ne {g : M → M} (hg : L.DefinableOver (univ : Set M) g) {a b : M}
    (hcont : ContinuousOn g (Ioo a b)) {s t : M} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hne : g s ≠ g t) : ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧ InjOn g (Ioo c d) := by
  wlog hst : s < t generalizing s t
  · exact this ht hs hne.symm (((not_lt.1 hst)).lt_of_ne fun h => hne (h ▸ rfl))
  have hsub : Icc s t ⊆ Ioo a b := fun x hx => ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
  have hconst : ∀ y : M, L.DefinableOver (univ : Set M) fun _ : M => y := fun y => .const_sort y
  -- every value between `g s` and `g t` is taken for a last time
  have key : ∀ y ∈ Ioo (min (g s) (g t)) (max (g s) (g t)), ∃ x,
      (x ∈ Ioo s t ∧ ∀ x', x' ∈ Ioo s t → x < x' → g x' ≠ g x) ∧ g x = y := by
    intro y hy
    rcases hne.lt_or_gt with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hy
      obtain ⟨x, hx, hxy, hlast⟩ := exists_eq_and_forall_lt hg (hconst y) hst.le (hcont.mono hsub)
        continuousOn_const hy.1 hy.2
      exact ⟨x, ⟨hx, fun x' hx' h' => hxy ▸ (hlast x' ⟨h', hx'.2.le⟩).ne'⟩, hxy⟩
    · rw [min_eq_right h.le, max_eq_left h.le] at hy
      obtain ⟨x, hx, hxy, hlast⟩ := exists_eq_and_forall_lt (hconst y) hg hst.le continuousOn_const
        (hcont.mono hsub) hy.2 hy.1
      exact ⟨x, ⟨hx, fun x' hx' h' => hxy ▸ (hlast x' ⟨h', hx'.2.le⟩).ne⟩, hxy.symm⟩
  obtain ⟨c, d, hc, hcd, hd, hinj⟩ := exists_Ioo_injOn_of_infinite hg (p := s) (q := t)
    fun hfin => Ioo_infinite (min_lt_max.2 hne) ((hfin.image g).subset key)
  exact ⟨c, d, hcd, (Ioo_subset_Icc_self.trans (Icc_subset_Icc hc hd)).trans hsub, hinj⟩

end Topology

/-! ### Relations on an interval -/

variable [NoMinOrder M] [NoMaxOrder M]

/-- Let `R` be a definable relation on `M` such that `R s t` or `R t s` holds for all `s` and `t` in
an interval. On a smaller interval, either `R s t` always holds, or for `s < t` only `R s t` holds,
or for `s < t` only `R t s` holds. -/
theorem exists_interval_of_total {R : M → M → Prop}
    (hR : L.DefinableOver (univ : Set M) fun p : M × M => R p.1 p.2) {lo hi : M} (hlt : lo < hi)
    (htotal : ∀ s ∈ Ioo lo hi, ∀ t ∈ Ioo lo hi, R s t ∨ R t s) :
    ∃ lo' hi', lo ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi ∧
      ((∀ s ∈ Ioo lo' hi', ∀ t ∈ Ioo lo' hi', R s t) ∨
        (∀ s ∈ Ioo lo' hi', ∀ t ∈ Ioo lo' hi', s < t → ¬ R t s) ∨
          ∀ s ∈ Ioo lo' hi', ∀ t ∈ Ioo lo' hi', s < t → ¬ R s t) := by
  let : TopologicalSpace M := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  obtain ⟨a, b, hab, h₁⟩ := exists_box_of_total (n := 1) (R := fun _ s t => R s t)
    (hR.comp .snd) 0 (a := fun _ => lo) (b := fun _ => hi) (fun _ => hlt) (fun _ _ _ _ => Iff.rfl)
    fun _ _ => htotal
  obtain ⟨m, hm⟩ := exists_between (hab.lt 0)
  have hx : (fun _ => m : Fin 1 → M) ∈ box a b := fun i => by rwa [Subsingleton.elim i 0]
  refine ⟨a 0, b 0, hab.left 0, hab.lt 0, hab.right 0, ?_⟩
  exact h₁.imp (fun h₂ => h₂ _ hx) (Or.imp (fun h₂ s hs t ht hst => (h₂ _ hx s hs t ht hst).2)
    fun h₂ s hs t ht hst => (h₂ _ hx s hs t ht hst).2)

/-- Let `Q a c d` be a definable property of a point `a` and an interval `(c, d)` that passes to
smaller intervals `(c, d)`. If `Q` does not hold on any box, then it fails for all `a` in a smaller
interval and all `c < d`. -/
theorem exists_interval_forall_not {Q : M → M → M → Prop}
    (hQ : L.DefinableOver (univ : Set M) fun p : M × M × M => Q p.1 p.2.1 p.2.2) {lo hi : M}
    (hlt : lo < hi)
    (hmono : ∀ a ∈ Ioo lo hi, ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, Q a c d →
      ∀ c' d', c ≤ c' → c' < d' → d' ≤ d → Q a c' d')
    (hbox : ∀ A C D : Set M, IsInterval A → IsInterval C → IsInterval D → A ⊆ Ioo lo hi →
      C ⊆ Ioo lo hi → D ⊆ Ioo lo hi → (∀ c ∈ C, ∀ d ∈ D, c < d) →
        ∃ a ∈ A, ∃ c ∈ C, ∃ d ∈ D, ¬ Q a c d) :
    ∃ lo' hi', lo ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi ∧
      ∀ a ∈ Ioo lo' hi', ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, c < d → ¬ Q a c d := by
  let : TopologicalSpace M := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  obtain ⟨a, b, hab, ⟨t, t', htt', h⟩ | h⟩ := exists_box_pair_or (n := 1) (T := M)
    (Q := fun x t t' => (t ∈ Ioo lo hi ∧ t' ∈ Ioo lo hi) ∧ Q (x 0) t t')
    (.and (.and (definableOver_mem_Ioo (.comp .fst .snd) lo hi)
      (definableOver_mem_Ioo (.comp .snd .snd) lo hi)) (hQ.comp (.prodMk
        ((DefinableOver.apply 0).comp .fst) .snd)))
    (a := fun _ => lo) (b := fun _ => hi) (fun _ => hlt)
    fun x hx t t' _ ⟨⟨ht, ht'⟩, h⟩ r r' htr hrr' hrt =>
      ⟨⟨⟨ht.1.trans_le htr, hrr'.trans (hrt.trans_lt ht'.2)⟩, (ht.1.trans_le htr).trans hrr',
        hrt.trans_lt ht'.2⟩, hmono _ (hx 0) t ht t' ht' h r r' htr hrr' hrt⟩
  · -- the property holds for one pair and all points of an interval, so it holds on a box
    exfalso
    replace h : ∀ s ∈ Ioo (a 0) (b 0), (t ∈ Ioo lo hi ∧ t' ∈ Ioo lo hi) ∧ Q s t t' :=
      fun s hs => h (fun _ => s) fun i => Subsingleton.elim 0 i ▸ hs
    have hA : IsInterval (Ioo (a 0) (b 0)) := ⟨_, _, hab.lt 0, rfl⟩
    have hsub : Ioo (a 0) (b 0) ⊆ Ioo lo hi := Ioo_subset_Ioo (hab.left 0) (hab.right 0)
    obtain ⟨s₀, hs₀⟩ := hA.nonempty
    obtain ⟨⟨ht, ht'⟩, -⟩ := h s₀ hs₀
    obtain ⟨m, hm, hm'⟩ := exists_between htt'
    obtain ⟨s, hs, c, hc, d, hd, hn⟩ := hbox _ (Ioo t m) (Ioo m t') hA ⟨_, _, hm, rfl⟩
      ⟨_, _, hm', rfl⟩ hsub (Ioo_subset_Ioo ht.1.le (hm'.trans ht'.2).le)
      (Ioo_subset_Ioo (ht.1.trans hm).le ht'.2.le) fun c hc d hd => hc.2.trans hd.1
    exact hn (hmono s (hsub hs) t ht t' ht' (h s hs).2 c d hc.1.le (hc.2.trans hd.1) hd.2.le)
  · exact ⟨a 0, b 0, hab.left 0, hab.lt 0, hab.right 0, fun s hs c hc d hd hcd h₁ =>
      h (fun _ => s) (fun i => Subsingleton.elim 0 i ▸ hs) c d hcd ⟨⟨hc, hd⟩, h₁⟩⟩

end P0109.General
