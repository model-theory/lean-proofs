module

public import Formalized.P0080.Basic

/-!
# Chains of small sets

Let `M` be a tame structure with a dense linear order without endpoints. We show that the union of a
definable chain of subsets of `M` with empty interior has empty interior
(`P0080.Tame.interior_iUnion_of_chain`). All chains in this file are indexed by the elements of `M`.

The main step is the case of closed discrete sets (`P0080.Tame.not_Icc_subset_iUnion`). Suppose that
a definable chain of closed discrete sets covers a closed interval. We order the points of the
interval according to when they enter the chain, and points that enter together according to `<`.
This gives a definable linear order `r` on `M` such that, for every point `y` of the interval, the
set of the points `x` of the interval with `r x y` has no accumulation points. Then every open
subinterval has a least element with respect to `r` (`P0080.Tame.exists_forall_rel`). With the help
of these least elements, we find two disjoint definable sets that are both dense in the interval
(`P0080.Tame.false_of_linearOrder`). This is impossible in a tame structure.
-/

@[expose] public section

open Set Topology

namespace P0080

open FirstOrder FirstOrder.Language

variable {L : Language} [L.IsOrdered] {M : Type*} [LinearOrder M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] [L.OrderedStructure M]

/-- If a set is nowhere dense, then every open interval contains a closed interval that is disjoint
from it. -/
theorem exists_Icc_disjoint [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] {S : Set M}
    (hS : IsNowhereDense S) {a b : M} (hab : a < b) :
    ∃ p q, a < p ∧ p < q ∧ q < b ∧ Disjoint S (Icc p q) := by
  obtain ⟨x, hx, hxS⟩ : ∃ x ∈ Ioo a b, x ∉ closure S := by
    by_contra! hne
    exact ne_empty_iff_nonempty.2 (interior_nonempty_iff.2 ⟨a, b, hab, fun x h₁ h₂ =>
      hne x ⟨h₁, h₂⟩⟩) hS
  have hU : x ∈ interior (Ioo a b ∩ (closure S)ᶜ) := by
    rw [(isOpen_Ioo.inter isClosed_closure.isOpen_compl).interior_eq]
    exact ⟨hx, hxS⟩
  obtain ⟨c, d, hcx, hxd, hU⟩ := mem_interior_iff_exists_lt.1 hU
  obtain ⟨p, hcp, hpx⟩ := exists_between hcx
  obtain ⟨q, hxq, hqd⟩ := exists_between hxd
  have hpq := hpx.trans hxq
  refine ⟨p, q, (hU p hcp (hpq.trans hqd)).1.1, hpq, (hU q (hcp.trans hpq) hqd).1.2, ?_⟩
  exact disjoint_left.2 fun y hy hy' =>
    (hU y (hcp.trans_le hy'.1) (hy'.2.trans_lt hqd)).2 (subset_closure hy)

namespace Tame

/-! ### A second linear order -/

section LinearOrder

variable {r : M → M → Prop} {p q : M}

/-- Let `r` be a definable linear order such that every initial segment of `r` in the interval
`[p, q]` has no accumulation points. Then every open subinterval has a least element with respect
to `r`. -/
theorem exists_forall_rel [DenselyOrdered M] (h : Tame L M)
    (hr : L.DefinableMap M fun x : M × M => r x.1 x.2) (refl : ∀ x, r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) (total : ∀ x y, r x y ∨ r y x)
    (hd : ∀ y ∈ Icc p q, derivedSet {x ∈ Icc p q | r x y} = ∅) {u v : M} (hpu : p ≤ u)
    (huv : u < v) (hvq : v ≤ q) : ∃ c ∈ Ioo u v, ∀ x ∈ Ioo u v, r c x := by
  have hsub : ∀ {x}, x ∈ Ioo u v → x ∈ Icc p q := fun hx =>
    ⟨hpu.trans hx.1.le, hx.2.le.trans hvq⟩
  -- `S s` is the set of the points of the interval that come before `s`
  let S : M → Set M := fun s => {x | (u < x ∧ x < v) ∧ r x s}
  have hS : ∀ s, L.IsDefinableSet M (S s) := fun s => by
    unfold IsDefinableSet
    simp only [S, mem_ofPred_eq]
    fun_prop
  have hSd : ∀ s ∈ Ioo u v, derivedSet (S s) = ∅ := fun s hs => by
    refine subset_empty_iff.1 ((derivedSet_mono _ _ ?_).trans (hd s (hsub hs)).subset)
    exact fun x hx => ⟨hsub hx.1, hx.2⟩
  have hmin : ∀ s ∈ Ioo u v, ∃ m, IsLeast (S s) m := fun s hs =>
    h.exists_isLeast (hS s) ⟨s, hs, refl s⟩ ⟨u, fun x hx => hx.1.1.le⟩ (hSd s hs)
  -- `c` is the supremum of the least elements of these sets
  let Z : Set M := {m | ∃ s, (u < s ∧ s < v) ∧ IsLeast (S s) m}
  have hZ : L.IsDefinableSet M Z := by
    unfold IsDefinableSet
    simp only [Z, S, IsLeast, mem_lowerBounds, mem_ofPred_eq]
    fun_prop
  obtain ⟨s₁, hs₁⟩ := exists_between huv
  obtain ⟨m₁, hm₁⟩ := hmin s₁ hs₁
  obtain ⟨c, hc⟩ := h.exists_isLUB hZ ⟨m₁, s₁, hs₁, hm₁⟩
    ⟨v, fun m ⟨s, _, hm⟩ => hm.1.1.2.le⟩
  have key : ∀ s ∈ Ioo u v, c ∈ S s := by
    intro s hs
    obtain ⟨m, hm⟩ := hmin s hs
    let Z' : Set M := {m | ∃ t, (u < t ∧ t < v) ∧ r t s ∧ IsLeast (S t) m}
    have hZ' : Z' ⊆ S s := fun m ⟨t, _, hts, hm⟩ => ⟨hm.1.1, trans _ _ _ hm.1.2 hts⟩
    have hc' : IsLUB Z' c := by
      refine ⟨fun m ⟨t, ht, _, hm⟩ => hc.1 ⟨t, ht, hm⟩, fun b hb => hc.2 ?_⟩
      rintro m' ⟨t, ht, hm'⟩
      obtain hts | hst := total t s
      · exact hb ⟨t, ht, hts, hm'⟩
      · exact (hm'.2 ⟨hm.1.1, trans _ _ _ hm.1.2 hst⟩).trans (hb ⟨s, hs, refl s, hm⟩)
    have := closure_mono hZ' (hc'.mem_closure ⟨m, s, hs, refl s, hm⟩)
    rwa [closure_eq_self_union_derivedSet, hSd s hs, union_empty] at this
  exact ⟨c, (key s₁ hs₁).1, fun x hx => (key x hx).2⟩

/-- A tame structure has no definable linear order `r` such that every initial segment of `r` in the
interval `[p, q]` has no accumulation points. -/
theorem false_of_linearOrder [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] (h : Tame L M)
    (hr : L.DefinableMap M fun x : M × M => r x.1 x.2) (refl : ∀ x, r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) (antisymm : ∀ x y, r x y → r y x → x = y)
    (total : ∀ x y, r x y ∨ r y x) (hpq : p < q)
    (hd : ∀ y ∈ Icc p q, derivedSet {x ∈ Icc p q | r x y} = ∅) : False := by
  -- a point `x` is in `V` if, of its two closest predecessors, the one on the left comes first
  let V : Set M := {x | ∃ a z, p ≤ a ∧ a < x ∧ x < z ∧ z ≤ q ∧ r a z ∧ r z x ∧
    ∀ w, a < w → w < z → r x w}
  -- a point `x` is in `W` if, of its two closest predecessors, the one on the right comes first
  let W : Set M := {x | ∃ z b, p ≤ z ∧ z < x ∧ x < b ∧ b ≤ q ∧ r b z ∧ r z x ∧
    ∀ w, z < w → w < b → r x w}
  have hdense : ∀ u v, p ≤ u → u < v → v ≤ q →
      (∃ x ∈ V, u < x ∧ x < v) ∧ ∃ y ∈ W, u < y ∧ y < v := by
    intro u v hpu huv hvq
    have hmin := fun {u v : M} => h.exists_forall_rel hr refl trans total hd (u := u) (v := v)
    obtain ⟨a, ⟨hua, hav⟩, ha⟩ := hmin hpu huv hvq
    have hpa := hpu.trans hua.le
    obtain ⟨b, ⟨hab, hbv⟩, hb⟩ := hmin hpa hav hvq
    have hbq := hbv.le.trans hvq
    obtain ⟨z, ⟨haz, hzb⟩, hz⟩ := hmin hpa hab hbq
    obtain ⟨x, ⟨hax, hxz⟩, hx⟩ := hmin hpa haz (hzb.le.trans hbq)
    obtain ⟨y, ⟨hzy, hyb⟩, hy⟩ := hmin (hpa.trans haz.le) hzb hbq
    refine ⟨⟨x, ⟨a, z, hpa, hax, hxz, hzb.le.trans hbq, ?_, ?_, fun w h₁ h₂ => hx w ⟨h₁, h₂⟩⟩,
      hua.trans hax, hxz.trans (hzb.trans hbv)⟩,
      ⟨y, ⟨z, b, hpa.trans haz.le, hzy, hyb, hbq, ?_, ?_, fun w h₁ h₂ => hy w ⟨h₁, h₂⟩⟩,
      (hua.trans haz).trans hzy, hyb.trans hbv⟩⟩
    · exact ha z ⟨hua.trans haz, hzb.trans hbv⟩
    · exact hz x ⟨hax, hxz.trans hzb⟩
    · exact hb z ⟨haz, hzb.trans hbv⟩
    · exact hz y ⟨haz.trans hzy, hyb⟩
  have hdisj : ∀ x ∈ V, x ∉ W := by
    rintro x ⟨a, z, -, hax, hxz, -, haz, hzx, hV⟩ ⟨z', b', -, hzx', hxb', -, hbz', hzx'', hW⟩
    have hax' := trans _ _ _ haz hzx
    have hbx' := trans _ _ _ hbz' hzx''
    -- the predecessors of `x` in the two descriptions are the same
    have h₁ : a = z' := by
      obtain h₁ | h₁ | h₁ := lt_trichotomy a z'
      · exact (hzx'.ne (antisymm _ _ hzx'' (hV z' h₁ (hzx'.trans hxz)))).elim
      · exact h₁
      · exact (hax.ne (antisymm _ _ hax' (hW a h₁ (hax.trans hxb')))).elim
    have h₂ : z = b' := by
      obtain h₂ | h₂ | h₂ := lt_trichotomy z b'
      · exact (hxz.ne' (antisymm _ _ hzx (hW z (hzx'.trans hxz) h₂))).elim
      · exact h₂
      · exact (hxb'.ne' (antisymm _ _ hbx' (hV b' (hax.trans hxb') h₂))).elim
    subst h₁ h₂
    exact (hax.trans hxz).ne (antisymm _ _ haz hbz')
  have hV : L.IsDefinableSet M V := by
    unfold IsDefinableSet
    simp only [V, mem_ofPred_eq]
    fun_prop
  have hV' : interior V = ∅ := by
    by_contra hne
    obtain ⟨a, b, hab, hV'⟩ := interior_nonempty_iff.1 (ne_empty_iff_nonempty.1 hne)
    -- `V` contains an open interval that is contained in `[p, q]`
    obtain ⟨x, hax, hxb⟩ := exists_between hab
    obtain ⟨a', z', hpa', hax', hxz', hzq', -⟩ := hV' x hax hxb
    obtain ⟨y, hy, hay, hyb⟩ := (hdense (max a a') (min b z') (hpa'.trans (le_max_right _ _))
      ((max_lt hax hax').trans (lt_min hxb hxz')) ((min_le_right _ _).trans hzq')).2
    exact hdisj y (hV' y ((le_max_left _ _).trans_lt hay) (hyb.trans_le (min_le_left _ _))) hy
  -- but `V` is dense in the interval, so it is not nowhere dense
  refine ne_empty_iff_nonempty.2 (interior_nonempty_iff.2 ⟨p, q, hpq, fun x hpx hxq => ?_⟩)
    (h.isNowhereDense hV hV')
  rw [mem_closure_iff_forall_lt]
  intro a b hax hxb
  obtain ⟨y, hy, hay, hyb⟩ := (hdense (max p a) (min q b) (le_max_left _ _)
    ((max_lt hpx hax).trans (lt_min hxq hxb)) (min_le_left _ _)).1
  exact ⟨y, hy, (le_max_right _ _).trans_lt hay, hyb.trans_le (min_le_right _ _)⟩

end LinearOrder

/-! ### Chains -/

variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]

/-- Let `H` be a definable chain of subsets of `M` that is indexed by the elements of `M`. If its
members have no accumulation points in the interval `[p, q]`, then the chain does not cover this
interval. -/
theorem not_Icc_subset_iUnion (h : Tame L M) {H : M → Set M} (hH : L.DefinableMap M H)
    (hc : ∀ s t, H s ⊆ H t ∨ H t ⊆ H s) {p q : M} (hpq : p < q)
    (hd : ∀ t, Disjoint (derivedSet (H t)) (Icc p q)) : ¬ Icc p q ⊆ ⋃ t, H t := by
  intro hcover
  -- `R x y` means that `x` does not enter the chain later than `y`
  let R : M → M → Prop := fun x y => ∀ t, y ∈ H t → x ∈ H t
  have htrans : ∀ {x y z}, R x y → R y z → R x z := fun h₁ h₂ t ht => h₁ t (h₂ t ht)
  have htotal : ∀ x y, R x y ∨ R y x := by
    intro x y
    by_contra hne
    simp only [R] at hne
    push Not at hne
    obtain ⟨⟨s, hys, hxs⟩, t, hxt, hyt⟩ := hne
    obtain hst | hts := hc s t
    · exact hyt (hst hys)
    · exact hxs (hts hxt)
  refine h.false_of_linearOrder (r := fun x y => R x y ∧ (R y x → x ≤ y)) (by fun_prop)
    (fun x => ⟨fun _ hx => hx, fun _ => le_rfl⟩) ?_
    (fun x y h₁ h₂ => (h₁.2 h₂.1).antisymm (h₂.2 h₁.1)) ?_ hpq ?_
  · intro x y z ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    exact ⟨htrans h₁ h₂, fun h₃ => (h₁' (htrans h₂ h₃)).trans (h₂' (htrans h₃ h₁))⟩
  · intro x y
    by_cases h₁ : R x y
    · by_cases h₂ : R y x
      · exact (le_total x y).imp (fun h₃ => ⟨h₁, fun _ => h₃⟩) fun h₃ => ⟨h₂, fun _ => h₃⟩
      · exact .inl ⟨h₁, fun h₃ => (h₂ h₃).elim⟩
    · exact .inr ⟨(htotal x y).resolve_left h₁, fun h₃ => (h₁ h₃).elim⟩
  · intro y hy
    obtain ⟨t, ht⟩ := mem_iUnion.1 (hcover hy)
    have hsub : {x ∈ Icc p q | R x y ∧ (R y x → x ≤ y)} ⊆ H t ∩ Icc p q :=
      fun x hx => ⟨hx.2.1 t ht, hx.1⟩
    refine subset_empty_iff.1 fun x hx => (hd t).le_bot ⟨?_, ?_⟩
    · exact derivedSet_mono _ _ (hsub.trans inter_subset_left) hx
    · exact (isClosed_iff_derivedSet_subset _).1 isClosed_Icc
        (derivedSet_mono _ _ (hsub.trans inter_subset_right) hx)

/-- Let `F` be a definable chain of closed subsets of `M` that is indexed by the elements of `M`. If
its members become empty when we remove their isolated points `N` times, then the union of the chain
has empty interior. -/
theorem interior_iUnion_of_isClosed (h : Tame L M) (N : ℕ) {F : M → Set M}
    (hF : L.DefinableMap M F) (hc : ∀ s t, F s ⊆ F t ∨ F t ⊆ F s) (hF' : ∀ t, IsClosed (F t))
    (hN : ∀ t, relDerivedSet^[N] (F t) = ∅) : interior (⋃ t, F t) = ∅ := by
  induction N generalizing F with
  | zero =>
    have : ⋃ t, F t = ∅ := iUnion_eq_empty.2 hN
    rw [this, interior_empty]
  | succ N ih =>
    have ih := ih (F := fun t => relDerivedSet (F t)) (by fun_prop)
      (fun s t => (hc s t).imp (fun h => relDerivedSet.monotone h)
        fun h => relDerivedSet.monotone h)
      (fun t => by
        rw [(hF' t).relDerivedSet_eq]
        exact isClosed_derivedSet _) hN
    by_contra hne
    obtain ⟨a, b, hab, hsub⟩ := interior_nonempty_iff.1 (ne_empty_iff_nonempty.1 hne)
    have hU : L.IsDefinableSet M (⋃ t, relDerivedSet (F t)) := by
      unfold IsDefinableSet
      fun_prop
    obtain ⟨p, q, hap, hpq, hqb, hdisj⟩ := exists_Icc_disjoint (h.isNowhereDense hU ih) hab
    refine h.not_Icc_subset_iUnion hF hc hpq (fun t => hdisj.mono_left ?_)
      fun x hx => hsub x (hap.trans_le hx.1) (hx.2.trans_lt hqb)
    rw [← (hF' t).relDerivedSet_eq]
    exact subset_iUnion (fun t => relDerivedSet (F t)) t

/-- **Unions of chains.** In a tame structure, let `A` be a definable chain of subsets of `M` with
empty interior that is indexed by the elements of `M`. Then the union of the chain has empty
interior. -/
theorem interior_iUnion_of_chain (h : Tame L M) {A : M → Set M} (hA : L.DefinableMap M A)
    (hc : ∀ s t, A s ⊆ A t ∨ A t ⊆ A s) (hA' : ∀ t, interior (A t) = ∅) :
    interior (⋃ t, A t) = ∅ := by
  obtain ⟨N, hN⟩ := h.exists_iterate_eq_empty (E := fun t => closure (A t)) (by fun_prop)
  have hA'' : ∀ t, L.IsDefinableSet M (A t) := fun t => by
    unfold IsDefinableSet
    fun_prop
  have := h.interior_iUnion_of_isClosed N (F := fun t => closure (A t)) (by fun_prop)
    (fun s t => (hc s t).imp closure_mono closure_mono) (fun t => isClosed_closure)
    fun t => hN t (h.isNowhereDense (hA'' t) (hA' t))
  exact subset_empty_iff.1
    ((interior_mono (iUnion_mono fun t => subset_closure)).trans this.subset)

end Tame

end P0080
