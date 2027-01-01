module

public import Formalized.P0109.General.Field.NiceFamily

/-!
# Small changes in a line

Let `M` be an o-minimal expansion of a dense linear order without endpoints. The slopes of a nice
family lie in a line, that is, in an ordered sort that is isomorphic to `M` or to `M` with the
opposite order (`IsLine`). In this file some statements about boxes in `M ^ n` are extended to
products of a box and intervals in lines.

* `IsLine.exists_equiv`: a definable bijection between a line and `M` that maps intervals to
  intervals.
* `exists_box_pair_or`, `exists_box_line_pair_or`: let `Q x t t'` be a definable property of the
  points `x` of a box and of pairs `t < t'` in a line that is inherited by smaller pairs. If every
  `x` has such a pair, then on a smaller box one pair works for all `x`.
* `exists_small_change`: let `D x s t s' t'` be a definable comparison of pairs `(s, t)` and
  `(s', t')` of elements of two lines. If on no smaller box a change of `s` outweighs all changes of
  `t`, then on some smaller box every change of `t` outweighs some change of `s`.

The last statement is used in the file `Letters`, where a pair consists of the slopes of two lines,
and the comparison is the one of the composition of these lines.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

/-! ### Intervals and lines -/

/-- An interval that contains `a` contains an element `c` with `a < c ≤ b`, for every `b > a`. -/
theorem IsInterval.exists_gt {α : Type*} [LinearOrder α] [DenselyOrdered α] {I : Set α}
    (hI : IsInterval I) {a b : α} (ha : a ∈ I) (hab : a < b) : ∃ c ∈ I, a < c ∧ c ≤ b := by
  obtain ⟨p, q, -, rfl⟩ := hI
  obtain ⟨c, hac, hc⟩ := exists_between (lt_min hab ha.2)
  exact ⟨c, ⟨ha.1.trans hac, hc.trans_le (min_le_right _ _)⟩, hac,
    (hc.trans_le (min_le_left _ _)).le⟩

/-- An interval that contains `a` contains an element `c` with `b ≤ c < a`, for every `b < a`. -/
theorem IsInterval.exists_lt {α : Type*} [LinearOrder α] [DenselyOrdered α] {I : Set α}
    (hI : IsInterval I) {a b : α} (ha : a ∈ I) (hab : b < a) : ∃ c ∈ I, c < a ∧ b ≤ c := by
  obtain ⟨p, q, -, rfl⟩ := hI
  obtain ⟨c, hc, hca⟩ := exists_between (max_lt hab ha.1)
  exact ⟨c, ⟨(le_max_right _ _).trans_lt hc, hca.trans ha.2⟩, hca,
    ((le_max_left _ _).trans_lt hc).le⟩

section Line

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M]
  {S : Type w} [LinearOrder S] [PlotSpace L M S] [IsLine L M S] {V : Type*} [PlotSpace L M V]

/-- The order of a line is definable. -/
theorem IsLine.definableOver_lt [L.IsOrdered] [L.OrderedStructure M] {f g : V → S}
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x < g x := by
  obtain ⟨e, he⟩ | ⟨e, he⟩ := IsLine.exists_orderIso (L := L) (M := M) (S := S)
  · simp only [← e.lt_iff_lt (x := f _)]
    exact .lt (he.comp hf) (he.comp hg)
  · simp only [← e.lt_iff_lt (x := f _), ← OrderDual.ofDual_lt_ofDual (b := e (f _))]
    exact .lt (definableOver_ofDual_iff.2 (he.comp hg)) (definableOver_ofDual_iff.2 (he.comp hf))

/-- It is a definable condition that an element of a line lies in a given interval. -/
theorem IsInterval.definableOver_mem [L.IsOrdered] [L.OrderedStructure M] [IsSort L M S] {I : Set S}
    (hI : IsInterval I) {f : V → S} (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => f x ∈ I := by
  obtain ⟨p, q, -, rfl⟩ := hI
  exact .and (IsLine.definableOver_lt (.const_sort p) hf)
    (IsLine.definableOver_lt hf (.const_sort q))

/-- For a line `S` there is a definable bijection from `S` to `M` that maps the intervals of `S` to
the intervals of `M`. It is increasing or decreasing. -/
theorem IsLine.exists_equiv [IsSort L M S] : ∃ e : S ≃ M, L.DefinableOver (univ : Set M) e ∧
    L.DefinableOver (univ : Set M) e.symm ∧ (∀ I, IsInterval I → IsInterval (e '' I)) ∧
      ∀ I, IsInterval I → IsInterval (e ⁻¹' I) := by
  have hsymm {e : S ≃ M} (he : L.DefinableOver (univ : Set M) e) :
      L.DefinableOver (univ : Set M) e.symm := .of_graph_sort (by
    simp only [Equiv.symm_apply_eq]
    exact .eq .fst (he.comp .snd))
  obtain ⟨e, he⟩ | ⟨e, he⟩ := IsLine.exists_orderIso (L := L) (M := M) (S := S)
  · refine ⟨e.toEquiv, he, hsymm (e := e.toEquiv) he, ?_, ?_⟩
    · rintro _ ⟨p, q, hpq, rfl⟩
      exact ⟨e p, e q, e.lt_iff_lt.2 hpq, e.image_Ioo p q⟩
    · rintro _ ⟨p, q, hpq, rfl⟩
      exact ⟨e.symm p, e.symm q, e.symm.lt_iff_lt.2 hpq, e.preimage_Ioo p q⟩
  · have he' : L.DefinableOver (univ : Set M) (e.toEquiv.trans OrderDual.ofDual) :=
      definableOver_ofDual_iff.2 he
    refine ⟨e.toEquiv.trans OrderDual.ofDual, he', hsymm he', ?_, ?_⟩
    · rintro _ ⟨p, q, hpq, rfl⟩
      refine ⟨OrderDual.ofDual (e q), OrderDual.ofDual (e p), e.lt_iff_lt.2 hpq, ?_⟩
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨e.lt_iff_lt.2 hs.2, e.lt_iff_lt.2 hs.1⟩
      · exact fun hx => ⟨e.symm (OrderDual.toDual x), ⟨e.lt_symm_apply.2 hx.2,
          e.symm_apply_lt.2 hx.1⟩, e.apply_symm_apply _⟩
    · rintro _ ⟨p, q, hpq, rfl⟩
      refine ⟨e.symm (OrderDual.toDual q), e.symm (OrderDual.toDual p), e.symm.lt_iff_lt.2 hpq, ?_⟩
      ext x
      exact ⟨fun hx => ⟨e.symm_apply_lt.2 hx.2, e.lt_symm_apply.2 hx.1⟩,
        fun hx => ⟨e.lt_symm_apply.1 hx.2, e.symm_apply_lt.1 hx.1⟩⟩

end Line

/-! ### Pairs in a line -/

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M] {n : ℕ}
  {S : Type w} [LinearOrder S] [PlotSpace L M S] [IsSort L M S] [IsLine L M S]
  {T : Type w} [LinearOrder T] [DenselyOrdered T] [PlotSpace L M T] [IsSort L M T] [IsLine L M T]

omit [DenselyOrdered T] in
/-- If every fibre of a definable subset of `M ^ n × T` over a box in `M ^ n` contains an interval
of the line `T`, then the set contains the product of a box and an interval. -/
theorem exists_box_of_fibers_line {P : (Fin n → M) → T → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × T => P p.1 p.2)
    {a b : Fin n → M} (hab : ∀ i, a i < b i)
    (h : ∀ x ∈ box a b, ∃ I, IsInterval I ∧ ∀ t ∈ I, P x t) :
    ∃ a' b' I, IsSubbox a b a' b' ∧ IsInterval I ∧ ∀ x ∈ box a' b', ∀ t ∈ I, P x t := by
  obtain ⟨e, -, he, h₁, h₂⟩ := IsLine.exists_equiv (L := L) (M := M) (S := T)
  obtain ⟨a', b', c, d, hsub, hcd, h₃⟩ := exists_box_of_fibers (P := fun x t => P x (e.symm t))
    (hP.comp (.prodMk .fst (he.comp .snd))) hab fun x hx => by
      obtain ⟨I, hI, hP⟩ := h x hx
      obtain ⟨c, d, hcd, hI'⟩ := h₁ I hI
      refine ⟨c, d, hcd, fun t ht => ?_⟩
      obtain ⟨s, hs, rfl⟩ := hI' ▸ ht
      simpa using hP s hs
  exact ⟨a', b', e ⁻¹' Ioo c d, hsub, h₂ _ ⟨c, d, hcd, rfl⟩, fun x hx t ht =>
    by simpa using h₃ x hx (e t) ht⟩

/-- Let `Q x t t'` be a definable property of points `x` of a box and of pairs `t < t'` in the line
`T` that is inherited by smaller pairs. On a smaller box, either `Q x t t'` holds for one pair and
for all `x`, or it holds for no `x` and no pair. -/
theorem exists_box_pair_or {Q : (Fin n → M) → T → T → Prop}
    (hQ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × T × T => Q p.1 p.2.1 p.2.2)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) (h : ∀ x ∈ box a b, ∀ t t', t < t' → Q x t t' →
      ∀ r r', t ≤ r → r < r' → r' ≤ t' → Q x r r') :
    ∃ a' b', IsSubbox a b a' b' ∧ ((∃ t t', t < t' ∧ ∀ x ∈ box a' b', Q x t t') ∨
      ∀ x ∈ box a' b', ∀ t t', t < t' → ¬ Q x t t') := by
  have hlt {V : Type _} [PlotSpace L M V] {f g : V → T} (hf : L.DefinableOver (univ : Set M) f)
      (hg : L.DefinableOver (univ : Set M) g) : L.DefinableOver (univ : Set M) fun x => f x < g x :=
    IsLine.definableOver_lt hf hg
  have hdef : L.DefinableOver (univ : Set M) fun x : Fin n → M => ∃ t t', t < t' ∧ Q x t t' :=
    .exists_sort (.exists_sort (P := fun (p : (Fin n → M) × T) t' => p.2 < t' ∧ Q p.1 p.2 t')
      (.and (hlt (by fun_prop) .snd) (hQ.comp (g := fun p : ((Fin n → M) × T) × T =>
        (p.1.1, p.1.2, p.2)) (by fun_prop))))
  obtain ⟨a₁, b₁, h₁, hR | hR⟩ := exists_box_forall_or hdef hab
  swap
  · exact ⟨a₁, b₁, h₁, .inr fun x hx t t' htt' hq => hR x hx ⟨t, t', htt', hq⟩⟩
  -- First we find a left element `t₀` of the pair that is the same for all points of a smaller box.
  have hdef₁ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × T =>
      ∃ r r', r < r' ∧ ∀ t', t' ∈ Ioo r r' → p.2 < t' ∧ Q p.1 p.2 t' :=
    .exists_sort (.exists_sort (P := fun (p : ((Fin n → M) × T) × T) r' =>
      p.2 < r' ∧ ∀ t', t' ∈ Ioo p.2 r' → p.1.2 < t' ∧ Q p.1.1 p.1.2 t')
        (.and (hlt (by fun_prop) .snd) (.forall_sort
          (P := fun (p : (((Fin n → M) × T) × T) × T) t' =>
            t' ∈ Ioo p.1.2 p.2 → p.1.1.2 < t' ∧ Q p.1.1.1 p.1.1.2 t')
          (.imp (.and (hlt (by fun_prop) .snd) (hlt .snd (by fun_prop)))
            (.and (hlt (by fun_prop) .snd)
              (hQ.comp (g := fun p : ((((Fin n → M) × T) × T) × T) × T =>
                (p.1.1.1.1, p.1.1.1.2, p.2)) (by fun_prop)))))))
  obtain ⟨a₂, b₂, I, h₂, hI, hI'⟩ := exists_box_of_fibers_line
    (P := fun x t => ∃ r r', r < r' ∧ ∀ t', t' ∈ Ioo r r' → t < t' ∧ Q x t t') hdef₁ h₁.lt
    fun x hx => by
      obtain ⟨t, t', htt', hq⟩ := hR x hx
      exact ⟨Ioo t t', ⟨t, t', htt', rfl⟩, fun r hr => ⟨r, t', hr.2, fun r' hr' =>
        ⟨hr'.1, h x (h₁.subset hx) t t' htt' hq r r' hr.1.le hr'.1 hr'.2.le⟩⟩⟩
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  -- Then we find a right element.
  have hdef₂ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × T => t₀ < p.2 ∧ Q p.1 t₀ p.2 :=
    .and (hlt (.const_sort t₀) .snd) (hQ.comp (.prodMk .fst (.prodMk (.const_sort t₀) .snd)))
  obtain ⟨a₃, b₃, J, h₃, hJ, hJ'⟩ := exists_box_of_fibers_line
    (P := fun x t' => t₀ < t' ∧ Q x t₀ t') hdef₂ h₂.lt fun x hx => by
      obtain ⟨r, r', hrr', hr⟩ := hI' x hx t₀ ht₀
      exact ⟨_, ⟨r, r', hrr', rfl⟩, hr⟩
  obtain ⟨t₁, ht₁⟩ := hJ.nonempty
  obtain ⟨x, hx⟩ := nonempty_box h₃.lt
  exact ⟨a₃, b₃, (h₁.trans h₂).trans h₃, .inl ⟨t₀, t₁, (hJ' x hx t₁ ht₁).1,
    fun x hx => (hJ' x hx t₁ ht₁).2⟩⟩

/-- The same as `exists_box_pair_or` with an additional variable in an interval of a line `S`. -/
theorem exists_box_line_pair_or {Q : (Fin n → M) → S → T → T → Prop}
    (hQ : L.DefinableOver (univ : Set M) fun p : ((Fin n → M) × S) × T × T =>
      Q p.1.1 p.1.2 p.2.1 p.2.2) {a b : Fin n → M} (hab : ∀ i, a i < b i) {A : Set S}
    (hA : IsInterval A) (h : ∀ x ∈ box a b, ∀ s ∈ A, ∀ t t', t < t' → Q x s t t' →
      ∀ r r', t ≤ r → r < r' → r' ≤ t' → Q x s r r') :
    ∃ a' b' A', IsSubbox a b a' b' ∧ IsInterval A' ∧ A' ⊆ A ∧
      ((∃ t t', t < t' ∧ ∀ x ∈ box a' b', ∀ s ∈ A', Q x s t t') ∨
        ∀ x ∈ box a' b', ∀ s ∈ A', ∀ t t', t < t' → ¬ Q x s t t') := by
  obtain ⟨e, -, he, h₁, h₂⟩ := IsLine.exists_equiv (L := L) (M := M) (S := S)
  obtain ⟨p, q, hpq, hA'⟩ := h₁ A hA
  have hmem {s : S} : e s ∈ Ioo p q → s ∈ A := fun hs => by
    rwa [← hA', e.injective.mem_set_image] at hs
  -- We regard the pairs `(x, s)` as points of `M ^ (n + 1)`.
  obtain ⟨a', b', hsub, hQ'⟩ := exists_box_pair_or (a := (Fin.cons p a : Fin (n + 1) → M))
    (b := (Fin.cons q b : Fin (n + 1) → M))
    (Q := fun y t t' => Q (Fin.tail y) (e.symm (y 0)) t t')
    (hQ.comp (g := fun z : (Fin (n + 1) → M) × T × T => ((Fin.tail z.1, e.symm (z.1 0)), z.2))
      (.prodMk (.prodMk (.pi fun i => (DefinableOver.apply i.succ).comp .fst)
        (he.comp ((DefinableOver.apply 0).comp .fst))) .snd))
    (Fin.forall_fin_succ.2 ⟨by simpa using hpq, fun i => by simpa using hab i⟩)
    fun y hy => h _ (fun i => by simpa [Fin.tail] using hy i.succ) _ (hmem (by simpa using hy 0))
  have hcons {x : Fin n → M} {s : S} (hx : x ∈ box (Fin.tail a') (Fin.tail b'))
      (hs : e s ∈ Ioo (a' 0) (b' 0)) : (Fin.cons (e s) x : Fin (n + 1) → M) ∈ box a' b' :=
    Fin.forall_fin_succ.2 ⟨by simpa using hs, fun i => by simpa [Fin.tail] using hx i⟩
  refine ⟨Fin.tail a', Fin.tail b', e ⁻¹' Ioo (a' 0) (b' 0), ⟨fun i => hsub.lt i.succ,
    fun i => by simpa [Fin.tail] using hsub.left i.succ,
    fun i => by simpa [Fin.tail] using hsub.right i.succ⟩,
    h₂ _ ⟨_, _, hsub.lt 0, rfl⟩, fun s hs => hmem ?_, hQ'.imp ?_ ?_⟩
  · simpa using hsub.Ioo_subset 0 hs
  · rintro ⟨t, t', htt', h₃⟩
    exact ⟨t, t', htt', fun x hx s hs => by simpa using h₃ _ (hcons hx hs)⟩
  · exact fun h₃ x hx s hs t t' htt' => by simpa using h₃ _ (hcons hx hs) t t' htt'

/-! ### Small changes -/

/-- Let `D x s t s' t'` be a definable relation between pairs `(s, t)` and `(s', t')` in `S × T`
that depends on a point `x` of a box, for example "the slope of `(s, t)` at `x` is smaller than the
slope of `(s', t')`". Suppose that `D x s t s' t'` cannot hold for all `s < s'` and all `t` and `t'`
on smaller boxes and intervals. Then on a smaller box and for all `s` in a smaller interval, a
change from `t` to `t' > t` outweighs some change of `s` in both directions. -/
theorem exists_small_change [DenselyOrdered S] {D : (Fin n → M) → S → T → S → T → Prop}
    (hD : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × (S × T) × S × T =>
      D p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) {a b : Fin n → M} (hab : ∀ i, a i < b i) {A : Set S}
    (hA : IsInterval A) {C : Set T} (hC : IsInterval C)
    (hmono : ∀ x ∈ box a b, ∀ s ∈ A, ∀ s' ∈ A, ∀ t ∈ C, ∀ r ∈ C, r ≤ t → ∀ t' ∈ C, ∀ r' ∈ C,
      t' ≤ r' → D x s t s' t' → D x s r s' r')
    (hdom : ∀ a' b' A' C', IsSubbox a b a' b' → IsInterval A' → A' ⊆ A → IsInterval C' → C' ⊆ C →
      ¬ ∀ x ∈ box a' b', ∀ s ∈ A', ∀ s' ∈ A', s < s' → ∀ t ∈ C', ∀ t' ∈ C', D x s t s' t') :
    ∃ a' b' A', IsSubbox a b a' b' ∧ IsInterval A' ∧ A' ⊆ A ∧ ∀ x ∈ box a' b', ∀ s ∈ A',
      ∀ t ∈ C, ∀ t' ∈ C, t < t' →
        (∃ s' ∈ A, s < s' ∧ ¬ D x s t' s' t) ∧ ∃ s' ∈ A, s' < s ∧ ¬ D x s' t' s t := by
  obtain ⟨c, d, hcd, rfl⟩ := id hC
  -- There is no pair `t < t'` that is outweighed by all changes of `s`.
  have hpair {a' b' : Fin n → M} {A' : Set S} (hsub : IsSubbox a b a' b') (hA' : IsInterval A')
      (hAA : A' ⊆ A) : ¬ ∃ t t', t < t' ∧ ∀ x ∈ box a' b', ∀ s ∈ A', ∀ s' ∈ A', s < s' →
        t ∈ Ioo c d ∧ t' ∈ Ioo c d ∧ D x s t' s' t := by
    rintro ⟨t, t', htt', h⟩
    obtain ⟨x, hx⟩ := nonempty_box hsub.lt
    have ht : t ∈ Ioo c d ∧ t' ∈ Ioo c d := by
      obtain ⟨p, q, hpq, rfl⟩ := hA'
      obtain ⟨s, hs, hsq⟩ := exists_between hpq
      obtain ⟨s', hs', hsq'⟩ := exists_between hsq
      have h₁ := h x hx s ⟨hs, hsq⟩ s' ⟨hs.trans hs', hsq'⟩ hs'
      exact ⟨h₁.1, h₁.2.1⟩
    have hsub' : Ioo t t' ⊆ Ioo c d := Ioo_subset_Ioo ht.1.1.le ht.2.2.le
    refine hdom a' b' A' (Ioo t t') hsub hA' hAA ⟨t, t', htt', rfl⟩ hsub'
      fun x hx s hs s' hs' hss' r hr r' hr' => ?_
    exact hmono x (hsub.subset hx) s (hAA hs) s' (hAA hs') t' ht.2 r (hsub' hr) hr.2.le t ht.1 r'
      (hsub' hr') hr'.1.le (h x hx s hs s' hs' hss').2.2
  have hQ₁ : L.DefinableOver (univ : Set M) fun p : ((Fin n → M) × S) × T × T =>
      p.2.1 ∈ Ioo c d ∧ p.2.2 ∈ Ioo c d ∧
        ∀ s', s' ∈ A → p.1.2 < s' → D p.1.1 p.1.2 p.2.2 s' p.2.1 :=
    .and (hC.definableOver_mem (by fun_prop)) (.and (hC.definableOver_mem (by fun_prop))
      (.forall_sort (P := fun (p : ((Fin n → M) × S) × T × T) s' =>
        s' ∈ A → p.1.2 < s' → D p.1.1 p.1.2 p.2.2 s' p.2.1)
          (.imp (hA.definableOver_mem .snd) (.imp (IsLine.definableOver_lt (by fun_prop) .snd)
            (hD.comp (g := fun p : (((Fin n → M) × S) × T × T) × S =>
              (p.1.1.1, (p.1.1.2, p.1.2.2), p.2, p.1.2.1)) (by fun_prop))))))
  have hQ₂ : L.DefinableOver (univ : Set M) fun p : ((Fin n → M) × S) × T × T =>
      p.2.1 ∈ Ioo c d ∧ p.2.2 ∈ Ioo c d ∧
        ∀ s', s' ∈ A → s' < p.1.2 → D p.1.1 s' p.2.2 p.1.2 p.2.1 :=
    .and (hC.definableOver_mem (by fun_prop)) (.and (hC.definableOver_mem (by fun_prop))
      (.forall_sort (P := fun (p : ((Fin n → M) × S) × T × T) s' =>
        s' ∈ A → s' < p.1.2 → D p.1.1 s' p.2.2 p.1.2 p.2.1)
          (.imp (hA.definableOver_mem .snd) (.imp (IsLine.definableOver_lt .snd (by fun_prop))
            (hD.comp (g := fun p : (((Fin n → M) × S) × T × T) × S =>
              (p.1.1.1, (p.2, p.1.2.2), p.1.1.2, p.1.2.1)) (by fun_prop))))))
  have hmem {t t' r r' : T} (ht : t ∈ Ioo c d) (ht' : t' ∈ Ioo c d) (h₁ : t ≤ r) (h₂ : r < r')
      (h₃ : r' ≤ t') : r ∈ Ioo c d ∧ r' ∈ Ioo c d :=
    ⟨⟨ht.1.trans_le h₁, h₂.trans (h₃.trans_lt ht'.2)⟩, (ht.1.trans_le h₁).trans h₂,
      h₃.trans_lt ht'.2⟩
  obtain ⟨a₁, b₁, A₁, hsub₁, hA₁, hAA₁, h₁ | h₁⟩ := exists_box_line_pair_or
    (Q := fun x s t t' => t ∈ Ioo c d ∧ t' ∈ Ioo c d ∧ ∀ s', s' ∈ A → s < s' → D x s t' s' t)
    hQ₁ hab hA fun x hx s hs t t' _ ⟨ht, ht', h⟩ r r' htr hrr' hrt => by
      obtain ⟨hr, hr'⟩ := hmem ht ht' htr hrr' hrt
      exact ⟨hr, hr', fun s' hs' hss' => hmono x hx s hs s' hs' t' ht' r' hr' hrt t ht r hr htr
        (h s' hs' hss')⟩
  · obtain ⟨t, t', htt', h₁⟩ := h₁
    refine (hpair hsub₁ hA₁ hAA₁ ⟨t, t', htt', fun x hx s hs s' hs' hss' => ?_⟩).elim
    obtain ⟨ht, ht', h⟩ := h₁ x hx s hs
    exact ⟨ht, ht', h s' (hAA₁ hs') hss'⟩
  obtain ⟨a₂, b₂, A₂, hsub₂, hA₂, hAA₂, h₂ | h₂⟩ := exists_box_line_pair_or
    (Q := fun x s t t' => t ∈ Ioo c d ∧ t' ∈ Ioo c d ∧ ∀ s', s' ∈ A → s' < s → D x s' t' s t)
    hQ₂ hsub₁.lt hA₁ fun x hx s hs t t' _ ⟨ht, ht', h⟩ r r' htr hrr' hrt => by
      obtain ⟨hr, hr'⟩ := hmem ht ht' htr hrr' hrt
      exact ⟨hr, hr', fun s' hs' hss' => hmono x (hsub₁.subset hx) s' hs' s (hAA₁ hs) t' ht' r' hr'
        hrt t ht r hr htr (h s' hs' hss')⟩
  · obtain ⟨t, t', htt', h₂⟩ := h₂
    refine (hpair (hsub₁.trans hsub₂) hA₂ (hAA₂.trans hAA₁) ⟨t, t', htt',
      fun x hx s hs s' hs' hss' => ?_⟩).elim
    obtain ⟨ht, ht', h⟩ := h₂ x hx s' hs'
    exact ⟨ht, ht', h s (hAA₁ (hAA₂ hs)) hss'⟩
  refine ⟨a₂, b₂, A₂, hsub₁.trans hsub₂, hA₂, hAA₂.trans hAA₁,
    fun x hx s hs t ht t' ht' htt' => ⟨?_, ?_⟩⟩
  · by_contra! h
    exact h₁ x (hsub₂.subset hx) s (hAA₂ hs) t t' htt' ⟨ht, ht', h⟩
  · by_contra! h
    exact h₂ x hx s hs t t' htt' ⟨ht, ht', h⟩

end P0109.General
