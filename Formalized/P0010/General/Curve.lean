module

public import Formalized.Common.DefinableSort
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Formalized.Common.OMinimalChoice
import Formalized.P0109.General.Field.IntervalLemmas

/-!
# An interval in an infinite interpretable set

Let `U` be an o-minimal expansion of a dense linear order without endpoints, and let `Y` be an
infinite interpretable set, given as a sort of `U`. We show that there is a definable map from an
interval of `U` to `Y` that is injective (`P0010.exists_Ioo_injOn_of_infinite_range`).

If `Y` is a definable subset of a power of `U`, this is clear. In general, `Y` is a quotient, and
there need not be definable representatives of its elements. But one can choose an element of a
finite subset of `Y` that depends definably on parameters
(`FirstOrder.Language.DefinableOver.exists_choice_of_finite`). So it suffices to find a definable
relation `P` between `Y` and `U` such that every element of one of the two sides is related to only
finitely many elements of the other side, and infinitely many elements of `U` are related to
something (`exists_Ioo_injOn_of_relation`).

Let `g` be a definable map from `U ^ (n + 1)` to `Y` with an infinite image. If for some `s ∈ U`
the set `F s` of all values `g (s, v)` is infinite, then we use induction on `n`. Otherwise let
`T z` be the set of all `s` with `z ∈ F s`. Suppose first that for some `s₀ ∈ U ∪ {-∞}` there are
infinitely many `z` such that `T z` contains an interval `(s₀, ε)`. Then we relate `z` to the
supremum of these `ε`. Otherwise we relate `z` to the infimum of `T z`.
-/

@[expose] public section

open Set Filter Topology FirstOrder FirstOrder.Language P0109.General

universe u v w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [DenselyOrdered U] [NoMinOrder U]
  [NoMaxOrder U] [L.IsOrdered] [L.Structure U] [L.OrderedStructure U] [L.IsOMinimal U]
  {Y : Type w'} [PlotSpace L U Y] [IsSort L U Y]

omit [NoMinOrder U] [NoMaxOrder U] in
/-- Let `P` be a definable relation between `Y` and `U` such that every element of one side is
related to only finitely many elements of the other side. If infinitely many elements of `U` are
related to something, then there is an injective definable map from an interval to `Y`. -/
theorem exists_Ioo_injOn_of_relation {P : Y → U → Prop}
    (hP : L.DefinableOver (univ : Set U) fun p : Y × U => P p.1 p.2)
    (h₁ : ∀ s, {z | P z s}.Finite) (h₂ : ∀ z, {s | P z s}.Finite)
    (h₃ : {s | ∃ z, P z s}.Infinite) :
    ∃ (e : U → Y) (p q : U), L.DefinableOver (univ : Set U) e ∧ p < q ∧ InjOn e (Ioo p q) := by
  classical
  have hD : L.IsDefinableSetOver (univ : Set U) {s | ∃ z, P z s} :=
    .exists_sort (P := fun s z => P z s) (hP.comp (.prodMk .snd .fst))
  obtain ⟨p, q, hpq, hsub⟩ := exists_Ioo_subset_of_infinite hD h₃
  obtain ⟨s₀, hs₀⟩ := h₃.nonempty
  obtain ⟨z₀, hz₀⟩ := hs₀
  -- choose an element that is related to `s`
  obtain ⟨e, he, heP, -⟩ := DefinableOver.exists_choice_of_finite (L := L) (M := U)
    (E := fun s => {z | P z s ∨ (¬ ∃ z', P z' s) ∧ z = z₀})
    (.ofPred (.or (hP.comp (.prodMk .snd .fst)) (.and (.not (hD.comp .fst))
      (.eq_sort .snd (.const_sort z₀))))) (fun s => by
        refine ((h₁ s).union (finite_singleton z₀)).subset ?_
        rintro z (h | h)
        · exact .inl h
        · exact .inr h.2) fun s => by
        by_cases h : ∃ z, P z s
        · exact h.imp fun z hz => .inl hz
        · exact ⟨z₀, .inr ⟨h, rfl⟩⟩
  have heP' : ∀ s ∈ Ioo p q, P (e s) s := fun s hs =>
    (heP s).resolve_right fun h => h.1 (hsub hs)
  obtain ⟨p', q', hp, hpq', hq, hinj⟩ := exists_Ioo_injOn he hpq fun z =>
    (h₂ z).subset fun s hs => hs.2 ▸ heP' s hs.1
  exact ⟨e, p', q', he, hpq', hinj⟩

omit [DenselyOrdered U] [NoMinOrder U] [NoMaxOrder U] in
/-- A definable condition holds for all sufficiently small elements, or its negation does. -/
theorem exists_forall_lt_or {P : U → Prop} (hP : L.DefinableOver (univ : Set U) P) [Nonempty U] :
    (∃ ε, ∀ s, s < ε → P s) ∨ ∃ ε, ∀ s, s < ε → ¬ P s := by
  obtain ⟨F, hF⟩ := TauCeti.OMinimalStructure.Definable.exists_finset_forall_subset_or_disjoint
    (S := L.oMinimalStructure U) (A := {s | P s})
      (DefinableOver.definable_oMinimalStructure (hP.comp (.apply 0)))
  obtain ⟨ε, hε⟩ : ∃ ε, ∀ s ∈ F, ε ≤ s := by
    obtain h | h := F.eq_empty_or_nonempty
    · exact ⟨Classical.arbitrary U, by simp [h]⟩
    · exact ⟨F.min' h, fun s hs => F.min'_le s hs⟩
  refine (hF (Iio ε) ordConnected_Iio (disjoint_left.2 fun s hs hs' =>
    (hε s hs').not_gt hs)).imp (fun h => ⟨ε, fun s hs => h hs⟩) fun h =>
      ⟨ε, fun s hs => disjoint_left.1 h hs⟩

omit [NoMinOrder U] [NoMaxOrder U] in
/-- Let `T` be a definable relation between `Y` and `U` such that every element of `U` is related to
only finitely many elements. Let `A` be a definable set without a least element. If there are
infinitely many `z` that are related to all sufficiently small elements of `A`, then there is an
injective definable map from an interval to `Y`. -/
theorem exists_Ioo_injOn_of_germ {T : Y → U → Prop}
    (hT : L.DefinableOver (univ : Set U) fun p : Y × U => T p.1 p.2)
    (h₁ : ∀ s, {z | T z s}.Finite) {A : Set U} (hA : L.IsDefinableSetOver (univ : Set U) A)
    (hA' : ∀ ε ∈ A, ∃ s ∈ A, s < ε)
    (h₂ : {z | ∃ ε ∈ A, ∀ s ∈ A, s < ε → T z s}.Infinite) :
    ∃ (e : U → Y) (p q : U), L.DefinableOver (univ : Set U) e ∧ p < q ∧ InjOn e (Ioo p q) := by
  -- the set of the bounds `ε`
  let S : Y → Set U := fun z => {ε | ε ∈ A ∧ ∀ s ∈ A, s < ε → T z s}
  have hS : L.DefinableOver (univ : Set U) fun p : Y × U => p.2 ∈ S p.1 :=
    .and (DefinableOver.comp hA .snd) (.forall_elem (P := fun (p : Y × U) s =>
      s ∈ A → s < p.2 → T p.1 s) (.imp (DefinableOver.comp hA .snd) (.imp
        (.lt .snd (.comp .snd .fst)) (hT.comp (.prodMk (.comp .fst .fst) .snd)))))
  -- all `z` with the same supremum `r` are related to a common element
  have hr : ∀ r, {z | (S z).Nonempty ∧ IsLUB (S z) r}.Finite := by
    intro r
    obtain h | ⟨z, ⟨ε, hε⟩, hz⟩ :=
      {z | (S z).Nonempty ∧ IsLUB (S z) r}.eq_empty_or_nonempty
    · rw [h]
      exact finite_empty
    · obtain ⟨s₁, hs₁, hs₁ε⟩ := hA' ε hε.1
      have hr : s₁ < r := hs₁ε.trans_le (hz.1 hε)
      refine (h₁ s₁).subset fun z' hz' => ?_
      obtain ⟨ε', hε', hε''⟩ := (lt_isLUB_iff hz'.2).1 hr
      exact hε'.2 s₁ hs₁ hε''
  refine exists_Ioo_injOn_of_relation (L := L) (P := fun z r => (S z).Nonempty ∧ IsLUB (S z) r)
    ?_ hr (fun z => ?_) fun hfin => h₂ ?_
  · have h : L.DefinableOver (univ : Set U) fun p : Y × U => (∃ ε, ε ∈ S p.1) ∧
        (∀ ε, ε ∈ S p.1 → ε ≤ p.2) ∧ ∀ b : U, (∀ ε, ε ∈ S p.1 → ε ≤ b) → p.2 ≤ b :=
      .and (.exists_elem (hS.comp (.prodMk (.comp .fst .fst) .snd))) (.and
        (.forall_elem (P := fun (p : Y × U) ε => ε ∈ S p.1 → ε ≤ p.2)
          (.imp (hS.comp (.prodMk (.comp .fst .fst) .snd)) (.le .snd (.comp .snd .fst))))
        (.forall_elem (P := fun (p : Y × U) b => (∀ ε, ε ∈ S p.1 → ε ≤ b) → p.2 ≤ b)
          (.imp (.forall_elem (P := fun (q : (Y × U) × U) ε => ε ∈ S q.1.1 → ε ≤ q.2)
            (.imp (hS.comp (.prodMk (.comp .fst (.comp .fst .fst)) .snd))
              (.le .snd (.comp .snd .fst)))) (.le (.comp .snd .fst) .snd))))
    exact h
  · exact Set.Subsingleton.finite fun s hs t ht => hs.2.unique ht.2
  · -- almost all `z` have a supremum
    obtain ⟨-, s₁, hs₁, -⟩ := h₂.nonempty
    refine ((h₁ s₁).union (hfin.biUnion (t := fun r => {z | (S z).Nonempty ∧ IsLUB (S z) r})
      fun r _ => hr r)).subset fun z hz => ?_
    obtain ⟨ε, hε, hεT⟩ := hz
    have hne : (S z).Nonempty := ⟨ε, hε, hεT⟩
    by_cases hb : BddAbove (S z)
    · have hSz : L.IsDefinableSetOver (univ : Set U) (S z) :=
        hS.comp (g := fun s : U => (z, s)) (.prodMk (.const_sort z) .id)
      obtain ⟨r, hr⟩ := exists_isLUB_of_definable₁ (isDefinableSetOver_iff_definable₁.1 hSz) hne hb
      exact .inr (mem_biUnion (x := r) ⟨z, hne, hr⟩ ⟨hne, hr⟩)
    · rw [not_bddAbove_iff] at hb
      obtain ⟨ε', hε', h⟩ := hb s₁
      exact .inl (hε'.2 s₁ hs₁ h)

/-- Let `T` be a definable relation between `Y` and `U` such that every element of `U` is related to
only finitely many elements. If infinitely many elements of `Y` are related to something, then there
is an injective definable map from an interval to `Y`. -/
theorem exists_Ioo_injOn_of_finite_fibres {T : Y → U → Prop}
    (hT : L.DefinableOver (univ : Set U) fun p : Y × U => T p.1 p.2)
    (h₁ : ∀ s, {z | T z s}.Finite) (h₂ : {z | ∃ s, T z s}.Infinite) :
    ∃ (e : U → Y) (p q : U), L.DefinableOver (univ : Set U) e ∧ p < q ∧ InjOn e (Ioo p q) := by
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  have _ : Nonempty U := by
    obtain ⟨-, s, -⟩ := h₂.nonempty
    exact ⟨s⟩
  by_contra hno
  have hTz : ∀ z, L.DefinableOver (univ : Set U) (T z) := fun z =>
    hT.comp (g := fun s : U => (z, s)) (.prodMk (.const_sort z) .id)
  -- only finitely many `z` are related to all elements just above a given `s`, or to all small ones
  have h₃ : ∀ s, {z | ∃ ε ∈ Ioi s, ∀ t ∈ Ioi s, t < ε → T z t}.Finite := fun s => by
    by_contra h
    refine hno (exists_Ioo_injOn_of_germ hT h₁ (A := Ioi s) (.lt (.const_sort s) .id) (fun ε hε =>
      ?_) h)
    obtain ⟨t, ht, ht'⟩ := exists_between (mem_Ioi.1 hε)
    exact ⟨t, ht, ht'⟩
  have h₄ : {z | ∃ ε, ∀ t, t < ε → T z t}.Finite := by
    by_contra h
    refine hno (exists_Ioo_injOn_of_germ hT h₁ (A := univ) (.const_prop True) (fun ε _ =>
      (exists_lt ε).imp fun s hs => ⟨trivial, hs⟩) ?_)
    simpa using h
  -- so only finitely many `T z` have a given infimum
  have h₅ : ∀ s, {z | (∃ t, T z t) ∧ IsGLB {t | T z t} s}.Finite := by
    refine fun s => ((h₁ s).union (h₃ s)).subset fun z hz => ?_
    by_cases hzs : T z s
    · exact .inl hzs
    · refine .inr ?_
      rcases eventually_nhdsGT_or (hTz z) s with h | h
      · obtain ⟨ε, hε, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
        exact ⟨ε, hε, fun t ht ht' => h ⟨ht, ht'⟩⟩
      · obtain ⟨ε, hε, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
        obtain ⟨t, ht, ht'⟩ := (isGLB_lt_iff hz.2).1 hε
        exact (h ⟨lt_of_le_of_ne (hz.2.1 ht) fun h => hzs (h ▸ ht), ht'⟩ ht).elim
  refine hno (exists_Ioo_injOn_of_relation (L := L)
    (P := fun z s => (∃ t, T z t) ∧ IsGLB {t | T z t} s) ?_ h₅ (fun z => ?_) fun hfin => h₂ ?_)
  · have h : L.DefinableOver (univ : Set U) fun p : Y × U => (∃ t, T p.1 t) ∧
        (∀ t, T p.1 t → p.2 ≤ t) ∧ ∀ b : U, (∀ t, T p.1 t → b ≤ t) → b ≤ p.2 :=
      .and (.exists_elem (hT.comp (.prodMk (.comp .fst .fst) .snd))) (.and
        (.forall_elem (P := fun (p : Y × U) t => T p.1 t → p.2 ≤ t)
          (.imp (hT.comp (.prodMk (.comp .fst .fst) .snd)) (.le (.comp .snd .fst) .snd)))
        (.forall_elem (P := fun (p : Y × U) b => (∀ t, T p.1 t → b ≤ t) → b ≤ p.2)
          (.imp (.forall_elem (P := fun (q : (Y × U) × U) t => T q.1.1 t → q.2 ≤ t)
            (.imp (hT.comp (.prodMk (.comp .fst (.comp .fst .fst)) .snd))
              (.le (.comp .snd .fst) .snd))) (.le .snd (.comp .snd .fst)))))
    exact h
  · exact Set.Subsingleton.finite fun s hs t ht => hs.2.unique ht.2
  · refine (h₄.union (hfin.biUnion (t := fun s => {z | (∃ t, T z t) ∧ IsGLB {t | T z t} s})
      fun s _ => h₅ s)).subset fun z hz => ?_
    rcases exists_forall_lt_or (hTz z) with h | ⟨ε, h⟩
    · exact .inl h
    · obtain ⟨s, hs⟩ := exists_isGLB_of_definable₁ (L := L) (S := {t | T z t})
        (isDefinableSetOver_iff_definable₁.1 (hTz z)) hz ⟨ε, fun t ht => not_lt.1 fun h' =>
          h t h' ht⟩
      exact .inr (mem_biUnion (x := s) ⟨z, hz, hs⟩ ⟨hz, hs⟩)

/-- **An interval in an infinite interpretable set.** Let `g` be a definable map from a power of `U`
to an interpretable set `Y`, with an infinite image. Then there is an injective definable map from
an interval of `U` to `Y`. -/
theorem exists_Ioo_injOn_of_infinite_range : ∀ (n : ℕ) (g : (Fin n → U) → Y),
    L.DefinableOver (univ : Set U) g → (range g).Infinite →
      ∃ (e : U → Y) (p q : U), L.DefinableOver (univ : Set U) e ∧ p < q ∧ InjOn e (Ioo p q) := by
  intro n
  induction n with
  | zero => exact fun g _ h => (h (finite_range g)).elim
  | succ n ih =>
    intro g hg hinf
    by_cases h : ∃ s : U, (range fun v : Fin n → U => g (Fin.cons s v)).Infinite
    · obtain ⟨s, hs⟩ := h
      exact ih _ (hg.comp (.finCons (.const_sort s) .id)) hs
    · push Not at h
      refine exists_Ioo_injOn_of_finite_fibres (L := L)
        (T := fun z s => ∃ v : Fin n → U, g (Fin.cons s v) = z) ?_ h ?_
      · exact .exists_tuple (.eq_sort (hg.comp (.finCons (.comp .snd .fst) .snd))
          (.comp .fst .fst))
      · refine hinf.mono ?_
        rintro _ ⟨v, rfl⟩
        exact ⟨v 0, Fin.tail v, by rw [Fin.cons_self_tail]⟩

variable (L U Y) in
/-- Every infinite interpretable set contains the image of an interval under an injective definable
map. -/
theorem exists_Ioo_injOn_of_infinite_sort [Infinite Y] :
    ∃ (e : U → Y) (p q : U), L.DefinableOver (univ : Set U) e ∧ p < q ∧ InjOn e (Ioo p q) := by
  obtain ⟨n, π, hπ, hπD⟩ := IsSort.exists_param L U Y
  exact exists_Ioo_injOn_of_infinite_range n π hπD (by rw [hπ.range_eq]; exact infinite_univ)

end P0010
