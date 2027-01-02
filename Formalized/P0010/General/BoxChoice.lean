module

public import Formalized.P0109.General.Field.TwoParameters
import Formalized.Common.OMinimalChoice
import Formalized.P0109.General.Field.IntervalLemmas

/-!
# Definable choice on smaller boxes

Let `U` be an o-minimal expansion of a dense linear order without endpoints. In general there are no
definable choice functions in `U`. But one can choose definably after a box of parameters has been
made smaller:

* `P0010.exists_box_choice`: let `(E x)` be a definable family of nonempty subsets of `U ^ m`, where
  the parameter `x` belongs to an open box. Then there is a definable function `z` with `z x ∈ E x`
  on a smaller box. We choose the coordinates one after the other. If there are infinitely many
  possible values for a coordinate, then one value is possible for all points of a smaller box, and
  otherwise we take a definable choice from a finite set.
* `P0010.exists_box_curve`: if the sets `E x` are infinite, then there are a definable function
  `Z x t` on the product of a smaller box and an interval and a coordinate `i` such that `Z x t`
  belongs to `E x` and has the `i`-th coordinate `t`.
* `P0010.exists_box_forall_isCoherent`: if none of finitely many families of functions is nowhere
  coherent on a smaller box, then they are coherent on a common smaller box.
-/

@[expose] public section

open Set Filter Topology FirstOrder FirstOrder.Language P0109.General

universe u v w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [DenselyOrdered U] [NoMinOrder U]
  [NoMaxOrder U] [L.IsOrdered] [L.Structure U] [L.OrderedStructure U] [L.IsOMinimal U] {n : ℕ}

/-- Let `P i`, for `i` in a finite set, be definable conditions such that every point of a box
satisfies one of them. Then one of them is satisfied by all points of a smaller box. -/
theorem exists_box_forall_of_forall_exists {ι : Type*} [Finite ι] {P : ι → (Fin n → U) → Prop}
    (hP : ∀ i, L.DefinableOver (univ : Set U) (P i)) {a b : Fin n → U} (hab : ∀ i, a i < b i)
    (h : ∀ x ∈ box a b, ∃ i, P i x) :
    ∃ (i : ι) (a' b' : Fin n → U), IsSubbox a b a' b' ∧ ∀ x ∈ box a' b', P i x := by
  classical
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  have _ := Fintype.ofFinite ι
  by_contra! hcon
  have hstep (S : Finset ι) : ∃ a' b', IsSubbox a b a' b' ∧
      ∀ i ∈ S, ∀ x ∈ box a' b', ¬ P i x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨a, b, .refl hab, by simp⟩
    | insert i S _ ih =>
      obtain ⟨a₁, b₁, h₁, hS⟩ := ih
      obtain ⟨a₂, b₂, h₂, h₃ | h₃⟩ := exists_box_forall_or (hP i) h₁.lt
      · obtain ⟨x, hx, hx'⟩ := hcon i a₂ b₂ (h₁.trans h₂)
        exact (hx' (h₃ x hx)).elim
      · refine ⟨a₂, b₂, h₁.trans h₂, fun j hj => ?_⟩
        obtain rfl | hj := Finset.mem_insert.1 hj
        · exact h₃
        · exact fun x hx => hS j hj x (h₂.subset hx)
  obtain ⟨a', b', h₁, h₂⟩ := hstep Finset.univ
  obtain ⟨x, hx⟩ := nonempty_box h₁.lt
  obtain ⟨i, hi⟩ := h x (h₁.subset hx)
  exact h₂ i (Finset.mem_univ i) x hx hi

omit [NoMinOrder U] [NoMaxOrder U] [L.IsOrdered] [L.OrderedStructure U] in
/-- A definable set of tuples is infinite if and only if one of its coordinates takes all values in
an interval. -/
theorem infinite_iff_exists_Ioo {m : ℕ} {E : Set (Fin m → U)}
    (hE : L.IsDefinableSetOver (univ : Set U) E) :
    E.Infinite ↔ ∃ (i : Fin m) (p q : U), p < q ∧ ∀ t ∈ Ioo p q, ∃ z, z ∈ E ∧ z i = t := by
  constructor
  · intro hinf
    by_contra! hcon
    refine hinf ((Set.Finite.pi fun i => ?_ :
      (Set.pi univ fun i => {t | ∃ z, z ∈ E ∧ z i = t}).Finite).subset fun z hz i _ => ⟨z, hz, rfl⟩)
    by_contra hinf'
    have hP : L.IsDefinableSetOver (univ : Set U) {t | ∃ z, z ∈ E ∧ z i = t} :=
      .exists_tuple (.and (hE.comp .snd) (.eq (.comp (.apply i) .snd) .fst))
    obtain ⟨p, q, hpq, h⟩ := exists_Ioo_subset_of_infinite hP hinf'
    obtain ⟨t, ht, ht'⟩ := hcon i p q hpq
    obtain ⟨z, hz, hz'⟩ := h ht
    exact ht' z hz hz'
  · rintro ⟨i, p, q, hpq, h⟩ hfin
    refine Ioo_infinite hpq ((hfin.image fun z => z i).subset fun t ht => ?_)
    obtain ⟨z, hz, hz'⟩ := h t ht
    exact ⟨z, hz, hz'⟩

omit [NoMinOrder U] [NoMaxOrder U] in
/-- In a definable family of sets of tuples it is a definable condition that a member of the family
is infinite. -/
theorem definableOver_infinite {X : Type*} [PlotSpace L U X] [IsSort L U X] {m : ℕ}
    {E : X → Set (Fin m → U)} (hE : L.DefinableOver (univ : Set U) E) :
    L.DefinableOver (univ : Set U) fun x => (E x).Infinite := by
  have h : ∀ x, (E x).Infinite ↔
      ∃ (i : Fin m) (p q : U), p < q ∧ ∀ t ∈ Ioo p q, ∃ z, z ∈ E x ∧ z i = t :=
    fun x => infinite_iff_exists_Ioo (hE.isDefinableSetOver (.const_sort x))
  simp only [h]
  refine .exists_finite fun i => .exists_elem (.exists_elem (.and (.lt (.comp .snd .fst) .snd)
    (definableOver_forall_Ioo (.comp .snd .fst) .snd
      (P := fun (y : (X × U) × U) t => ∃ z, z ∈ E y.1.1 ∧ z i = t) ?_)))
  exact .exists_tuple (.and (.mem (hE.comp (.comp .fst (.comp .fst (.comp .fst .fst)))) .snd)
    (.eq (.comp (.apply i) .snd) (.comp .snd .fst)))

/-- **Definable choice on a smaller box.** -/
theorem exists_box_choice : ∀ (m : ℕ) {E : (Fin n → U) → Set (Fin m → U)},
    L.DefinableOver (univ : Set U) E → ∀ {a b : Fin n → U}, (∀ i, a i < b i) →
      (∀ x ∈ box a b, (E x).Nonempty) → ∃ (a' b' : Fin n → U) (z : (Fin n → U) → Fin m → U),
        IsSubbox a b a' b' ∧ L.DefinableOver (univ : Set U) z ∧ ∀ x ∈ box a' b', z x ∈ E x := by
  classical
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  intro m
  induction m with
  | zero =>
    intro E _ a b hab hne
    refine ⟨a, b, fun _ => ![], .refl hab, .vecEmpty, fun x hx => ?_⟩
    obtain ⟨v, hv⟩ := hne x hx
    rwa [Subsingleton.elim ![] v]
  | succ m ih =>
    intro E hE a b hab hne
    -- it suffices to choose the first coordinate
    suffices h : ∃ (a₁ b₁ : Fin n → U) (t : (Fin n → U) → U), IsSubbox a b a₁ b₁ ∧
        L.DefinableOver (univ : Set U) t ∧
          ∀ x ∈ box a₁ b₁, ∃ v : Fin m → U, (Fin.cons (t x) v : Fin (m + 1) → U) ∈ E x by
      obtain ⟨a₁, b₁, t, h₁, ht, h₂⟩ := h
      obtain ⟨a₂, b₂, z, h₃, hz, h₄⟩ := ih (E := fun x =>
          {v : Fin m → U | (Fin.cons (t x) v : Fin (m + 1) → U) ∈ E x})
        (.ofPred (.mem (hE.comp .fst) (.finCons (ht.comp .fst) .snd))) h₁.lt h₂
      exact ⟨a₂, b₂, fun x => Fin.cons (t x) (z x), h₁.trans h₃, .finCons ht hz, h₄⟩
    -- the possible values of the first coordinate
    have hP : L.DefinableOver (univ : Set U) fun p : (Fin n → U) × U =>
        ∃ v : Fin m → U, (Fin.cons p.2 v : Fin (m + 1) → U) ∈ E p.1 :=
      .exists_tuple (.mem (hE.comp (.comp .fst .fst)) (.finCons (.comp .snd .fst) .snd))
    have hne' : ∀ x ∈ box a b, ∃ t, ∃ v : Fin m → U, (Fin.cons t v : Fin (m + 1) → U) ∈ E x := by
      intro x hx
      obtain ⟨v, hv⟩ := hne x hx
      exact ⟨v 0, Fin.tail v, by rwa [Fin.cons_self_tail]⟩
    have hR : L.DefinableOver (univ : Set U) fun x : Fin n → U => ∃ p q : U, p < q ∧ ∀ t ∈ Ioo p q,
        ∃ v : Fin m → U, (Fin.cons t v : Fin (m + 1) → U) ∈ E x := by
      refine .exists_elem (.exists_elem (.and (.lt (.comp .snd .fst) .snd)
        (definableOver_forall_Ioo (.comp .snd .fst) .snd
          (P := fun (y : ((Fin n → U) × U) × U) t => ∃ v : Fin m → U,
            (Fin.cons t v : Fin (m + 1) → U) ∈ E y.1.1) ?_)))
      exact hP.comp (.prodMk (.comp .fst (.comp .fst .fst)) .snd)
    obtain ⟨a₁, b₁, h₁, h₂ | h₂⟩ := exists_box_forall_or hR hab
    · -- infinitely many values: one of them can be used for all points of a smaller box
      obtain ⟨a₂, b₂, t, h₃, ht⟩ := exists_box_of_infinite hP h₁.lt fun x hx => by
        obtain ⟨p, q, hpq, h⟩ := h₂ x hx
        exact (Ioo_infinite hpq).mono h
      exact ⟨a₂, b₂, fun _ => t, h₁.trans h₃, .const_sort t, ht⟩
    · -- finitely many values
      obtain ⟨x₀, hx₀⟩ := nonempty_box hab
      obtain ⟨t₀, -⟩ := hne' x₀ hx₀
      have hB : L.DefinableOver (univ : Set U) fun x : Fin n → U => x ∈ box a₁ b₁ :=
        definableOver_mem_box .id (.const_sort a₁) (.const_sort b₁)
      have hfin : ∀ x ∈ box a₁ b₁,
          {t | ∃ v : Fin m → U, (Fin.cons t v : Fin (m + 1) → U) ∈ E x}.Finite := by
        intro x hx
        by_contra hinf
        have hPx : L.IsDefinableSetOver (univ : Set U)
            {t | ∃ v : Fin m → U, (Fin.cons t v : Fin (m + 1) → U) ∈ E x} :=
          hP.comp (g := fun t : U => (x, t)) (.prodMk (.const_sort x) .id)
        obtain ⟨p, q, hpq, h⟩ := exists_Ioo_subset_of_infinite hPx hinf
        exact h₂ x hx ⟨p, q, hpq, h⟩
      let E' : (Fin n → U) → Set U := fun x => {t | (x ∈ box a₁ b₁ ∧
        ∃ v : Fin m → U, (Fin.cons t v : Fin (m + 1) → U) ∈ E x) ∨ (x ∉ box a₁ b₁ ∧ t = t₀)}
      have hE' : L.DefinableOver (univ : Set U) E' :=
        .ofPred (.or (.and (hB.comp .fst) hP) (.and (.not (hB.comp .fst))
          (.eq .snd (.const_sort t₀))))
      obtain ⟨t, ht, ht', -⟩ := hE'.exists_choice_of_finite (fun x => by
        by_cases hx : x ∈ box a₁ b₁
        · exact (hfin x hx).subset fun t ht => ht.elim (fun h => h.2) fun h => (h.1 hx).elim
        · exact (finite_singleton t₀).subset fun t ht =>
            ht.elim (fun h => (hx h.1).elim) fun h => h.2) fun x => by
        by_cases hx : x ∈ box a₁ b₁
        · exact (hne' x (h₁.subset hx)).imp fun t ht => .inl ⟨hx, ht⟩
        · exact ⟨t₀, .inr ⟨hx, rfl⟩⟩
      refine ⟨a₁, b₁, t, h₁, ht, fun x hx => ?_⟩
      rcases ht' x with h | h
      · exact h.2
      · exact (h.1 hx).elim

/-- **Curves in the members of a definable family.** Let `(E x)` be a definable family of infinite
subsets of `U ^ m`, where `x` belongs to a box. Then there is a definable function `Z x t` on the
product of a smaller box and an interval such that `Z x t` is a point of `E x` with the `i`-th
coordinate `t`, for a fixed `i`. -/
theorem exists_box_curve {m : ℕ} {E : (Fin n → U) → Set (Fin m → U)}
    (hE : L.DefinableOver (univ : Set U) E) {a b : Fin n → U} (hab : ∀ i, a i < b i)
    (hinf : ∀ x ∈ box a b, (E x).Infinite) :
    ∃ (a' b' : Fin n → U) (i : Fin m) (p q : U) (Z : (Fin n → U) → U → Fin m → U),
      IsSubbox a b a' b' ∧ p < q ∧ L.DefinableOver (univ : Set U) (fun y : (Fin n → U) × U =>
        Z y.1 y.2) ∧ ∀ x ∈ box a' b', ∀ t ∈ Ioo p q, Z x t ∈ E x ∧ Z x t i = t := by
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  -- the values of the `i`-th coordinate
  have hP (i : Fin m) : L.DefinableOver (univ : Set U) fun p : (Fin n → U) × U =>
      ∃ z, z ∈ E p.1 ∧ z i = p.2 :=
    .exists_tuple (.and (.mem (hE.comp (.comp .fst .fst)) .snd)
      (.eq (.comp (.apply i) .snd) (.comp .snd .fst)))
  have hR (i : Fin m) : L.DefinableOver (univ : Set U) fun x : Fin n → U => ∃ p q : U, p < q ∧
      ∀ t ∈ Ioo p q, ∃ z, z ∈ E x ∧ z i = t :=
    .exists_elem (.exists_elem (.and (.lt (.comp .snd .fst) .snd)
      (definableOver_forall_Ioo (.comp .snd .fst) .snd
        (P := fun (y : ((Fin n → U) × U) × U) t => ∃ z, z ∈ E y.1.1 ∧ z i = t)
          ((hP i).comp (.prodMk (.comp .fst (.comp .fst .fst)) .snd)))))
  obtain ⟨i, a₁, b₁, h₁, h₂⟩ := exists_box_forall_of_forall_exists hR hab fun x hx =>
    (infinite_iff_exists_Ioo (hE.isDefinableSetOver (.const_sort x))).1 (hinf x hx)
  obtain ⟨a₂, b₂, p, q, h₃, hpq, h₄⟩ := exists_box_of_fibers (hP i) h₁.lt h₂
  -- choose a point of `E x` with the coordinate `t`, where `(t, x)` is a point of a box
  obtain ⟨a₃, b₃, z, h₅, hz, h₆⟩ := exists_box_choice (L := L) m (n := n + 1)
    (E := fun y => {z | z ∈ E (Fin.tail y) ∧ z i = y 0})
    (.ofPred (.and (.mem (hE.comp (.pi fun j => .comp (.apply j.succ) .fst)) .snd)
      (.eq (.comp (.apply i) .snd) (.comp (.apply 0) .fst))))
    (a := Fin.cons p a₂) (b := Fin.cons q b₂) (Fin.cases hpq h₃.lt) fun y hy => by
      have hy' := mem_box_succ_iff.1 hy
      exact h₄ _ (by simpa using hy'.2) _ (by simpa using hy'.1)
  have h₇ : IsSubbox a₂ b₂ (Fin.tail a₃) (Fin.tail b₃) :=
    ⟨fun j => h₅.lt j.succ, fun j => h₅.left j.succ, fun j => h₅.right j.succ⟩
  refine ⟨Fin.tail a₃, Fin.tail b₃, i, a₃ 0, b₃ 0, fun x t => z (Fin.cons t x),
    (h₁.trans h₃).trans h₇, h₅.lt 0, hz.comp (.finCons .snd .fst), fun x hx t ht => ?_⟩
  have h₈ := h₆ (Fin.cons t x) (mem_box_succ_iff.2 ⟨ht, hx⟩)
  simpa using h₈

omit [DenselyOrdered U] [NoMinOrder U] [NoMaxOrder U] in
/-- If none of finitely many families of functions is nowhere coherent on a smaller box and a
smaller interval, then they are coherent on a common smaller box and a common smaller interval. -/
theorem exists_box_forall_isCoherent [TopologicalSpace U] [OrderTopology U] {ι : Type*}
    [Finite ι] {Φ : ι → (Fin n → U) → U → U}
    {a b : Fin n → U} (hab : ∀ i, a i < b i) {p q : U} (hpq : p < q)
    (h : ∀ i a' b' p' q', IsSubbox a b a' b' → p ≤ p' → p' < q' → q' ≤ q →
      ¬ IsNowhereCoherent (Φ i) a' b' p' q') :
    ∃ a' b' p' q', IsSubbox a b a' b' ∧ p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧
      ∀ i, IsCoherent (Φ i) a' b' p' q' := by
  classical
  have _ := Fintype.ofFinite ι
  have hstep (S : Finset ι) : ∃ a' b' p' q', IsSubbox a b a' b' ∧ p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧
      ∀ i ∈ S, IsCoherent (Φ i) a' b' p' q' := by
    induction S using Finset.induction_on with
    | empty => exact ⟨a, b, p, q, .refl hab, le_rfl, hpq, le_rfl, by simp⟩
    | insert i S _ ih =>
      obtain ⟨a₁, b₁, p₁, q₁, hsub, hp, hpq₁, hq, hS⟩ := ih
      have h₁ := h i a₁ b₁ p₁ q₁ hsub hp hpq₁ hq
      unfold IsNowhereCoherent at h₁
      push Not at h₁
      obtain ⟨a₂, b₂, p₂, q₂, hsub₂, hp₂, hpq₂, hq₂, h₂⟩ := h₁
      refine ⟨a₂, b₂, p₂, q₂, hsub.trans hsub₂, hp.trans hp₂, hpq₂, hq₂.trans hq, fun j hj => ?_⟩
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact h₂
      · exact fun w hw w' hw' x hx => hS j hj w (hsub₂.subset hw) w' (hsub₂.subset hw') x
          ⟨hp₂.trans_lt hx.1, hx.2.trans_le hq₂⟩
  obtain ⟨a', b', p', q', h₁, h₂, h₃, h₄, h₅⟩ := hstep Finset.univ
  exact ⟨a', b', p', q', h₁, h₂, h₃, h₄, fun i => h₅ i (Finset.mem_univ i)⟩

end P0010
