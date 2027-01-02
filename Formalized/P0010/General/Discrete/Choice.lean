module

public import Formalized.P0010.General.Discrete.Shift

/-!
# Definable choice for separated tuples

Let `e 0, e 1, …` be a sequence of consecutive elements of an o-minimal structure `U`, and let
`S y`, for `y ∈ U ^ r`, be a definable family of subsets of a sort of `U`. Suppose that `S y` is not
empty for all separated tuples `y` of members of the sequence. We show that there is a definable
map `c` such that `c y ∈ S y` for all separated tuples `y` (`P0010.IsConsecutive.exists_choice`). In
general an o-minimal structure has no definable choice functions.

It suffices to consider subsets of `U`. If the sets `S y` have least elements, or if their first
components (`P0010.firstComponent`) have greatest elements, then we choose these elements. Otherwise
the first component of `S y` is an open interval without end points, and its boundary points have no
immediate successor and no immediate predecessor, respectively. So the first component cannot change
along a sequence of consecutive elements (`P0010.IsConsecutive.eventually_eq_of_ordConnected`). It
follows that it is the same interval for all separated tuples `y`, and we can choose a constant.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

section Component

variable {U : Type w} [LinearOrder U]

/-- The first convex component of a set: the elements `u` of `A` such that `A` contains the interval
between `u` and every smaller element of `A`. -/
def firstComponent (A : Set U) : Set U :=
  {u | u ∈ A ∧ ∀ v ∈ A, v < u → ∀ w, v < w → w < u → w ∈ A}

theorem firstComponent_subset (A : Set U) : firstComponent A ⊆ A := fun _ h => h.1

theorem mem_firstComponent_of_lt {A : Set U} {u v : U} (hu : u ∈ firstComponent A) (hv : v ∈ A)
    (hvu : v < u) : v ∈ firstComponent A :=
  ⟨hv, fun _ hv' _ _ h₁ h₂ => hu.2 _ hv' ((h₁.trans h₂).trans hvu) _ h₁ (h₂.trans hvu)⟩

theorem ordConnected_firstComponent (A : Set U) : (firstComponent A).OrdConnected := by
  refine ⟨fun u hu v hv w hw => ?_⟩
  rcases hw.2.eq_or_lt with rfl | h₁
  · exact hv
  · rcases hw.1.eq_or_lt with rfl | h₂
    · exact hu
    · exact mem_firstComponent_of_lt hv (hv.2 u hu.1 (h₂.trans h₁) w h₂ h₁) h₁

theorem firstComponent_nonempty {A : Set U} (hA : A.IsFiniteUnionOfPointsAndIntervals)
    (hne : A.Nonempty) : (firstComponent A).Nonempty := by
  by_contra hcon
  have h : ∀ u : A, ∃ v : A, ∃ w, (v : U) < w ∧ w < u ∧ w ∉ A := by
    intro ⟨u, hu⟩
    by_contra! h'
    exact hcon ⟨u, hu, fun v hv _ w hvw hwu => h' ⟨v, hv⟩ w hvw hwu⟩
  choose v w h₁ h₂ h₃ using h
  obtain ⟨u₀, hu₀⟩ := hne
  let a : ℕ → A := fun n => v^[n] ⟨u₀, hu₀⟩
  have ha (n : ℕ) : a (n + 1) = v (a n) := Function.iterate_succ_apply' ..
  refine IsDirection.false_of_alternate (R := (· > ·)) (.inr rfl) hA (a := fun n => a n)
    (b := fun n => w (a n)) (fun n => h₂ _) (fun n => ?_) (fun n => (a n).2) fun n => h₃ _
  rw [ha]
  exact h₁ _

end Component

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] [LinearOrder U] [L.IsOrdered]
  [L.OrderedStructure U] {R : U → U → Prop} {e : ℕ → U}

theorem definableOver_firstComponent {X : Type*} [PlotSpace L U X] {A : X → Set U}
    (hA : L.DefinableOver (univ : Set U) A) :
    L.DefinableOver (univ : Set U) fun x => firstComponent (A x) := by
  refine .ofPred (P := fun x u => u ∈ A x ∧ ∀ v, v ∈ A x → v < u → ∀ w, v < w → w < u → w ∈ A x)
    (.and (.mem (hA.comp .fst) .snd) (.forall_elem (P := fun (p : X × U) v => v ∈ A p.1 →
      v < p.2 → ∀ w, v < w → w < p.2 → w ∈ A p.1) (.imp (.mem (hA.comp (.comp .fst .fst)) .snd)
        (.imp (.lt .snd (.comp .snd .fst)) (.forall_elem (P := fun (q : (X × U) × U) w => q.2 < w →
          w < q.1.2 → w ∈ A q.1.1) ?_)))))
  exact .imp (.lt (.comp .snd .fst) .snd) (.imp (.lt .snd (.comp .snd (.comp .fst .fst)))
    (.mem (hA.comp (.comp .fst (.comp .fst .fst))) .snd))

variable [L.IsOMinimal U]

/-- Let `A u` be a definable family of nonempty sets without a first element in the direction `Q`.
Along the sequence, the set of all elements after an element of `A u` is eventually constant. -/
theorem IsConsecutive.eventually_eq_closure (he : IsConsecutive R e) {A : U → Set U}
    (hA : L.DefinableOver (univ : Set U) A) {Q : U → U → Prop} (hQ : IsDirection Q)
    (h : ∀ᶠ n in atTop, (A (e n)).Nonempty ∧ ∀ a ∈ A (e n), ∃ a' ∈ A (e n), Q a' a) :
    ∀ᶠ n in atTop, {v | ∃ a ∈ A (e (n + 1)), Q a v} = {v | ∃ a ∈ A (e n), Q a v} := by
  have hnext := he.isDirection.definableOver_next (L := L)
  let B : U → Set U := fun u => {v | ∃ a ∈ A u, Q a v}
  have hB : L.DefinableOver (univ : Set U) B :=
    .ofPred (P := fun u v => ∃ a, a ∈ A u ∧ Q a v) (.exists_elem
      (P := fun (p : U × U) a => a ∈ A p.1 ∧ Q a p.2)
        (.and (.mem (hA.comp (.comp .fst .fst)) .snd) (hQ.definable .snd (.comp .snd .fst))))
  have h₁ : L.IsDefinableSetOver (univ : Set U) {u | ∀ v, v ∈ B (next R u) ↔ v ∈ B u} :=
    .forall_elem (P := fun u v => v ∈ B (next R u) ↔ v ∈ B u)
      (.iff (.mem (hB.comp (hnext.comp .fst)) .snd) (.mem (hB.comp .fst) .snd))
  rcases he.eventually_mem_or h₁ with h₁ | h₁
  · refine h₁.mono fun n hn => Set.ext fun v => ?_
    have h₂ := hn v
    rwa [he.next_apply] at h₂
  exfalso
  have h₂ : L.IsDefinableSetOver (univ : Set U) {u | ∀ v, v ∈ B u} :=
    .forall_elem (P := fun u v => v ∈ B u) (.mem (hB.comp .fst) .snd)
  rcases he.eventually_mem_or h₂ with h₂ | h₂
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h₁.and h₂)
    refine (hN N le_rfl).1 fun v => ?_
    rw [he.next_apply]
    exact ⟨fun _ => (hN N le_rfl).2 v, fun _ => (hN (N + 1) (by omega)).2 v⟩
  -- the set is an open ray, and its end point is a definable function
  have hray : ∀ᶠ n in atTop, ∃ c, ∀ v, v ∈ B (e n) ↔ Q c v := by
    filter_upwards [h, h₂] with n hn hn'
    have hBd : L.IsDefinableSetOver (univ : Set U) (B (e n)) :=
      hB.isDefinableSetOver (.const_sort (e n))
    have hfin := (isDefinableSetOver_iff_definable₁.1 hBd).isFiniteUnionOfPointsAndIntervals
    have hne : (B (e n)).Nonempty := by
      obtain ⟨a, ha⟩ := hn.1
      obtain ⟨a', ha', h'⟩ := hn.2 a ha
      exact ⟨a, a', ha', h'⟩
    have huniv : B (e n) ≠ univ := fun h' => hn' fun v => h' ▸ mem_univ v
    -- the end point does not belong to the set
    have hend (c : U) (hc : c ∈ B (e n)) : ¬ ∀ v ∈ B (e n), c = v ∨ Q c v := by
      intro h'
      obtain ⟨a, ha, hac⟩ := hc
      obtain ⟨a', ha', h''⟩ := hn.2 a ha
      rcases h' a ⟨a', ha', h''⟩ with rfl | h₃
      · exact hQ.irrefl _ hac
      · exact hQ.irrefl _ (hQ.trans h₃ hac)
    rcases hQ with rfl | rfl
    · obtain ⟨c, hc | hc⟩ := hfin.exists_Ici_or_Ioi_of_isUpperSet hne huniv
        fun v v' hv ⟨a, ha, hav⟩ => ⟨a, ha, lt_of_lt_of_le hav hv⟩
      · refine (hend c (by rw [hc]; exact self_mem_Ici) fun v hv => ?_).elim
        rw [hc] at hv
        exact (mem_Ici.1 hv).eq_or_lt
      · exact ⟨c, fun v => by rw [hc]; exact mem_Ioi⟩
    · obtain ⟨c, hc | hc⟩ := hfin.exists_Iic_or_Iio_of_isLowerSet hne huniv
        fun v v' hv ⟨a, ha, hav⟩ => ⟨a, ha, lt_of_le_of_lt hv hav⟩
      · refine (hend c (by rw [hc]; exact self_mem_Iic) fun v hv => ?_).elim
        rw [hc] at hv
        exact (mem_Iic.1 hv).eq_or_lt.imp Eq.symm id
      · exact ⟨c, fun v => by rw [hc]; exact mem_Iio⟩
  have : Nonempty U := ⟨e 0⟩
  obtain ⟨c, hc, hc'⟩ := exists_definableOver_eq (L := L) (U := U) (X := U) (Y := U)
    (P := fun u c => ∀ v, v ∈ B u ↔ Q c v) (.forall_elem
      (P := fun (p : U × U) v => v ∈ B p.1 ↔ Q p.2 v)
        (.iff (.mem (hB.comp (.comp .fst .fst)) .snd) (hQ.definable (.comp .snd .fst) .snd)))
      fun u c c' h₃ h₄ => by
        rcases hQ.trichotomy c c' with h₅ | h₅ | h₅
        · exact (hQ.irrefl _ ((h₄ c').1 ((h₃ c').2 h₅))).elim
        · exact h₅
        · exact (hQ.irrefl _ ((h₃ c).1 ((h₄ c).2 h₅))).elim
  have hBc : ∀ᶠ n in atTop, ∀ v, v ∈ B (e n) ↔ Q (c (e n)) v := by
    refine hray.mono fun n ⟨c', hn⟩ => ?_
    rwa [hc' _ _ hn]
  rcases he.eventually_eq_or_covers hc with h₃ | ⟨Q', hQ', h₃⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ((h₁.and hBc).and h₃)
    refine (hN N le_rfl).1.1 fun v => ?_
    rw [he.next_apply, (hN N le_rfl).1.2, (hN (N + 1) (by omega)).1.2, (hN N le_rfl).2]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.and hBc).and h₃)
    have hN₀ := hN N le_rfl
    have hN₁ := hN (N + 1) (by omega)
    rcases hQ'.eq_or_eq_swap hQ with rfl | rfl
    · obtain ⟨a, ha, h₄⟩ := (hN₀.1.2 _).2 hN₀.2.1
      obtain ⟨a', ha', h₅⟩ := hN₀.1.1.2 a ha
      exact hN₀.2.2 a ((hN₀.1.2 a).1 ⟨a', ha', h₅⟩) h₄
    · obtain ⟨a, ha, h₄⟩ := (hN₁.1.2 _).2 hN₀.2.1
      obtain ⟨a', ha', h₅⟩ := hN₁.1.1.2 a ha
      exact hN₀.2.2 a h₄ ((hN₁.1.2 a).1 ⟨a', ha', h₅⟩)

/-- A definable family of nonempty convex sets without least and without greatest elements is
eventually constant along the sequence. -/
theorem IsConsecutive.eventually_eq_of_ordConnected (he : IsConsecutive R e) {A : U → Set U}
    (hA : L.DefinableOver (univ : Set U) A) (h : ∀ᶠ n in atTop, (A (e n)).Nonempty ∧
      (A (e n)).OrdConnected ∧ (∀ a ∈ A (e n), ∃ a' ∈ A (e n), a' < a) ∧
        ∀ a ∈ A (e n), ∃ a' ∈ A (e n), a < a') :
    ∀ᶠ n in atTop, A (e (n + 1)) = A (e n) := by
  have h₁ := he.eventually_eq_closure hA (Q := (· < ·)) (.inl rfl)
    (h.mono fun n hn => ⟨hn.1, hn.2.2.1⟩)
  have h₂ := he.eventually_eq_closure hA (Q := (· > ·)) (.inr rfl)
    (h.mono fun n hn => ⟨hn.1, hn.2.2.2⟩)
  have h₃ : ∀ᶠ n in atTop, A (e n) = {v | ∃ a ∈ A (e n), a < v} ∩ {v | ∃ a ∈ A (e n), a > v} := by
    refine h.mono fun n hn => Set.ext fun v => ⟨fun hv => ⟨hn.2.2.1 v hv, hn.2.2.2 v hv⟩, ?_⟩
    rintro ⟨⟨a, ha, h'⟩, a', ha', h''⟩
    exact hn.2.1.out ha ha' ⟨h'.le, (show v < a' from h'').le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h₁.and h₂).and h₃)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  rw [(hN n hn).2, (hN (n + 1) (by omega)).2, (hN n hn).1.1, (hN n hn).1.2]

/-- Definable choice for separated tuples, for subsets of the structure. -/
theorem IsConsecutive.exists_choice_elem (he : IsConsecutive R e) {r : ℕ}
    {S : (Fin r → U) → Set U} (hS : L.DefinableOver (univ : Set U) S) {D₀ : ℕ}
    (hne : ∀ x, Separated D₀ x → (S fun l => e (x l)).Nonempty) :
    ∃ (c : (Fin r → U) → U) (D : ℕ), L.DefinableOver (univ : Set U) c ∧
      ∀ x, Separated D x → c (fun l => e (x l)) ∈ S fun l => e (x l) := by
  have : Nonempty U := ⟨e 0⟩
  -- first case: there are least elements
  have hP₁ : L.DefinableOver (univ : Set U) fun p : (Fin r → U) × U =>
      p.2 ∈ S p.1 ∧ ∀ v, v ∈ S p.1 → p.2 ≤ v :=
    .and (.mem (hS.comp .fst) .snd) (.forall_elem
      (P := fun (p : (Fin r → U) × U) v => v ∈ S p.1 → p.2 ≤ v)
        (.imp (.mem (hS.comp (.comp .fst .fst)) .snd) (.le (.comp .snd .fst) .snd)))
  have hS₁ : L.IsDefinableSetOver (univ : Set U) {y | ∃ u, u ∈ S y ∧ ∀ v, v ∈ S y → u ≤ v} :=
    .exists_elem hP₁
  obtain ⟨D₁, hD₁ | hD₁⟩ := he.exists_separated hS₁
  · obtain ⟨c, hc, hc'⟩ := exists_definableOver_eq
      (P := fun (y : Fin r → U) u => u ∈ S y ∧ ∀ v, v ∈ S y → u ≤ v) hP₁
      fun y u u' hu hu' => le_antisymm (hu.2 _ hu'.1) (hu'.2 _ hu.1)
    refine ⟨c, D₁, hc, fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := hD₁ x hx
    rw [hc' _ u hu]
    exact hu.1
  -- second case: the first components have greatest elements
  let A : (Fin r → U) → Set U := fun y => firstComponent (S y)
  have hA : L.DefinableOver (univ : Set U) A := definableOver_firstComponent hS
  have hP₂ : L.DefinableOver (univ : Set U) fun p : (Fin r → U) × U =>
      p.2 ∈ A p.1 ∧ ∀ v, v ∈ A p.1 → v ≤ p.2 :=
    .and (.mem (hA.comp .fst) .snd) (.forall_elem
      (P := fun (p : (Fin r → U) × U) v => v ∈ A p.1 → v ≤ p.2)
        (.imp (.mem (hA.comp (.comp .fst .fst)) .snd) (.le .snd (.comp .snd .fst))))
  have hS₂ : L.IsDefinableSetOver (univ : Set U) {y | ∃ u, u ∈ A y ∧ ∀ v, v ∈ A y → v ≤ u} :=
    .exists_elem hP₂
  obtain ⟨D₂, hD₂ | hD₂⟩ := he.exists_separated hS₂
  · obtain ⟨c, hc, hc'⟩ := exists_definableOver_eq
      (P := fun (y : Fin r → U) u => u ∈ A y ∧ ∀ v, v ∈ A y → v ≤ u) hP₂
      fun y u u' hu hu' => le_antisymm (hu'.2 _ hu.1) (hu.2 _ hu'.1)
    refine ⟨c, D₂, hc, fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := hD₂ x hx
    rw [hc' _ u hu]
    exact hu.1.1
  -- third case: the first components are intervals without end points, and they are all equal
  have hcomp (x : Fin r → ℕ) (hx : Separated (max D₀ (max D₁ D₂)) x) :
      (A fun l => e (x l)).Nonempty ∧ (A fun l => e (x l)).OrdConnected ∧
        (∀ a ∈ A fun l => e (x l), ∃ a' ∈ A fun l => e (x l), a' < a) ∧
          ∀ a ∈ A fun l => e (x l), ∃ a' ∈ A fun l => e (x l), a < a' := by
    have hSd : L.IsDefinableSetOver (univ : Set U) (S fun l => e (x l)) :=
      hS.isDefinableSetOver (.const_sort fun l => e (x l))
    refine ⟨firstComponent_nonempty
      (isDefinableSetOver_iff_definable₁.1 hSd).isFiniteUnionOfPointsAndIntervals
      (hne x (hx.mono (le_max_left _ _))), ordConnected_firstComponent _, fun a ha => ?_,
      fun a ha => ?_⟩
    · by_contra! hcon
      refine hD₁ x (hx.mono ((le_max_left _ _).trans (le_max_right _ _))) ⟨a, ha.1, fun v hv => ?_⟩
      by_contra hva
      exact hva (hcon v (mem_firstComponent_of_lt ha hv (not_le.1 hva)))
    · by_contra! hcon
      exact hD₂ x (hx.mono ((le_max_right _ _).trans (le_max_right _ _))) ⟨a, ha, hcon⟩
  have hshift (i : ℕ) : ∃ D, ∀ x, Separated D x →
      (A fun l => e (shiftFrom i x l)) = A fun l => e (x l) := by
    obtain ⟨σ, hσ, hσe⟩ := he.exists_definableOver_shiftFrom (L := L) (m := r) i
    have hS₃ : L.IsDefinableSetOver (univ : Set U) {y | ∀ v, v ∈ A (σ y) ↔ v ∈ A y} :=
      .forall_elem (P := fun y v => v ∈ A (σ y) ↔ v ∈ A y)
        (.iff (.mem (hA.comp (hσ.comp .fst)) .snd) (.mem (hA.comp .fst) .snd))
    obtain ⟨D, hD⟩ := he.exists_separated hS₃
    refine ⟨D, fun x hx => ?_⟩
    have h₁ := hD.resolve_right fun hD' => ?_
    · have h₂ := h₁ x hx
      simp only [mem_ofPred_eq, hσe] at h₂
      exact Set.ext h₂
    obtain ⟨x, τ, hτ, hτe, hxs, hx⟩ :=
      he.exists_path (L := L) r i (max D (max D₀ (max D₁ D₂)))
    have h₂ := he.eventually_eq_of_ordConnected (A := fun u => A (τ u)) (hA.comp hτ)
      (hx.mono fun n hn => by rw [hτe]; exact hcomp _ (hn.mono (le_max_right _ _)))
    obtain ⟨n, hn, hn'⟩ := (h₂.and hx).exists
    refine hD' (x n) (hn'.mono (le_max_left _ _)) ?_
    rw [mem_ofPred_eq, hσe, hxs]
    rw [hτe, hτe] at hn
    exact fun v => by rw [hn]
  choose D' hD' using hshift
  let D := max (max D₀ (max D₁ D₂)) ((Finset.range r).sup D')
  have hconst (x : Fin r → ℕ) (hx : Separated D x) :
      (A fun l => e (x l)) = A fun l : Fin r => e ((l + 1) * D) := by
    refine Separated.eq_of_forall_shiftFrom (F := fun x => A fun l => e (x l)) (fun i x hx => ?_) hx
    by_cases hi : i < r
    · exact hD' i x (hx.mono ((Finset.le_sup (Finset.mem_range.2 hi)).trans (le_max_right _ _)))
    · refine congrArg (fun x' : Fin r → ℕ => A fun l => e (x' l)) (funext fun l => ?_)
      have := l.isLt
      simp only [shiftFrom]
      rw [ite_eq_right (by omega)]
  by_cases hex : ∃ x : Fin r → ℕ, Separated D x
  · obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨u, hu⟩ := (hcomp x₀ (hx₀.mono (le_max_left _ _))).1
    refine ⟨fun _ => u, D, .const_sort u, fun x hx => ?_⟩
    rw [hconst _ hx₀, ← hconst x hx] at hu
    exact hu.1
  · exact ⟨fun _ => Classical.arbitrary U, D, .const_sort _, fun x hx => (hex ⟨x, hx⟩).elim⟩

/-- **Definable choice for separated tuples.** Let `S y`, for `y ∈ U ^ r`, be a definable family of
subsets of a sort such that `S y` is not empty for all separated tuples `y` of members of the
sequence. There is a definable map `c` such that `c y ∈ S y` for all separated tuples `y`. -/
theorem IsConsecutive.exists_choice (he : IsConsecutive R e) {r : ℕ} {Y : Type w'}
    [PlotSpace L U Y] [IsSort L U Y] {S : (Fin r → U) → Set Y}
    (hS : L.DefinableOver (univ : Set U) S) {D₀ : ℕ}
    (hne : ∀ x, Separated D₀ x → (S fun l => e (x l)).Nonempty) :
    ∃ (c : (Fin r → U) → Y) (D : ℕ), L.DefinableOver (univ : Set U) c ∧
      ∀ x, Separated D x → c (fun l => e (x l)) ∈ S fun l => e (x l) := by
  have : Nonempty U := ⟨e 0⟩
  -- finite powers of the structure
  have hpow (k : ℕ) : ∀ {S : (Fin r → U) → Set (Fin k → U)}, L.DefinableOver (univ : Set U) S →
      ∀ {D₀ : ℕ}, (∀ x, Separated D₀ x → (S fun l => e (x l)).Nonempty) →
        ∃ (c : (Fin r → U) → Fin k → U) (D : ℕ), L.DefinableOver (univ : Set U) c ∧
          ∀ x, Separated D x → c (fun l => e (x l)) ∈ S fun l => e (x l) := by
    induction k with
    | zero =>
      intro S _ D₀ hne
      refine ⟨fun _ => ![], D₀, .vecEmpty, fun x hx => ?_⟩
      obtain ⟨y, hy⟩ := hne x hx
      rwa [Subsingleton.elim ![] y]
    | succ k ih =>
      intro S hS D₀ hne
      have hS₁ : L.DefinableOver (univ : Set U) fun y : Fin r → U =>
          {u | ∃ z : Fin k → U, Matrix.vecCons u z ∈ S y} :=
        .ofPred (P := fun (y : Fin r → U) u => ∃ z : Fin k → U, Matrix.vecCons u z ∈ S y)
          (.exists_tuple (P := fun (p : (Fin r → U) × U) z => Matrix.vecCons p.2 z ∈ S p.1)
            (.mem (hS.comp (.comp .fst .fst)) (.vecCons (.comp .snd .fst) .snd)))
      obtain ⟨c₁, D₁, hc₁, h₁⟩ := he.exists_choice_elem hS₁ (D₀ := D₀) fun x hx => by
        obtain ⟨y, hy⟩ := hne x hx
        refine ⟨y 0, Fin.tail y, ?_⟩
        rwa [show Matrix.vecCons (y 0) (Fin.tail y) = y from Fin.cons_self_tail y]
      have hS₂ : L.DefinableOver (univ : Set U) fun y : Fin r → U =>
          {z : Fin k → U | Matrix.vecCons (c₁ y) z ∈ S y} :=
        .ofPred (P := fun (y : Fin r → U) (z : Fin k → U) => Matrix.vecCons (c₁ y) z ∈ S y)
          (.mem (hS.comp .fst) (.vecCons (hc₁.comp .fst) .snd))
      obtain ⟨c₂, D₂, hc₂, h₂⟩ := ih hS₂ h₁
      exact ⟨fun y => Matrix.vecCons (c₁ y) (c₂ y), D₂, .vecCons hc₁ hc₂, h₂⟩
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param L U Y
  have hS' : L.DefinableOver (univ : Set U) fun y : Fin r → U => {z : Fin n → U | π z ∈ S y} :=
    .ofPred (P := fun (y : Fin r → U) (z : Fin n → U) => π z ∈ S y)
      (.mem (hS.comp .fst) (hπ'.comp .snd))
  obtain ⟨c, D, hc, h⟩ := hpow n hS' (D₀ := D₀) fun x hx => by
    obtain ⟨y, hy⟩ := hne x hx
    obtain ⟨z, rfl⟩ := hπ y
    exact ⟨z, hy⟩
  exact ⟨fun y => π (c y), D, hπ'.comp hc, h⟩

end P0010
