module

public import Formalized.P0010.General.Discrete.Choice

/-!
# The dense part and the discrete part of an o-minimal structure

Let `U` be an o-minimal structure with an arbitrary linear order. We say that an element of `U`
belongs to the *dense part* if it has no immediate successor and no immediate predecessor
(`P0010.densePart`). All other elements, with finitely many exceptions, have both an immediate
successor and an immediate predecessor (`P0010.finite_discrete_ends`).

* Every infinite definable set of elements outside of the dense part contains a sequence of
  consecutive elements (`P0010.exists_isConsecutive`).
* Let `X₀` be a set such that definable maps to `X₀` are eventually constant along all sequences of
  consecutive elements (`P0010.ConstantOnSequences`). The dense part has this property
  (`P0010.constantOnSequences_densePart`). Suppose that `Φ y` is a finite subset of `X₀` for every
  `y` outside of the dense part, and that it depends definably on `y`. Then the union of all these
  sets is finite (`P0010.ConstantOnSequences.finite_iUnion`). The same holds for families that are
  indexed by tuples of elements outside of the dense part
  (`P0010.ConstantOnSequences.finite_iUnion_tuple`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

/-- The set of all elements without immediate successor and without immediate predecessor. -/
def densePart (U : Type w) [LinearOrder U] : Set U := {x | (∀ y, ¬ x ⋖ y) ∧ ∀ y, ¬ y ⋖ x}

theorem isConsecutive_lt_iff {U : Type w} [LinearOrder U] {e : ℕ → U} :
    IsConsecutive (· < ·) e ↔ ∀ n, e n ⋖ e (n + 1) :=
  ⟨fun h n => ⟨h.rel n, fun c hc hc' => h.not_between n c hc hc'⟩,
    fun h => ⟨.inl rfl, fun n => (h n).1, fun n _ hc hc' => (h n).2 hc hc'⟩⟩

theorem isConsecutive_gt_iff {U : Type w} [LinearOrder U] {e : ℕ → U} :
    IsConsecutive (· > ·) e ↔ ∀ n, e (n + 1) ⋖ e n :=
  ⟨fun h n => ⟨h.rel n, fun c hc hc' => h.not_between n c hc' hc⟩,
    fun h => ⟨.inr rfl, fun n => (h n).1, fun n _ hc hc' => (h n).2 hc' hc⟩⟩

/-- Let `I` be a convex set whose elements have immediate successors in the direction `R`. If there
are infinitely many elements of `I` after `x₀ ∈ I`, then `I` contains a sequence of consecutive
elements. -/
theorem exists_isConsecutive_of_infinite {U : Type w} [LinearOrder U] {R : U → U → Prop}
    (hR : IsDirection R) {I : Set U} (hI : I.OrdConnected)
    (hnext : ∀ x ∈ I, ∃ y, R x y ∧ ∀ c, R x c → ¬ R c y) {x₀ : U} (hx₀ : x₀ ∈ I)
    (hinf : {w | w ∈ I ∧ R x₀ w}.Infinite) : ∃ e, IsConsecutive R e ∧ ∀ n, e n ∈ I := by
  have hstep : ∀ x : {x | x ∈ I ∧ {w | w ∈ I ∧ R x w}.Infinite},
      ∃ y : {x | x ∈ I ∧ {w | w ∈ I ∧ R x w}.Infinite}, R x y ∧ ∀ c, R x c → ¬ R c y := by
    rintro ⟨x, hx, hxinf⟩
    obtain ⟨y, hy, hy'⟩ := hnext x hx
    have hsub : {w | w ∈ I ∧ R x w} ⊆ insert y {w | w ∈ I ∧ R y w} := by
      rintro w ⟨hw, hxw⟩
      rcases hR.trichotomy w y with h | h | h
      · exact (hy' w hxw h).elim
      · exact .inl h
      · exact .inr ⟨hw, h⟩
    have hyinf : {w | w ∈ I ∧ R y w}.Infinite := fun hfin => hxinf ((hfin.insert y).subset hsub)
    obtain ⟨w, hw, hyw⟩ := hyinf.nonempty
    have hyI : y ∈ I := by
      rcases hR with rfl | rfl
      · exact hI.out hx hw ⟨le_of_lt hy, le_of_lt hyw⟩
      · exact hI.out hw hx ⟨le_of_lt hyw, le_of_lt hy⟩
    exact ⟨⟨y, hyI, hyinf⟩, hy, hy'⟩
  choose f hf hf' using hstep
  let e : ℕ → {x | x ∈ I ∧ {w | w ∈ I ∧ R x w}.Infinite} := fun n => f^[n] ⟨x₀, hx₀, hinf⟩
  have he (n : ℕ) : e (n + 1) = f (e n) := Function.iterate_succ_apply' ..
  refine ⟨fun n => e n, ⟨hR, fun n => ?_, fun n => ?_⟩, fun n => (e n).2.1⟩
  · rw [he]
    exact hf _
  · rw [he]
    exact hf' _

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] [LinearOrder U] [L.IsOrdered]
  [L.OrderedStructure U]

theorem definable_covBy {X : Type*} [PlotSpace L U X] {f g : X → U}
    (hf : L.DefinableOver (univ : Set U) f) (hg : L.DefinableOver (univ : Set U) g) :
    L.DefinableOver (univ : Set U) fun x => f x ⋖ g x :=
  (congrArg (L.DefinableOver (univ : Set U)) (funext fun _ => propext
    ⟨fun h => ⟨h.1, fun c hc hc' => h.2 c hc hc'⟩, fun h => ⟨h.1, fun _ hc hc' => h.2 hc hc'⟩⟩)).mp
      (IsDirection.definable_covers (R := (· < ·)) (.inl rfl) hf hg)

theorem definable_densePart : L.IsDefinableSetOver (univ : Set U) (densePart U) :=
  .and (.forall_elem (P := fun x y => ¬ x ⋖ y) (.not (definable_covBy .fst .snd)))
    (.forall_elem (P := fun x y => ¬ y ⋖ x) (.not (definable_covBy .snd .fst)))

/-- An open interval or an open ray is definable. -/
theorem definable_of_isOpenIntervalOrRay {I : Set U} (hI : I.IsOpenIntervalOrRay) :
    L.IsDefinableSetOver (univ : Set U) I := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact .const_prop False
  · exact .const_prop True
  · exact .lt .id (.const_sort b)
  · exact .lt (.const_sort a) .id
  · exact .and (.lt (.const_sort a) .id) (.lt .id (.const_sort b))

theorem ordConnected_of_isOpenIntervalOrRay {I : Set U} (hI : I.IsOpenIntervalOrRay) :
    I.OrdConnected := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ordConnected_empty
  · exact ordConnected_univ
  · exact ordConnected_Iio
  · exact ordConnected_Ioi
  · exact ordConnected_Ioo

variable [L.IsOMinimal U]

/-- A definable set is the union of a finite set and finitely many convex definable sets. -/
theorem exists_finite_convex {S : Set U} (hS : L.IsDefinableSetOver (univ : Set U) S) :
    ∃ (P : Set U) (ℐ : Set (Set U)), P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.OrdConnected ∧
      L.IsDefinableSetOver (univ : Set U) I ∧ I ⊆ S) ∧ S ⊆ P ∪ ⋃₀ ℐ := by
  obtain ⟨P, ℐ, hP, hℐ, hI, h⟩ :=
    (isDefinableSetOver_iff_definable₁.1 hS).isFiniteUnionOfPointsAndIntervals
  refine ⟨P, ℐ, hP, hℐ, fun I hI' => ⟨ordConnected_of_isOpenIntervalOrRay (hI I hI'),
    definable_of_isOpenIntervalOrRay (hI I hI'), ?_⟩, h.subset⟩
  rw [h]
  exact (subset_sUnion_of_mem hI').trans subset_union_right

/-- An infinite definable set contains an infinite convex definable set. -/
theorem exists_infinite_convex {S : Set U} (hS : L.IsDefinableSetOver (univ : Set U) S)
    (hinf : S.Infinite) : ∃ I ⊆ S, I.OrdConnected ∧ I.Infinite ∧
      L.IsDefinableSetOver (univ : Set U) I := by
  obtain ⟨P, ℐ, hP, hℐ, hI, h⟩ := exists_finite_convex hS
  by_contra! hcon
  refine hinf ((hP.union (hℐ.sUnion fun I hI' => ?_)).subset h)
  by_contra hIinf
  exact hcon I (hI I hI').2.2 (hI I hI').1 hIinf (hI I hI').2.1

/-- A nonempty definable set that is bounded above has a least upper bound. -/
theorem exists_isLUB {S : Set U} (hS : L.IsDefinableSetOver (univ : Set U) S)
    (hne : S.Nonempty) (hbdd : BddAbove S) : ∃ c, IsLUB S c := by
  have hB : L.IsDefinableSetOver (univ : Set U) (upperBounds S) :=
    .forall_elem (P := fun u s => s ∈ S → s ≤ u) (.imp (hS.comp .snd) (.le .snd .fst))
  by_cases hB' : upperBounds S = univ
  · obtain ⟨s, hs⟩ := hne
    have h (u : U) : u ∈ upperBounds S := hB' ▸ mem_univ u
    exact ⟨s, h s, fun u _ => h u hs⟩
  · rcases (isDefinableSetOver_iff_definable₁.1
      hB).isFiniteUnionOfPointsAndIntervals.exists_Ici_or_Ioi_of_isUpperSet hbdd hB'
      (fun _ _ hu h₁ _ hx => (h₁ hx).trans hu) with ⟨c, hc | hc⟩
    · exact ⟨c, by rw [IsLUB, hc]; exact isLeast_Ici⟩
    · have hc' : c ∉ upperBounds S := by rw [hc]; exact lt_irrefl c
      obtain ⟨s, hs, hcs⟩ : ∃ s ∈ S, c < s := by
        by_contra! h
        exact hc' h
      have hs' : s ∈ upperBounds S := by rw [hc]; exact hcs
      exact ⟨s, hs', fun u hu => hu hs⟩

/-- A function that is locally constant on a convex set is constant on this set, if its fibres are
definable. -/
theorem eq_of_locally_eq {α : Type*} {Φ : U → α}
    (hΦ : ∀ y, L.IsDefinableSetOver (univ : Set U) {t | Φ t = Φ y}) {I : Set U}
    (hI : I.OrdConnected)
    (hr : ∀ t ∈ I, (∃ s ∈ I, t < s) → ∃ t', t < t' ∧ ∀ w, t ≤ w → w ≤ t' → Φ w = Φ t)
    (hl : ∀ t ∈ I, (∃ s ∈ I, s < t) → ∃ t', t' < t ∧ ∀ w, t' ≤ w → w ≤ t → Φ w = Φ t) :
    ∀ y ∈ I, ∀ y' ∈ I, Φ y = Φ y' := by
  have key : ∀ y ∈ I, ∀ y' ∈ I, y ≤ y' → Φ y = Φ y' := by
    intro y hy y' hy' hyy'
    by_contra hne
    let T : Set U := {t | (y ≤ t ∧ t ≤ y') ∧ ∀ s, y ≤ s → s ≤ t → Φ s = Φ y}
    have hT : L.IsDefinableSetOver (univ : Set U) T :=
      .and (.and (.le (.const_sort y) .id) (.le .id (.const_sort y'))) (.forall_elem
        (P := fun t s => y ≤ s → s ≤ t → Φ s = Φ y) (.imp (.le (.const_sort y) .snd)
          (.imp (.le .snd .fst) (DefinableOver.comp (hΦ y) .snd))))
    obtain ⟨t₀, ht₀⟩ := exists_isLUB hT
      ⟨y, ⟨le_rfl, hyy'⟩, fun s hs hs' => by rw [le_antisymm hs' hs]⟩ ⟨y', fun t ht => ht.1.2⟩
    have h₁ : y ≤ t₀ := ht₀.1 ⟨⟨le_rfl, hyy'⟩, fun s hs hs' => by rw [le_antisymm hs' hs]⟩
    have h₂ : t₀ ≤ y' := ht₀.2 fun t ht => ht.1.2
    have ht₀I : t₀ ∈ I := hI.out hy hy' ⟨h₁, h₂⟩
    have ht₀T : ∀ s, y ≤ s → s ≤ t₀ → Φ s = Φ y := by
      intro s hs hs'
      rcases h₁.eq_or_lt with h₃ | h₃
      · rw [le_antisymm (hs'.trans h₃.ge) hs]
      · obtain ⟨t', ht', h₄⟩ := hl t₀ ht₀I ⟨y, hy, h₃⟩
        obtain ⟨t, ht, htt'⟩ := (lt_isLUB_iff ht₀).1 ht'
        rcases le_or_gt s t with h₅ | h₅
        · exact ht.2 s hs h₅
        · rw [h₄ s (htt'.trans h₅).le hs', ← h₄ t htt'.le (ht₀.1 ht), ht.2 t ht.1.1 le_rfl]
    have h₃ : t₀ < y' := lt_of_le_of_ne h₂ fun h => hne (h ▸ ht₀T t₀ h₁ le_rfl).symm
    obtain ⟨t', ht', h₄⟩ := hr t₀ ht₀I ⟨y', hy', h₃⟩
    have h₅ : min t' y' ∈ T := by
      refine ⟨⟨h₁.trans (lt_min ht' h₃).le, min_le_right _ _⟩, fun s hs hs' => ?_⟩
      rcases le_or_gt s t₀ with h₆ | h₆
      · exact ht₀T s hs h₆
      · rw [h₄ s h₆.le (hs'.trans (min_le_left _ _)), ht₀T t₀ h₁ le_rfl]
    exact absurd (ht₀.1 h₅) (not_le.2 (lt_min ht' h₃))
  intro y hy y' hy'
  rcases le_total y y' with h | h
  · exact key y hy y' hy' h
  · exact (key y' hy' y hy h).symm

include L in
/-- Almost all elements outside of the dense part have both an immediate successor and an immediate
predecessor. -/
theorem finite_discrete_ends :
    {x : U | x ∉ densePart U ∧ ¬ ((∃ y, x ⋖ y) ∧ ∃ y, y ⋖ x)}.Finite := by
  have h₁ : L.IsDefinableSetOver (univ : Set U) {x : U | ∃ y, x ⋖ y} :=
    .exists_elem (P := fun x y => x ⋖ y) (definable_covBy .fst .snd)
  have h₂ : L.IsDefinableSetOver (univ : Set U) {x : U | ∃ y, y ⋖ x} :=
    .exists_elem (P := fun x y => y ⋖ x) (definable_covBy .snd .fst)
  have hS : L.IsDefinableSetOver (univ : Set U) {x : U | (∃ y, x ⋖ y) ∧ ¬ ∃ y, y ⋖ x} :=
    .and h₁ (.not h₂)
  have hS' : L.IsDefinableSetOver (univ : Set U) {x : U | (∃ y, y ⋖ x) ∧ ¬ ∃ y, x ⋖ y} :=
    .and h₂ (.not h₁)
  have hfin : {x : U | (∃ y, x ⋖ y) ∧ ¬ ∃ y, y ⋖ x}.Finite := by
    by_contra hinf
    obtain ⟨I, hIS, hI, hIinf, -⟩ := exists_infinite_convex hS hinf
    obtain ⟨x, hx, x', hx', hxx'⟩ := hIinf.nontrivial.exists_lt
    obtain ⟨y, hy⟩ := (hIS hx).1
    exact (hIS (hI.out hx hx' ⟨hy.1.le, hy.ge_of_gt hxx'⟩)).2 ⟨x, hy⟩
  have hfin' : {x : U | (∃ y, y ⋖ x) ∧ ¬ ∃ y, x ⋖ y}.Finite := by
    by_contra hinf
    obtain ⟨I, hIS, hI, hIinf, -⟩ := exists_infinite_convex hS' hinf
    obtain ⟨x, hx, x', hx', hxx'⟩ := hIinf.nontrivial.exists_lt
    obtain ⟨y, hy⟩ := (hIS hx').1
    exact (hIS (hI.out hx hx' ⟨hy.le_of_lt hxx', hy.1.le⟩)).2 ⟨x', hy⟩
  refine (hfin.union hfin').subset fun x hx => ?_
  obtain ⟨hx, hx'⟩ := hx
  by_cases h : ∃ y, x ⋖ y
  · exact .inl ⟨h, fun h' => hx' ⟨h, h'⟩⟩
  · by_cases h' : ∃ y, y ⋖ x
    · exact .inr ⟨h', h⟩
    · exact (hx ⟨not_exists.1 h, not_exists.1 h'⟩).elim

/-- An infinite definable set of elements outside of the dense part contains a sequence of
consecutive elements. -/
theorem exists_isConsecutive {A : Set U} (hA : L.IsDefinableSetOver (univ : Set U) A)
    (hinf : A.Infinite) (hAd : ∀ x ∈ A, x ∉ densePart U) :
    ∃ (R : U → U → Prop) (e : ℕ → U), IsConsecutive R e ∧ ∀ n, e n ∈ A := by
  have hS : L.IsDefinableSetOver (univ : Set U)
      {x | x ∈ A ∧ (∃ y, x ⋖ y) ∧ ∃ y, y ⋖ x} :=
    .and hA (.and (.exists_elem (P := fun x y => x ⋖ y) (definable_covBy .fst .snd))
      (.exists_elem (P := fun x y => y ⋖ x) (definable_covBy .snd .fst)))
  have hSinf : {x | x ∈ A ∧ (∃ y, x ⋖ y) ∧ ∃ y, y ⋖ x}.Infinite := by
    intro hfin
    refine hinf ((hfin.union (finite_discrete_ends (L := L) (U := U))).subset fun x hx => ?_)
    by_cases h : (∃ y, x ⋖ y) ∧ ∃ y, y ⋖ x
    · exact .inl ⟨hx, h⟩
    · exact .inr ⟨hAd x hx, h⟩
  obtain ⟨I, hIS, hI, hIinf, -⟩ := exists_infinite_convex hS hSinf
  obtain ⟨x₀, hx₀⟩ := hIinf.nonempty
  by_cases hup : {w | w ∈ I ∧ x₀ < w}.Infinite
  · obtain ⟨e, he, heI⟩ := exists_isConsecutive_of_infinite (R := (· < ·)) (.inl rfl) hI
      (fun x hx => (hIS hx).2.1.imp fun y hy => ⟨hy.1, fun c hc hc' => hy.2 hc hc'⟩) hx₀ hup
    exact ⟨_, e, he, fun n => (hIS (heI n)).1⟩
  · have hdown : {w | w ∈ I ∧ x₀ > w}.Infinite := by
      intro hfin
      refine hIinf (((not_infinite.1 hup).union (hfin.union (finite_singleton x₀))).subset
        fun w hw => ?_)
      rcases lt_trichotomy x₀ w with h | h | h
      · exact .inl ⟨hw, h⟩
      · exact .inr (.inr h.symm)
      · exact .inr (.inl ⟨hw, h⟩)
    obtain ⟨e, he, heI⟩ := exists_isConsecutive_of_infinite (R := (· > ·)) (.inr rfl) hI
      (fun x hx => (hIS hx).2.2.imp fun y hy => ⟨hy.1, fun c hc hc' => hy.2 hc' hc⟩) hx₀ hdown
    exact ⟨_, e, he, fun n => (hIS (heI n)).1⟩

/-! ### Definable maps that are constant along sequences -/

variable (L U) in
/-- Every definable map from `U` whose values on a sequence of consecutive elements belong to `X₀`
is eventually constant along this sequence. -/
def ConstantOnSequences {X : Type w'} [PlotSpace L U X] (X₀ : Set X) : Prop :=
  ∀ (R : U → U → Prop) (e : ℕ → U), IsConsecutive R e → ∀ f : U → X,
    L.DefinableOver (univ : Set U) f → (∀ n, f (e n) ∈ X₀) → ∃ N, ∀ n, N ≤ n → f (e n) = f (e N)

/-- Definable maps to the dense part are eventually constant along sequences of consecutive
elements. -/
theorem constantOnSequences_densePart : ConstantOnSequences L U (densePart U) := by
  intro R e he f hf hfe
  rcases he.eventually_eq_or_covers hf with h | ⟨Q, hQ, h⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n hn).trans ih
  · obtain ⟨n, hn⟩ := h.exists
    rcases hQ with rfl | rfl
    · exact ((hfe n).1 _ ⟨hn.1, fun c hc hc' => hn.2 c hc hc'⟩).elim
    · exact ((hfe n).2 _ ⟨hn.1, fun c hc hc' => hn.2 c hc' hc⟩).elim

variable {X : Type w'} [PlotSpace L U X] [IsSort L U X] {X₀ : Set X}

/-- **Families of finite sets over the discrete part.** Let `Φ y` be a finite subset of `X₀` for
every `y` outside of the dense part, such that `Φ` is definable. Then the union of all these sets is
finite. -/
theorem ConstantOnSequences.finite_iUnion (h : ConstantOnSequences L U X₀) {Φ : U → Set X}
    (hΦ : L.DefinableOver (univ : Set U) Φ)
    (hfin : ∀ y, y ∉ densePart U → (Φ y).Finite ∧ Φ y ⊆ X₀) :
    (⋃ y ∈ (densePart U)ᶜ, Φ y).Finite := by
  -- the elements where the set `Φ y` changes
  let B : Set U := {y | ∃ y', y ⋖ y' ∧ ∃ z, ¬ (z ∈ Φ y' ↔ z ∈ Φ y)}
  have hB : L.IsDefinableSetOver (univ : Set U) B :=
    .exists_elem (P := fun y y' => y ⋖ y' ∧ ∃ z, ¬ (z ∈ Φ y' ↔ z ∈ Φ y))
      (.and (definable_covBy .fst .snd) (.exists_sort
        (P := fun (p : U × U) z => ¬ (z ∈ Φ p.2 ↔ z ∈ Φ p.1))
          (.not (.iff (.mem (hΦ.comp (.comp .snd .fst)) .snd)
            (.mem (hΦ.comp (.comp .fst .fst)) .snd)))))
  have hBfin : B.Finite := by
    by_contra hinf
    obtain ⟨R, e, he, heB⟩ := exists_isConsecutive hB hinf
      fun x ⟨y, hy, _⟩ hx => hx.1 y hy
    -- choose elements that belong to exactly one of two consecutive sets
    let S : (Fin 1 → U) → Set X := fun y => {z | ∃ y', y 0 ⋖ y' ∧ ¬ (z ∈ Φ y' ↔ z ∈ Φ (y 0))}
    have hS : L.DefinableOver (univ : Set U) S := by
      refine .ofPred (P := fun (y : Fin 1 → U) z => ∃ y', y 0 ⋖ y' ∧
        ¬ (z ∈ Φ y' ↔ z ∈ Φ (y 0))) (.exists_elem (P := fun (p : (Fin 1 → U) × X) y' =>
          p.1 0 ⋖ y' ∧ ¬ (p.2 ∈ Φ y' ↔ p.2 ∈ Φ (p.1 0))) ?_)
      have h₀ : L.DefinableOver (univ : Set U) fun q : ((Fin 1 → U) × X) × U => q.1.1 0 :=
        (DefinableOver.apply 0).comp (.comp .fst .fst)
      exact .and (definable_covBy h₀ .snd) (.not (.iff (.mem (hΦ.comp .snd) (.comp .snd .fst))
        (.mem (hΦ.comp h₀) (.comp .snd .fst))))
    obtain ⟨c, D, hc, hcS⟩ := he.exists_choice hS (D₀ := 0) fun x _ => by
      obtain ⟨y', hy', z, hz⟩ := heB (x 0)
      exact ⟨z, y', hy', hz⟩
    have he' := he.comp_add D
    have hf : L.DefinableOver (univ : Set U) fun u : U => c fun _ => u := hc.comp (.pi fun _ => .id)
    have hfS (n : ℕ) : ∃ y', e (n + D) ⋖ y' ∧
        ¬ ((c fun _ => e (n + D)) ∈ Φ y' ↔ (c fun _ => e (n + D)) ∈ Φ (e (n + D))) :=
      hcS (fun _ => n + D) ⟨fun _ => Nat.le_add_left D n, fun i j hij => absurd hij (by omega)⟩
    obtain ⟨N, hN⟩ := h R _ he' _ hf fun n => by
      obtain ⟨y', hy', hz⟩ := hfS n
      by_cases h₁ : (c fun _ => e (n + D)) ∈ Φ y'
      · exact (hfin y' fun hd => hd.2 _ hy').2 h₁
      · by_cases h₂ : (c fun _ => e (n + D)) ∈ Φ (e (n + D))
        · exact (hfin _ fun hd => hd.1 _ hy').2 h₂
        · exact (hz ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩).elim
    -- a fixed element cannot belong to exactly one of two consecutive sets infinitely often
    obtain ⟨z, hz⟩ : ∃ z, z = c fun _ => e (N + D) := ⟨_, rfl⟩
    have hz' (n : ℕ) (hn : N ≤ n) : ∃ y', e (n + D) ⋖ y' ∧ ¬ (z ∈ Φ y' ↔ z ∈ Φ (e (n + D))) := by
      have h₁ := hfS n
      rwa [show (c fun _ => e (n + D)) = z from (hN n hn).trans hz.symm] at h₁
    have hzd : L.IsDefinableSetOver (univ : Set U) {y | z ∈ Φ y} :=
      (.mem hΦ (.const_sort z) : L.DefinableOver (univ : Set U) fun y => z ∈ Φ y)
    have hconst : ∃ N', ∀ n, N' ≤ n → (z ∈ Φ (e (n + 1)) ↔ z ∈ Φ (e n)) := by
      rcases he.eventually_mem_or hzd with h₁ | h₁
      · obtain ⟨N', hN'⟩ := eventually_atTop.1 h₁
        exact ⟨N', fun n hn => ⟨fun _ => hN' n hn, fun _ => hN' (n + 1) (by omega)⟩⟩
      · obtain ⟨N', hN'⟩ := eventually_atTop.1 h₁
        exact ⟨N', fun n hn => ⟨fun h => (hN' (n + 1) (by omega) h).elim,
          fun h => (hN' n hn h).elim⟩⟩
    obtain ⟨N', hN'⟩ := hconst
    rcases he.isDirection with rfl | rfl
    · obtain ⟨y', hy', h₁⟩ := hz' (max N N') (le_max_left _ _)
      rw [hy'.unique_right (isConsecutive_lt_iff.1 he _)] at h₁
      exact h₁ (hN' _ (by omega))
    · obtain ⟨y', hy', h₁⟩ := hz' (max N N' + 1) (by omega)
      rw [show max N N' + 1 + D = max N N' + D + 1 by omega] at hy' h₁
      rw [hy'.unique_right (isConsecutive_gt_iff.1 he _)] at h₁
      exact h₁ (hN' _ (by omega)).symm
  -- outside of a finite set the map `Φ` is locally constant
  let K : Set U := {y | (((∃ y', y ⋖ y') ∧ ∃ y', y' ⋖ y) ∧ y ∉ B)}
  have hK : L.IsDefinableSetOver (univ : Set U) K :=
    .and (.and (.exists_elem (P := fun x y => x ⋖ y) (definable_covBy .fst .snd))
      (.exists_elem (P := fun x y => y ⋖ x) (definable_covBy .snd .fst))) (.not hB)
  obtain ⟨P, ℐ, hP, hℐ, hI, hKsub⟩ := exists_finite_convex hK
  have hconst : ∀ I ∈ ℐ, ∀ y ∈ I, ∀ y' ∈ I, Φ y = Φ y' := by
    intro I hI'
    obtain ⟨hIc, -, hIK⟩ := hI I hI'
    have hnotB (y y' : U) (hy : y ∈ I) (hyy' : y ⋖ y') : Φ y' = Φ y := by
      by_contra hne
      refine (hIK hy).2 ⟨y', hyy', ?_⟩
      by_contra! hcon
      exact hne (Set.ext hcon)
    refine eq_of_locally_eq (L := L) (fun y => ?_) hIc (fun t ht _ => ?_) fun t ht hs => ?_
    · refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun t => propext ?_)).mp
        (.forall_sort (P := fun t z => z ∈ Φ t ↔ z ∈ Φ y) (.iff (.mem (hΦ.comp .fst) .snd)
          (DefinableOver.comp (hΦ.isDefinableSetOver (.const_sort y)) .snd)))
      exact Set.ext_iff.symm
    · obtain ⟨t', ht'⟩ := (hIK ht).1.1
      refine ⟨t', ht'.1, fun w hw hw' => ?_⟩
      rcases ht'.eq_or_eq hw hw' with rfl | rfl
      · rfl
      · exact hnotB _ _ ht ht'
    · obtain ⟨t', ht'⟩ := (hIK ht).1.2
      obtain ⟨s, hs, hst⟩ := hs
      have h₁ : t' ∈ I := hIc.out hs ht ⟨ht'.le_of_lt hst, ht'.1.le⟩
      refine ⟨t', ht'.1, fun w hw hw' => ?_⟩
      rcases ht'.eq_or_eq hw hw' with rfl | rfl
      · exact (hnotB _ _ h₁ ht').symm
      · rfl
  have hsub : (⋃ y ∈ (densePart U)ᶜ, Φ y) ⊆
      (⋃ y ∈ ({x : U | x ∉ densePart U ∧ ¬ ((∃ y, x ⋖ y) ∧ ∃ y, y ⋖ x)} ∪ (B ∪ P)) ∩
        (densePart U)ᶜ, Φ y) ∪ ⋃ I ∈ ℐ, ⋃ y ∈ I, Φ y := by
    refine iUnion₂_subset fun y hy => ?_
    by_cases hyK : y ∈ K
    · rcases hKsub hyK with h₁ | ⟨I, hI', hyI⟩
      · refine subset_union_of_subset_left (subset_biUnion_of_mem (u := Φ) ?_) _
        exact ⟨.inr (.inr h₁), hy⟩
      · exact subset_union_of_subset_right ((subset_biUnion_of_mem (u := Φ) hyI).trans
          (subset_biUnion_of_mem (u := fun I => ⋃ y ∈ I, Φ y) hI')) _
    · refine subset_union_of_subset_left (subset_biUnion_of_mem (u := Φ) ?_) _
      by_cases h₁ : (∃ y', y ⋖ y') ∧ ∃ y', y' ⋖ y
      · exact ⟨.inr (.inl (by_contra fun h₂ => hyK ⟨h₁, h₂⟩)), hy⟩
      · exact ⟨.inl ⟨hy, h₁⟩, hy⟩
  refine Set.Finite.subset (.union ?_ ?_) hsub
  · exact (((finite_discrete_ends (L := L)).union (hBfin.union hP)).inter_of_left _).biUnion
      fun y hy => (hfin y hy.2).1
  · refine hℐ.biUnion fun I hI' => ?_
    rcases I.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp
    · refine (hfin y₀ fun hd => hd.1 _ ((hI I hI').2.2 hy₀).1.1.choose_spec).1.subset ?_
      exact iUnion₂_subset fun y hy => (hconst I hI' y hy y₀ hy₀).subset

/-- **Families of finite sets over powers of the discrete part.** Let `Φ y` be a finite subset of
`X₀` for every tuple `y` of elements outside of the dense part, such that `Φ` is definable. Then the
union of all these sets is finite. -/
theorem ConstantOnSequences.finite_iUnion_tuple (h : ConstantOnSequences L U X₀) {b : ℕ}
    {Φ : (Fin b → U) → Set X} (hΦ : L.DefinableOver (univ : Set U) Φ)
    (hfin : ∀ y, (∀ i, y i ∉ densePart U) → (Φ y).Finite ∧ Φ y ⊆ X₀) :
    (⋃ y ∈ {y : Fin b → U | ∀ i, y i ∉ densePart U}, Φ y).Finite := by
  induction b with
  | zero =>
    refine ((hfin ![] fun i => i.elim0).1).subset (iUnion₂_subset fun y _ => ?_)
    exact (congrArg Φ (Subsingleton.elim y _)).subset
  | succ b ih =>
    let Ψ : U → Set X := fun y₀ => {z | ∃ y : Fin b → U, (∀ i, y i ∉ densePart U) ∧
      z ∈ Φ (Matrix.vecCons y₀ y)}
    have hd : L.IsDefinableSetOver (univ : Set U) (densePart U) := definable_densePart
    have hΨ : L.DefinableOver (univ : Set U) Ψ := by
      refine .ofPred (P := fun y₀ z => ∃ y : Fin b → U, (∀ i, y i ∉ densePart U) ∧
        z ∈ Φ (Matrix.vecCons y₀ y)) (.exists_tuple (P := fun (p : U × X) (y : Fin b → U) =>
          (∀ i, y i ∉ densePart U) ∧ p.2 ∈ Φ (Matrix.vecCons p.1 y)) (.and (.forall_finite
            fun i => .not (DefinableOver.comp hd ((DefinableOver.apply i).comp .snd)))
              (.mem (hΦ.comp (.vecCons (.comp .fst .fst) .snd)) (.comp .snd .fst))))
    have hcons (y₀ : U) (y : Fin b → U) (hy₀ : y₀ ∉ densePart U) (hy : ∀ i, y i ∉ densePart U) :
        ∀ i, (Matrix.vecCons y₀ y : Fin (b + 1) → U) i ∉ densePart U :=
      Fin.cases hy₀ hy
    have h₁ := h.finite_iUnion hΨ fun y₀ hy₀ => by
      refine ⟨?_, ?_⟩
      · refine (ih (Φ := fun y => Φ (Matrix.vecCons y₀ y))
          (hΦ.comp (.vecCons (.const_sort y₀) .id))
          fun y hy => hfin _ (hcons y₀ y hy₀ hy)).subset ?_
        rintro z ⟨y, hy, hz⟩
        exact mem_biUnion (x := y) hy hz
      · rintro z ⟨y, hy, hz⟩
        exact (hfin _ (hcons y₀ y hy₀ hy)).2 hz
    refine h₁.subset (iUnion₂_subset fun y hy z hz => ?_)
    refine mem_biUnion (x := y 0) (hy 0) ⟨Fin.tail y, fun i => hy i.succ, ?_⟩
    rwa [show Matrix.vecCons (y 0) (Fin.tail y) = y from Fin.cons_self_tail y]

end P0010
