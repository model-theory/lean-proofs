module

public import Formalized.Common.DefinableSort
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic

/-!
# Sequences of consecutive elements in an o-minimal structure

Let `U` be an o-minimal structure whose order may have elements with an immediate successor. We
consider a sequence `e 0, e 1, …` in `U` such that `e (n + 1)` is the immediate successor of `e n`
for all `n`, or such that `e (n + 1)` is the immediate predecessor of `e n` for all `n`
(`P0010.IsConsecutive`). We do not assume that `U` is saturated, and we use no theorem on
elementary extensions of `U`.

* A definable subset of `U` contains almost all elements of the sequence, or almost none
  (`P0010.IsConsecutive.eventually_mem_or`). This is the only consequence of o-minimality that we
  use.
* If `h : U → U` is definable, then for all sufficiently large `n` the element `h (e (n + 1))` is
  equal to `h (e n)`, or it is always the immediate successor of `h (e n)`, or it is always the
  immediate predecessor (`P0010.IsConsecutive.eventually_eq_or_covers`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w

namespace P0010

section Order

variable {U : Type w} [LinearOrder U] {R : U → U → Prop}

/-- The relation `R` is the order `<` or the order `>`. -/
def IsDirection (R : U → U → Prop) : Prop := R = (· < ·) ∨ R = (· > ·)

namespace IsDirection

variable (hR : IsDirection R)
include hR

theorem trans {a b c : U} (h₁ : R a b) (h₂ : R b c) : R a c := by
  rcases hR with rfl | rfl
  · exact lt_trans h₁ h₂
  · exact lt_trans h₂ h₁

theorem irrefl (a : U) : ¬ R a a := by
  rcases hR with rfl | rfl
  · exact lt_irrefl a
  · exact lt_irrefl a

theorem trichotomy (a b : U) : R a b ∨ a = b ∨ R b a := by
  rcases hR with rfl | rfl
  · exact lt_trichotomy a b
  · rcases lt_trichotomy a b with h | h | h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · exact .inl h

theorem swap : IsDirection fun a b => R b a := by
  rcases hR with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

/-- If `b` and `b'` are immediate successors of `a` in the direction `R`, then `b = b'`. -/
theorem unique_right {a b b' : U} (h : R a b ∧ ∀ c, R a c → ¬ R c b)
    (h' : R a b' ∧ ∀ c, R a c → ¬ R c b') : b = b' := by
  rcases hR.trichotomy b b' with h₁ | h₁ | h₁
  · exact (h'.2 b h.1 h₁).elim
  · exact h₁
  · exact (h.2 b' h'.1 h₁).elim

/-- If `b` is an immediate successor of `a` and of `a'` in the direction `R`, then `a = a'`. -/
theorem unique_left {a a' b : U} (h : R a b ∧ ∀ c, R a c → ¬ R c b)
    (h' : R a' b ∧ ∀ c, R a' c → ¬ R c b) : a = a' := by
  rcases hR.trichotomy a a' with h₁ | h₁ | h₁
  · exact (h.2 a' h₁ h'.1).elim
  · exact h₁
  · exact (h'.2 a h₁ h.1).elim

end IsDirection

/-- A condition on natural numbers that holds for all larger numbers if it holds for one number is
true for almost all numbers or false for almost all numbers. -/
theorem eventually_or_of_imp {p : ℕ → Prop} (h : ∀ m n, m ≤ n → p m → p n) :
    (∀ᶠ n in atTop, p n) ∨ ∀ᶠ n in atTop, ¬ p n := by
  by_cases h₁ : ∃ m, p m
  · obtain ⟨m, hm⟩ := h₁
    exact .inl (eventually_atTop.2 ⟨m, fun n hn => h m n hn hm⟩)
  · exact .inr (.of_forall fun n hn => h₁ ⟨n, hn⟩)

/-- A finite union of points and intervals contains almost all members of a strictly monotone
sequence, or almost none. -/
theorem IsDirection.eventually_mem_or (hR : IsDirection R) {w : ℕ → U}
    (hw : ∀ n, R (w n) (w (n + 1))) {A : Set U} (hA : A.IsFiniteUnionOfPointsAndIntervals) :
    (∀ᶠ n in atTop, w n ∈ A) ∨ ∀ᶠ n in atTop, w n ∉ A := by
  have hlt : ∀ m n, m < n → R (w m) (w n) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact hw m
    | succ n _ ih => exact hR.trans ih (hw n)
  have hinj : Function.Injective w := by
    intro m n hmn
    rcases lt_trichotomy m n with h | h | h
    · exact (hR.irrefl (w m) (by simpa only [← hmn] using hlt m n h)).elim
    · exact h
    · exact (hR.irrefl (w m) (by simpa only [← hmn] using hlt n m h)).elim
  -- the comparison with a fixed element is eventually constant
  have hup (a : U) : (∀ᶠ n in atTop, a < w n) ∨ ∀ᶠ n in atTop, ¬ a < w n := by
    rcases hR with rfl | rfl
    · refine eventually_or_of_imp fun m n hmn h => ?_
      rcases hmn.eq_or_lt with rfl | hmn
      · exact h
      · exact h.trans (hlt m n hmn)
    · have h₁ : ∀ m n, m ≤ n → ¬ a < w m → ¬ a < w n := by
        intro m n hmn h
        rcases hmn.eq_or_lt with rfl | hmn
        · exact h
        · exact fun h' => h (h'.trans (hlt m n hmn))
      rcases eventually_or_of_imp h₁ with h | h
      · exact .inr h
      · exact .inl (h.mono fun n hn => not_not.1 hn)
  have hlow (b : U) : (∀ᶠ n in atTop, w n < b) ∨ ∀ᶠ n in atTop, ¬ w n < b := by
    rcases hR with rfl | rfl
    · have h₁ : ∀ m n, m ≤ n → ¬ w m < b → ¬ w n < b := by
        intro m n hmn h
        rcases hmn.eq_or_lt with rfl | hmn
        · exact h
        · exact fun h' => h ((hlt m n hmn).trans h')
      rcases eventually_or_of_imp h₁ with h | h
      · exact .inr h
      · exact .inl (h.mono fun n hn => not_not.1 hn)
    · refine eventually_or_of_imp fun m n hmn h => ?_
      rcases hmn.eq_or_lt with rfl | hmn
      · exact h
      · exact (hlt m n hmn).trans h
  obtain ⟨P, ℐ, hP, hℐ, hI, rfl⟩ := hA
  have hI' (I : Set U) (h : I ∈ ℐ) : (∀ᶠ n in atTop, w n ∈ I) ∨ ∀ᶠ n in atTop, w n ∉ I := by
    rcases hI I h with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact .inr (.of_forall fun n => notMem_empty _)
    · exact .inl (.of_forall fun n => mem_univ _)
    · exact hlow b
    · exact hup a
    · rcases hup a with h₁ | h₁
      · rcases hlow b with h₂ | h₂
        · exact .inl (h₁.and h₂)
        · exact .inr (h₂.mono fun n hn hn' => hn hn'.2)
      · exact .inr (h₁.mono fun n hn hn' => hn hn'.1)
  by_cases h : ∃ I ∈ ℐ, ∀ᶠ n in atTop, w n ∈ I
  · obtain ⟨I, hI, h⟩ := h
    exact .inl (h.mono fun n hn => .inr ⟨I, hI, hn⟩)
  · have h₁ : ∀ᶠ n in atTop, ∀ I ∈ ℐ, w n ∉ I :=
      (eventually_all_finite hℐ).2 fun I hI => (hI' I hI).resolve_left fun h' => h ⟨I, hI, h'⟩
    have h₂ : ∀ᶠ n in atTop, w n ∉ P := by
      rw [← Nat.cofinite_eq_atTop]
      exact (hP.preimage hinj.injOn).eventually_cofinite_notMem
    refine .inr (h₁.mp (h₂.mono fun n hn hn' => ?_))
    rintro (h | ⟨I, hI, h⟩)
    · exact hn h
    · exact hn' I hI h

/-- The elements of a finite union of points and intervals and the other elements do not alternate
infinitely often along a monotone sequence. -/
theorem IsDirection.false_of_alternate (hR : IsDirection R) {A : Set U}
    (hA : A.IsFiniteUnionOfPointsAndIntervals) {a b : ℕ → U} (h₁ : ∀ n, R (a n) (b n))
    (h₂ : ∀ n, R (b n) (a (n + 1))) (ha : ∀ n, a n ∈ A) (hb : ∀ n, b n ∉ A) : False := by
  have hw : ∀ n, R (if Even n then a (n / 2) else b (n / 2))
      (if Even (n + 1) then a ((n + 1) / 2) else b ((n + 1) / 2)) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h₃ : ¬ Even (2 * k + 1) := by simp
      rw [ite_eq_left (by simp : Even (2 * k)), ite_eq_right h₃, show 2 * k / 2 = k by omega,
        show (2 * k + 1) / 2 = k by omega]
      exact h₁ k
    · have h₃ : ¬ Even (2 * k + 1) := by simp
      have h₄ : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      rw [ite_eq_right h₃, ite_eq_left h₄, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      exact h₂ k
  rcases hR.eventually_mem_or hw hA with h | h
  · obtain ⟨m, hm⟩ := eventually_atTop.1 h
    have h₃ := hm (2 * m + 1) (by omega)
    rw [ite_eq_right (by simp), show (2 * m + 1) / 2 = m by omega] at h₃
    exact hb m h₃
  · obtain ⟨m, hm⟩ := eventually_atTop.1 h
    have h₃ := hm (2 * m) (by omega)
    rw [ite_eq_left (by simp), show 2 * m / 2 = m by omega] at h₃
    exact h₃ (ha m)

/-- The sequence `e` is strictly monotone in the direction `R`, and there is no element between two
consecutive members of the sequence. -/
structure IsConsecutive (R : U → U → Prop) (e : ℕ → U) : Prop where
  isDirection : IsDirection R
  rel : ∀ n, R (e n) (e (n + 1))
  not_between : ∀ n c, R (e n) c → ¬ R c (e (n + 1))

open Classical in
/-- The immediate successor of `u` in the direction `R` if it exists, and `u` otherwise. -/
noncomputable def next (R : U → U → Prop) (u : U) : U :=
  if h : ∃ v, R u v ∧ ∀ c, R u c → ¬ R c v then h.choose else u

theorem IsDirection.next_eq (hR : IsDirection R) {a b : U} (h : R a b ∧ ∀ c, R a c → ¬ R c b) :
    next R a = b := by
  have h₁ : ∃ v, R a v ∧ ∀ c, R a c → ¬ R c v := ⟨b, h⟩
  have h₂ : next R a = h₁.choose := dite_eq_left h₁
  exact h₂.trans (hR.unique_right h₁.choose_spec h)

namespace IsConsecutive

variable {e : ℕ → U} (he : IsConsecutive R e)
include he

theorem rel_of_lt {m n : ℕ} (hmn : m < n) : R (e m) (e n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact he.rel m
  | succ n _ ih => exact he.isDirection.trans ih (he.rel n)

theorem rel_iff {m n : ℕ} : R (e m) (e n) ↔ m < n := by
  refine ⟨fun h => ?_, he.rel_of_lt⟩
  by_contra hmn
  rcases (not_lt.1 hmn).eq_or_lt with h' | h'
  · subst h'
    exact he.isDirection.irrefl _ h
  · exact he.isDirection.irrefl _ (he.isDirection.trans h (he.rel_of_lt h'))

theorem injective : Function.Injective e := by
  intro m n hmn
  rcases lt_trichotomy m n with h | h | h
  · exact (he.isDirection.irrefl (e m) (by simpa only [← hmn] using he.rel_of_lt h)).elim
  · exact h
  · exact (he.isDirection.irrefl (e m) (by simpa only [← hmn] using he.rel_of_lt h)).elim

theorem next_apply (n : ℕ) : next R (e n) = e (n + 1) :=
  he.isDirection.next_eq ⟨he.rel n, he.not_between n⟩

theorem next_iterate (n k : ℕ) : (next R)^[k] (e n) = e (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, he.next_apply, Nat.add_assoc]

/-- An element between two members of the sequence is a member of the sequence. -/
theorem exists_eq {m n : ℕ} {z : U} (h₁ : ¬ R z (e m)) (h₂ : ¬ R (e n) z) :
    ∃ j, m ≤ j ∧ j ≤ n ∧ z = e j := by
  have hR := he.isDirection
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base =>
      refine ⟨m, le_rfl, le_rfl, ?_⟩
      rcases hR.trichotomy z (e m) with h | h | h
      · exact (h₁ h).elim
      · exact h
      · exact (h₂ h).elim
    | succ n hmn ih =>
      by_cases h : R (e n) z
      · refine ⟨n + 1, by omega, le_rfl, ?_⟩
        rcases hR.trichotomy z (e (n + 1)) with h' | h' | h'
        · exact (he.not_between n z h h').elim
        · exact h'
        · exact (h₂ h').elim
      · obtain ⟨j, h₃, h₄, h₅⟩ := ih h
        exact ⟨j, h₃, by omega, h₅⟩
  · exfalso
    have h₃ := he.rel_of_lt (not_le.1 hmn)
    rcases hR.trichotomy z (e n) with h | h | h
    · exact h₁ (hR.trans h h₃)
    · exact h₁ (h ▸ h₃)
    · exact h₂ h

/-- The sequence from a later index on. -/
theorem comp_add (k : ℕ) : IsConsecutive R fun n => e (n + k) where
  isDirection := he.isDirection
  rel n := by
    have h := he.rel (n + k)
    rwa [show n + k + 1 = n + 1 + k by omega] at h
  not_between n c := by
    have h := he.not_between (n + k) c
    rwa [show n + k + 1 = n + 1 + k by omega] at h

end IsConsecutive

end Order

/-! ### Definable functions along the sequence -/

section Definable

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [L.IsOrdered] [L.Structure U]
  [L.OrderedStructure U] {R : U → U → Prop} {e : ℕ → U}

theorem IsDirection.definable (hR : IsDirection R) {X : Type*} [PlotSpace L U X] {f g : X → U}
    (hf : L.DefinableOver (univ : Set U) f) (hg : L.DefinableOver (univ : Set U) g) :
    L.DefinableOver (univ : Set U) fun x => R (f x) (g x) := by
  rcases hR with rfl | rfl
  · exact .lt hf hg
  · exact .lt hg hf

/-- It is definable whether `g x` is the immediate successor of `f x` in the direction `R`. -/
theorem IsDirection.definable_covers (hR : IsDirection R) {X : Type*} [PlotSpace L U X]
    {f g : X → U} (hf : L.DefinableOver (univ : Set U) f) (hg : L.DefinableOver (univ : Set U) g) :
    L.DefinableOver (univ : Set U) fun x => R (f x) (g x) ∧ ∀ c, R (f x) c → ¬ R c (g x) :=
  .and (hR.definable hf hg) (.forall_elem (P := fun x c => R (f x) c → ¬ R c (g x))
    (.imp (hR.definable (hf.comp .fst) .snd) (.not (hR.definable .snd (hg.comp .fst)))))

theorem IsDirection.definableOver_next (hR : IsDirection R) :
    L.DefinableOver (univ : Set U) (next R) := by
  have h : L.DefinableOver (univ : Set U) fun p : U × U =>
      (R p.1 p.2 ∧ ∀ c, R p.1 c → ¬ R c p.2) ∨
        (¬ ∃ v, R p.1 v ∧ ∀ c, R p.1 c → ¬ R c v) ∧ p.1 = p.2 :=
    .or (hR.definable_covers .fst .snd) (.and (.not (.exists_elem
      (P := fun (p : U × U) v => R p.1 v ∧ ∀ c, R p.1 c → ¬ R c v)
        (hR.definable_covers (.comp .fst .fst) .snd))) (.eq .fst .snd))
  refine .of_graph ((congrArg _ (funext fun p => propext ?_)).mp h)
  by_cases hp : ∃ v, R p.1 v ∧ ∀ c, R p.1 c → ¬ R c v
  · obtain ⟨v, hv⟩ := hp
    rw [hR.next_eq hv]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hR.unique_right hv h
      · exact (h ⟨v, hv⟩).elim
    · rintro rfl
      exact .inl hv
  · have h₁ : next R p.1 = p.1 := dite_eq_right hp
    rw [h₁]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact (hp ⟨_, h⟩).elim
      · exact h
    · exact fun h => .inr ⟨hp, h⟩

variable [L.IsOMinimal U]

omit [L.IsOrdered] [L.OrderedStructure U] in
/-- A definable set contains almost all members of the sequence, or almost none. -/
theorem IsConsecutive.eventually_mem_or (he : IsConsecutive R e) {A : Set U}
    (hA : L.IsDefinableSetOver (univ : Set U) A) :
    (∀ᶠ n in atTop, e n ∈ A) ∨ ∀ᶠ n in atTop, e n ∉ A :=
  he.isDirection.eventually_mem_or he.rel
    (isDefinableSetOver_iff_definable₁.1 hA).isFiniteUnionOfPointsAndIntervals

/-- If a definable function is strictly monotone in the direction `Q` along the sequence, then the
values are consecutive elements. -/
theorem IsConsecutive.eventually_covers (he : IsConsecutive R e) {h : U → U}
    (hh : L.DefinableOver (univ : Set U) h) {Q : U → U → Prop} (hQ : IsDirection Q)
    (hmono : ∀ᶠ n in atTop, Q (h (e n)) (h (e (n + 1)))) :
    ∀ᶠ n in atTop, Q (h (e n)) (h (e (n + 1))) ∧
      ∀ c, Q (h (e n)) c → ¬ Q c (h (e (n + 1))) := by
  have hR := he.isDirection
  -- the condition that there is an element between two consecutive values
  have hA : L.IsDefinableSetOver (univ : Set U) {x | ∃ c, Q (h x) c ∧ Q c (h (next R x))} :=
    .exists_elem (P := fun x c => Q (h x) c ∧ Q c (h (next R x)))
      (.and (hQ.definable (hh.comp .fst) .snd)
        (hQ.definable .snd (hh.comp (hR.definableOver_next.comp .fst))))
  rcases he.eventually_mem_or hA with h₁ | h₁
  swap
  · filter_upwards [hmono, h₁] with n hn hn'
    refine ⟨hn, fun c hc hc' => hn' ⟨c, hc, ?_⟩⟩
    rwa [he.next_apply]
  exfalso
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmono.and h₁)
  have hc (n : ℕ) : ∃ c, Q (h (e (N + n))) c ∧ Q c (h (e (N + n + 1))) := by
    obtain ⟨c, hc⟩ := (hN (N + n) (by omega)).2
    rw [he.next_apply] at hc
    exact ⟨c, hc⟩
  choose c hc₁ hc₂ using hc
  have hv (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) : h (e m) = h (e n) ∨ Q (h (e m)) (h (e n)) := by
    induction n, hmn using Nat.le_induction with
    | base => exact .inl rfl
    | succ n hmn ih =>
      have h₂ := (hN n (by omega)).1
      rcases ih with h₃ | h₃
      · exact .inr (h₃ ▸ h₂)
      · exact .inr (hQ.trans h₃ h₂)
  -- the values that are at least as large as all earlier values
  let B : Set U := {y | ∃ x, ¬ R x (e N) ∧ h x = y ∧ ∀ z, ¬ R z (e N) → ¬ R x z → ¬ Q y (h z)}
  have hB : L.IsDefinableSetOver (univ : Set U) B := by
    have hN' : L.DefinableOver (univ : Set U) fun _ : (U × U) × U => e N := .const_sort _
    have hN'' : L.DefinableOver (univ : Set U) fun _ : U × U => e N := .const_sort _
    refine .exists_elem (P := fun y x => ¬ R x (e N) ∧ h x = y ∧
      ∀ z, ¬ R z (e N) → ¬ R x z → ¬ Q y (h z)) (.and (.not (hR.definable .snd hN''))
        (.and (.eq (hh.comp .snd) .fst) (.forall_elem
          (P := fun (p : U × U) z => ¬ R z (e N) → ¬ R p.2 z → ¬ Q p.1 (h z)) ?_)))
    exact .imp (.not (hR.definable .snd hN')) (.imp (.not (hR.definable (.comp .snd .fst) .snd))
      (.not (hQ.definable (.comp .fst .fst) (hh.comp .snd))))
  have hB₁ (n : ℕ) : h (e (N + n)) ∈ B := by
    refine ⟨e (N + n), fun h' => ?_, rfl, fun z hz hz' hQz => ?_⟩
    · have := he.rel_iff.1 h'
      omega
    · obtain ⟨j, hj, hj', rfl⟩ := he.exists_eq hz hz'
      rcases hv j (N + n) hj hj' with h₂ | h₂
      · exact hQ.irrefl _ (h₂ ▸ hQz)
      · exact hQ.irrefl _ (hQ.trans hQz h₂)
  have hB₂ (n : ℕ) : c n ∉ B := by
    rintro ⟨x, hx, hxc, hx'⟩
    by_cases h₂ : R x (e (N + n + 1))
    · obtain ⟨j, hj, hj', rfl⟩ := he.exists_eq hx fun h₃ => hR.irrefl _ (hR.trans h₂ h₃)
      have h₃ := he.rel_iff.1 h₂
      have h₄ := hc₁ n
      rw [← hxc] at h₄
      rcases hv j (N + n) hj (by omega) with h₅ | h₅
      · exact hQ.irrefl _ (h₅ ▸ h₄)
      · exact hQ.irrefl _ (hQ.trans h₄ h₅)
    · refine hx' (e (N + n + 1)) (fun h₃ => ?_) h₂ (hc₂ n)
      have := he.rel_iff.1 h₃
      omega
  exact hQ.false_of_alternate
    (isDefinableSetOver_iff_definable₁.1 hB).isFiniteUnionOfPointsAndIntervals
    (a := fun n => h (e (N + n))) hc₁ hc₂ hB₁ hB₂

/-- **Definable functions along the sequence.** Let `h` be a definable function. For almost all `n`
the value at `e (n + 1)` is the value at `e n`; or there is a direction `Q` such that for almost all
`n` the value at `e (n + 1)` is the immediate successor, in the direction `Q`, of the value at
`e n`. -/
theorem IsConsecutive.eventually_eq_or_covers (he : IsConsecutive R e) {h : U → U}
    (hh : L.DefinableOver (univ : Set U) h) :
    (∀ᶠ n in atTop, h (e (n + 1)) = h (e n)) ∨ ∃ Q : U → U → Prop, IsDirection Q ∧
      ∀ᶠ n in atTop, Q (h (e n)) (h (e (n + 1))) ∧
        ∀ c, Q (h (e n)) c → ¬ Q c (h (e (n + 1))) := by
  have hnext := hh.comp (he.isDirection.definableOver_next (L := L))
  have h₁ : L.IsDefinableSetOver (univ : Set U) {x | h x < h (next R x)} := .lt hh hnext
  have h₂ : L.IsDefinableSetOver (univ : Set U) {x | h (next R x) < h x} := .lt hnext hh
  rcases he.eventually_mem_or h₁ with h₁ | h₁
  · refine .inr ⟨(· < ·), .inl rfl, he.eventually_covers hh (.inl rfl) (h₁.mono fun n hn => ?_)⟩
    rw [← he.next_apply]
    exact hn
  · rcases he.eventually_mem_or h₂ with h₂ | h₂
    · refine .inr ⟨(· > ·), .inr rfl, he.eventually_covers hh (.inr rfl) (h₂.mono fun n hn => ?_)⟩
      rw [← he.next_apply]
      exact hn
    · refine .inl ?_
      filter_upwards [h₁, h₂] with n hn hn'
      rw [← he.next_apply]
      exact le_antisymm (not_lt.1 hn) (not_lt.1 hn')

end Definable

end P0010
