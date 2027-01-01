module

public import Formalized.P0021.Burden
public import Formalized.P0021.Covering
public import Formalized.P0021.Curves
import Formalized.Common.EncardUnion

/-!
# Curves through points of a large subset

Let `M` be a sort of an algebraically closed valued field `K`, with a definable family of plane
curves as in `P0021.PlaneFamily`. We consider a class `P` of definable subsets of `M` that is closed
under finite-to-finite correspondences (`P0021.IsClosedClass`), and an infinite set `X` in this
class such that no set in the class has patterns with more rows than `X` (`P0021.IsLarge`). The
number of rows is at least one, so `X × X` has patterns with more rows than any set in the class.

* `P0021.IsLarge.exists_curves`: for every `n` there is a point `x` of `X × X` with more than `n`
  curves through `x` that satisfy a given condition, provided that on every curve only `N` points
  violate the condition. In a saturated structure, `x` could be any generic point of `X × X`.
* `P0021.cov_univ`: if an infinite definable subset of `M` is covered by the residue field, then `M`
  is covered by the residue field. This is a part of Fact 7.2 (b) of the paper.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

/-! ### Finite unions -/

section Union

variable {Y : Type*} [PlotSpace valLang K Y]

theorem not_hasPattern_empty (n : ℕ) : ¬ HasPattern K (∅ : Set Y) n := by
  rintro ⟨l, m, F, -, h⟩
  obtain ⟨c, -, h⟩ := h 1
  obtain ⟨y, hy, -⟩ := h fun _ => 0
  exact hy

/-- If a finite union has a pattern with `n` rows, then one of the sets has one. -/
theorem exists_hasPattern_of_iUnion {ι : Type*} [Finite ι] {S : ι → Set Y} {n : ℕ}
    (h : HasPattern K (⋃ i, S i) n) : ∃ i, HasPattern K (S i) n := by
  classical
  have := Fintype.ofFinite ι
  have key (J : Finset ι) (h : HasPattern K (⋃ i ∈ J, S i) n) : ∃ i, HasPattern K (S i) n := by
    induction J using Finset.induction_on with
    | empty => exact (not_hasPattern_empty n (by simpa using h)).elim
    | insert i J _ ih =>
      rw [Finset.set_biUnion_insert] at h
      exact (hasPattern_union h).elim (fun h => ⟨i, h⟩) ih
  exact key Finset.univ (by simpa using h)

/-- A finite set does not have a pattern with one row. -/
theorem not_hasPattern_of_finite [IsSort valLang K Y] {S : Set Y} (hS : S.Finite) (n : ℕ) :
    ¬ HasPattern K S (n + 1) :=
  fun hp => hasPattern_one_iff.1 (hp.mono (Nat.le_add_left 1 n)) hS

end Union

/-! ### Large sets -/

variable {M : Type*} [PlotSpace valLang K M]

variable (K) in
/-- A class of subsets of `M` that is closed under finite-to-finite correspondences: if `X` belongs
to the class, and if the definable set `A` is in a finite-to-finite correspondence with a subset of
`X × X`, then `A` belongs to the class. -/
def IsClosedClass (P : Set M → Prop) : Prop :=
  ∀ (X A : Set M) (G : Set (M × (M × M))) (N : ℕ), P X → DefSet[K] A → DefSet[K] G →
    (∀ a, {y | (a, y) ∈ G}.encard ≤ N) → (∀ y, {a | (a, y) ∈ G}.encard ≤ N) →
    (∀ a ∈ A, ∃ y ∈ X ×ˢ X, (a, y) ∈ G) → P A

variable (K) in
/-- The infinite definable set `X` belongs to the class `P` and has a pattern with `β` rows, and no
definable set of the class has a pattern with `β + 1` rows. -/
structure IsLarge (P : Set M → Prop) (β : ℕ) (X : Set M) : Prop where
  definable : DefSet[K] X
  infinite : X.Infinite
  mem : P X
  hasPattern : HasPattern K X β
  not_hasPattern : ∀ A : Set M, DefSet[K] A → P A → ¬ HasPattern K A (β + 1)

variable [IsSort valLang K M] {P : Set M → Prop} {X : Set M} {β : ℕ}

theorem IsLarge.one_le (h : IsLarge K P β X) : 1 ≤ β := by
  by_contra h₁
  obtain rfl : β = 0 := by omega
  exact h.not_hasPattern X h.definable h.mem (hasPattern_one_iff.2 h.infinite)

/-- If there is an infinite definable set in the class, then there is a large one. -/
theorem exists_isLarge [IsAlgClosed K] {A : Set M} (hA : DefSet[K] A) (hinf : A.Infinite)
    (hP : P A) : ∃ β X, IsLarge K P β X := by
  classical
  obtain ⟨m, hm⟩ := exists_not_hasPattern K M
  let Q (n : ℕ) : Prop := ∀ X : Set M, DefSet[K] X → P X → ¬ HasPattern K X n
  have hQ : ∃ n, Q n := ⟨m, fun X _ _ => hm X⟩
  have h₁ : 1 < Nat.find hQ := by
    by_contra h
    exact Nat.find_spec hQ A hA hP ((hasPattern_one_iff.2 hinf).mono (not_lt.1 h))
  obtain ⟨β, hβ⟩ : ∃ β, Nat.find hQ = β + 1 := ⟨Nat.find hQ - 1, by omega⟩
  have h₂ : ¬ Q β := Nat.find_min hQ (by omega)
  simp only [Q, not_forall, not_not] at h₂
  obtain ⟨X, hX, hPX, hXβ⟩ := h₂
  refine ⟨β, X, hX, hasPattern_one_iff.1 (hXβ.mono (by omega)), hPX, hXβ, ?_⟩
  exact hβ ▸ Nat.find_spec hQ

/-! ### Small subsets of the plane -/

namespace IsLarge

/-- A definable set `S` of pairs that contains at most `N` points of almost every vertical line does
not contain a large part of `X × X`. -/
theorem not_hasPattern_of_vertical (h : IsLarge K P β X) {S : Set (M × M)} (hS : DefSet[K] S)
    {N : ℕ} (hfin : {x | ¬ {y | (x, y) ∈ S}.encard ≤ N}.Finite) :
    ¬ HasPattern K (S ∩ X ×ˢ X) (β + 1) := by
  intro hp
  have hX := h.definable
  -- the exceptional lines, and the other lines
  have h₁ : S ∩ X ×ˢ X ⊆ {p | (¬ {y | (p.1, y) ∈ S}.encard ≤ N) ∧ p.2 ∈ X} ∪
      {p | (p ∈ S ∧ {y | (p.1, y) ∈ S}.encard ≤ N) ∧ p.1 ∈ X} := fun p hp => by
    by_cases h : {y | (p.1, y) ∈ S}.encard ≤ N
    · exact .inr ⟨⟨hp.1, h⟩, hp.2.1⟩
    · exact .inl ⟨h, hp.2.2⟩
  have hdef : Def[K] fun p : M × M => {y | (p.1, y) ∈ S}.encard ≤ N :=
    .encard_le (by fun_prop (disch := assumption))
  rcases hasPattern_union (hp.mono_set h₁) with hp | hp
  · refine h.not_hasPattern X hX h.mem (hp.of_relation
      (G := {q : (M × M) × M | q.1.2 = q.2 ∧ ¬ {y | (q.1.1, y) ∈ S}.encard ≤ N})
      (N₀ := hfin.toFinset.card) (.and (.eq_sort (by fun_prop) (by fun_prop)) (.not ?_))
      (fun y => ?_) fun p hp => ⟨p.2, hp.2, rfl, hp.1⟩)
    · exact .encard_le (by fun_prop (disch := assumption))
    · rw [← encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
      refine encard_le_encard_of_injOn (f := fun p => p.1) (fun p hp => hp.2) ?_
      rintro ⟨x, z⟩ ⟨hz, -⟩ ⟨x', z'⟩ ⟨hz', -⟩ rfl
      exact Prod.ext rfl (Eq.trans hz hz'.symm)
  · refine h.not_hasPattern X hX h.mem (hp.of_relation
      (G := {q : (M × M) × M | q.1.1 = q.2 ∧ q.1 ∈ S ∧ {y | (q.1.1, y) ∈ S}.encard ≤ N})
      (N₀ := N) (.and (.eq_sort (by fun_prop) (by fun_prop)) (.and
        (by fun_prop (disch := assumption)) ?_))
      (fun x => ?_) fun p hp => ⟨p.1, hp.2, rfl, hp.1.1, hp.1.2⟩)
    · exact .encard_le (by fun_prop (disch := assumption))
    · by_cases hx : {y | (x, y) ∈ S}.encard ≤ N
      · refine (encard_le_encard_of_injOn (f := fun p => p.2) (fun p hp => ?_) ?_).trans hx
        · obtain ⟨h₂ : p.1 = x, h₃ : p ∈ S, -⟩ := hp
          exact h₂ ▸ h₃
        · rintro ⟨z, y⟩ ⟨hz, -⟩ ⟨z', y'⟩ ⟨hz', -⟩ rfl
          exact Prod.ext (Eq.trans hz hz'.symm) rfl
      · refine (encard_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => ?_)).trans_le zero_le
        obtain ⟨h₂ : p.1 = x, -, h₃⟩ := hp
        exact hx (h₂ ▸ h₃)

variable {L' : Language} [L'.Structure M] (E : PlaneFamily L' M) (hE : DefSet[K] E.I)

include hE

/-- Let `Bad` be a set of pairs `(x, t)`, where `x` is a point of `X × X` on the curve `t`, such
that there are at most `N₀` such points on every curve. Then the curves `t` through a given point
`u` with `(x, t) ∈ Bad` do not contain a large part of `X × X`. We consider only points `x` such
that at most `N` curves contain `u` and `x`. -/
theorem not_hasPattern_of_bad (hP : IsClosedClass K P) (h : IsLarge K P β X)
    {Bad : Set ((M × M) × (M × M))} (hBad : DefSet[K] Bad) {N₀ : ℕ}
    (hN₀ : ∀ t, {x | (x, t) ∈ Bad ∧ x ∈ X ×ˢ X}.encard ≤ N₀) (u : M × M) :
    ¬ HasPattern K ({x | (∃ t, (u, t) ∈ E.I ∧ (x, t) ∈ E.I ∧ (x, t) ∈ Bad) ∧
      {t | (u, t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N} ∩ X ×ˢ X) (β + 1) := by
  have hX := h.definable
  -- the point `x` corresponds to the first component of the parameter of the curve
  let G : Set (M × (M × M)) := {p | (∃ t₂, (u, (p.1, t₂)) ∈ E.I ∧ (p.2, (p.1, t₂)) ∈ E.I ∧
    (p.2, (p.1, t₂)) ∈ Bad) ∧ {t | (u, t) ∈ E.I ∧ (p.2, t) ∈ E.I}.encard ≤ E.N ∧ p.2 ∈ X ×ˢ X}
  have hG : DefSet[K] G := by
    refine .and (by fun_prop (disch := assumption)) (.and (.encard_le ?_) ?_)
    · fun_prop (disch := assumption)
    · exact .and (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption))
  have hG₁ (y : M × M) : {a | (a, y) ∈ G}.encard ≤ (E.N + E.N * N₀ : ℕ) := by
    by_cases hy : {t | (u, t) ∈ E.I ∧ (y, t) ∈ E.I}.encard ≤ E.N
    · refine le_trans ?_ (hy.trans (by exact_mod_cast Nat.le_add_right _ _))
      refine le_trans (encard_le_encard ?_) (encard_image_le Prod.fst _)
      rintro a ⟨⟨t₂, h₁, h₂, -⟩, -⟩
      exact ⟨(a, t₂), ⟨h₁, h₂⟩, rfl⟩
    · refine (encard_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => ?_)).trans_le zero_le
      exact hy hp.2.1
  have hG₂ (a : M) : {y | (a, y) ∈ G}.encard ≤ (E.N + E.N * N₀ : ℕ) := by
    have h₁ : {y | (a, y) ∈ G} ⊆ ⋃ t₂ ∈ {t₂ | (u, (a, t₂)) ∈ E.I},
        {x | (x, (a, t₂)) ∈ Bad ∧ x ∈ X ×ˢ X} := by
      rintro y ⟨⟨t₂, h₁, -, h₂⟩, -, hy⟩
      exact mem_biUnion (x := t₂) h₁ ⟨h₂, hy⟩
    refine (encard_le_encard h₁).trans ((encard_biUnion_le_mul (E.encard_snd_le u a)
      fun t₂ _ => hN₀ (a, t₂)).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  have hA : DefSet[K] {a | ∃ y, (a, y) ∈ G} := by def_set
  have hPA := hP X {a | ∃ y, (a, y) ∈ G} G _ h.mem hA hG hG₂ hG₁
    fun a ⟨y, hy⟩ => ⟨y, hy.2.2, hy⟩
  refine fun hp => h.not_hasPattern _ hA hPA (hp.of_relation
    (G := {q | (q.2, q.1) ∈ G}) (by def_set) hG₂ ?_)
  rintro x ⟨⟨⟨⟨t₁, t₂⟩, h₁, h₂, h₃⟩, h₄⟩, hx⟩
  exact ⟨t₁, ⟨x, ⟨t₂, h₁, h₂, h₃⟩, h₄, hx⟩, ⟨t₂, h₁, h₂, h₃⟩, h₄, hx⟩

/-- The points `x` such that no curve, or more than `N` curves, contain the points `u` and `x` do
not contain a large part of `X × X`, if `u` is a point such that there is a curve through `u` and
almost every point. -/
theorem not_hasPattern_of_generic (h : IsLarge K P β X) {u : M × M}
    (hu : {x | {y | ∀ t, ¬ ((u, t) ∈ E.I ∧ ((x, y), t) ∈ E.I)}.Infinite}.Finite) :
    ¬ HasPattern K ({x | (∀ t, ¬ ((u, t) ∈ E.I ∧ (x, t) ∈ E.I)) ∨
      ¬ {t | (u, t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N} ∩ X ×ˢ X) (β + 1) := by
  intro hp
  have h₁ : ({x | (∀ t, ¬ ((u, t) ∈ E.I ∧ (x, t) ∈ E.I)) ∨
      ¬ {t | (u, t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N} ∩ X ×ˢ X) =
      ({x | ∀ t, ¬ ((u, t) ∈ E.I ∧ (x, t) ∈ E.I)} ∩ X ×ˢ X) ∪
        ({x | ¬ {t | (u, t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N} ∩ X ×ˢ X) := by
    rw [← union_inter_distrib_right]
    rfl
  rw [h₁] at hp
  rcases hasPattern_union hp with hp | hp
  · refine h.not_hasPattern_of_vertical (N := E.N) ?_ (hu.subset fun x hx => ?_) hp
    · def_set
    · exact (E.infinite_or_encard_le u x).resolve_right hx
  · exact not_hasPattern_of_finite ((finite_of_encard_le_coe (E.encard_points_le u)).subset
      inter_subset_left) β hp

omit hE in
/-- There are many points `u` such that there is a curve through `u` and almost every point, and
such that two of them do not have more than `N` curves in common. -/
theorem _root_.P0021.PlaneFamily.exists_points [Infinite M] (n : ℕ) : ∃ u : Fin n → M × M,
    (∀ i, {x | {y | ∀ t, ¬ ((u i, t) ∈ E.I ∧ ((x, y), t) ∈ E.I)}.Infinite}.Finite) ∧
    ∀ i j, i ≠ j → {t | (u i, t) ∈ E.I ∧ (u j, t) ∈ E.I}.encard ≤ E.N := by
  classical
  obtain ⟨v, hv⟩ := E.generic.infinite_compl.nonempty
  have hv' : {u | {x | {y | ∀ t, ¬ (((u, v), t) ∈ E.I ∧ ((x, y), t) ∈ E.I)}.Infinite}
    |>.Infinite}.Finite := not_infinite.1 hv
  let R (a b : M) : Prop := {t | ((a, v), t) ∈ E.I ∧ ((b, v), t) ∈ E.I}.encard ≤ E.N
  have hR : Std.Symm R := ⟨fun a b h => by simpa only [R, and_comm] using h⟩
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists'
    (fun u => {x | {y | ∀ t, ¬ (((u, v), t) ∈ E.I ∧ ((x, y), t) ∈ E.I)}.Infinite}.Finite) R
    fun s _ => by
      have h₁ : (⋃ a ∈ s, {b | ¬ R a b}).Finite := s.finite_toSet.biUnion fun a _ =>
        ((finite_of_encard_le_coe (E.encard_points_le (a, v))).preimage
          (f := fun b => (b, v)) fun b _ b' _ h => (Prod.ext_iff.1 h).1).subset fun b hb => hb
      obtain ⟨b, hb⟩ := (hv'.union h₁).infinite_compl.nonempty
      rw [compl_union] at hb
      refine ⟨b, not_infinite.1 hb.1, fun a ha => ?_⟩
      by_contra h
      exact hb.2 (mem_biUnion (x := a) ha h)
  exact ⟨fun i => (f i, v), fun i => hf i, fun i j hij => hf' fun h => hij (Fin.ext h)⟩

/-- **Many curves through a point.** Let `Bad` be a definable set of pairs `(x, t)`, where `x` is a
point and `t` a curve, such that on every curve `t` at most `N₀` points `x` of `X × X` satisfy
`(x, t) ∈ Bad`. Then for every `n` there is a point `x` of `X × X` with more than `n` curves `t`
through `x` such that `(x, t) ∉ Bad`. -/
theorem exists_curves (hP : IsClosedClass K P) (h : IsLarge K P β X)
    {Bad : Set ((M × M) × (M × M))} (hBad : DefSet[K] Bad) {N₀ : ℕ}
    (hN₀ : ∀ t, {x | (x, t) ∈ Bad ∧ x ∈ X ×ˢ X}.encard ≤ N₀) (n : ℕ) :
    ∃ x ∈ X ×ˢ X, ¬ {t | (x, t) ∈ E.I ∧ (x, t) ∉ Bad}.encard ≤ n := by
  classical
  have : Infinite M := infinite_univ_iff.1 (h.infinite.mono (subset_univ _))
  obtain ⟨u, hu, hu'⟩ := E.exists_points (n + 1)
  by_contra! hcon
  -- the square of `X` is contained in a union of finitely many sets that are not large
  let S₁ (i : Fin (n + 1)) : Set (M × M) := {x | (∃ t, (u i, t) ∈ E.I ∧ (x, t) ∈ E.I ∧
    (x, t) ∈ Bad) ∧ {t | (u i, t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N}
  let S₂ (i : Fin (n + 1)) : Set (M × M) := {x | (∀ t, ¬ ((u i, t) ∈ E.I ∧ (x, t) ∈ E.I)) ∨
    ¬ {t | (u i, t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N}
  let S₃ (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2}) : Set (M × M) :=
    {x | ∃ t, ((u p.1.1, t) ∈ E.I ∧ (u p.1.2, t) ∈ E.I) ∧ (x, t) ∈ E.I}
  have h₁ : X ×ˢ X ⊆ (⋃ i, S₁ i ∩ X ×ˢ X) ∪ ((⋃ i, S₂ i ∩ X ×ˢ X) ∪ ⋃ p, S₃ p ∩ X ×ˢ X) := by
    intro x hx
    by_contra hx'
    simp only [mem_union, mem_iUnion, mem_inter_iff, hx, and_true, not_or, not_exists] at hx'
    obtain ⟨h₁, h₂, h₃⟩ := hx'
    -- there is a curve through each of the points `u i`, and they are different
    have h₄ (i) : ∃ t, (u i, t) ∈ E.I ∧ (x, t) ∈ E.I := by
      by_contra! h
      exact h₂ i (.inl fun t ht => h t ht.1 ht.2)
    have h₅ (i) : {t | (u i, t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N :=
      not_not.1 fun h => h₂ i (.inr h)
    choose t ht using h₄
    have hinj : Function.Injective t := fun i j hij => by
      by_contra hne
      exact h₃ ⟨(i, j), hne⟩ ⟨t i, ⟨(ht i).1, hij ▸ (ht j).1⟩, (ht i).2⟩
    have h₆ : range t ⊆ {t | (x, t) ∈ E.I ∧ (x, t) ∉ Bad} := by
      rintro _ ⟨i, rfl⟩
      exact ⟨(ht i).2, fun hB => h₁ i ⟨⟨t i, (ht i).1, (ht i).2, hB⟩, h₅ i⟩⟩
    have h₇ := (encard_le_encard h₆).trans (hcon x hx)
    rw [← image_univ, hinj.encard_image, encard_univ] at h₇
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h₇
    exact absurd h₇ (by exact_mod_cast Nat.not_succ_le_self n)
  have h₂ : HasPattern K (X ×ˢ X) (β + 1) :=
    (h.hasPattern.prod h.hasPattern).mono (Nat.add_le_add_left h.one_le β)
  rcases hasPattern_union (h₂.mono_set h₁) with hp | hp
  · obtain ⟨i, hp⟩ := exists_hasPattern_of_iUnion hp
    exact not_hasPattern_of_bad E hE hP h hBad hN₀ (u i) hp
  rcases hasPattern_union hp with hp | hp
  · obtain ⟨i, hp⟩ := exists_hasPattern_of_iUnion hp
    exact not_hasPattern_of_generic E hE h (hu i) hp
  · obtain ⟨⟨⟨i, j⟩, hij⟩, hp⟩ := exists_hasPattern_of_iUnion hp
    refine h.not_hasPattern_of_vertical (N := E.N * E.N) ?_ ?_ hp
    · def_set
    · refine finite_empty.subset fun x hx => hx ?_
      have h₃ : {y | (x, y) ∈ S₃ ⟨(i, j), hij⟩} ⊆ ⋃ t ∈ {t | (u i, t) ∈ E.I ∧ (u j, t) ∈ E.I},
          {y | ((x, y), t) ∈ E.I} := by
        rintro y ⟨t, ht, hy⟩
        exact mem_biUnion (x := t) ht hy
      refine (encard_le_encard h₃).trans ?_
      rw [Nat.cast_mul]
      exact encard_biUnion_le_mul (hu' i j hij) fun t _ => E.encard_y_le x t

end IsLarge

/-! ### The case of sets that are covered by the residue field -/

/-- The class of the sets that are covered by the residue field is closed under finite-to-finite
correspondences. -/
theorem isClosedClass_cov : IsClosedClass K fun A : Set M => Cov K A :=
  fun _ _ _ _ hX _ hG _ hN h => (hX.prod hX).of_relation hG hN h

variable {L' : Language} [L'.Structure M]

/-- If an infinite definable subset of `M` is covered by the residue field, then `M` is covered by
the residue field. This is the second statement of Fact 7.2 (b) of the paper, for the residue
field. -/
theorem cov_univ [IsAlgClosed K] (E : PlaneFamily L' M) (hE : DefSet[K] E.I) {A : Set M}
    (hA : DefSet[K] A) (hinf : A.Infinite) (hcov : Cov K A) : Cov K (univ : Set M) := by
  obtain ⟨β, X, h⟩ := exists_isLarge (P := fun A => Cov K A) hA hinf hcov
  have hX := h.definable
  have hX₂ : Cov K (X ×ˢ X) := h.mem.prod h.mem
  have hXX : DefSet[K] (X ×ˢ X) := by
    change Def[K] fun p : M × M => p.1 ∈ X ∧ p.2 ∈ X
    fun_prop (disch := assumption)
  -- a bound for the number of points of `X × X` on a curve if this number is finite
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ t, ¬ {x | x ∈ X ×ˢ X ∧ (x, t) ∈ E.I}.encard ≤ N₀ →
      {x | x ∈ X ×ˢ X ∧ (x, t) ∈ E.I}.Infinite := by
    obtain ⟨r, N, Z, hZ, hN, hc⟩ := hX₂
    obtain ⟨N₀, hN₀⟩ := exists_encard_iUnion_le (X := M × M)
      (Z := fun t α => {x | x ∈ Z α ∧ x ∈ X ×ˢ X ∧ (x, t) ∈ E.I})
      (by fun_prop (disch := assumption))
      fun t α => le_trans (encard_le_encard (by rintro x ⟨hx, -⟩; exact hx)) (hN α)
    refine ⟨N₀, fun t ht hfin => ht ?_⟩
    have h₁ : {x | x ∈ X ×ˢ X ∧ (x, t) ∈ E.I} =
        ⋃ α, {x | x ∈ Z α ∧ x ∈ X ×ˢ X ∧ (x, t) ∈ E.I} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, exists_and_right]
      exact ⟨fun hx => ⟨mem_iUnion.1 (hc hx.1), hx⟩, fun hx => hx.2⟩
    rw [h₁] at hfin ⊢
    exact hN₀ t hfin
  let Bad : Set ((M × M) × (M × M)) :=
    {p | {x | x ∈ X ×ˢ X ∧ (x, p.2) ∈ E.I}.encard ≤ N₀ ∧ p ∈ E.I}
  have hBad : DefSet[K] Bad := by
    refine .and (.encard_le ?_) hE
    fun_prop (disch := assumption)
  have hBad' (t : M × M) : {x | (x, t) ∈ Bad ∧ x ∈ X ×ˢ X}.encard ≤ N₀ := by
    by_cases ht : {x | x ∈ X ×ˢ X ∧ (x, t) ∈ E.I}.encard ≤ N₀
    · exact le_trans (encard_le_encard (by rintro x ⟨⟨-, hx⟩, hx'⟩; exact ⟨hx', hx⟩)) ht
    · refine (encard_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_)).trans_le zero_le
      exact ht hx.1.1
  -- almost every element `w` is determined, up to finitely many possibilities, by an element `a`
  -- of `X` and two points `x`, `x'` of `X × X` such that a curve contains `x`, `x'` and `(a, w)`
  let G : Set (M × (M × (M × M) × (M × M))) :=
    {p | {t | (p.2.2.1, t) ∈ E.I ∧ (p.2.2.2, t) ∈ E.I}.encard ≤ E.N ∧
      ∃ t, ((p.2.2.1, t) ∈ E.I ∧ (p.2.2.2, t) ∈ E.I) ∧ ((p.2.1, p.1), t) ∈ E.I}
  have hG : DefSet[K] G := by
    refine .and (.encard_le ?_) ?_
    · fun_prop (disch := assumption)
    · fun_prop (disch := assumption)
  have hG' (y : M × (M × M) × (M × M)) : {w | (w, y) ∈ G}.encard ≤ (E.N * E.N : ℕ) := by
    by_cases hy : {t | (y.2.1, t) ∈ E.I ∧ (y.2.2, t) ∈ E.I}.encard ≤ E.N
    · have h₁ : {w | (w, y) ∈ G} ⊆ ⋃ t ∈ {t | (y.2.1, t) ∈ E.I ∧ (y.2.2, t) ∈ E.I},
          {w | ((y.1, w), t) ∈ E.I} := by
        rintro w ⟨-, t, ht, hw⟩
        exact mem_biUnion (x := t) ht hw
      refine (encard_le_encard h₁).trans ?_
      rw [Nat.cast_mul]
      exact encard_biUnion_le_mul hy fun t _ => E.encard_y_le y.1 t
    · refine (encard_eq_zero.2 (eq_empty_of_forall_notMem fun w hw => ?_)).trans_le zero_le
      exact hy hw.1
  refine ((Cov.of_finite E.generic).union ((h.mem.prod (hX₂.prod hX₂)).of_relation hG hG'
    (A := {v | ¬ {u | {x | {y | ∀ t, ¬ (((u, v), t) ∈ E.I ∧ ((x, y), t) ∈ E.I)}.Infinite}
      |>.Infinite}.Infinite}) fun w hw => ?_)).mono fun w _ => em _
  obtain ⟨a, ha, ha'⟩ := (h.infinite.sdiff (not_infinite.1 hw)).nonempty
  have ha'' := not_infinite.1 ha'
  -- a curve through `(a, w)` with infinitely many points of `X × X`
  obtain ⟨x, hx, t, ht₁, ht₂, ht₃⟩ : ∃ x ∈ X ×ˢ X, ∃ t, ((a, w), t) ∈ E.I ∧ (x, t) ∈ E.I ∧
      (x, t) ∉ Bad := by
    by_contra! hcon
    have h₁ : HasPattern K (X ×ˢ X) (β + 1) :=
      (h.hasPattern.prod h.hasPattern).mono (Nat.add_le_add_left h.one_le β)
    refine (hasPattern_union (h₁.mono_set fun x hx => ?_)).elim
      (IsLarge.not_hasPattern_of_bad E hE isClosedClass_cov h hBad hBad' (a, w))
      (IsLarge.not_hasPattern_of_generic E hE h ha'')
    by_cases h₂ : (∀ t, ¬ (((a, w), t) ∈ E.I ∧ (x, t) ∈ E.I)) ∨
        ¬ {t | ((a, w), t) ∈ E.I ∧ (x, t) ∈ E.I}.encard ≤ E.N
    · exact .inr ⟨h₂, hx⟩
    · push Not at h₂
      obtain ⟨⟨t, ht, ht'⟩, h₃⟩ := h₂
      exact .inl ⟨⟨⟨t, ht, ht', hcon x hx t ht ht'⟩, h₃⟩, hx⟩
  have hinf' := hN₀ t fun h => ht₃ ⟨h, ht₂⟩
  obtain ⟨x', ⟨hx', ht'⟩, hx''⟩ :=
    (hinf'.sdiff (finite_of_encard_le_coe (E.encard_points_le x))).nonempty
  exact ⟨(a, x, x'), ⟨ha, hx, hx'⟩, not_not.1 hx'', t, ⟨ht₂, ht'⟩, ht₁⟩

end P0021
