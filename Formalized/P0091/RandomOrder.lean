module

public import Formalized.P0091.FinProb
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic
import Mathlib.Order.OrderIsoNat

/-!
# Random linear orders

A *random order* on a set `M` is a finitely additive probability on the set `Lin M` of all strict
linear orders on `M`. All that we need of a random order `μ` are the numbers `μ.p a`: the
probability that the tuple `a` is increasing, that is, `a 0 < a 1 < … `. They determine the
distribution of the restriction of the random order to every finite set.

* `P0091.Lin`, `P0091.Lin.Chain`: strict linear orders, and increasing tuples.
* `P0091.Lin.comap`, `P0091.RandomOrder.comap`: the pullback of an order along an arbitrary map. If
  two points have the same image, then a fixed well-order decides.
* `P0091.Lin.pattern`: the restriction of an order to a finite family of points.
* `P0091.RandomOrder.p_comap`, `P0091.RandomOrder.p_mix`: the numbers `μ.p a` for pullbacks and for
  convex combinations.
* `P0091.RandomOrder.eq_iff_p_pair`: the numbers `μ.p a` for pairs show which points are equal.
* `P0091.RandomOrder.one_le_sum_cycle`: there is no random order for which all inequalities
  `a₀ < a₁`, `a₁ < a₂`, …, `aₙ₋₁ < a₀` of a directed cycle are very likely.
* `P0091.RandomOrder.abs_pattern_sub_le`, `P0091.RandomOrder.pattern_congr`: the numbers `μ.p a`
  determine the distribution of the restriction to a finite family.
-/

@[expose] public noncomputable section

namespace P0091

open Function Set

/-! ### Linear orders -/

/-- A map is applied to the entries of a pair. -/
theorem comp_pair {M N : Type*} (f : M → N) (x y : M) : f ∘ ![x, y] = ![f x, f y] := by
  funext i
  revert i
  simp [Fin.forall_fin_two]

/-- A strict linear order on `M`. -/
structure Lin (M : Type*) where
  /-- The relation `x < y`. -/
  lt : M → M → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z
  total : ∀ x y, x ≠ y → lt x y ∨ lt y x

namespace Lin

variable {M N J : Type*}

theorem asymm (r : Lin M) {x y : M} (h : r.lt x y) : ¬ r.lt y x := fun h' =>
  r.irrefl x (r.trans x y x h h')

/-- The tuple `a` is increasing for the order `r`. -/
def Chain (r : Lin M) {n : ℕ} (a : Fin n → M) : Prop := ∀ i j, i < j → r.lt (a i) (a j)

theorem Chain.injective {r : Lin M} {n : ℕ} {a : Fin n → M} (h : r.Chain a) : Injective a := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact r.irrefl (a i) (by simpa only [← hij] using h i j h')
  · exact r.irrefl (a i) (by simpa only [← hij] using h j i h')

theorem chain_pair {r : Lin M} {x y : M} : r.Chain ![x, y] ↔ r.lt x y := by
  simp [Chain, Fin.forall_fin_two]

/-- The pullback of a linear order along a map `g`. Points with the same image are ordered by a
fixed well-order. -/
def comap (g : N → M) (r : Lin M) : Lin N where
  lt x y := r.lt (g x) (g y) ∨ g x = g y ∧ WellOrderingRel x y
  irrefl x h := h.elim (r.irrefl _) fun h' => irrefl_of WellOrderingRel x h'.2
  trans x y z := by
    rintro (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact .inl (r.trans _ _ _ h k)
    · exact .inl (k ▸ h)
    · exact .inl (h ▸ k)
    · exact .inr ⟨h.trans k, trans_of WellOrderingRel h' k'⟩
  total x y hxy := by
    by_cases h : g x = g y
    · rcases trichotomous_of WellOrderingRel x y with h' | h' | h'
      exacts [.inl (.inr ⟨h, h'⟩), (hxy h').elim, .inr (.inr ⟨h.symm, h'⟩)]
    · exact (r.total _ _ h).imp .inl .inl

theorem comap_lt {g : N → M} {r : Lin M} {x y : N} (h : g x = g y → x = y) :
    (r.comap g).lt x y ↔ r.lt (g x) (g y) := by
  refine ⟨?_, .inl⟩
  rintro (h' | ⟨h', h''⟩)
  · exact h'
  · obtain rfl := h h'
    exact (irrefl_of WellOrderingRel x h'').elim

theorem chain_comap {g : N → M} {r : Lin M} {n : ℕ} {a : Fin n → N}
    (h : ∀ i j, g (a i) = g (a j) → a i = a j) : (r.comap g).Chain a ↔ r.Chain (g ∘ a) :=
  forall₂_congr fun i j => imp_congr_right fun _ => comap_lt (h i j)

/-- The relation that the order `r` induces on the indices of the family `b`. -/
def pattern (b : J → M) (r : Lin M) : J → J → Prop := fun i j => r.lt (b i) (b j)

/-- Let `e` be a tuple of indices such that `b ∘ e` is increasing for `r₀` and has all members of
the family `b` as entries. If `b'` is a family in which the same members are equal, then the
restriction of a linear order to `b'` is the same as that of `r₀` to `b` if and only if `b' ∘ e` is
increasing. -/
theorem pattern_eq_iff_chain {b : J → M} {b' : J → N} (hb : ∀ i j, b i = b j ↔ b' i = b' j)
    {r₀ : Lin M} {n : ℕ} {e : Fin n → J} (he : r₀.Chain (b ∘ e)) (hs : ∀ j, ∃ i, b (e i) = b j)
    (r : Lin N) : pattern b' r = pattern b r₀ ↔ r.Chain (b' ∘ e) := by
  refine ⟨fun h i j hij => ?_, fun h => ?_⟩
  · have := congrFun₂ h (e i) (e j)
    exact this.mpr (he i j hij)
  · funext y z
    obtain ⟨i, hi⟩ := hs y
    obtain ⟨j, hj⟩ := hs z
    rw [pattern, pattern, ← hi, ← hj, ← (hb _ _).1 hi, ← (hb _ _).1 hj]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact propext (iff_of_true (h i j hij) (he i j hij))
    · exact propext (iff_of_false (r.irrefl _) (r₀.irrefl _))
    · exact propext (iff_of_false (r.asymm (h j i hij)) (r₀.asymm (he j i hij)))

/-- **A restriction to a finite set is described by one increasing tuple.** Let `b` and `b'` be
finite families in which the same members are equal. For every linear order `r₀` there is a tuple of
indices `e` such that the restriction of a linear order to the family `b`, or to the family `b'`, is
the same as that of `r₀` to `b` if and only if the tuple `b ∘ e`, or `b' ∘ e`, is increasing. -/
theorem exists_chain_iff_pattern [Finite J] (b : J → M) (b' : J → N)
    (hb : ∀ i j, b i = b j ↔ b' i = b' j) (r₀ : Lin M) : ∃ (n : ℕ) (e : Fin n → J),
      (∀ r : Lin M, pattern b r = pattern b r₀ ↔ r.Chain (b ∘ e)) ∧
      ∀ r : Lin N, pattern b' r = pattern b r₀ ↔ r.Chain (b' ∘ e) := by
  classical
  cases nonempty_fintype J
  have : IsStrictTotalOrder M r₀.lt :=
    { irrefl := r₀.irrefl
      trans := r₀.trans
      trichotomous := fun x y h h' => by_contra fun hne => (r₀.total x y hne).elim h h' }
  let : LinearOrder M := linearOrderOfSTO r₀.lt
  let S : Finset M := Finset.univ.image b
  have hS (i : Fin S.card) : ∃ j, b j = S.orderEmbOfFin rfl i :=
    (Finset.mem_image.1 (S.orderEmbOfFin_mem rfl i)).imp fun _ h => h.2
  choose e he using hS
  have hchain : r₀.Chain (b ∘ e) := fun i j hij => by
    rw [comp_apply, comp_apply, he, he]
    exact (S.orderEmbOfFin rfl).strictMono hij
  have hs (j : J) : ∃ i, b (e i) = b j := by
    have : b j ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      simp [S]
    obtain ⟨i, hi⟩ := this
    exact ⟨i, (he i).trans hi⟩
  exact ⟨S.card, e, pattern_eq_iff_chain (fun _ _ => Iff.rfl) hchain hs,
    pattern_eq_iff_chain hb hchain hs⟩

end Lin

/-! ### Random orders -/

/-- A random order on `M`: a finitely additive probability on the set of all linear orders. -/
abbrev RandomOrder (M : Type*) := FinProb (Lin M)

namespace RandomOrder

variable {M N J : Type*}

/-- The probability that the tuple `a` is increasing. -/
def p (μ : RandomOrder M) {n : ℕ} (a : Fin n → M) : ℝ := μ {r | r.Chain a}

/-- The pullback of a random order along a map. -/
def comap (μ : RandomOrder M) (g : N → M) : RandomOrder N := FinProb.map μ (Lin.comap g)

theorem p_nonneg (μ : RandomOrder M) {n : ℕ} (a : Fin n → M) : 0 ≤ μ.p a := μ.nonneg _

theorem p_le_one (μ : RandomOrder M) {n : ℕ} (a : Fin n → M) : μ.p a ≤ 1 := μ.le_one _

/-- A tuple in which some element occurs twice is never increasing. -/
theorem p_eq_zero (μ : RandomOrder M) {n : ℕ} {a : Fin n → M} (h : ¬ Injective a) : μ.p a = 0 := by
  rw [p, show {r : Lin M | r.Chain a} = ∅ from
    Set.eq_empty_of_forall_notMem fun r hr => h hr.injective]
  exact FinProb.empty μ

/-- Tuples of length at most `1` are always increasing. -/
theorem p_eq_one (μ : RandomOrder M) {n : ℕ} (hn : n ≤ 1) (a : Fin n → M) : μ.p a = 1 := by
  rw [p, show {r : Lin M | r.Chain a} = Set.univ from
    Set.eq_univ_of_forall fun r i j hij => by have := i.2; have := j.2; omega]
  exact FinProb.univ μ

/-- The probabilities for a pullback. The map `g` has to be injective on the entries of the
tuple. -/
theorem p_comap (μ : RandomOrder M) (g : N → M) {n : ℕ} {a : Fin n → N}
    (h : ∀ i j, g (a i) = g (a j) → a i = a j) : (μ.comap g).p a = μ.p (g ∘ a) :=
  congrArg μ (Set.ext fun _ => Lin.chain_comap h)

@[simp] theorem p_mix (s : unitInterval) (μ ν : RandomOrder M) {n : ℕ} (a : Fin n → M) :
    p (FinProb.mix s μ ν) a = (1 - s) * μ.p a + s * ν.p a := rfl

/-- Of two different points one is smaller, so the two probabilities have the sum `1`. -/
theorem p_pair_add (μ : RandomOrder M) {x y : M} (h : x ≠ y) : μ.p ![x, y] + μ.p ![y, x] = 1 := by
  have key (x y : M) : {r : Lin M | r.Chain ![x, y]} = {r | r.lt x y} :=
    Set.ext fun _ => Lin.chain_pair
  rw [p, p, key, key, ← FinProb.union μ (Set.disjoint_left.2 fun r => r.asymm), ← FinProb.univ μ]
  exact congrArg μ (Set.eq_univ_of_forall fun r => r.total x y h)

/-- Two points are equal if and only if each of them is smaller than the other one with
probability `0`. -/
theorem eq_iff_p_pair (μ : RandomOrder M) {x y : M} :
    x = y ↔ μ.p ![x, y] = 0 ∧ μ.p ![y, x] = 0 := by
  refine ⟨?_, fun h => by_contra fun hne => ?_⟩
  · rintro rfl
    have h : ¬ Injective ![x, x] := fun h => absurd (@h 0 1 rfl) (by decide)
    exact ⟨μ.p_eq_zero h, μ.p_eq_zero h⟩
  · have := μ.p_pair_add hne
    rw [h.1, h.2] at this
    norm_num at this

/-- **There are no directed cycles.** In a linear order at least one of the inequalities
`a₀ < a₁`, …, `aₙ₋₁ < aₙ = a₀` is false. So the probabilities that they are false have a sum of at
least `1`. -/
theorem one_le_sum_cycle (μ : RandomOrder M) {n : ℕ} (hn : 0 < n) {a : ℕ → M} (h : a n = a 0) :
    1 ≤ ∑ i ∈ Finset.range n, (1 - μ.p ![a i, a (i + 1)]) := by
  classical
  -- for every initial part of the cycle: if all inequalities are true, then `a₀ < aₘ`
  have key (m : ℕ) : 1 - ∑ i ∈ Finset.range m, (1 - μ.p ![a i, a (i + 1)]) ≤
      μ {r | ∀ i < m, r.lt (a i) (a (i + 1))} := by
    induction m with
    | zero =>
      rw [show {r : Lin M | ∀ i < 0, r.lt (a i) (a (i + 1))} = Set.univ by simp]
      simpa using (FinProb.univ μ).ge
    | succ m ih =>
      have h₁ : {r : Lin M | ∀ i < m + 1, r.lt (a i) (a (i + 1))} =
          {r | ∀ i < m, r.lt (a i) (a (i + 1))} ∩ {r | r.Chain ![a m, a (m + 1)]} := by
        ext r
        refine ⟨fun hr => ⟨fun i hi => hr i (by omega), Lin.chain_pair.2 (hr m (by omega))⟩,
          fun hr i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [hr.1 i hi, Lin.chain_pair.1 hr.2]
      have h₂ := μ.map_sup_add_map_inf {r : Lin M | ∀ i < m, r.lt (a i) (a (i + 1))}
        {r | r.Chain ![a m, a (m + 1)]}
      have h₃ := μ.le_one ({r : Lin M | ∀ i < m, r.lt (a i) (a (i + 1))} ⊔
        {r | r.Chain ![a m, a (m + 1)]})
      rw [Finset.sum_range_succ, h₁]
      change _ ≤ μ (_ ⊓ _)
      rw [p]
      linarith
  have h₀ : {r : Lin M | ∀ i < n, r.lt (a i) (a (i + 1))} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun r hr => ?_
    have h' (m : ℕ) (hm : m < n) : r.lt (a 0) (a (m + 1)) := by
      induction m with
      | zero => exact hr 0 hm
      | succ m ih => exact r.trans _ _ _ (ih (by omega)) (hr (m + 1) hm)
    have := h' (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn, h] at this
    exact r.irrefl _ this
  have := key n
  rw [h₀, FinProb.empty μ] at this
  linarith

/-- If the probabilities of all increasing tuples from a finite family differ by at most `δ`, then
so do the probabilities of all restrictions to this family. -/
theorem abs_pattern_sub_le [Finite J] (μ ν : RandomOrder M) (b : J → M) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ {l : ℕ} (e : Fin (l + 2) → J), |μ.p (b ∘ e) - ν.p (b ∘ e)| ≤ δ) (o : J → J → Prop) :
    |μ (Lin.pattern b ⁻¹' {o}) - ν (Lin.pattern b ⁻¹' {o})| ≤ δ := by
  by_cases ho : ∃ r₀, Lin.pattern b r₀ = o
  · obtain ⟨r₀, rfl⟩ := ho
    obtain ⟨n, e, he, -⟩ := Lin.exists_chain_iff_pattern b b (fun _ _ => Iff.rfl) r₀
    have key (μ : RandomOrder M) : μ (Lin.pattern b ⁻¹' {Lin.pattern b r₀}) = μ.p (b ∘ e) :=
      congrArg μ (Set.ext he)
    rw [key, key]
    match n, e with
    | 0, e | 1, e =>
      rw [p_eq_one _ (by omega), p_eq_one _ (by omega), sub_self, abs_zero]
      exact hδ
    | l + 2, e => exact h e
  · have key : Lin.pattern b ⁻¹' {o} = ∅ :=
      Set.eq_empty_of_forall_notMem fun r hr => ho ⟨r, hr⟩
    rw [key, FinProb.empty, FinProb.empty, sub_self, abs_zero]
    exact hδ

private theorem pattern_congr_aux [Finite J] (μ : RandomOrder M) (ν : RandomOrder N) (b : J → M)
    (b' : J → N) (h : ∀ {l : ℕ} (e : Fin (l + 2) → J), μ.p (b ∘ e) = ν.p (b' ∘ e))
    (hb : ∀ i j, b i = b j ↔ b' i = b' j) (r₀ : Lin M) :
    μ (Lin.pattern b ⁻¹' {Lin.pattern b r₀}) = ν (Lin.pattern b' ⁻¹' {Lin.pattern b r₀}) := by
  obtain ⟨n, e, he, he'⟩ := Lin.exists_chain_iff_pattern b b' hb r₀
  have h₁ : μ (Lin.pattern b ⁻¹' {Lin.pattern b r₀}) = μ.p (b ∘ e) := congrArg μ (Set.ext he)
  have h₂ : ν (Lin.pattern b' ⁻¹' {Lin.pattern b r₀}) = ν.p (b' ∘ e) := congrArg ν (Set.ext he')
  rw [h₁, h₂]
  match n, e with
  | 0, e | 1, e => rw [p_eq_one _ (by omega), p_eq_one _ (by omega)]
  | l + 2, e => exact h e

/-- If the probabilities of all increasing tuples from two finite families are the same, then so are
the distributions of the restrictions to these families. -/
theorem pattern_congr [Finite J] (μ : RandomOrder M) (ν : RandomOrder N) (b : J → M) (b' : J → N)
    (h : ∀ {l : ℕ} (e : Fin (l + 2) → J), μ.p (b ∘ e) = ν.p (b' ∘ e)) (o : J → J → Prop) :
    μ (Lin.pattern b ⁻¹' {o}) = ν (Lin.pattern b' ⁻¹' {o}) := by
  have hb (i j : J) : b i = b j ↔ b' i = b' j := by
    simp only [μ.eq_iff_p_pair, ν.eq_iff_p_pair, ← comp_pair, h]
  by_cases ho : ∃ r₀, Lin.pattern b r₀ = o
  · obtain ⟨r₀, rfl⟩ := ho
    exact pattern_congr_aux μ ν b b' h hb r₀
  by_cases ho' : ∃ r₀, Lin.pattern b' r₀ = o
  · obtain ⟨r₀, rfl⟩ := ho'
    exact (pattern_congr_aux ν μ b' b (fun e => (h e).symm) (fun i j => (hb i j).symm) r₀).symm
  · have h₁ : Lin.pattern b ⁻¹' {o} = ∅ :=
      Set.eq_empty_of_forall_notMem fun r hr => ho ⟨r, hr⟩
    have h₂ : Lin.pattern b' ⁻¹' {o} = ∅ :=
      Set.eq_empty_of_forall_notMem fun r hr => ho' ⟨r, hr⟩
    rw [h₁, h₂, FinProb.empty, FinProb.empty]

end RandomOrder

end P0091
