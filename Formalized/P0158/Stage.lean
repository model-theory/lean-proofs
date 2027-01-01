module

public import Formalized.P0158.Count
public import Formalized.P0158.PairBad
public import Formalized.P0158.PairGraph
public import Formalized.P0158.Witnesses

/-!
# One stage: a random pair with witnesses

Let `R` be a relation between a linearly ordered set `X` and a set `Y`, and let `S ⊆ X` and
`T ⊆ Y` be finite sets such that `P0158.members R S T` contains more than `J * |S| ^ (2 - ξ)`
pairs. `P0158.exists_stage` gives

* a nonempty set `G` of pairs `(x, y)` in `S` with `x < y`,
* a probability distribution `q` on `G` that maximizes the functional `P0158.PhiG`, and
* finitely many choices of witnesses in `T` for all pairs in `G`, with probabilities, such that
  for every test the probability that two of the four witnesses of a random pair give different
  answers is at most `16 * ε + η`.

Here the tests are the elements of a finite set with nets of size `n₀` for `ε`, and `J` has to be
large in terms of `η` and `n₀`.
-/

@[expose] public section

open Finset FiniteEntropy

namespace P0158

variable {X Y : Type*} [LinearOrder X] {R : X → Y → Prop}

/-- The pairs `(x, y)` in `S` with `x < y` such that `{x, y}` is a member. -/
noncomputable def pairSet (R : X → Y → Prop) (S : Finset X) (T : Finset Y) : Finset (X × X) :=
  (S ×ˢ S).filter fun g => g.1 < g.2 ∧ ({g.1, g.2} : Finset X) ∈ members R S T

theorem cnt_two_le_card_pairSet (S : Finset X) (T : Finset Y) :
    cnt R 2 S T ≤ (pairSet R S T).card := by
  refine (card_le_card fun B hB => ?_).trans
    (card_image_le (s := pairSet R S T) (f := fun g => ({g.1, g.2} : Finset X)))
  rw [mem_filter] at hB
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hB.2
  have hsub := subset_of_mem_members hB.1
  have hx : x ∈ S := hsub (by simp)
  have hy : y ∈ S := hsub (by simp)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, h, hB.1⟩, rfl⟩
  · refine mem_image.2 ⟨(y, x), mem_filter.2 ⟨mem_product.2 ⟨hy, hx⟩, h, ?_⟩, pair_comm _ _⟩
    rw [pair_comm]
    exact hB.1

theorem card_pairSet_le (S : Finset X) (T : Finset Y) :
    (pairSet R S T).card ≤ S.card * S.card :=
  (card_le_card (filter_subset _ _)).trans_eq (card_product S S)

/-- The pairs in `pairSet` whose first coordinate belongs to at least `|S| ^ (1 - ξ) / 2` of the
pairs. -/
noncomputable def prunedSet (R : X → Y → Prop) (ξ : ℝ) (S : Finset X) (T : Finset Y) :
    Finset (X × X) :=
  (pairSet R S T).filter fun g => (S.card : ℝ) ^ (1 - ξ) / 2 ≤ deg (pairSet R S T) g.1

theorem deg_prunedSet {ξ : ℝ} {S : Finset X} {T : Finset Y} {g : X × X}
    (hg : g ∈ prunedSet R ξ S T) : deg (prunedSet R ξ S T) g.1 = deg (pairSet R S T) g.1 := by
  unfold deg
  congr 1
  ext g'
  simp only [prunedSet, mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    rw [h2]
    exact (mem_filter.1 hg).2

/-- Few pairs are removed. -/
theorem card_pairSet_sub_le (ξ : ℝ) {S : Finset X} (hS : S.Nonempty) (T : Finset Y) :
    ((pairSet R S T).card : ℝ) - (S.card : ℝ) ^ (2 - ξ) / 2 ≤ (prunedSet R ξ S T).card := by
  classical
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set thr : ℝ := (S.card : ℝ) ^ (1 - ξ) / 2 with hthr
  have hthr0 : 0 ≤ thr := by positivity
  set rest := (pairSet R S T).filter fun g => ¬ thr ≤ deg (pairSet R S T) g.1 with hrest
  have hsplit := card_filter_add_card_filter_not (s := pairSet R S T)
    fun g => thr ≤ deg (pairSet R S T) g.1
  have hrestS : ∀ g ∈ rest, g.1 ∈ S := fun g hg =>
    (mem_product.1 (mem_filter.1 (mem_filter.1 hg).1).1).1
  have hcard : (rest.card : ℝ) ≤ S.card * thr := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) hrestS, Nat.cast_sum]
    calc ∑ x ∈ S, ((rest.filter fun g => g.1 = x).card : ℝ) ≤ ∑ _x ∈ S, thr := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : thr ≤ deg (pairSet R S T) x
          · have : rest.filter (fun g => g.1 = x) = ∅ := by
              refine filter_eq_empty_iff.2 fun g hg hgx => ?_
              rw [hrest, mem_filter, hgx] at hg
              exact hg.2 hx
            rw [this, card_empty, Nat.cast_zero]
            exact hthr0
          · have h1 : (rest.filter fun g => g.1 = x).card ≤ deg (pairSet R S T) x :=
              card_le_card (filter_subset_filter _ (filter_subset _ _))
            have h2 : ((rest.filter fun g => g.1 = x).card : ℝ) ≤ deg (pairSet R S T) x := by
              exact_mod_cast h1
            linarith [not_le.1 hx]
      _ = S.card * thr := by rw [sum_const, nsmul_eq_mul]
  have hpow : (S.card : ℝ) * thr = (S.card : ℝ) ^ (2 - ξ) / 2 := by
    rw [hthr, show (2 : ℝ) - ξ = 1 + (1 - ξ) by ring, Real.rpow_add hm, Real.rpow_one]
    ring
  have h3 : ((prunedSet R ξ S T).card : ℝ) + rest.card = (pairSet R S T).card := by
    exact_mod_cast hsplit
  linarith

open Classical in
/-- **One stage.** -/
theorem exists_stage {ξ lam C ε η J : ℝ} {n₀ : ℕ} (hξ0 : 0 < ξ) (hξlam : ξ < lam) (hlam1 : lam < 1)
    (hC : 0 ≤ C) (hlamC : lam ≤ C * (1 - ξ)) (hε : 0 ≤ ε) (hη : 0 < η) (hJ1 : 1 ≤ J)
    (hJ : (lam + 1 + C) * Real.log 3 / η + Real.log 2 +
      C * Real.log (2 * ((4 * 2 ^ n₀ : ℕ) : ℝ)) + Real.log ((4 * 2 ^ n₀ : ℕ) : ℝ) ≤
      (lam - ξ) * (Real.log J / ξ))
    (S : Finset X) (T : Finset Y) (hcnt : J * (S.card : ℝ) ^ (2 - ξ) < cnt R 2 S T)
    {Tst : Type*} [Fintype Tst] [Nonempty Tst] (ans : Tst → T → Prop)
    (hnet : ∀ β ∈ FiniteMinimax.simplex Tst, ∃ N : Finset Tst, N.card ≤ n₀ ∧
      ∀ w w', (∀ τ ∈ N, ans τ w ↔ ans τ w') →
        ∑ τ, (if (ans τ w ↔ ans τ w') then 0 else β τ) ≤ ε) :
    ∃ (G : Finset (X × X)) (q : G → ℝ), G.Nonempty ∧ (∀ g ∈ G, g.1 ∈ S ∧ g.2 ∈ S) ∧
      (∀ g, 0 ≤ q g) ∧ ∑ g, q g = 1 ∧
      (∀ q' : G → ℝ, (∀ g, 0 ≤ q' g) → ∑ g, q' g = 1 → PhiG G lam C q' ≤ PhiG G lam C q) ∧
      ∃ (Zs : Finset (G → Bool × Bool → T)) (π : (G → Bool × Bool → T) → ℝ),
        (∀ Z ∈ Zs, 0 ≤ π Z) ∧ ∑ Z ∈ Zs, π Z = 1 ∧
        (∀ Z ∈ Zs, ∀ g, IsWitness (fun (a : X) (w : T) => R a w.1) g.1 (Z g)) ∧
        ∀ τ, ∑ Z ∈ Zs, π Z * failProb ans q Z τ ≤ 16 * ε + η := by
  have hlam0 : 0 ≤ lam := by linarith
  -- the number of points
  have hcnt0 : (0 : ℝ) < cnt R 2 S T :=
    lt_of_le_of_lt (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hcnt
  have hG₀pos : 0 < (pairSet R S T).card :=
    lt_of_lt_of_le (by exact_mod_cast hcnt0) (cnt_two_le_card_pairSet S T)
  obtain ⟨g₀, hg₀⟩ := card_pos.1 hG₀pos
  have hS : S.Nonempty := ⟨g₀.1, (mem_product.1 (mem_filter.1 hg₀).1).1⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = S.card := ⟨_, rfl⟩
  have hm : 1 ≤ m := by
    rw [hmdef]
    exact_mod_cast hS.card_pos
  have hm0 : 0 < m := by linarith
  rw [← hmdef] at hcnt
  have hG₀ : J * m ^ (2 - ξ) < (pairSet R S T).card :=
    hcnt.trans_le (by exact_mod_cast cnt_two_le_card_pairSet S T)
  have hG₀' : ((pairSet R S T).card : ℝ) ≤ m * m := by
    rw [hmdef]
    exact_mod_cast card_pairSet_le S T
  have hpow : m ^ (2 - ξ) * m ^ ξ = m * m := by
    rw [← Real.rpow_add hm0, show (2 : ℝ) - ξ + ξ = 2 by ring, Real.rpow_two]
    ring
  have hp0 : 0 < m ^ (2 - ξ) := Real.rpow_pos_of_pos hm0 _
  have hJm : J < m ^ ξ := by
    have : m ^ (2 - ξ) * J < m ^ (2 - ξ) * m ^ ξ := by linarith
    exact lt_of_mul_lt_mul_left this hp0.le
  have hlogm : Real.log J / ξ < Real.log m := by
    have := Real.log_lt_log (by linarith) hJm
    rw [Real.log_rpow hm0] at this
    rw [div_lt_iff₀ hξ0]
    linarith
  -- the set of pairs
  obtain ⟨G, hGdef⟩ : ∃ G : Finset (X × X), G = prunedSet R ξ S T := ⟨_, rfl⟩
  have hGcard : m ^ (2 - ξ) / 2 ≤ G.card := by
    have := card_pairSet_sub_le (R := R) ξ hS T
    rw [← hmdef, ← hGdef] at this
    nlinarith
  have hGne : G.Nonempty := card_pos.1 (by
    have : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hGcard
    exact_mod_cast this)
  have : Nonempty G := hGne.to_subtype
  have hGS : ∀ g ∈ G, g.1 ∈ S ∧ g.2 ∈ S := fun g hg => by
    rw [hGdef] at hg
    exact mem_product.1 (mem_filter.1 (mem_filter.1 hg).1).1
  have hX : ((univ.image fun g : G => g.1.1).card : ℝ) ≤ m := by
    rw [hmdef]
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨g, -, rfl⟩ := mem_image.1 hx
      exact (hGS g.1 g.2).1
  have hY : ((univ.image fun g : G => g.1.2).card : ℝ) ≤ m := by
    rw [hmdef]
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨g, -, rfl⟩ := mem_image.1 hx
      exact (hGS g.1 g.2).2
  have hdeg : ∀ g : G, m ^ (1 - ξ) / 2 ≤ deg G g.1.1 := fun g => by
    have hg : g.1 ∈ prunedSet R ξ S T := hGdef ▸ g.2
    have e := deg_prunedSet hg
    rw [← hGdef] at e
    rw [e, hmdef]
    exact (mem_filter.1 hg).2
  -- the distribution
  obtain ⟨q, hq, hq1, hmax⟩ := exists_isMaxOn_Phi lam C (fun x => (deg G x : ℝ))
    (fun g : G => g.1.1) fun g : G => g.1.2
  have hΦ : (lam - ξ) * Real.log m - Real.log 2 ≤ PhiG G lam C q := by
    refine (le_PhiG_uniform (C := C) hlam1.le hGne hm hGcard hX hY).trans
      (hmax _ (fun _ => by positivity) ?_)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hGne.card_pos.ne')
  have hk1 : (1 : ℝ) ≤ ((4 * 2 ^ n₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hb₁ : 0 ≤ C * Real.log (2 * ((4 * 2 ^ n₀ : ℕ) : ℝ)) :=
    mul_nonneg hC (Real.log_nonneg (by linarith))
  have hb₂ : 0 ≤ Real.log ((4 * 2 ^ n₀ : ℕ) : ℝ) := Real.log_nonneg hk1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hQ : 0 < (lam + 1 + C) * Real.log 3 / η := by positivity
  have hΦ' : (lam + 1 + C) * Real.log 3 / η + C * Real.log (2 * ((4 * 2 ^ n₀ : ℕ) : ℝ)) +
      Real.log ((4 * 2 ^ n₀ : ℕ) : ℝ) ≤ PhiG G lam C q := by
    have := mul_le_mul_of_nonneg_left hlogm.le (by linarith : 0 ≤ lam - ξ)
    linarith
  have hη' : ∀ E₁ E₂ : Finset G, (∀ x, (E₁.filter fun g => g.1.1 = x).card ≤ 4 * 2 ^ n₀) →
      (∀ y, (E₂.filter fun g => g.1.2 = y).card ≤ 4 * 2 ^ n₀) → ∑ g ∈ E₁ ∪ E₂, q g ≤ η := by
    intro E₁ E₂ h₁ h₂
    have h := prob_mul_le (d := fun x => (deg G x : ℝ)) hlam0 hC hq hq1 (fun g : G => g.1.1)
      (fun g : G => g.1.2) hmax E₁ E₂
      (fun q' hq' hq1' hsupp => PhiG_le_of_fst hlam0 hC hlamC hm hX hdeg hq' hq1' E₁ hsupp h₁)
      (fun q' hq' hq1' hsupp => PhiG_le_of_snd hlam1.le hC hq' hq1' E₂ hsupp h₂)
    have ha₁ : 0 ≤ ∑ g ∈ E₁, q g := sum_nonneg fun g _ => hq g
    have ha₂ : 0 ≤ ∑ g ∈ E₂ \ E₁, q g := sum_nonneg fun g _ => hq g
    have hsum : ∑ g ∈ E₁ ∪ E₂, q g = ∑ g ∈ E₁, q g + ∑ g ∈ E₂ \ E₁, q g := by
      rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
    rw [hsum]
    change (∑ g ∈ E₁, q g) * (PhiG G lam C q - _) + (∑ g ∈ E₂ \ E₁, q g) * (PhiG G lam C q - _) ≤
      _ at h
    have h3 : (∑ g ∈ E₁, q g) * ((lam + 1 + C) * Real.log 3 / η) ≤
        (∑ g ∈ E₁, q g) * (PhiG G lam C q - C * Real.log (2 * ((4 * 2 ^ n₀ : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    have h4 : (∑ g ∈ E₂ \ E₁, q g) * ((lam + 1 + C) * Real.log 3 / η) ≤
        (∑ g ∈ E₂ \ E₁, q g) * (PhiG G lam C q - Real.log ((4 * 2 ^ n₀ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₂
    have h5 : (∑ g ∈ E₁, q g + ∑ g ∈ E₂ \ E₁, q g) * ((lam + 1 + C) * Real.log 3 / η) ≤
        η * ((lam + 1 + C) * Real.log 3 / η) := by
      have : η * ((lam + 1 + C) * Real.log 3 / η) = (lam + 1 + C) * Real.log 3 := by
        field_simp
      rw [this]
      push_cast at h h3 h4 ⊢
      linarith
    exact le_of_mul_le_mul_right h5 hQ
  have hGb : ∀ g ∈ G, g.1 < g.2 ∧
      ({g.1, g.2} : Finset X) ∈ basic (fun (a : X) (w : T) => R a w.1) S := fun g hg => by
    rw [hGdef] at hg
    exact (mem_filter.1 (mem_filter.1 hg).1).2
  exact ⟨G, q, hGne, hGS, hq, hq1, hmax, exists_strategies hε hGb hq hq1 hη' hnet⟩

end P0158
