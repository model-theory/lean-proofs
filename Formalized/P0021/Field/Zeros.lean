module

public import Formalized.P0021.Field.MinimalSort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Zeros of generic linear combinations

Let `K` be a field that is a strongly minimal sort of a structure `M` and whose operations are
definable. Let `G` be an infinite definable set of dimension one: there is a definable map from `G`
to `K` with finite fibres. Let `f₀, …, f_{m-1}` be definable functions on `G` with values in `K`
such that every nontrivial linear combination of them has only finitely many zeros. We prove that
almost all linear combinations have at least `m - 1` zeros in `G`
(`FirstOrder.Language.almostAll_le_encard_zeros`).

*Proof.* For `g` in `G` with `f₀ g ≠ 0` the linear combinations that vanish at `g` are linear
combinations of the `m - 1` functions `fᵢ - (fᵢ g / f₀ g) f₀` with `i > 0`. By induction almost all
of these have `m - 2` zeros different from `g`. So it is enough to see that, for almost all `g`, a
property of almost all linear combinations of `f₀, …, f_{m-1}` is also true for almost all of those
that vanish at `g`. This follows by exchanging the quantifiers: for almost all values of the other
coefficients, the coefficient of `f₀` that belongs to `g` takes every value only finitely often.
-/

@[expose] public section

open Set Filter

namespace FirstOrder.Language

variable {L : Language} {M : Type*} [L.Structure M] {K : Type*} [Field K] [PlotSpace L M K]
  [IsMinimalSort L M K] [DefinableFieldSort L M K] {Y : Type*} [PlotSpace L M Y] [IsSort L M Y]

/-- **Zeros of generic linear combinations.** Let `G` be an infinite definable set with a definable
map `t` to `K` whose fibres in `G` are finite, and let `f₀, …, f_{m-1}` be definable functions such
that every nontrivial linear combination of them has only finitely many zeros in `G`. Then almost
all linear combinations have at least `m - 1` zeros in `G`. -/
theorem almostAll_le_encard_zeros {t : Y → K} (ht : L.DefinableOver (univ : Set M) t) {m : ℕ} :
    ∀ {f : Y → Fin m → K} {G : Set Y}, L.DefinableOver (univ : Set M) f →
      L.IsDefinableSetOver (univ : Set M) G → G.Infinite → (∀ a, {g ∈ G | t g = a}.Finite) →
      (∀ μ : Fin m → K, μ ≠ 0 → {g ∈ G | ∑ i, μ i * f g i = 0}.Finite) →
      ∀ᶠ μ in almostAll K m, (m : ℕ∞) ≤ {g ∈ G | ∑ i, μ i * f g i = 0}.encard + 1 := by
  have _ : Infinite K := IsMinimalSort.infinite L M
  induction m with
  | zero => exact fun _ _ _ _ _ => .of_forall fun _ => by simp
  | succ m ih =>
    intro f G hf hG hinf hfib hind
    obtain _ | m := m
    · exact .of_forall fun _ => by simp
    let Z (μ : Fin (m + 2) → K) : Set Y := {g | g ∈ G ∧ ∑ i, μ i * f g i = 0}
    have hZ : L.DefinableOver (univ : Set M) Z := .ofPred (.and (.comp hG .snd) (by fun_prop))
    have hcons {a : K} {μ : Fin (m + 1) → K} {g : Y} :
        ∑ i, (Fin.cons a μ : Fin (m + 2) → K) i * f g i = a * f g 0 + ∑ i, μ i * f g i.succ := by
      simp [Fin.sum_univ_succ (n := m + 1)]
    have hne {a : K} {μ : Fin (m + 1) → K} (hμ : μ ≠ 0) : (Fin.cons a μ : Fin (m + 2) → K) ≠ 0 :=
      fun h => hμ (funext fun i => by simpa using congrFun h i.succ)
    -- otherwise almost all linear combinations have at most `m` zeros
    refine (almostAll_or (L := L) (M := M) (P := fun μ => ¬ (Z μ).encard ≤ m)
      (DefinableOver.encard_le hZ).not).elim (fun h => h.mono fun μ hμ => ?_) fun h => ?_
    · have h₁ : ((m + 1 : ℕ) : ℕ∞) ≤ (Z μ).encard := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.1 hμ)
      calc ((m + 1 + 1 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ (Z μ).encard + 1 := by gcongr
    exfalso
    simp only [not_not] at h
    -- the coefficient of the first function for which the linear combination vanishes at `g`
    let φ (g : Y) (μ : Fin (m + 1) → K) : K := -(∑ i, μ i * f g i.succ) / f g 0
    let R (b : K) (μ : Fin (m + 1) → K) : Prop :=
      ∀ g, g ∈ G ∧ t g = b → f g 0 ≠ 0 ∧ (Z (Fin.cons (φ g μ) μ)).encard ≤ m
    have h₁ : ∀ᶠ μ in almostAll K (m + 1), ∀ᶠ b in cofinite, R b μ := by
      filter_upwards [eventually_almostAll_succ.1 h, eventually_almostAll_ne 0] with μ hμ hμ₀
      have h₂ : {g | g ∈ G ∧ ¬ (f g 0 ≠ 0 ∧ (Z (Fin.cons (φ g μ) μ)).encard ≤ m)}.Finite := by
        refine ((hind (Pi.single 0 1) fun h => one_ne_zero (α := K) ?_).union
          (Set.Finite.biUnion (s := {a | ¬ (Z (Fin.cons a μ)).encard ≤ m})
            (t := fun a => Z (Fin.cons a μ)) hμ fun a _ => hind _ (hne hμ₀))).subset ?_
        · simpa using congrFun h 0
        · rintro g ⟨hg, hg'⟩
          by_cases h₀ : f g 0 = 0
          · refine .inl ⟨hg, ?_⟩
            rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
            simp [h₀]
          · refine .inr (mem_biUnion (x := φ g μ) (fun h => hg' ⟨h₀, h⟩) ⟨hg, ?_⟩)
            rw [hcons, div_mul_cancel₀ _ h₀, neg_add_cancel]
      filter_upwards [(h₂.image t).eventually_cofinite_notMem] with b hb g hg
      by_contra hn
      exact hb ⟨g, ⟨hg.1, hn⟩, hg.2⟩
    have hφ : L.DefinableOver (univ : Set M) fun p : Y × (Fin (m + 1) → K) => φ p.1 p.2 := by
      fun_prop
    have hE : L.DefinableOver (univ : Set M) fun μ => (Z μ).encard ≤ m :=
      DefinableOver.encard_le hZ
    have hφ' : L.DefinableOver (univ : Set M) fun q : (K × (Fin (m + 1) → K)) × Y =>
        (Fin.cons (φ q.2 q.1.2) q.1.2 : Fin (m + 2) → K) :=
      .finCons (hφ.comp (g := fun q : (K × (Fin (m + 1) → K)) × Y => (q.2, q.1.2))
        (by fun_prop)) (by fun_prop)
    have hR : L.DefinableOver (univ : Set M) fun p : K × (Fin (m + 1) → K) => R p.1 p.2 :=
      .forall_sort (.imp (.and (.comp hG .snd) (by fun_prop)) (.and (by fun_prop) (hE.comp hφ')))
    have h₂ := almostAll_swap hR h₁
    -- so there is an element `g` of `G` such that almost all linear combinations that vanish at `g`
    -- have at most `m` zeros
    have h₃ : (t '' G).Infinite := fun h => hinf (h.of_finite_fibers t fun a _ =>
      (hfib a).subset fun g hg => ⟨hg.1, hg.2⟩)
    obtain ⟨_, ⟨g, hg, rfl⟩, h₄⟩ := h₃.exists_notMem_finite h₂
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at h₄
    have h₅ : ∀ᶠ μ in almostAll K (m + 1),
        f g 0 ≠ 0 ∧ (Z (Fin.cons (φ g μ) μ)).encard ≤ m := h₄.mono fun μ hμ => hμ g ⟨hg, rfl⟩
    have h₀ : f g 0 ≠ 0 := h₅.exists.elim fun _ h => h.1
    -- almost all of them have `m` zeros different from `g`, by induction
    have hsum (μ : Fin (m + 1) → K) (g' : Y) :
        ∑ i, (Fin.cons (φ g μ) μ : Fin (m + 2) → K) i * f g' i =
          ∑ i, μ i * (f g' i.succ - f g i.succ / f g 0 * f g' 0) := by
      have h : φ g μ * f g' 0 = -∑ i, μ i * (f g i.succ / f g 0 * f g' 0) := by
        simp only [φ, div_eq_mul_inv, neg_mul, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
      rw [hcons, h]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hG' : L.DefinableOver (univ : Set M) fun g' => g' ∈ G ∧ g' ≠ g := .and hG (by fun_prop)
    have h₆ := ih (f := fun g' i => f g' i.succ - f g i.succ / f g 0 * f g' 0)
      (G := {g' | g' ∈ G ∧ g' ≠ g}) (by fun_prop) hG' (hinf.sdiff (finite_singleton g))
      (fun a => (hfib a).subset fun g' hg' => ⟨hg'.1.1, hg'.2⟩) fun μ hμ =>
        (hind (Fin.cons (φ g μ) μ) (hne hμ)).subset fun g' hg' =>
          ⟨hg'.1.1, (hsum μ g').trans hg'.2⟩
    obtain ⟨μ, ⟨-, hμ⟩, hμ'⟩ := (h₅.and h₆).exists
    -- together with `g` these are too many
    have h₇ : insert g {g' | g' ∈ {g' | g' ∈ G ∧ g' ≠ g} ∧
        ∑ i, μ i * (f g' i.succ - f g i.succ / f g 0 * f g' 0) = 0} ⊆ Z (Fin.cons (φ g μ) μ) := by
      refine insert_subset ⟨hg, ?_⟩ fun g' hg' => ⟨hg'.1.1, (hsum μ g').trans hg'.2⟩
      rw [hsum]
      exact Finset.sum_eq_zero fun i _ => by rw [div_mul_cancel₀ _ h₀, sub_self, mul_zero]
    have h₈ := (encard_le_encard h₇).trans hμ
    rw [encard_insert_of_notMem (by simp)] at h₈
    exact absurd (hμ'.trans h₈) (by exact_mod_cast Nat.not_succ_le_self m)

end FirstOrder.Language
