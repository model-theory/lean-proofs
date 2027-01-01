module

public import Formalized.P0158.Grid
public import Formalized.Common.FinitelySatisfiableTypes
public import Formalized.Common.NSOP1.Basic

/-!
# Few types over a model are split by one instance of a formula

Let `p(w)` be a partial type of dp-rank at most one, and let `φ(w; v)` and `δ(w; y)` be formulas.

`P0158.exists_card_le_of_split`: there are a number `K` and a finite part `p₀` of `p` such that for
every small model `M` and every tuple `b` there are at most `K` different `δ`-types over `M` of
pairs `u⁰`, `u¹` of realizations of `p₀` that have the same `δ`-type and the same `φ`-type over
`M` and satisfy `¬φ(u⁰; b)` and `φ(u¹; b)`.

For example, in a dense linear order at most one type over `M` has realizations on both sides
of a given element `b`.

The proof finds, among many such types, a sequence of parameters in `M` that a realization of each
type cuts at a different place, and a sequence of copies of `b` whose type over `M` is finitely
satisfiable in `M`; together they contradict the finite form of dp-rank at most one.
-/

@[expose] public section

universe u v

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

/-- **A ladder in a family of distinct sets.** Let `R j x` say that `x` belongs to the `j`-th set of
a family of pairwise different sets. In a subfamily with at least `2 ^ N` members there are members
`q₀, …, q_{N-1}` and points `a₀, …, a_{N-1}` such that `aᵢ` belongs to `q_k` for `k > i` if and
only if `ε i` holds, and to `qᵢ` if and only if it does not hold. -/
theorem exists_ladder {J X : Type*} (R : J → X → Prop)
    (hR : ∀ j j', j ≠ j' → ∃ x, ¬ (R j x ↔ R j' x)) (N : ℕ) (F : Finset J)
    (hF : 2 ^ N ≤ F.card) :
    ∃ (a : Fin N → X) (q : Fin N → J) (ε : Fin N → Prop), (∀ i, q i ∈ F) ∧
      (∀ i, R (q i) (a i) ↔ ¬ ε i) ∧ ∀ i k, i < k → (R (q k) (a i) ↔ ε i) := by
  classical
  induction N generalizing F with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ N ih =>
    have h2 : 1 < F.card := lt_of_lt_of_le (Nat.one_lt_two_pow (Nat.succ_ne_zero N)) hF
    obtain ⟨j, hj, j', hj', hjj'⟩ := Finset.one_lt_card.1 h2
    obtain ⟨x, hx⟩ := hR j j' hjj'
    have hsplit : (F.filter fun i => R i x).card + (F.filter fun i => ¬ R i x).card = F.card :=
      Finset.card_filter_add_card_filter_not _
    have hne1 : (F.filter fun i => R i x).Nonempty := by
      by_cases h1 : R j x
      · exact ⟨j, Finset.mem_filter.2 ⟨hj, h1⟩⟩
      · exact ⟨j', Finset.mem_filter.2 ⟨hj', by tauto⟩⟩
    have hne2 : (F.filter fun i => ¬ R i x).Nonempty := by
      by_cases h1 : R j x
      · exact ⟨j', Finset.mem_filter.2 ⟨hj', by tauto⟩⟩
      · exact ⟨j, Finset.mem_filter.2 ⟨hj, h1⟩⟩
    rw [pow_succ] at hF
    -- the step is the same for the two parts
    have step : ∀ (ε₀ : Prop) (F' : Finset J) (q₀ : J), q₀ ∈ F → F' ⊆ F → (R q₀ x ↔ ¬ ε₀) →
        (∀ i ∈ F', R i x ↔ ε₀) → 2 ^ N ≤ F'.card →
        ∃ (a : Fin (N + 1) → X) (q : Fin (N + 1) → J) (ε : Fin (N + 1) → Prop),
          (∀ i, q i ∈ F) ∧ (∀ i, R (q i) (a i) ↔ ¬ ε i) ∧
          ∀ i k, i < k → (R (q k) (a i) ↔ ε i) := by
      intro ε₀ F' q₀ hq₀ hF' hq₀x hF'x hcard
      obtain ⟨a, q, ε, h0, h1, h2⟩ := ih F' hcard
      refine ⟨Fin.cons x a, Fin.cons q₀ q, Fin.cons ε₀ ε, fun i => ?_, fun i => ?_,
        fun i k hik => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hq₀
        · simpa using hF' (h0 i)
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hq₀x
        · simpa using h1 i
      · induction k using Fin.cases with
        | zero => exact absurd hik (Fin.not_lt_zero i)
        | succ k =>
          induction i using Fin.cases with
          | zero => simpa using hF'x _ (h0 k)
          | succ i => simpa using h2 i k (Fin.succ_lt_succ_iff.1 hik)
    by_cases hbig : 2 ^ N ≤ (F.filter fun i => R i x).card
    · obtain ⟨q₀, hq₀⟩ := hne2
      exact step True _ q₀ (Finset.mem_filter.1 hq₀).1 (Finset.filter_subset _ _)
        (by simpa using (Finset.mem_filter.1 hq₀).2)
        (fun i hi => by simpa using (Finset.mem_filter.1 hi).2) hbig
    · obtain ⟨q₀, hq₀⟩ := hne1
      exact step False _ q₀ (Finset.mem_filter.1 hq₀).1 (Finset.filter_subset _ _)
        (by simpa using (Finset.mem_filter.1 hq₀).2)
        (fun i hi => by simpa using (Finset.mem_filter.1 hi).2) (by omega)

/-- In a sequence of `2 * N` truth values, `N` of them at increasing places are equal. -/
theorem exists_strictMono_const (N : ℕ) (ε : Fin (2 * N) → Prop) :
    ∃ (e : Fin N → Fin (2 * N)) (ε₀ : Prop), StrictMono e ∧ ∀ i, ε (e i) ↔ ε₀ := by
  classical
  have hsplit : (Finset.univ.filter fun i => ε i).card + (Finset.univ.filter fun i => ¬ ε i).card
      = 2 * N := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  by_cases hbig : N ≤ (Finset.univ.filter fun i => ε i).card
  · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hbig
    refine ⟨t.orderEmbOfFin htc, True, (t.orderEmbOfFin htc).strictMono, fun i => ?_⟩
    simpa using (Finset.mem_filter.1 (ht (Finset.orderEmbOfFin_mem t htc i))).2
  · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq
      (show N ≤ (Finset.univ.filter fun i => ¬ ε i).card by omega)
    refine ⟨t.orderEmbOfFin htc, False, (t.orderEmbOfFin htc).strictMono, fun i => ?_⟩
    simpa using (Finset.mem_filter.1 (ht (Finset.orderEmbOfFin_mem t htc i))).2

section General

universe w

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-- Two pairs `(x, x')` and `(y, y')` in which the first tuple realizes an invariant type over `A`
and the second one realizes it over `A` and the first one have the same type over `A`. -/
theorem sameTypeOver_pair_of_realizes {β : Type} {r : L.GlobalType U β} {A : Set U}
    (hr : r.IsInvariant A) {x x' y y' : β → U} (h0 : r.Realizes A x)
    (h1 : r.Realizes (A ∪ Set.range x) x') (h0' : r.Realizes A y)
    (h1' : r.Realizes (A ∪ Set.range y) y') :
    L.SameTypeOver A (Sum.elim x x') (Sum.elim y y') := by
  have hxy : L.SameTypeOver A x y := fun φ =>
    (h0.realize_iff φ _ fun c => c.2).symm.trans (h0'.realize_iff φ _ fun c => c.2)
  intro φ
  let φ' : L.Formula (β ⊕ (β ⊕ A)) :=
    φ.relabel (Sum.elim (Sum.elim (fun z => .inr (.inl z)) .inl) fun c => .inr (.inr c))
  have e : ∀ x x' : β → U, φ'.Realize (Sum.elim x' (Sum.elim x fun c : A => (c : U))) ↔
      φ.Realize (Sum.elim (Sum.elim x x') fun c : A => (c : U)) := by
    intro x x'
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with (z | z) | z <;> rfl
  have hmem : ∀ z : β → U, ∀ i, Sum.elim z (fun c : A => (c : U)) i ∈ A ∪ Set.range z := by
    rintro z (i | i)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl i.2
  rw [← e, ← e, ← h1.realize_iff φ' _ (hmem x), ← h1'.realize_iff φ' _ (hmem y)]
  exact hr.contains_iff φ' (hxy.sumElim fun c => c.2)

end General

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

/-- **Few types over a model are split.** For formulas `φ(w; v)` and `δ(w; y)` there are a number
`K` and a finite part `p₀` of `p` with the following property. Let `M` be a small model, `b` a
tuple, and let `(u₀ j, u₁ j)`, for `j < n`, be pairs of realizations of `p₀` that have the same
`δ`-type and the same `φ`-type over `M` and satisfy `¬φ(u₀ j; b)` and `φ(u₁ j; b)`. If the
`δ`-types over `M` of different pairs are different, then `n < K`. -/
theorem exists_card_le_of_split (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {β γ : Type} [Finite β] [Finite γ] (φ : L.Formula (Fin l ⊕ β)) (δ : L.Formula (Fin l ⊕ γ)) :
    ∃ (K : ℕ) (p₀ : Finset (L.Formula (Fin l))), ↑p₀ ⊆ p ∧ ∀ (M : Set 𝕄) [IsModelSet L M],
      #M < κ → ∀ (b : β → 𝕄) (n : ℕ) (u₀ u₁ : Fin n → Fin l → 𝕄),
      (∀ j, ∀ χ ∈ p₀, χ.Realize (u₀ j)) → (∀ j, ∀ χ ∈ p₀, χ.Realize (u₁ j)) →
      (∀ j (a : γ → 𝕄), (∀ i, a i ∈ M) →
        (δ.Realize (Sum.elim (u₀ j) a) ↔ δ.Realize (Sum.elim (u₁ j) a))) →
      (∀ j (c : β → 𝕄), (∀ i, c i ∈ M) →
        (φ.Realize (Sum.elim (u₀ j) c) ↔ φ.Realize (Sum.elim (u₁ j) c))) →
      (∀ j, ¬ φ.Realize (Sum.elim (u₀ j) b)) → (∀ j, φ.Realize (Sum.elim (u₁ j) b)) →
      (∀ j j', j ≠ j' → ∃ a : γ → 𝕄, (∀ i, a i ∈ M) ∧
        ¬ (δ.Realize (Sum.elim (u₀ j) a) ↔ δ.Realize (Sum.elim (u₀ j') a))) →
      n < K := by
  classical
  obtain ⟨p₀, N, hp₀, hN⟩ := exists_finset_forall_exists_lt_of_iff hκ h𝕄 h δ φ
  refine ⟨2 ^ (2 * N), p₀, hp₀, fun M _ hM b n u₀ u₁ hu₀ hu₁ hδ hφ hφ0 hφ1 hdist => ?_⟩
  by_contra hn
  push Not at hn
  -- a ladder of parameters in `M`
  obtain ⟨a, q, ε, -, h1, h2⟩ := exists_ladder (J := Fin n)
    (X := {a : γ → 𝕄 // ∀ i, a i ∈ M}) (fun j a => δ.Realize (Sum.elim (u₀ j) a.1))
    (fun j j' hjj' => by
      obtain ⟨a, ha, hne⟩ := hdist j j' hjj'
      exact ⟨⟨a, ha⟩, hne⟩) (2 * N) Finset.univ (by simpa using hn)
  obtain ⟨e, ε₀, he, hε⟩ := exists_strictMono_const N ε
  -- a sequence of copies of `b` whose type over `M` is finitely satisfiable in `M`
  obtain ⟨r, hrfs, hrb⟩ : ∃ r : L.GlobalType 𝕄 β,
      r.IsFinitelySatisfiableIn M ∧ r.Realizes M b := by
    obtain ⟨S, rfl⟩ := (inferInstance : IsModelSet L M).exists_eq
    obtain ⟨ι, 𝒰, a₀, ha₀, hq⟩ := GlobalType.exists_limit_realizes S b
    exact ⟨_, GlobalType.isFinitelySatisfiableIn_limit ha₀, hq⟩
  have hrinv := hrfs.isInvariant
  obtain ⟨bs, hbs⟩ := GlobalType.exists_isMorleySequence h𝕄 hκ hM r
  have key : ∀ (j : Fin n) (i i' : ℕ), i < i' → ∃ w : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w) ∧
      (∀ a : γ → 𝕄, (∀ k, a k ∈ M) →
        (δ.Realize (Sum.elim w a) ↔ δ.Realize (Sum.elim (u₀ j) a))) ∧
      (φ.Realize (Sum.elim w (bs i)) ↔ ¬ φ.Realize (Sum.elim w (bs i'))) := by
    intro j i i' hii'
    have hfin : ∀ {γ' : Type} [Finite γ'] (x : γ' → 𝕄), #(Set.range x) < κ := fun x =>
      (Set.finite_range x).mk_lt_aleph0.trans hκ
    have hD : #(M ∪ Set.range b ∪ Set.range (u₀ j) ∪ Set.range (u₁ j) : Set 𝕄) < κ := by
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le ?_ (hfin _))
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le ?_ (hfin _))
      exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hM (hfin _))
    obtain ⟨b', hb'⟩ := GlobalType.exists_realizes h𝕄 hκ.le (lift_mk_lt_of_finite hκ.le) hD r
    have hagree : φ.Realize (Sum.elim (u₀ j) b') ↔ φ.Realize (Sum.elim (u₁ j) b') := by
      by_contra hne
      let θ : L.Formula (β ⊕ (Fin l ⊕ Fin l)) :=
        (φ.relabel (Sum.elim (fun x => .inr (.inl x)) .inl)).iff
          (φ.relabel (Sum.elim (fun x => .inr (.inr x)) .inl)).not
      have hθ : ∀ y : β → 𝕄, θ.Realize (Sum.elim y (Sum.elim (u₀ j) (u₁ j))) ↔
          (φ.Realize (Sum.elim (u₀ j) y) ↔ ¬ φ.Realize (Sum.elim (u₁ j) y)) := by
        intro y
        simp only [θ, Formula.realize_iff, Formula.realize_not, Formula.realize_relabel]
        refine iff_congr (iff_of_eq (congrArg _ ?_)) (not_congr (iff_of_eq (congrArg _ ?_))) <;>
          (funext z; rcases z with z | z <;> rfl)
      have h3 : r.Contains θ (Sum.elim (u₀ j) (u₁ j)) :=
        (hb'.realize_iff θ _ (by
          rintro (k | k)
          · exact Or.inl (Or.inr ⟨k, rfl⟩)
          · exact Or.inr ⟨k, rfl⟩)).2 ((hθ b').2 (by tauto))
      obtain ⟨c, hc, hcθ⟩ := hrfs.exists_realize h3
      have h4 := (hθ c).1 hcθ
      have h5 := hφ j c hc
      tauto
    obtain ⟨w₀, hw₀p, hw₀δ, hw₀φ⟩ : ∃ w₀ : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w₀) ∧
        (∀ a : γ → 𝕄, (∀ k, a k ∈ M) →
          (δ.Realize (Sum.elim w₀ a) ↔ δ.Realize (Sum.elim (u₀ j) a))) ∧
        (φ.Realize (Sum.elim w₀ b) ↔ ¬ φ.Realize (Sum.elim w₀ b')) := by
      by_cases hb0 : φ.Realize (Sum.elim (u₀ j) b')
      · exact ⟨u₀ j, hu₀ j, fun a _ => Iff.rfl, by have := hφ0 j; tauto⟩
      · exact ⟨u₁ j, hu₁ j, fun a ha => (hδ j a ha).symm, by have := hφ1 j; tauto⟩
    have hpair : L.SameTypeOver M (Sum.elim b b') (Sum.elim (bs i) (bs i')) := by
      refine sameTypeOver_pair_of_realizes hrinv hrb (hb'.mono ?_)
        ((hbs i).mono Set.subset_union_left) ((hbs i').mono ?_)
      · rintro x (hx | hx)
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inl (Or.inr hx))
      · rintro x (hx | ⟨k, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨i, hii', k, rfl⟩
    obtain ⟨w, hw⟩ := h𝕄.exists_sameType_sumElim hκ.le (ι := (β ⊕ β) ⊕ M) (J := Fin l)
      (lift_mk_sum_lt hκ.le (lift_mk_lt_of_finite hκ.le) (lift_lt.2 hM))
      (lift_mk_lt_of_finite hκ.le) hpair w₀
    refine ⟨w, fun χ hχ => ?_, fun a ha => ?_, ?_⟩
    · have := hw (χ.relabel Sum.inr)
      rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_inr,
        Sum.elim_comp_inr] at this
      exact this.1 (hw₀p χ hχ)
    · have := hw (δ.relabel (Sum.elim .inr fun k => .inl (.inr ⟨a k, ha k⟩)))
      rw [Formula.realize_relabel, Formula.realize_relabel] at this
      have e : ∀ (X : β ⊕ β → 𝕄) (z : Fin l → 𝕄),
          Sum.elim (Sum.elim X (fun c : M => (c : 𝕄))) z ∘
            Sum.elim .inr (fun k => .inl (.inr ⟨a k, ha k⟩)) = Sum.elim z a := by
        intro X z
        funext y
        rcases y with y | y <;> rfl
      rw [e, e] at this
      exact this.symm.trans (hw₀δ a ha)
    · have h3 := hw (φ.relabel (Sum.elim .inr fun k => .inl (.inl (.inl k))))
      have h4 := hw (φ.relabel (Sum.elim .inr fun k => .inl (.inl (.inr k))))
      rw [Formula.realize_relabel, Formula.realize_relabel] at h3 h4
      have e1 : ∀ (x x' : β → 𝕄) (z : Fin l → 𝕄),
          Sum.elim (Sum.elim (Sum.elim x x') (fun c : M => (c : 𝕄))) z ∘
            Sum.elim .inr (fun k => .inl (.inl (.inl k))) = Sum.elim z x := by
        intro x x' z
        funext y
        rcases y with y | y <;> rfl
      have e2 : ∀ (x x' : β → 𝕄) (z : Fin l → 𝕄),
          Sum.elim (Sum.elim (Sum.elim x x') (fun c : M => (c : 𝕄))) z ∘
            Sum.elim .inr (fun k => .inl (.inl (.inr k))) = Sum.elim z x' := by
        intro x x' z
        funext y
        rcases y with y | y <;> rfl
      rw [e1, e1] at h3
      rw [e2, e2] at h4
      rw [← h3, ← h4]
      exact hw₀φ
  -- the two sequences contradict the finite form of dp-rank at most one
  obtain ⟨i, i', k, k', hi, hi', hk, -, himp⟩ := hN
    (fun m => if hm : m < N then (a (e ⟨m, hm⟩)).1 else fun _ => Classical.arbitrary 𝕄) bs
  have hiN : i < N := hi.trans hi'
  obtain ⟨w, hwp, hwδ, hwφ⟩ := key (q (e ⟨i', hi'⟩)) k k' hk
  have hA : δ.Realize (Sum.elim w (a (e ⟨i, hiN⟩)).1) ↔ ε₀ :=
    ((hwδ _ (a (e ⟨i, hiN⟩)).2).trans
      (h2 (e ⟨i, hiN⟩) (e ⟨i', hi'⟩) (he (Fin.mk_lt_mk.2 hi)))).trans (hε ⟨i, hiN⟩)
  have hB : δ.Realize (Sum.elim w (a (e ⟨i', hi'⟩)).1) ↔ ¬ ε₀ :=
    ((hwδ _ (a (e ⟨i', hi'⟩)).2).trans (h1 (e ⟨i', hi'⟩))).trans (not_congr (hε ⟨i', hi'⟩))
  have h7 := himp w hwp (by
    simp only [hiN, hi', dite_true]
    rw [hA, hB, not_not])
  exact iff_not_self (h7.symm.trans hwφ)

end P0158
