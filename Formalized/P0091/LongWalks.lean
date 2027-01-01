module

public import Formalized.P0091.Blocks
public import Formalized.P0091.SimpleNSOPn
import Formalized.Common.Indiscernible
import Formalized.Common.Monster
import Formalized.P0091.Patterns

/-!
# Closed walks of all large lengths

Let `φ(x; y; z)` be a formula in which `x` and `y` have the same length, and let `c` be a tuple in a
model of the theory of the example. We regard `φ(x; y; c)` as a directed graph on the tuples of this
length. We show that this graph has closed walks of all lengths `n ≥ n₀` if it has an infinite
forward chain, and that `n₀` can be chosen such that it depends only on `φ`. This is Proposition 7.1
of the paper. So a single formula can have the property SOPₙ only for finitely many `n`, although
the theory has this property for all `n ≥ 3`.

## The proof

We may assume that the chain `b₀, b₁, …` is indiscernible, and that the parameters are a part of the
tuples. Let `ψ(x; y)` be the formula that says that there are walks with two and with three edges
from `x` to `y`. Then `ψ(b₀; b₃)` is true, because we can go through `b₁` and `b₂`. We put `r + 1`
members of the chain on a circle, and we take the average of the random orders that we obtain from
the `r + 1` rotations (`IsPairSeq.exists_average`). For every pair of neighbours on the circle only
one rotation puts them in the wrong order. So their distribution differs by at most `1 / (r + 1)`
from the distribution of a pair of members of the chain. We choose labels on the circle that are
rounded values of the probabilities for the averaged order.

Why is `ψ` true for two neighbours `bᵢ, bᵢ₊₁` on the circle? Up to the precision that `ψ` sees,
their labels are also correct for the distribution of the pair `(b₀, b₃)` in the old order, if `r`
is large. So we can give these labels to the pair `(b₀, b₃)`. This does not change the labels of the
pairs `(b₀, b₁)`, `(b₁, b₂)`, `(b₁, b₃)` and `(b₂, b₃)`. So `ψ(b₀; b₃)` is still true, and since `ψ`
is equivalent to a formula without quantifiers, it is true for the two neighbours as well
(`IsPairSeq.exists_circle`). Hence we can go around the circle with two or three edges from every
point to the next one, and this gives closed walks of all lengths between `2 * (r + 1)` and
`3 * (r + 1)`.

In the paper the walk goes through the points of the circle itself. Then the errors of the labels
can be too large by `1 / (r + 1)`, and the paper adds arrows between neighbours, which allow for a
larger error. Here the additional points in between make this unnecessary.

* `P0091.HasForwardChain`, `P0091.HasClosedWalk`: infinite forward chains and closed walks in a
  directed graph.
* `P0091.exists_forall_hasClosedWalk`: the theorem.
-/

@[expose] public section

universe w

namespace P0091

open FirstOrder Language Function Rounded

/-! ### Chains and closed walks -/

/-- The directed graph `R` has an **infinite forward chain**: there are vertices `a₀, a₁, …` such
that there is an edge from `aᵢ` to `aⱼ` for all `i < j`. -/
def HasForwardChain {V : Type*} (R : V → V → Prop) : Prop :=
  ∃ a : ℕ → V, ∀ i j, i < j → R (a i) (a j)

/-- The directed graph `R` has a **closed walk** of length `n`: there are vertices
`a₀, a₁, …, aₙ = a₀`, possibly with repetitions, such that there is an edge from `aᵢ` to `aᵢ₊₁` for
all `i < n`. -/
def HasClosedWalk {V : Type*} (R : V → V → Prop) (n : ℕ) : Prop :=
  ∃ a : ℕ → V, a n = a 0 ∧ ∀ i < n, R (a i) (a (i + 1))

/-! ### Pairs of tuples -/

/-- The pair of the tuples `b i` and `b j`, as one tuple. -/
def pairOf {N I γ : Type*} (b : I → γ → N) (i j : I) : Bool × γ → N :=
  fun x => b (bif x.1 then j else i) x.2

theorem pairOf_comp {N I γ : Type*} (b : I → γ → N) (i j : I) :
    pairOf b i j ∘ Sum.elim (Prod.mk false) (Prod.mk true) = Sum.elim (b i) (b j) := by
  funext x
  cases x <;> rfl

/-- A sequence in which all increasing pairs of tuples have the same type. -/
def IsPairSeq {N γ : Type*} [lang.Structure N] (b : ℕ → γ → N) : Prop :=
  ∀ i j, i < j → lang.SameType (Sum.elim (b i) (b j)) (Sum.elim (b 0) (b 1))

section Sequence

variable {N γ : Type*} [lang.Structure N] {b : ℕ → γ → N}

/-- All tuples in the sequence have the same type. -/
theorem IsPairSeq.sameType (hb : IsPairSeq b) (i j : ℕ) : lang.SameType (b i) (b j) :=
  ((hb i (i + 1) i.lt_succ_self).comp Sum.inl).trans
    ((hb j (j + 1) j.lt_succ_self).comp Sum.inl).symm

/-- All increasing pairs have the same type. -/
theorem IsPairSeq.sameType_pairOf (hb : IsPairSeq b) {i j i' j' : ℕ} (h : i < j) (h' : i' < j') :
    lang.SameType (pairOf b i j) (pairOf b i' j') := by
  have key (i j : ℕ) : pairOf b i j =
      Sum.elim (b i) (b j) ∘ fun x : Bool × γ => bif x.1 then .inr x.2 else .inl x.2 := by
    funext ⟨s, y⟩
    cases s <;> rfl
  rw [key, key]
  exact ((hb i j h).trans (hb i' j' h').symm).comp _

variable {F : Frame N}

/-- A tuple of elements of the blocks of `b i` and `b j`, for `i ≠ j`, is contained in one block if
and only if, up to elements that belong to all blocks, it is contained in one of these two. -/
theorem IsPairSeq.exists_block_iff (hF : F.toLabelling.Fits) (hb : IsPairSeq b) {T : Type*}
    {i j : ℕ} (hij : i ≠ j) (e : T → List ℕ × (Bool × γ)) :
    (∃ u, ∀ t, ∃ p, F.at (pairOf b i j) (e t) = F.at (b u) p) ↔
      ∃ s : Bool, ∀ t, (e t).2.1 = s ∨
        ∀ u u', F.at (b u) ((e t).1, (e t).2.2) = F.at (b u') ((e t).1, (e t).2.2) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨decide (u = j), fun t => ?_⟩
    obtain ⟨p, hp⟩ := hu t
    have hp' : F.at (b (bif (e t).2.1 then j else i)) ((e t).1, (e t).2.2) = F.at (b u) p := hp
    by_cases h : (bif (e t).2.1 then j else i) = u
    · left
      cases h' : (e t).2.1 <;> rw [h'] at h
      · exact (decide_eq_false (h ▸ hij)).symm
      · exact (decide_eq_true h.symm).symm
    · right
      have h₁ := (at_eq_of_pairs hF hb hp').2 h
      exact fun v v' => (h₁ v 0).trans (h₁ v' 0).symm
  · rintro ⟨s, hs⟩
    refine ⟨bif s then j else i, fun t => ⟨((e t).1, (e t).2.2), ?_⟩⟩
    rcases hs t with h | h
    · rw [← h]
      rfl
    · exact h _ _

/-- The equalities between the elements of two different blocks do not depend on the blocks. -/
theorem IsPairSeq.at_pairOf_eq (hF : F.toLabelling.Fits) (hb : IsPairSeq b) {i j : ℕ}
    (hij : i ≠ j) {p q : List ℕ × (Bool × γ)}
    (h : F.at (pairOf b i j) p = F.at (pairOf b i j) q) (i' j' : ℕ) :
    F.at (pairOf b i' j') p = F.at (pairOf b i' j') q := by
  obtain ⟨u, s, x⟩ := p
  obtain ⟨u', s', x'⟩ := q
  have key {m n : ℕ} (h : F.at (b m) (u, x) = F.at (b n) (u', x')) := at_eq_of_pairs hF hb h
  cases s <;> cases s'
  · exact (key (m := i) (n := i) h).1 _
  · exact (key (m := i) (n := j) h).2 hij _ _
  · exact (key (m := j) (n := i) h).2 hij.symm _ _
  · exact (key (m := j) (n := j) h).1 _

end Sequence

/-! ### The average over all rotations -/

section Average

variable {N γ : Type*} [lang.Structure N] {b : ℕ → γ → N} {F : Frame N}

/-- **The average over the rotations of a circle.** We put the first `r + 1` tuples of the sequence
on a circle, and we take the average of the random orders that we obtain from the random order of
`F` by the `r + 1` rotations. It gives the old probabilities to all tuples in a single block. The
probabilities of two neighbours on the circle differ by at most `1 / (r + 1)` from those of an
increasing pair in the sequence, because only one rotation separates them. -/
theorem IsPairSeq.exists_average (hF : F.toLabelling.Fits) (hb : IsPairSeq b) (r : ℕ) :
    ∃ μ : RandomOrder N,
      (∀ (i : Fin (r + 1)) {l : ℕ} (e : Fin (l + 2) → List ℕ × γ),
        μ.p (F.at (b i) ∘ e) = F.ord.p (F.at (b i) ∘ e)) ∧
      ∀ (i : Fin (r + 1)) {l : ℕ} (e : Fin (l + 2) → List ℕ × (Bool × γ)),
        |μ.p (F.at (pairOf b i ((i + 1 : Fin (r + 1)) : ℕ)) ∘ e) -
          F.ord.p (F.at (pairOf b 0 1) ∘ e)| ≤ 1 / (r + 1) := by
  classical
  -- the rotations
  have hθ (s : Fin (r + 1)) : ∃ θ : N → N,
      (∀ (i : Fin (r + 1)) p, θ (F.at (b i) p) = F.at (b ((i + s : Fin (r + 1)) : ℕ)) p) ∧
      ∀ (i j : Fin (r + 1)) p q, θ (F.at (b i) p) = θ (F.at (b j) q) →
        F.at (b i) p = F.at (b j) q := by
    let f : Fin (r + 1) × List ℕ × γ → N := fun x => F.at (b x.1) x.2
    let g : Fin (r + 1) × List ℕ × γ → N := fun x => F.at (b ((x.1 + s : Fin (r + 1)) : ℕ)) x.2
    have hfg : g.FactorsThrough f := by
      rintro ⟨i, p⟩ ⟨j, q⟩ h
      have h' := at_eq_of_pairs hF hb h
      by_cases hij : i = j
      · subst hij
        exact h'.1 _
      · exact h'.2 (fun e => hij (Fin.ext e)) _ _
    have hθ (i : Fin (r + 1)) (p) : extend f g id (F.at (b i) p) =
        F.at (b ((i + s : Fin (r + 1)) : ℕ)) p := hfg.extend_apply id (i, p)
    refine ⟨extend f g id, hθ, fun i j p q h => ?_⟩
    rw [hθ, hθ] at h
    have h' := at_eq_of_pairs hF hb h
    by_cases hij : i = j
    · subst hij
      exact h'.1 _
    · exact h'.2 (fun e => hij (add_right_cancel (Fin.ext e))) _ _
  choose θ hθ hθ' using hθ
  let ν (s : Fin (r + 1)) : RandomOrder N := F.ord.comap (θ s)
  have hν (s : Fin (r + 1)) {l : ℕ} (i : Fin (l + 2) → Fin (r + 1))
      (e : Fin (l + 2) → List ℕ × γ) : (ν s).p (fun t => F.at (b (i t)) (e t)) =
        F.ord.p fun t => F.at (b ((i t + s : Fin (r + 1)) : ℕ)) (e t) :=
    (F.ord.p_comap (θ s) fun _ _ h => hθ' s _ _ _ _ h).trans
      (congrArg _ (funext fun t => hθ s _ _))
  have hw : ∑ _s : Fin (r + 1), (1 / (r + 1) : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  let μ : RandomOrder N := FinProb.mixture (fun _ : Fin (r + 1) => (1 / (r + 1) : ℝ))
    (fun _ => by positivity) hw ν
  have hμ {l : ℕ} (x : Fin l → N) : μ.p x = ∑ s, (1 / (r + 1) : ℝ) * (ν s).p x := rfl
  refine ⟨μ, fun i l e => ?_, fun i l e => ?_⟩
  · have h₁ : F.ord.p (F.at (b i) ∘ e) = ∑ _s : Fin (r + 1),
        (1 / (r + 1) : ℝ) * F.ord.p (F.at (b i) ∘ e) := by rw [← Finset.sum_mul, hw, one_mul]
    rw [hμ, h₁]
    refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
    exact (hν s (fun _ => i) e).trans (p_eq_of_sameType hF hF (hb.sameType _ _) e)
  · set x := F.at (pairOf b i ((i + 1 : Fin (r + 1)) : ℕ)) ∘ e with hx
    set c := F.ord.p (F.at (pairOf b 0 1) ∘ e) with hc
    have hx' (s : Fin (r + 1)) : (ν s).p x = F.ord.p (F.at (pairOf b ((i + s : Fin (r + 1)) : ℕ)
        ((i + 1 + s : Fin (r + 1)) : ℕ)) ∘ e) := by
      have h₁ : x = fun t => F.at (b ((bif (e t).2.1 then i + 1 else i : Fin (r + 1)) : ℕ))
          ((e t).1, (e t).2.2) := by
        funext t
        rw [hx, comp_apply]
        obtain ⟨u, s, y⟩ := e t
        cases s <;> rfl
      rw [h₁, hν]
      refine congrArg _ (funext fun t => ?_)
      rw [comp_apply]
      obtain ⟨u, s, y⟩ := e t
      cases s <;> rfl
    have h₀ (s : Fin (r + 1)) (hs : s ≠ Fin.last r - i) : (ν s).p x = c := by
      have h₁ : i + s ≠ Fin.last r := fun h => hs (eq_sub_of_add_eq' h)
      rw [hx', hc]
      refine p_eq_of_sameType hF hF (hb.sameType_pairOf ?_ Nat.zero_lt_one) e
      rw [add_right_comm i 1 s, Fin.val_add_one, ite_eq_right h₁]
      exact Nat.lt_succ_self _
    have h₂ : μ.p x - c = ∑ s, (1 / (r + 1) : ℝ) * ((ν s).p x - c) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, hμ]
    rw [h₂, Finset.sum_eq_single (Fin.last r - i)
      (fun s _ hs => by rw [h₀ s hs, sub_self, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim),
      abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [(ν (Fin.last r - i)).p_nonneg x, F.ord.p_le_one (F.at (pairOf b 0 1) ∘ e)]
    · linarith [(ν (Fin.last r - i)).p_le_one x, F.ord.p_nonneg (F.at (pairOf b 0 1) ∘ e)]

end Average

/-! ### The circle -/

section Circle

/-- Tuples that look the same for all finite sets of terms and for all precisions have the same
type. -/
theorem sameType_of_sameView {M M' : Type w} {α : Type*} [lang.Structure M] [lang.Structure M']
    [Nonempty M] [Nonempty M'] [M ⊨ theory] [M' ⊨ theory] {E : Labelling M} {E' : Labelling M'}
    (hE : E.Fits) (hE' : E'.Fits) {v : α → M} {v' : α → M'}
    (h : ∀ Θ K, E.SameView E' Θ K v v') : lang.SameType v v' := by
  intro φ
  obtain ⟨ψ, hψ, hφψ⟩ := exists_isQF_realize_iff.{w} φ
  obtain ⟨Θ, K, hΘ⟩ := exists_view.{w, w} hψ
  exact (hφψ v).trans ((hΘ E E' hE hE' v v' (h Θ K)).trans (hφψ v').symm)

variable {N : Type w} {γ : Type*} [lang.Structure N] {b : ℕ → γ → N} {F : Frame N}

/-- **The circle.** Let `b` be a sequence in which all increasing pairs of tuples have the same
type, and let `1 / (r + 1) ≤ rad K / 2`. Then there are tuples `b₀ i`, for `i ∈ Fin (r + 1)`, in a
model `N₀` of the theory, each of which has the same type as the tuples in the sequence, such that
the following holds for two neighbours `b₀ i` and `b₀ (i + 1)`. Up to the precision `K` this pair
looks like the pair `(b' 0, b' 3)` in a sequence `b'` in another model, where all other pairs among
`b' 0, …, b' 3` look like the corresponding pairs in `b`. -/
theorem IsPairSeq.exists_circle (hF : F.toLabelling.Fits) (hb : IsPairSeq b) {K r : ℕ} (hr : 1 ≤ r)
    (hK : 1 / (r + 1) ≤ rad K / 2) :
    ∃ (N₀ : Type w) (_ : lang.Structure N₀) (_ : Nonempty N₀) (_ : N₀ ⊨ theory) (E₀ : Frame N₀)
      (b₀ : Fin (r + 1) → γ → N₀), E₀.toLabelling.Fits ∧
      (∀ (i : Fin (r + 1)) Θ K', F.SameView E₀.toLabelling Θ K' (b i) (b₀ i)) ∧
      ∀ i : Fin (r + 1), ∃ (N' : Type w) (_ : lang.Structure N') (_ : Nonempty N')
        (_ : N' ⊨ theory) (E' : Frame N') (b' : ℕ → γ → N'), E'.toLabelling.Fits ∧
        (∀ j j', j < j' → j' ≤ 3 → ¬ (j = 0 ∧ j' = 3) → ∀ Θ K',
          F.SameView E'.toLabelling Θ K' (pairOf b j j') (pairOf b' j j')) ∧
        ∀ Θ, E'.SameView E₀.toLabelling Θ K (pairOf b' 0 3) (pairOf b₀ i (i + 1)) := by
  classical
  obtain ⟨μ, hμ₁, hμ₂⟩ := hb.exists_average hF r
  -- the labels on the circle
  have hrnd (k : ℕ) {l : ℕ} (x : Fin (l + 2) → N) : ∃ c : Label k, |μ.p x - val c| ≤ rad k / 2 :=
    exists_label k ⟨μ.p_nonneg x, μ.p_le_one x⟩
  choose rnd hrnd using @hrnd
  let C (k : ℕ) {l : ℕ} (x : Fin (l + 2) → N) : Label k :=
    if ∃ i : Fin (r + 1), ∀ t, ∃ p, x t = F.at (b i) p then F.lab k x else
      if Injective x then rnd k x else 0
  have hC (i : Fin (r + 1)) (k : ℕ) {l : ℕ} (e : Fin (l + 2) → List ℕ × γ) :
      C k (F.at (b i) ∘ e) = F.lab k (F.at (b i) ∘ e) :=
    ite_eq_left ⟨i, fun t => ⟨e t, rfl⟩⟩
  have hC₀ (k : ℕ) {l : ℕ} (x : Fin (l + 2) → N) (hx : ¬ Injective x) : C k x = 0 := by
    by_cases h : ∃ i : Fin (r + 1), ∀ t, ∃ p, x t = F.at (b i) p
    · exact (ite_eq_left h).trans (F.lab_eq_zero k x hx)
    · exact (ite_eq_right h).trans (ite_eq_right hx)
  have hCerr (k : ℕ) {l : ℕ} (x : Fin (l + 2) → N)
      (h : ¬ ∃ i : Fin (r + 1), ∀ t, ∃ p, x t = F.at (b i) p) :
      |μ.p x - val (C k x)| ≤ rad k / 2 := by
    by_cases hx : Injective x
    · rw [show C k x = rnd k x from (ite_eq_right h).trans (ite_eq_left hx)]
      exact hrnd k x
    · rw [hC₀ k x hx, μ.p_eq_zero hx, val_zero, sub_zero, abs_zero]
      exact (half_pos (rad_pos k)).le
  obtain ⟨N₀, _, _, _, E₀, b₀, hE₀, heq₀, hlab₀⟩ := exists_relabel_blocks
    (fun i : Fin (r + 1) => b i) μ (fun i _ e => hμ₁ i e) C hC₀ hC fun k _ e he =>
      (hCerr k _ he).trans (by linarith [rad_pos k])
  refine ⟨N₀, inferInstance, inferInstance, inferInstance, E₀, b₀, hE₀, fun i Θ K' =>
    ⟨fun p _ q _ => (heq₀ i i p q).symm, fun k _ l e _ =>
      (hlab₀ k fun t => (i, e t)).trans (hC i k e)⟩, fun i => ?_⟩
  have hi : (i : ℕ) ≠ ((i + 1 : Fin (r + 1)) : ℕ) := by
    rw [Fin.val_add_one]
    split_ifs with h
    · rw [h, Fin.val_last]
      omega
    · omega
  have h03 : (0 : ℕ) ≠ 3 := by decide
  -- the corresponding tuples in the blocks of `b i` and `b (i + 1)`
  let y {l : ℕ} (e : Fin (l + 2) → List ℕ × (Bool × γ)) : Fin (l + 2) → N :=
    F.at (pairOf b i ((i + 1 : Fin (r + 1)) : ℕ)) ∘ e
  have hy {l : ℕ} {e e' : Fin (l + 2) → List ℕ × (Bool × γ)}
      (h : F.at (pairOf b 0 3) ∘ e = F.at (pairOf b 0 3) ∘ e') : y e = y e' :=
    funext fun t => hb.at_pairOf_eq hF h03 (congrFun h t) _ _
  let P (k : ℕ) {l : ℕ} (x : Fin (l + 2) → N) (e : Fin (l + 2) → List ℕ × (Bool × γ)) : Prop :=
    x = F.at (pairOf b 0 3) ∘ e ∧ (¬ ∃ j, ∀ t, ∃ p, x t = F.at (b j) p) ∧
      |F.ord.p x - val (C k (y e))| ≤ rad k
  let C' (k : ℕ) {l : ℕ} (x : Fin (l + 2) → N) : Label k :=
    if h : ∃ e, P k x e then C k (y h.choose) else F.lab k x
  have hC' (k : ℕ) {l : ℕ} {x : Fin (l + 2) → N} (hx : ∃ j, ∀ t, ∃ p, x t = F.at (b j) p) :
      C' k x = F.lab k x := dite_eq_right fun ⟨_, h⟩ => h.2.1 hx
  obtain ⟨N', _, _, _, E', b', hE', heq', hlab'⟩ := exists_relabel_blocks b F.ord
    (fun _ _ _ => rfl) C' (fun k l x hx => by
      by_cases h : ∃ e, P k x e
      · refine (dite_eq_left h).trans (hC₀ k _ fun hinj => hx fun s t hst => hinj ?_)
        have h₁ := h.choose_spec.1
        rw [h₁] at hst
        exact hb.at_pairOf_eq hF h03 hst _ _
      · exact (dite_eq_right h).trans (F.lab_eq_zero k x hx))
    (fun j k _ e => hC' k ⟨j, fun t => ⟨e t, rfl⟩⟩) fun k l e he => by
      set x : Fin (l + 2) → N := fun t => F.at (b (e t).1) (e t).2 with hx
      by_cases h : ∃ e, P k x e
      · rw [show C' k x = _ from dite_eq_left h]
        exact h.choose_spec.2.2
      · rw [show C' k x = _ from dite_eq_right h]
        refine (F.err k x).resolve_right fun ⟨v, n, hs, _⟩ => he ?_
        obtain ⟨t₀, ht₀⟩ := hs.source
        refine ⟨(e t₀).1, fun t => ?_⟩
        rcases hs.entry t with h' | ⟨m, -, h'⟩
        · exact ⟨(e t₀).2, h'.trans ht₀.symm⟩
        · exact ⟨_, h'.symm.trans ((congrArg (F.mv m) ht₀).symm.trans
            (F.at_append _ (e t₀).2 m).symm)⟩
  refine ⟨N', inferInstance, inferInstance, inferInstance, E', b', hE', fun j j' hj hj' hjj Θ K' =>
    ⟨fun p _ q _ => (heq' (bif p.2.1 then j' else j) (bif q.2.1 then j' else j) (p.1, p.2.2)
      (q.1, q.2.2)).symm, fun k _ l e _ => ?_⟩, fun Θ => ⟨fun p _ q _ => ?_, fun k hk l e _ => ?_⟩⟩
  · -- the labels for the other pairs of blocks have not changed
    refine (hlab' k fun t => (bif (e t).2.1 then j' else j, (e t).1, (e t).2.2)).trans ?_
    refine dite_eq_right fun ⟨e', h, h', _⟩ => h' ⟨if j' = 3 then 3 else 0, fun t => ?_⟩
    have ht : F.at (b (bif (e t).2.1 then j' else j)) ((e t).1, (e t).2.2) =
      F.at (b (bif (e' t).2.1 then 3 else 0)) ((e' t).1, (e' t).2.2) := congrFun h t
    by_cases h₁ : (bif (e t).2.1 then j' else j) = bif (e' t).2.1 then 3 else 0
    · refine ⟨((e t).1, (e t).2.2), congrArg (fun m => F.at (b m) ((e t).1, (e t).2.2)) ?_⟩
      cases h₂ : (e t).2.1 <;> cases h₃ : (e' t).2.1 <;>
        simp only [h₂, h₃, Bool.cond_true, Bool.cond_false] at h₁ ⊢ <;> split_ifs <;> omega
    · exact ⟨_, (at_eq_of_pairs hF hb ht).2 h₁ _ _⟩
  · refine (heq' (bif p.2.1 then 3 else 0) (bif q.2.1 then 3 else 0) (p.1, p.2.2)
      (q.1, q.2.2)).trans (Iff.trans ⟨fun h => hb.at_pairOf_eq hF h03 (p := p) (q := q) h _ _,
        fun h => hb.at_pairOf_eq hF hi h 0 3⟩ ?_)
    have h₁ (p : List ℕ × (Bool × γ)) : E₀.at (pairOf b₀ i (i + 1)) p =
        E₀.at (b₀ (bif p.2.1 then i + 1 else i)) (p.1, p.2.2) := rfl
    have h₂ (p : List ℕ × (Bool × γ)) : F.at (pairOf b i ((i + 1 : Fin (r + 1)) : ℕ)) p =
        F.at (b ((bif p.2.1 then i + 1 else i : Fin (r + 1)) : ℕ)) (p.1, p.2.2) := by
      obtain ⟨u, s, x⟩ := p
      cases s <;> rfl
    rw [h₁, h₁, h₂, h₂]
    exact (heq₀ _ _ _ _).symm
  · have h₁ : E₀.lab k (E₀.at (pairOf b₀ i (i + 1)) ∘ e) = C k (y e) := by
      refine (hlab₀ k fun t => (bif (e t).2.1 then i + 1 else i, (e t).1, (e t).2.2)).trans
        (congrArg (C k) (funext fun t => ?_))
      dsimp only [y, comp_apply]
      obtain ⟨u, s, x⟩ := e t
      cases s <;> rfl
    have h₂ : E'.lab k (E'.at (pairOf b' 0 3) ∘ e) = C' k (F.at (pairOf b 0 3) ∘ e) :=
      hlab' k fun t => (bif (e t).2.1 then 3 else 0, (e t).1, (e t).2.2)
    rw [h₁, h₂]
    by_cases hx : ∃ j, ∀ t, ∃ p, (F.at (pairOf b 0 3) ∘ e) t = F.at (b j) p
    · -- a tuple in a single block
      obtain ⟨s, hs⟩ := (hb.exists_block_iff hF h03 e).1 hx
      let e' (t : Fin (l + 2)) : List ℕ × γ := ((e t).1, (e t).2.2)
      have h₃ (i' j' : ℕ) : F.at (pairOf b i' j') ∘ e = F.at (b (bif s then j' else i')) ∘ e' := by
        funext t
        rcases hs t with h | h
        · rw [← h]
          rfl
        · exact h _ _
      have h₄ : y e = F.at (b ((bif s then i + 1 else i : Fin (r + 1)) : ℕ)) ∘ e' := by
        refine (h₃ _ _).trans ?_
        cases s <;> rfl
      rw [hC' k hx, h₄, hC, h₃]
      exact lab_eq_of_sameType hF hF (hb.sameType _ _) k e'
    · have h₃ : ¬ ∃ j : Fin (r + 1), ∀ t, ∃ p, y e t = F.at (b j) p := fun ⟨j, hj⟩ =>
        hx ((hb.exists_block_iff hF h03 e).2 ((hb.exists_block_iff hF hi e).1 ⟨j, hj⟩))
      have h₄ : P k (F.at (pairOf b 0 3) ∘ e) e := by
        refine ⟨rfl, hx, ?_⟩
        have h₅ := hμ₂ i e
        have h₆ := hCerr k (y e) h₃
        have h₇ := rad_antitone hk
        rw [show F.ord.p (F.at (pairOf b 0 3) ∘ e) = F.ord.p (F.at (pairOf b 0 1) ∘ e) from
          p_eq_of_sameType hF hF (hb.sameType_pairOf (by decide) (by decide)) e]
        rw [abs_le] at h₅ h₆ ⊢
        constructor <;> linarith
      have h : ∃ e', P k (F.at (pairOf b 0 3) ∘ e) e' := ⟨e, h₄⟩
      rw [show C' k (F.at (pairOf b 0 3) ∘ e) = C k (y h.choose) from dite_eq_left h]
      exact congrArg (C k) (hy h.choose_spec.1)

end Circle

/-! ### Closed walks -/

/-- There is a walk with `n` edges from `x` to `y` in the directed graph `R`. -/
def IsWalk {V : Type*} (R : V → V → Prop) (n : ℕ) (x y : V) : Prop :=
  ∃ c : ℕ → V, c 0 = x ∧ c n = y ∧ ∀ j < n, R (c j) (c (j + 1))

/-- Two walks can be joined if the second one begins where the first one ends. -/
theorem IsWalk.trans {V : Type*} {R : V → V → Prop} {n m : ℕ} {x y z : V} (h : IsWalk R n x y)
    (h' : IsWalk R m y z) : IsWalk R (n + m) x z := by
  obtain ⟨c, rfl, rfl, hc⟩ := h
  obtain ⟨c', h₀, rfl, hc'⟩ := h'
  have key (j : ℕ) : (if n + j ≤ n then c (n + j) else c' (n + j - n)) = c' j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (ite_eq_left (Nat.le_refl _)).trans h₀.symm
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨fun j => if j ≤ n then c j else c' (j - n), ite_eq_left (Nat.zero_le _), key m,
    fun j hj => ?_⟩
  dsimp only
  by_cases hjn : j < n
  · rw [ite_eq_left hjn.le, ite_eq_left (Nat.succ_le_of_lt hjn)]
    exact hc j hjn
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjn)
    rw [key, Nat.add_assoc, key]
    exact hc' i (by omega)

/-- In the directed graph `R` let there be walks with `s` and with `s + 1` edges from `x i` to
`x (i + 1)` for all points `x i` of a circle of length `r + 1`. Then there are closed walks of all
lengths between `s * (r + 1)` and `(s + 1) * (r + 1)`. -/
theorem isWalk_of_circle {V : Type*} {R : V → V → Prop} {r s : ℕ} {x : Fin (r + 1) → V}
    (h : ∀ i, IsWalk R s (x i) (x (i + 1))) (h' : ∀ i, IsWalk R (s + 1) (x i) (x (i + 1))) {n : ℕ}
    (hn : s * (r + 1) ≤ n) (hn' : n ≤ (s + 1) * (r + 1)) : IsWalk R n (x 0) (x 0) := by
  have key (m : ℕ) : ∀ n, s * m ≤ n → n ≤ (s + 1) * m →
      IsWalk R n (x 0) (x (Fin.ofNat (r + 1) m)) := by
    induction m with
    | zero =>
      intro n _ hn
      obtain rfl : n = 0 := by omega
      exact ⟨fun _ => x 0, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      intro n hn hn'
      have hm : Fin.ofNat (r + 1) (m + 1) = Fin.ofNat (r + 1) m + 1 := by
        ext
        simp [Fin.val_add]
      rw [hm]
      rw [Nat.mul_succ] at hn hn'
      by_cases hns : n ≤ (s + 1) * m + s
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show s ≤ n by omega)
        exact (ih k (by omega) (by omega)).trans (h _)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show s + 1 ≤ n by omega)
        have hk : (s + 1) * m ≤ k := by omega
        exact (ih k ((Nat.mul_le_mul_right m (Nat.le_succ s)).trans hk) (by omega)).trans (h' _)
  have := key (r + 1) n hn hn'
  rwa [show Fin.ofNat (r + 1) (r + 1) = 0 by ext; simp] at this

/-- The meaning of the formula `φ.walk r`. -/
theorem realize_walk_iff {L : Language} {M : Type*} [L.Structure M] {m r : ℕ}
    {φ : L.Formula (Fin m ⊕ Fin m)} {x y : Fin m → M} : (φ.walk r).Realize (Sum.elim x y) ↔
      IsWalk (fun x y => φ.Realize (Sum.elim x y)) (r + 1) x y := by
  refine ⟨Formula.exists_of_realize_walk, ?_⟩
  induction r generalizing x with
  | zero =>
    rintro ⟨c, rfl, rfl, hc⟩
    exact hc 0 Nat.zero_lt_one
  | succ r ih =>
    rintro ⟨c, rfl, rfl, hc⟩
    exact Formula.realize_walk_succ.2 ⟨c 1, hc 0 (Nat.succ_pos _), ih ⟨fun i => c (i + 1), rfl, rfl,
      fun j hj => hc (j + 1) (by omega)⟩⟩

/-- **Closed walks of all large lengths, for a formula without parameters.** Let `b` be a sequence
in which all increasing pairs of tuples have the same type, and let `φ` be true for these pairs.
Then there are closed walks for `φ` of all large lengths `n` in models of the theory, and we can
begin with a tuple that has the same type as the tuples in the sequence. -/
theorem exists_closedWalks_of_isPairSeq {m : ℕ} (φ : lang.Formula (Fin m ⊕ Fin m)) : ∃ n₀ : ℕ,
    ∀ {N : Type w} [lang.Structure N] [Nonempty N] [N ⊨ theory] {b : ℕ → Fin m → N}, IsPairSeq b →
      φ.Realize (Sum.elim (b 0) (b 1)) → ∀ n, n₀ ≤ n →
        ∃ (N₀ : Type w) (_ : lang.Structure N₀) (_ : Nonempty N₀) (_ : N₀ ⊨ theory)
          (a : ℕ → Fin m → N₀), a n = a 0 ∧
            (∀ j < n, φ.Realize (Sum.elim (a j) (a (j + 1)))) ∧ lang.SameType (a 0) (b 0) := by
  -- the formula that says that there are walks with two and with three edges
  let f : Fin m ⊕ Fin m → Bool × Fin m := Sum.elim (Prod.mk false) (Prod.mk true)
  obtain ⟨φ₀, hφ₀, hφ⟩ := exists_isQF_realize_iff.{w} (φ.relabel f)
  obtain ⟨ψ₀, hψ₀, hψ⟩ := exists_isQF_realize_iff.{w} ((φ.walk 1 ⊓ φ.walk 2).relabel f)
  simp only [Formula.realize_relabel] at hφ hψ
  obtain ⟨Θ, K, hΘ⟩ := exists_view.{w, w} hφ₀
  obtain ⟨Θ', K', hΘ'⟩ := exists_view.{w, w} hψ₀
  obtain ⟨r₀, hr₀⟩ := exists_nat_one_div_lt (half_pos (rad_pos K'))
  refine ⟨2 * (r₀ + 2), fun {N} _ _ _ b hb hφb n hn => ?_⟩
  obtain ⟨F, hF⟩ := exists_frame_of_model N
  obtain ⟨r, hr⟩ : ∃ r, n / 2 = r + 1 := Nat.exists_eq_add_of_le' (by omega)
  have hrK : (1 / (r + 1) : ℝ) ≤ rad K' / 2 := by
    refine le_trans ?_ hr₀.le
    have : (r₀ : ℝ) ≤ r := by
      have : r₀ ≤ r := by omega
      exact_mod_cast this
    gcongr
  obtain ⟨N₀, _, _, _, E₀, b₀, hE₀, hsame, hcirc⟩ := hb.exists_circle hF (by omega) hrK
  have key (i : Fin (r + 1)) :
      (φ.walk 1 ⊓ φ.walk 2).Realize (Sum.elim (b₀ i) (b₀ (i + 1))) := by
    obtain ⟨N', _, _, _, E', b', hE', h₁, h₂⟩ := hcirc i
    have hφ' (j j' : ℕ) (hj : j < j') (hj' : j' ≤ 3) (h : ¬ (j = 0 ∧ j' = 3)) :
        φ.Realize (Sum.elim (b' j) (b' j')) := by
      rw [← pairOf_comp, hφ, ← hΘ _ _ hF hE' _ _ (h₁ j j' hj hj' h Θ K), ← hφ, pairOf_comp]
      exact ((hb j j' hj) φ).2 hφb
    rw [← pairOf_comp, hψ, ← hΘ' _ _ hE' hE₀ _ _ (h₂ Θ'), ← hψ, pairOf_comp, Formula.realize_inf]
    have h₀₁ := hφ' 0 1 (by decide) (by decide) (by decide)
    have h₁₂ := hφ' 1 2 (by decide) (by decide) (by decide)
    have h₁₃ := hφ' 1 3 (by decide) (by decide) (by decide)
    have h₂₃ := hφ' 2 3 (by decide) (by decide) (by decide)
    exact ⟨Formula.realize_walk_succ.2 ⟨b' 1, h₀₁, h₁₃⟩, Formula.realize_walk_succ.2
      ⟨b' 1, h₀₁, Formula.realize_walk_succ.2 ⟨b' 2, h₁₂, h₂₃⟩⟩⟩
  obtain ⟨a, ha₀, han, ha⟩ := isWalk_of_circle (R := fun x y => φ.Realize (Sum.elim x y)) (x := b₀)
    (fun i => realize_walk_iff.1 (Formula.realize_inf.1 (key i)).1)
    (fun i => realize_walk_iff.1 (Formula.realize_inf.1 (key i)).2) (n := n)
    (by omega) (by omega)
  refine ⟨N₀, inferInstance, inferInstance, inferInstance, a, han.trans ha₀.symm, ha, ?_⟩
  rw [ha₀]
  exact (sameType_of_sameView hF hE₀ (hsame 0)).symm

/-- **Closed walks of all large lengths.** Let `T` be the theory of the example, and let
`φ(x; y; z)` be a formula in which `x` and `y` have the same length. Then there is a number `n₀`
such that the following holds for every tuple `c` in a model of `T`. If `φ(x; y; c)` has an infinite
forward chain, then it has a closed walk of length `n` for every `n ≥ n₀`. -/
theorem exists_forall_hasClosedWalk {m r : ℕ} (φ : lang.Formula ((Fin m ⊕ Fin m) ⊕ Fin r)) :
    ∃ n₀ : ℕ, ∀ {M : Type w} [lang.Structure M] [Nonempty M] [M ⊨ theory] (c : Fin r → M),
      HasForwardChain (fun x y : Fin m → M => φ.Realize (Sum.elim (Sum.elim x y) c)) →
        ∀ n, n₀ ≤ n →
          HasClosedWalk (fun x y : Fin m → M => φ.Realize (Sum.elim (Sum.elim x y) c)) n := by
  classical
  -- the parameters become a part of the tuples
  let P : Fin m → Fin (m + r) := Fin.castAdd r
  let Q : Fin r → Fin (m + r) := Fin.natAdd m
  let φ' : lang.Formula (Fin (m + r) ⊕ Fin (m + r)) :=
    φ.relabel (Sum.elim (Sum.map P P) fun k => .inl (Q k)) ⊓
      Formula.iInf fun k => (Term.var (.inl (Q k))).equal (Term.var (.inr (Q k)))
  have hφ' {M : Type w} [lang.Structure M] (x y : Fin (m + r) → M) :
      φ'.Realize (Sum.elim x y) ↔
        φ.Realize (Sum.elim (Sum.elim (x ∘ P) (y ∘ P)) (x ∘ Q)) ∧ x ∘ Q = y ∘ Q := by
    rw [Formula.realize_inf, Formula.realize_relabel, Sum.comp_elim, Sum.elim_comp_map,
      Formula.realize_iInf, funext_iff]
    exact and_congr Iff.rfl (forall_congr' fun k => Formula.realize_equal)
  obtain ⟨n₀, hn₀⟩ := exists_closedWalks_of_isPairSeq.{w} φ'
  refine ⟨n₀, fun {M} _ _ _ c ⟨a, ha⟩ n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨a, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  -- an indiscernible sequence in a saturated model
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ := exists_isMonster.{0, 0, w, w} (L := lang) M (Cardinal.aleph 1)
  have : Nonempty 𝕄 := ⟨f (Classical.arbitrary M)⟩
  have : 𝕄 ⊨ theory := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  let d (i : ℕ) : Fin (m + r) → M := Fin.append (a i) c
  have hdP (i : ℕ) : d i ∘ P = a i := funext fun k => Fin.append_left _ _ k
  have hdQ (i : ℕ) : d i ∘ Q = c := funext fun k => Fin.append_right _ _ k
  obtain ⟨b, hind, -, hb⟩ := h𝕄.isSaturated.exists_isIndiscernibleSeq'
    Cardinal.aleph0_lt_aleph_one.le f.elementarilyEquivalent d (I := ℕ) (by
      rw [Cardinal.lift_uzero]
      exact (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0).trans_lt
        Cardinal.aleph0_lt_aleph_one)
  have h2 {V : Type w} (x : ℕ → Fin (m + r) → V) (i j : ℕ) :
      (fun y : Fin 2 × Fin (m + r) => x (![i, j] y.1) y.2) ∘ Sum.elim (Prod.mk 0) (Prod.mk 1) =
        Sum.elim (x i) (x j) := by
    funext y
    cases y <;> rfl
  have hpair : IsPairSeq b := fun i j hij => by
    have := (isIndiscernibleSeq_empty_iff.1 hind 2 ![i, j] ![0, 1] (Theory.strictMono_pair hij)
      (Theory.strictMono_pair Nat.zero_lt_one)).comp (Sum.elim (Prod.mk 0) (Prod.mk 1))
    rwa [h2, h2] at this
  have hφb : φ'.Realize (Sum.elim (b 0) (b 1)) := by
    have := hb 2 (φ'.relabel (Sum.elim (Prod.mk 0) (Prod.mk 1))) (fun g hg => by
      have hg' : g = ![g 0, g 1] := by
        ext i
        match i with
        | 0 => rfl
        | 1 => rfl
      rw [hg', Formula.realize_relabel, h2, hφ', hdP, hdP, hdQ, hdQ]
      exact ⟨ha _ _ (hg (by decide)), rfl⟩) ![0, 1] (Theory.strictMono_pair Nat.zero_lt_one)
    rwa [Formula.realize_relabel, h2] at this
  have hcb : lang.SameType c (b 0 ∘ Q) := by
    have key (χ : lang.Formula (Fin r)) (h : χ.Realize c) : χ.Realize (b 0 ∘ Q) := by
      have := hb 1 (χ.relabel fun k => (0, Q k)) (fun g _ => by
        rw [Formula.realize_relabel]
        exact (congrArg χ.Realize (hdQ (g 0))).mpr h) (fun _ => 0) (Subsingleton.strictMono _)
      rwa [Formula.realize_relabel] at this
    refine fun χ => ⟨key χ, fun h => by_contra fun h' => ?_⟩
    exact Formula.realize_not.1 (key χ.not (Formula.realize_not.2 h')) h
  -- the closed walk in another model
  obtain ⟨N₀, _, _, _, e, hen, he, hsame⟩ := hn₀ hpair hφb n hn
  have hQ (j : ℕ) (hj : j < n) : e j ∘ Q = e 0 ∘ Q := by
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (((hφ' _ _).1 (he j (by omega))).2).symm.trans (ih (by omega))
  -- the same formulas are true for some tuples in `M`
  let s (j : ℕ) : Fin n := ⟨j % n, Nat.mod_lt j hpos⟩
  have hs (j : ℕ) (hj : j ≤ n) : e (s j) = e j := by
    rcases hj.lt_or_eq with h | rfl
    · rw [show (s j : ℕ) = j from Nat.mod_eq_of_lt h]
    · rw [show (s j : ℕ) = 0 from Nat.mod_self j, hen]
  let θ (j : ℕ) : lang.Formula (Fin r ⊕ (Fin n × Fin m)) :=
    φ.relabel (Sum.elim (Sum.elim (fun i => .inr (s j, i)) fun i => .inr (s (j + 1), i)) .inl)
  have hθ {V : Type w} [lang.Structure V] (c : Fin r → V) (x : Fin n × Fin m → V) (j : ℕ) :
      (θ j).Realize (Sum.elim c x) ↔ φ.Realize
        (Sum.elim (Sum.elim (fun i => x (s j, i)) fun i => x (s (j + 1), i)) c) := by
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim]
    rfl
  obtain ⟨y, hy⟩ := (hcb.trans (hsame.symm.comp Q)).symm.exists_forall_realize_sumElim
    ((Finset.range n).image θ) (x := fun x => e x.1 (P x.2)) fun χ hχ => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hχ
      rw [Finset.mem_range] at hj
      have := ((hφ' _ _).1 (he j hj)).1
      rw [hQ j hj, ← hs j hj.le, ← hs (j + 1) hj] at this
      exact (hθ _ _ j).2 this
  refine ⟨fun j i => y (s j, i), ?_, fun j hj => (hθ _ _ j).1 (hy _ ?_)⟩
  · have : s n = s 0 := Fin.ext ((Nat.mod_self n).trans (Nat.zero_mod n).symm)
    exact funext fun i => congrArg (fun z => y (z, i)) this
  · exact Finset.mem_image_of_mem θ (Finset.mem_range.2 hj)

end P0091
