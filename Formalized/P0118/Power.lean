module

public import Formalized.P0118.Sum
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring

/-!
# P0118: many copies of a structure

Let `X` be a structure with labels and an order, and let `X.pow n` be the sum of `n + 1` copies
of `X`. If `n` is large, then Duplicator can go on for `k` rounds on `X.pow n` and on the sum with
one more copy (`P0118.Similar.pow_succ`). To find the copy in which she answers she uses a strategy
for two long finite linear orders (`P0118.game_intervals`), and inside the copies she gives back the
same element.
-/

@[expose] public section

namespace P0118

universe u v w z

/-! ### Long finite linear orders -/

/-- A position on two intervals of natural numbers that preserves the order. -/
def PosLt (S : Set (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (p.1 < q.1 ↔ p.2 < q.2)

/-- The position preserves the order, and it preserves distances up to `2 ^ k`: for any two pairs
in `S` the distances of their first and of their second entries are equal or both at least
`2 ^ k`. -/
def Gap (k : ℕ) (S : Set (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 →
    p.2 ≤ q.2 ∧ min (q.1 - p.1) (2 ^ k) = min (q.2 - p.2) (2 ^ k)

theorem Gap.posLt {k : ℕ} {S : Set (ℕ × ℕ)} (h : Gap k S) : PosLt S := by
  intro p hp q hq
  have h1 := h p hp q hq
  have h2 := h q hq p hp
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  constructor <;> intro <;> omega

theorem Gap.swap {k : ℕ} {S : Set (ℕ × ℕ)} (h : Gap k S) : Gap k (Prod.swap ⁻¹' S) := by
  intro p hp q hq hpq
  have h1 := h _ hp _ hq
  have h2 := h _ hq _ hp
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
  omega

/-- One move of Duplicator: she answers to `x` such that distances up to `2 ^ k` are preserved, if
before this move the distances up to `2 ^ (k + 1)` were preserved. The ends of the two intervals
belong to the position. -/
theorem Gap.exists_answer {k : ℕ} {S : Set (ℕ × ℕ)} (h : Gap (k + 1) S) (h₀ : (0, 0) ∈ S)
    {n m : ℕ} (hnm : (n, m) ∈ S) {x : ℕ} (hx : x ≤ n) :
    ∃ y, Gap k (insert (x, y) S) := by
  classical
  -- the last chosen element before `x` and the first one after `x`
  let P : ℕ → Prop := fun i => ∃ j, (i, j) ∈ S
  obtain ⟨l', hl⟩ : P (Nat.findGreatest P x) := Nat.findGreatest_spec (Nat.zero_le x) ⟨0, h₀⟩
  have hlx : Nat.findGreatest P x ≤ x := Nat.findGreatest_le x
  have hlmax : ∀ p ∈ S, p.1 ≤ x → p.1 ≤ Nat.findGreatest P x := fun p hp hpx =>
    Nat.le_findGreatest hpx ⟨p.2, hp⟩
  have hex : ∃ i, x ≤ i ∧ P i := ⟨n, hx, m, hnm⟩
  obtain ⟨hux, u', hu⟩ := Nat.find_spec hex
  have humin : ∀ p ∈ S, x ≤ p.1 → Nat.find hex ≤ p.1 := fun p hp hpx =>
    Nat.find_min' hex ⟨hpx, p.2, hp⟩
  generalize Nat.findGreatest P x = l at hl hlx hlmax
  generalize Nat.find hex = u at hux hu humin
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hlu := h _ hl _ hu (hlx.trans hux)
  rw [h4] at hlu
  simp only at hlu
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ : ∃ y, l' ≤ y ∧ y ≤ u' ∧
      min (x - l) (2 ^ k) = min (y - l') (2 ^ k) ∧ min (u - x) (2 ^ k) = min (u' - y) (2 ^ k) := by
    by_cases h5 : x - l ≤ 2 ^ k
    · exact ⟨l' + (x - l), by omega, by omega, by omega, by omega⟩
    · by_cases h6 : u - x ≤ 2 ^ k
      · exact ⟨u' - (u - x), by omega, by omega, by omega, by omega⟩
      · exact ⟨l' + 2 ^ k, by omega, by omega, by omega, by omega⟩
  refine ⟨y, ?_⟩
  have below : ∀ p ∈ S, p.1 ≤ x → p.2 ≤ y ∧ min (x - p.1) (2 ^ k) = min (y - p.2) (2 ^ k) := by
    intro p hp hpx
    have h5 := h p hp _ hl (hlmax p hp hpx)
    have h6 := hlmax p hp hpx
    rw [h4] at h5
    simp only at h5
    omega
  have above : ∀ p ∈ S, x ≤ p.1 → y ≤ p.2 ∧ min (p.1 - x) (2 ^ k) = min (p.2 - y) (2 ^ k) := by
    intro p hp hpx
    have h5 := h _ hu p hp (humin p hp hpx)
    have h6 := humin p hp hpx
    rw [h4] at h5
    simp only at h5
    omega
  rintro p (rfl | hp) q (rfl | hq) hpq
  · simp
  · exact above q hq hpq
  · exact below p hp hpq
  · have h5 := h p hp q hq hpq
    rw [h4] at h5
    omega

theorem game_intervals_aux {n m : ℕ} : ∀ (k : ℕ) (S : Set (ℕ × ℕ)), Gap k S → (0, 0) ∈ S →
    (n, m) ∈ S → Game PosLt {i | 0 < i ∧ i < n} {j | 0 < j ∧ j < m} k S
  | 0, _, h, _, _ => h.posLt
  | k + 1, S, h, h₀, hnm => by
    refine ⟨h.posLt, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy⟩ := h.exists_answer h₀ hnm hx.2.le
      have h1 := (hy.posLt (0, 0) (Or.inr h₀) (x, y) (Or.inl rfl)).1 hx.1
      have h2 := (hy.posLt (x, y) (Or.inl rfl) (n, m) (Or.inr hnm)).1 hx.2
      exact ⟨y, ⟨h1, h2⟩, game_intervals_aux k _ hy (Or.inr h₀) (Or.inr hnm)⟩
    · obtain ⟨x, hx⟩ := h.swap.exists_answer (n := m) (m := n) h₀ hnm hy.2.le
      have h1 := (hx.posLt (0, 0) (Or.inr h₀) (y, x) (Or.inl rfl)).1 hy.1
      have h2 := (hx.posLt (y, x) (Or.inl rfl) (m, n) (Or.inr hnm)).1 hy.2
      have h3 : Gap k (insert (x, y) S) := by
        have := hx.swap
        convert this using 1
        ext ⟨i, j⟩
        simp [and_comm]
      exact ⟨x, ⟨h1, h2⟩, game_intervals_aux k _ h3 (Or.inr h₀) (Or.inr hnm)⟩

/-- Two finite linear orders with many elements: Duplicator can go on for `k` rounds. -/
theorem game_intervals {k n m : ℕ} (hn : 2 ^ k ≤ n) (hm : 2 ^ k ≤ m) :
    Game PosLt {i | 0 < i ∧ i < n} {j | 0 < j ∧ j < m} k {(0, 0), (n, m)} := by
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  refine game_intervals_aux k _ ?_ (Or.inl rfl) (Or.inr rfl)
  rintro p (rfl | rfl) q (rfl | rfl) hpq
  · simp
  · refine ⟨Nat.zero_le _, ?_⟩
    rw [min_eq_right (by simpa using hn), min_eq_right (by simpa using hm)]
  · simp only at hpq
    omega
  · simp

/-! ### Copies of a structure -/

variable {σ : ℕ → Type w} {Λ : Type z}

/-- The sum of `n + 1` copies of `X`. -/
def OStr.pow (X : OStr.{u} σ Λ) : ℕ → OStr.{u} σ Λ
  | 0 => X
  | n + 1 => (X.pow n).sum X

/-- Infinitely many copies of `X`, one for every natural number, one after the other. -/
def OStr.copies (X : OStr.{u} σ Λ) : OStr.{u} σ Λ where
  V := ℕ × X.V
  str n r t := ∃ i t', t = (fun j => (i, t' j)) ∧ X.str n r t'
  lab q := X.lab q.2
  lt q q' := q.1 < q'.1 ∨ q.1 = q'.1 ∧ X.lt q.2 q'.2

/-- The embedding of `X.pow n` into `X.copies` which uses the copies with the numbers `1`, …,
`n + 1`. -/
def powEmb (X : OStr.{u} σ Λ) : ∀ n, (X.pow n).V → ℕ × X.V
  | 0, v => (1, v)
  | n + 1, .inl u => powEmb X n u
  | n + 1, .inr v => (n + 2, v)

theorem powEmb_bounds (X : OStr.{u} σ Λ) : ∀ n u, 0 < (powEmb X n u).1 ∧ (powEmb X n u).1 < n + 2
  | 0, _ => ⟨Nat.one_pos, Nat.one_lt_two⟩
  | n + 1, .inl u => by
    have h := powEmb_bounds X n u
    change 0 < (powEmb X n u).1 ∧ (powEmb X n u).1 < n + 1 + 2
    omega
  | n + 1, .inr v => by
    change 0 < n + 2 ∧ n + 2 < n + 1 + 2
    omega

theorem range_powEmb (X : OStr.{u} σ Λ) : ∀ n, Set.range (powEmb X n) =
    {q | q.1 ∈ {i | 0 < i ∧ i < n + 2}} := by
  intro n
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact powEmb_bounds X n u
  · induction n with
    | zero =>
      rintro ⟨i, v⟩ ⟨h1, h2⟩
      obtain rfl : i = 1 := by simp only at h1 h2; omega
      exact ⟨v, rfl⟩
    | succ n ih =>
      rintro ⟨i, v⟩ ⟨h1, h2⟩
      simp only at h1 h2
      by_cases h : i = n + 2
      · exact ⟨.inr v, by rw [h]; rfl⟩
      · obtain ⟨u, hu⟩ := ih (show (i, v) ∈ _ from ⟨h1, by simp only; omega⟩)
        exact ⟨.inl u, hu⟩

/-- The embedding of `X.pow n` into `X.copies` is an isomorphism onto its image. -/
theorem game_powEmb (X : OStr.{u} σ Λ) (n k : ℕ) :
    Game (Pos (X.pow n) X.copies) Set.univ {q | q.1 ∈ {i | 0 < i ∧ i < n + 2}} k
      {p | powEmb X n p.1 = p.2} := by
  have hinj : ∀ n, Function.Injective (powEmb X n) := by
    intro n
    induction n with
    | zero => exact fun v v' h => congrArg Prod.snd h
    | succ n ih =>
      have key : ∀ u v, powEmb X n u ≠ (n + 2, v) := fun u v h => by
        have := (powEmb_bounds X n u).2
        rw [h] at this
        exact lt_irrefl _ this
      rintro (u | v) (u' | v') h
      · exact congrArg Sum.inl (ih h)
      · exact absurd h (key u v')
      · exact absurd h.symm (key u' v)
      · exact congrArg Sum.inr (congrArg Prod.snd h)
  have hlab : ∀ n u, (X.pow n).lab u = X.copies.lab (powEmb X n u) := by
    intro n
    induction n with
    | zero => exact fun v => rfl
    | succ n ih =>
      rintro (u | v)
      · exact ih u
      · rfl
  have hlt : ∀ n u u', (X.pow n).lt u u' ↔ X.copies.lt (powEmb X n u) (powEmb X n u') := by
    intro n
    induction n with
    | zero => exact fun v v' => by simp [OStr.pow, OStr.copies, powEmb]
    | succ n ih =>
      rintro (u | v) (u' | v')
      · exact Sum.lex_inl_inl.trans (ih u u')
      · exact iff_of_true (Sum.Lex.sep _ _) (Or.inl (powEmb_bounds X n u).2)
      · refine iff_of_false Sum.lex_inr_inl ?_
        have h := (powEmb_bounds X n u').2
        change ¬ (n + 2 < (powEmb X n u').1 ∨ n + 2 = (powEmb X n u').1 ∧ _)
        omega
      · refine Sum.lex_inr_inr.trans ?_
        change _ ↔ (n + 2 < n + 2 ∨ n + 2 = n + 2 ∧ X.lt v v')
        simp
  have hstr : ∀ n m (r : σ (m + 1)) t, (X.pow n).str _ r t ↔ X.copies.str _ r (powEmb X n ∘ t) := by
    intro n
    induction n with
    | zero =>
      intro m r t
      constructor
      · exact fun h => ⟨1, t, rfl, h⟩
      · rintro ⟨i, t', h, ht'⟩
        obtain rfl : t = t' := funext fun j => congrArg Prod.snd (congrFun h j)
        exact ht'
    | succ n ih =>
      intro m r t
      constructor
      · rintro (⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩)
        · exact (ih m r t).1 ht
        · exact ⟨n + 2, t, rfl, ht⟩
      · rintro ⟨i, t', h, ht'⟩
        by_cases hi : i = n + 2
        · refine Or.inr ⟨t', ?_, ht'⟩
          funext j
          refine hinj (n + 1) ((congrFun h j).trans ?_)
          rw [hi]
          rfl
        · have key : ∀ j, ∃ u, t j = Sum.inl u := fun j => by
            have hj := congrFun h j
            change powEmb X (n + 1) (t j) = (i, t' j) at hj
            generalize t j = tj at hj
            rcases tj with u | v
            · exact ⟨u, rfl⟩
            · exact absurd (congrArg Prod.fst hj).symm hi
          choose u hu using key
          obtain rfl : t = Sum.inl ∘ u := funext hu
          exact Or.inl ⟨u, rfl, (ih m r u).2 ⟨i, t', h, ht'⟩⟩
  have h := Emb.game (X := X.pow n) (Y := X.copies) (f := powEmb X n)
    ⟨hinj n, hlab n, hlt n, hstr n⟩ k
  have e : (Set.range (powEmb X n) : Set X.copies.V) = {q | q.1 ∈ {i | 0 < i ∧ i < n + 2}} :=
    range_powEmb X n
  rwa [e] at h

/-- A position on the numbers of the copies gives a position on the copies. -/
theorem pos_copies (X : OStr.{u} σ Λ) {S : Set (ℕ × ℕ)} (hS : PosLt S) :
    Pos X.copies X.copies {p | (p.1.1, p.2.1) ∈ S ∧ p.1.2 = p.2.2} := by
  have heq : ∀ {i j i' j'}, (i, j) ∈ S → (i', j') ∈ S → (i = i' ↔ j = j') := by
    intro i j i' j' h h'
    have h1 := hS _ h _ h'
    have h2 := hS _ h' _ h
    simp only at h1 h2
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, v⟩ ⟨j, w⟩ ⟨h, rfl : v = w⟩ ⟨i', v'⟩ ⟨j', w'⟩ ⟨h', rfl : v' = w'⟩
    exact ⟨fun e => Prod.ext ((heq h h').1 (Prod.mk.inj e).1) (Prod.mk.inj e).2,
      fun e => Prod.ext ((heq h h').2 (Prod.mk.inj e).1) (Prod.mk.inj e).2⟩
  · intro n r x y hxy
    have h1 : ∀ l, ((x l).1, (y l).1) ∈ S := fun l => (hxy l).1
    have h2 : ∀ l, (x l).2 = (y l).2 := fun l => (hxy l).2
    constructor
    · rintro ⟨i, t, rfl, ht⟩
      refine ⟨(y 0).1, t, funext fun l => Prod.ext ?_ (h2 l).symm, ht⟩
      exact (heq (h1 l) (h1 0)).1 rfl
    · rintro ⟨i, t, rfl, ht⟩
      refine ⟨(x 0).1, t, funext fun l => Prod.ext ?_ (h2 l), ht⟩
      exact (heq (h1 l) (h1 0)).2 rfl
  · rintro ⟨i, v⟩ ⟨j, w⟩ ⟨h, rfl : v = w⟩
    rfl
  · rintro ⟨i, v⟩ ⟨j, w⟩ ⟨h, rfl : v = w⟩ ⟨i', v'⟩ ⟨j', w'⟩ ⟨h', rfl : v' = w'⟩ _
    exact or_congr (hS _ h _ h') (and_congr (heq h h') Iff.rfl)

theorem game_copies (X : OStr.{u} σ Λ) {I J : Set ℕ} : ∀ {k : ℕ} {S : Set (ℕ × ℕ)},
    Game PosLt I J k S → Game (Pos X.copies X.copies) {q | q.1 ∈ I} {q | q.1 ∈ J} k
      {p | (p.1.1, p.2.1) ∈ S ∧ p.1.2 = p.2.2}
  | 0, _, h => pos_copies X h
  | k + 1, S, h => by
    have key : ∀ i j v, insert ((i, v), (j, v)) {p : (ℕ × X.V) × (ℕ × X.V) |
        (p.1.1, p.2.1) ∈ S ∧ p.1.2 = p.2.2} ⊆
          {p | (p.1.1, p.2.1) ∈ insert (i, j) S ∧ p.1.2 = p.2.2} := by
      rintro i j v p (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr h1, h2⟩
    refine ⟨pos_copies X h.pos, ?_, ?_⟩
    · rintro ⟨i, v⟩ hi
      obtain ⟨j, hj, hij⟩ := h.2.1 i hi
      exact ⟨(j, v), hj, (game_copies X hij).anti_pos (key i j v)⟩
    · rintro ⟨j, v⟩ hj
      obtain ⟨i, hi, hij⟩ := h.2.2 j hj
      exact ⟨(i, v), hi, (game_copies X hij).anti_pos (key i j v)⟩

/-- If `n` is large, then Duplicator can go on for `k` rounds on `n + 1` and `n + 2` copies
of `X`. -/
theorem Similar.pow_succ (X : OStr.{u} σ Λ) {k n : ℕ} (hn : 2 ^ k ≤ n) :
    Similar k (X.pow n) (X.pow (n + 1)) := by
  have h1 := game_powEmb X n k
  have h2 := game_copies X (game_intervals (k := k) (n := n + 2) (m := n + 1 + 2) (by omega)
    (by omega))
  have h3 := Game.swap (Q := Pos X.copies (X.pow (n + 1))) (fun _ => Pos.swap)
    (game_powEmb X (n + 1) k)
  have h4 := Game.comp (O := Pos (X.pow n) X.copies) (fun _ _ h h' => Pos.anti h h')
    (fun _ _ => Pos.comp) h1 h2
  have h5 := Game.comp (O := Pos (X.pow n) (X.pow (n + 1))) (fun _ _ h h' => Pos.anti h h')
    (fun _ _ => Pos.comp) h4 h3
  exact h5.anti_pos (Set.empty_subset _)

end P0118
