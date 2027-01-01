module

public import Formalized.P0027.Definable
public import Formalized.P0030.Defs
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Set.Finite.List

/-!
# P0030: arithmetically closed families are Scott sets

Let `X` be an arithmetically closed family of sets of natural numbers. Then `X` is a Scott set
(`P0030.isScottSet_of_arithClosed`).

* If `f` is a partial function that is recursive in `A`, then the graph of `f` can be defined from
  `A` in arithmetic. This is proved by induction along the definition of the functions that are
  recursive in `A` (`P0030.in_graph_of_recursiveIn`).
* Let `T` be an infinite binary tree. We call a finite sequence *large* if it has extensions of
  arbitrary length in `T`. The empty sequence is large, and if `σ` is large, then so is one of its
  two extensions by one more entry. So there is a leftmost infinite path all of whose initial
  segments are large, and it can be defined from `T` in arithmetic.
-/

@[expose] public section

open Encodable
open P0027 (PrimrecClosed ArithClosed In InF InS)

namespace P0030

variable {X : Set (Set ℕ)} [PrimrecClosed X]

/-! ### Turing reducibility -/

local macro_rules
  | `(tactic| prim) => `(tactic| with_reducible first
    | (refine Primrec.unpair.comp ?_; prim)
    | (refine Primrec₂.natPair.comp ?_ ?_ <;> prim))

section

variable {F H : ℕ → Set ℕ} (hF : InS X F) (hH : InS X H)

include hF hH

theorem inS_pair : InS X fun n => {c | ∃ a b, (a ∈ F n ∧ b ∈ H n) ∧ Nat.pair a b = c} := by
  change In X fun p : ℕ × ℕ => ∃ a b, (a ∈ F p.1 ∧ b ∈ H p.1) ∧ Nat.pair a b = p.2
  belongs

theorem inS_comp : InS X fun n => {c | ∃ a, a ∈ H n ∧ c ∈ F a} := by
  change In X fun p : ℕ × ℕ => ∃ a, a ∈ H p.1 ∧ p.2 ∈ F a
  belongs

theorem inS_prec : InS X fun n => {c | ∃ l : List ℕ, l.getD 0 0 ∈ F n.unpair.1 ∧
    (∀ y, y < n.unpair.2 →
      l.getD (y + 1) 0 ∈ H (Nat.pair n.unpair.1 (Nat.pair y (l.getD y 0)))) ∧
    l.getD n.unpair.2 0 = c} := by
  change In X fun p : ℕ × ℕ => ∃ l : List ℕ, l.getD 0 0 ∈ F p.1.unpair.1 ∧
    (∀ y, y < p.1.unpair.2 →
      l.getD (y + 1) 0 ∈ H (Nat.pair p.1.unpair.1 (Nat.pair y (l.getD y 0)))) ∧
    l.getD p.1.unpair.2 0 = p.2
  belongs

omit hH in
theorem inS_rfind : InS X fun n => {c | 0 ∈ F (Nat.pair n c) ∧
    ∀ m, m < c → ∃ v, v ∈ F (Nat.pair n m) ∧ ¬ v = 0} := by
  change In X fun p : ℕ × ℕ => 0 ∈ F (Nat.pair p.1 p.2) ∧
    ∀ m, m < p.2 → ∃ v, v ∈ F (Nat.pair p.1 m) ∧ ¬ v = 0
  belongs

end

/-- The values of a function that is defined by primitive recursion from partial functions. -/
theorem mem_rec_iff {c : Part ℕ} {g : ℕ → ℕ →. ℕ} {n b : ℕ} :
    b ∈ (Nat.rec c (fun y IH => IH.bind (g y)) n : Part ℕ) ↔ ∃ l : List ℕ, l.getD 0 0 ∈ c ∧
      (∀ y, y < n → l.getD (y + 1) 0 ∈ g y (l.getD y 0)) ∧ l.getD n 0 = b := by
  constructor
  · intro h
    suffices h : ∃ l : List ℕ, l.length = n + 1 ∧ l.getD 0 0 ∈ c ∧
        (∀ y, y < n → l.getD (y + 1) 0 ∈ g y (l.getD y 0)) ∧ l.getD n 0 = b from
      h.imp fun l hl => hl.2
    induction n generalizing b with
    | zero => exact ⟨[b], rfl, h, fun y hy => absurd hy y.not_lt_zero, rfl⟩
    | succ n ih =>
      obtain ⟨a, ha, hb⟩ := Part.mem_bind_iff.1 h
      obtain ⟨l, hl, h0, hs, rfl⟩ := ih ha
      have h1 {i : ℕ} (hi : i < n + 1) : (l ++ [b]).getD i 0 = l.getD i 0 :=
        List.getD_append _ _ _ _ (hl ▸ hi)
      have h2 : (l ++ [b]).getD (n + 1) 0 = b := by
        rw [List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self]
        rfl
      refine ⟨l ++ [b], by simp [hl], h1 n.succ_pos ▸ h0, fun y hy => ?_, h2⟩
      obtain hy | rfl := Nat.lt_succ_iff_lt_or_eq.1 hy
      · rw [h1 (Nat.succ_lt_succ hy), h1 (hy.trans n.lt_succ_self)]
        exact hs y hy
      · rw [h2, h1 y.lt_succ_self]
        exact hb
  · rintro ⟨l, h0, hs, rfl⟩
    induction n with
    | zero => exact h0
    | succ n ih =>
      exact Part.mem_bind_iff.2 ⟨_, ih fun y hy => hs y (hy.trans n.lt_succ_self),
        hs n n.lt_succ_self⟩

/-- The graph of a partial function that is recursive in `A` belongs to every arithmetically closed
family that contains `A`. -/
theorem inS_of_recursiveIn {A : Set ℕ} (hA : A ∈ X) {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn {charFun A} f) : InS X fun n => {b | b ∈ f n} := by
  induction hf with
  | zero =>
    exact (In.prim (P := fun p : ℕ × ℕ => p.2 = 0) (by prim)).congr fun p => Part.mem_some_iff
  | succ =>
    exact (In.prim (P := fun p : ℕ × ℕ => p.2 = p.1 + 1) (by prim)).congr fun p =>
      Part.mem_some_iff
  | left =>
    exact (In.prim (P := fun p : ℕ × ℕ => p.2 = p.1.unpair.1) (by prim)).congr fun p =>
      Part.mem_some_iff
  | right =>
    exact (In.prim (P := fun p : ℕ × ℕ => p.2 = p.1.unpair.2) (by prim)).congr fun p =>
      Part.mem_some_iff
  | oracle g hg =>
    obtain rfl : g = charFun A := hg
    have h : In X fun p : ℕ × ℕ => (p.1 ∈ A ∧ p.2 = 1) ∨ (¬ p.1 ∈ A ∧ p.2 = 0) := by belongs
    refine h.congr fun p => Part.mem_some_iff.trans ?_
    by_cases hp : p.1 ∈ A <;> simp [hp]
  | pair _ _ hf hh =>
    refine (inS_pair hf hh).congr fun p => ?_
    simp only [Set.mem_ofPred_eq, Seq.seq, Part.mem_bind_iff, Part.mem_map_iff, Part.map_eq_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, h⟩
      exact ⟨a, b, ⟨ha, hb⟩, h⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
      exact ⟨_, ⟨a, ha, rfl⟩, b, hb, h⟩
  | comp _ _ hf hh => exact (inS_comp hf hh).congr fun p => Part.mem_bind_iff
  | prec _ _ hf hh => exact (inS_prec hf hh).congr fun p => mem_rec_iff
  | rfind _ hf =>
    refine (inS_rfind hf).congr fun p => Nat.mem_rfind.trans ?_
    simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not,
      exists_eq_right, Set.mem_ofPred_eq]

/-- Every arithmetically closed family is closed under Turing reducibility. -/
theorem mem_of_turingReducible {A B : Set ℕ} (hA : A ∈ X)
    (h : TuringReducible (charFun B) (charFun A)) : B ∈ X := by
  replace h : Nat.RecursiveIn {charFun A} (charFun B) := by
    have h1 : Nat.RecursiveIn {charFun A} fun n =>
        Part.bind (decode (α := ℕ) n) fun a => (charFun B a).map encode := h
    simpa [Part.map_id'] using h1
  have h1 : In X fun n : ℕ => 1 ∈ charFun B n := by
    have h2 : In X fun p : ℕ × ℕ => p.2 ∈ charFun B p.1 := inS_of_recursiveIn hA h
    exact h2.comp (f := fun n : ℕ => (n, 1)) (by prim)
  refine P0027.in_mem.1 (h1.congr fun n => ?_)
  by_cases hn : n ∈ B <;> simp [charFun, hn]

/-! ### Paths through infinite binary trees -/

section

variable {T : Set (List Bool)}

/-- The sequence `σ` is *large* if it has extensions of arbitrary length in `T`. -/
def IsLarge (T : Set (List Bool)) (σ : List Bool) : Prop :=
  ∀ n, ∃ ρ : List Bool, n ≤ ρ.length ∧ σ ++ ρ ∈ T

theorem isLarge_nil (hT : T.Infinite) : IsLarge T [] := by
  intro n
  by_contra! h
  refine hT ((List.finite_length_lt Bool n).subset fun σ hσ => ?_)
  exact not_le.1 fun hn => h σ hn hσ

theorem IsLarge.step {σ : List Bool} (h : IsLarge T σ) (h' : ¬ IsLarge T (σ ++ [false])) :
    IsLarge T (σ ++ [true]) := by
  intro n
  unfold IsLarge at h'
  push Not at h'
  obtain ⟨m, hm⟩ := h'
  obtain ⟨ρ, hρ, hρT⟩ := h (max m n + 1)
  cases ρ with
  | nil => simp at hρ
  | cons b ρ =>
    replace hρ : max m n ≤ ρ.length := Nat.le_of_succ_le_succ hρ
    rw [List.append_cons] at hρT
    cases b with
    | false => exact absurd hρT (hm ρ ((le_max_left m n).trans hρ))
    | true => exact ⟨ρ, (le_max_right m n).trans hρ, hρT⟩

open Classical in
/-- The next entry of the leftmost path, as a function of the list of all earlier entries. -/
noncomputable def nextEntry (T : Set (List Bool)) (l : List ℕ) : ℕ :=
  if IsLarge T (l.map (fun n => decide (n = 1)) ++ [false]) then 0 else 1

theorem inF_nextEntry (hT : encode '' T ∈ X) : InF X (nextEntry T) := by
  have h1 : In X fun σ : List Bool => σ ∈ T :=
    ((P0027.in_mem.2 hT).comp Primrec.encode).congr fun σ =>
      (encode_injective.mem_set_image).symm
  have h2 : In X fun p : (List Bool × ℕ) × List Bool => p.1.1 ++ p.2 ∈ T :=
    h1.comp (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have h3 : In X (IsLarge T) := by
    change In X fun σ : List Bool => ∀ n : ℕ, ∃ ρ : List Bool, n ≤ ρ.length ∧ σ ++ ρ ∈ T
    belongs
  have h4 : In X fun l : List ℕ => IsLarge T (l.map (fun n => decide (n = 1)) ++ [false]) := by
    refine h3.comp (Primrec.list_append.comp (Primrec.list_map Primrec.id ?_) (Primrec.const _))
    exact (Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide
  have h5 : In X fun p : List ℕ × ℕ =>
      (IsLarge T (p.1.map (fun n => decide (n = 1)) ++ [false]) ∧ p.2 = 0) ∨
        (¬ IsLarge T (p.1.map (fun n => decide (n = 1)) ++ [false]) ∧ p.2 = 1) := by
    have h6 := h4.comp (Primrec.fst (α := List ℕ) (β := ℕ))
    belongs
  refine h5.congr fun p => ?_
  by_cases h : IsLarge T (p.1.map (fun n => decide (n = 1)) ++ [false]) <;>
    simp [nextEntry, h, eq_comm]

/-- Every infinite binary tree in `X` has an infinite path in `X`. -/
theorem exists_path (hT : encode '' T ∈ X) (hinf : T.Infinite)
    (hpre : ∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T) :
    ∃ f : ℕ → Bool, {n | f n = true} ∈ X ∧ ∀ n, (List.range n).map f ∈ T := by
  let e : ℕ → ℕ := fun m => nextEntry T (P0027.hist (nextEntry T) m)
  have he : InF X e := InF.recursion (inF_nextEntry hT)
  refine ⟨fun n => decide (e n = 1), ?_, fun n => ?_⟩
  · refine P0027.in_mem.1 ((show In X fun n : ℕ => e n = 1 by belongs).congr fun n => ?_)
    simp
  · have h1 (n : ℕ) : (List.range n).map (fun n => decide (e n = 1)) =
        (P0027.hist (nextEntry T) n).map fun n => decide (n = 1) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.map_append, ih, P0027.hist, List.map_append]; rfl
    have h2 : IsLarge T ((List.range n).map fun n => decide (e n = 1)) := by
      induction n with
      | zero => exact isLarge_nil hinf
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        by_cases h : IsLarge T ((List.range n).map (fun n => decide (e n = 1)) ++ [false])
        · have h3 : e n = 0 := ite_eq_left (h1 n ▸ h)
          simpa [h3] using h
        · have h3 : e n = 1 := ite_eq_right (h1 n ▸ h)
          simpa [h3] using ih.step h
    obtain ⟨ρ, -, hρ⟩ := h2 0
    exact hpre _ _ (List.prefix_append _ _) hρ

end

/-- **Arithmetically closed families are Scott sets.** -/
theorem isScottSet_of_arithClosed {X : Set (Set ℕ)} (hX : ArithClosed X) : IsScottSet X := by
  have := hX.primrecClosed
  refine ⟨⟨∅, ?_⟩, fun A hA B hB => ?_, fun A hA B h => mem_of_turingReducible hA h,
    fun T hT hinf hpre => exists_path hT hinf hpre⟩
  · have h : PrimrecPred fun n : ℕ => n ≠ n := (Primrec.eq.comp Primrec.id Primrec.id).not
    exact P0027.in_mem.1 ((In.prim h).congr fun n => by simp)
  · have h : In X fun n : ℕ => (∃ m, m ∈ A ∧ 2 * m = n) ∨ ∃ m, m ∈ B ∧ 2 * m + 1 = n := by belongs
    exact P0027.in_mem.1 h

end P0030
