module

public import Formalized.P0027.TreeMaps

/-!
# P0027: images of the values of names

For a relation `V` between natural numbers and a set `A` let `V[A]` be the set of all `n` such that
`V n v` for some `v ∈ A`. This file contains the *normal form lemma* `P0027.exists_decide`. Let `R`
be an arithmetically closed family, let `V` be a primitive recursive relation, and let `G` be a name
in `R`. Then there are a tree map `φ` in `R` and a name `B` in `R` such that `B(x) = V[G(y)]` for
every branch `x`, where `y = hat φ x`. This is the reason why the values of the names in `R` at a
sufficiently general branch form an arithmetically closed family.

## The proof

We say that the number `p` *confirms* `n` if `V n v` for some `v < p` in the set `G p`, and that it
*decides* `n` if it confirms `n` or if no number above `p` confirms `n`. If `p` confirms or decides
`n`, then so does every number above `p`. Above every number there is one that decides `n`. For a
number `a` let `a*` be the least number above `a` that decides all `n < a`, and let `uₐ` be the set
of all `n < a` that `a*` confirms.

For every `p` there is a set `Lₚ` such that for every `m` there are infinitely many children `a` of
`p` for which `uₐ` and `Lₚ` have the same elements below `m`. We take the first such set in the
lexicographic order. Then the sequence of the sets `Lₚ` belongs to `R`. Let `φ 0 = 0`, and for
`m > 0` let `φ m = a*` for a child `a ≥ m` of `φ (par m)` such that `uₐ` and the set `L` for
`φ (par m)` have the same elements below `m`. For `n < m`, the number `φ m` decides `n`, and it
follows that the statements `n ∈ L_{φ (par m)}`, "`φ m` confirms `n`" and `n ∈ L_{φ m}` are
equivalent. So the sets `B m = L_{φ m}` form a name, and its value at `x` is `V[G(y)]`.

In Lean, `a*` is `P0027.decider G V a`, the condition `n ∈ uₐ` is `P0027.Answer G V a n`, and `Lₚ`
is `P0027.limitAnswer G V p`.
-/

@[expose] public section

open Set Encodable

namespace P0027

section

variable (G : ℕ → Set ℕ) (V : ℕ → ℕ → Prop)

/-- The number `p` *confirms* `n`: we have `V n v` for some `v < p` in the set `G p`. -/
def Confirms (p n : ℕ) : Prop := ∃ v, v < p ∧ v ∈ G p ∧ V n v

/-- The number `p` *decides* `n`: it confirms `n`, or no number above `p` confirms `n`. -/
def Decides (p n : ℕ) : Prop := Confirms G V p n ∨ ∀ q, Below p q → ¬ Confirms G V q n

/-- The least number `a*` above `a` that decides all `n < a`. -/
noncomputable def decider (a : ℕ) : ℕ := sInf {q | Below a q ∧ ∀ n, n < a → Decides G V q n}

/-- The number `n` belongs to the set `uₐ`: it is smaller than `a`, and `a*` confirms it. -/
def Answer (a n : ℕ) : Prop := n < a ∧ Confirms G V (decider G V a) n

/-- The finite sequence `t` of zeros and ones is the beginning of the characteristic function of
`uₐ` for infinitely many children `a` of `p`. -/
def Frequent (p : ℕ) (t : List ℕ) : Prop :=
  ∀ N, ∃ a, N < a ∧ 0 < a ∧ par a = p ∧ ∀ i, i < t.length → (t.getD i 0 = 1 ↔ Answer G V a i)

/-- The next value of the characteristic function of `Lₚ` after the values in the list `t`: it is
`0` if this is possible, and `1` otherwise. -/
noncomputable def limitBit (p : ℕ) (t : List ℕ) : ℕ :=
  sInf {y | (Frequent G V p (t ++ [0]) ∧ y = 0) ∨ (¬ Frequent G V p (t ++ [0]) ∧ y = 1)}

/-- The set `Lₚ`: the first limit, in the lexicographic order, of the sets `uₐ` for the children `a`
of `p`. -/
def limitAnswer (p : ℕ) : Set ℕ := {n | limitBit G V p (hist (limitBit G V p) n) = 1}

variable {G V}

theorem Confirms.mono (hG : IsName G) {p q n : ℕ} (h : Below p q) (hp : Confirms G V p n) :
    Confirms G V q n := by
  obtain ⟨v, hv, hvG, hV⟩ := hp
  exact ⟨v, hv.trans_le h.le, (hG.of_below h v hv).2 hvG, hV⟩

theorem Decides.mono (hG : IsName G) {p q n : ℕ} (h : Below p q) (hp : Decides G V p n) :
    Decides G V q n :=
  hp.imp (Confirms.mono hG h) fun h' r hr => h' r (h.trans hr)

theorem exists_decides (hG : IsName G) (a N : ℕ) :
    ∃ q, Below a q ∧ ∀ n, n < N → Decides G V q n := by
  induction N with
  | zero => exact ⟨a, .refl a, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨q, haq, hq⟩ := ih
    obtain ⟨q', hqq, hq'⟩ : ∃ q', Below q q' ∧ Decides G V q' N := by
      by_cases h : ∀ r, Below q r → ¬ Confirms G V r N
      · exact ⟨q, .refl q, .inr h⟩
      · push Not at h
        obtain ⟨r, hr, hc⟩ := h
        exact ⟨r, hr, .inl hc⟩
    refine ⟨q', haq.trans hqq, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact (hq n hn).mono hG hqq
    · exact hq'

theorem decider_spec (hG : IsName G) (a : ℕ) :
    Below a (decider G V a) ∧ ∀ n, n < a → Decides G V (decider G V a) n :=
  Nat.sInf_mem (s := {q | Below a q ∧ ∀ n, n < a → Decides G V q n}) (exists_decides hG a a)

theorem limitBit_eq (p : ℕ) (t : List ℕ) :
    (Frequent G V p (t ++ [0]) ∧ limitBit G V p t = 0) ∨
      (¬ Frequent G V p (t ++ [0]) ∧ limitBit G V p t = 1) := by
  unfold limitBit
  by_cases h : Frequent G V p (t ++ [0]) <;> simp [h]

theorem getD_concat (t : List ℕ) (c i : ℕ) :
    (t ++ [c]).getD i 0 = if i < t.length then t.getD i 0 else if i = t.length then c else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- All beginnings of the characteristic function of `Lₚ` occur for infinitely many children of
`p`. -/
theorem frequent_hist (p n : ℕ) : Frequent G V p (hist (limitBit G V p) n) := by
  induction n with
  | zero =>
    intro N
    obtain ⟨a, h1, h2, h3⟩ := exists_child p N
    exact ⟨a, h1, h2, h3, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    rw [hist]
    rcases limitBit_eq (G := G) (V := V) p (hist (limitBit G V p) n) with ⟨h, h0⟩ | ⟨h, h1⟩
    · rwa [h0]
    · rw [h1]
      intro N
      -- beyond `N₁` no child continues with `0`
      unfold Frequent at h
      push Not at h
      obtain ⟨N₁, hN₁⟩ := h
      obtain ⟨a, h1, h2, h3, h4⟩ := ih (max N N₁)
      refine ⟨a, (le_max_left _ _).trans_lt h1, h2, h3, ?_⟩
      have hans : Answer G V a (hist (limitBit G V p) n).length := by
        by_contra hU
        obtain ⟨i, hi, hne⟩ := hN₁ a ((le_max_right _ _).trans_lt h1) h2 h3
        rw [getD_concat] at hne
        rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi) with hi' | rfl
        · rw [ite_eq_left hi'] at hne
          rcases hne with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · exact h6 ((h4 i hi').1 h5)
          · exact h5 ((h4 i hi').2 h6)
        · simp at hne
          exact hU hne
      intro i hi
      rw [getD_concat]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi) with hi' | rfl
      · rw [ite_eq_left hi']; exact h4 i hi'
      · simp [hans]

/-- The property that defines `Lₚ`: for all `m` and `N` there is a child `a > N` of `p` such that
`uₐ` and `Lₚ` have the same elements below `m`. -/
theorem limitAnswer_spec (p m N : ℕ) : ∃ a, N < a ∧ 0 < a ∧ par a = p ∧
    ∀ i, i < m → (i ∈ limitAnswer G V p ↔ Answer G V a i) := by
  obtain ⟨a, h1, h2, h3, h4⟩ := frequent_hist (G := G) (V := V) p m N
  refine ⟨a, h1, h2, h3, fun i hi => ?_⟩
  have := h4 i (by rwa [hist_length])
  rwa [hist_getD _ hi] at this

end

/-! ### All this belongs to the family -/

section

variable {R : Set (Set ℕ)} [PrimrecClosed R] {G : ℕ → Set ℕ} {V : ℕ → ℕ → Prop}

theorem in_confirms (hG : G ∈ Names R) (hV : PrimrecRel V) :
    In R fun p : ℕ × ℕ => Confirms G V p.1 p.2 := by
  have hV' : In R fun p : ℕ × ℕ => V p.1 p.2 := In.prim hV
  unfold Confirms
  belongs

theorem in_decides (hG : G ∈ Names R) (hV : PrimrecRel V) :
    In R fun p : ℕ × ℕ => Decides G V p.1 p.2 := by
  have := in_confirms hG hV
  unfold Decides
  belongs

theorem inF_decider (hG : G ∈ Names R) (hV : PrimrecRel V) : InF R (decider G V) := by
  have := in_decides hG hV
  exact InF.least (C := fun a q => Below a q ∧ ∀ n, n < a → Decides G V q n) (by belongs)

theorem in_answer (hG : G ∈ Names R) (hV : PrimrecRel V) :
    In R fun p : ℕ × ℕ => Answer G V p.1 p.2 := by
  have := in_confirms hG hV
  have := inF_decider hG hV
  unfold Answer
  belongs

theorem in_frequent (hG : G ∈ Names R) (hV : PrimrecRel V) :
    In R fun p : ℕ × List ℕ => Frequent G V p.1 p.2 := by
  have := in_answer hG hV
  unfold Frequent
  belongs

theorem inF_limitBit (hG : G ∈ Names R) (hV : PrimrecRel V) :
    InF R fun p : ℕ × List ℕ => limitBit G V p.1 p.2 := by
  have := in_frequent hG hV
  exact InF.least (C := fun (p : ℕ × List ℕ) (y : ℕ) => (Frequent G V p.1 (p.2 ++ [0]) ∧ y = 0) ∨
    (¬ Frequent G V p.1 (p.2 ++ [0]) ∧ y = 1)) (by belongs)

theorem inS_limitAnswer (hG : G ∈ Names R) (hV : PrimrecRel V) : InS R (limitAnswer G V) :=
  in_eq (InF.recursion_param (α := ℕ) (g := fun p => limitBit G V p) (inF_limitBit hG hV))
    (InF.prim (Primrec.const 1))

/-- **The normal form lemma.** Let `G` be a name in `R`, and let `V` be a primitive recursive
relation. Then there are a tree map `φ` and a name `B` in `R` such that for every branch `x` the
value of `B` at `x` is the set of all `n` such that `V n v` for some `v` in the value of `G` at the
branch `hat φ x`. -/
theorem exists_decide (hG : G ∈ Names R) (hV : PrimrecRel V) :
    ∃ φ ∈ TreeMaps R, ∃ B ∈ Names R, ∀ x, IsBranch x →
      val B x = {n | ∃ v ∈ val G (hat φ x), V n v} := by
  -- the condition for the child `a` in the definition of `φ`
  let A (s : List ℕ) (a : ℕ) : Prop := 0 < a ∧ par a = s.getD (par s.length) 0 ∧ s.length ≤ a ∧
    ∀ i, i < s.length → (i ∈ limitAnswer G V (s.getD (par s.length) 0) ↔ Answer G V a i)
  have hL := inS_limitAnswer hG hV
  have hC : In R fun p : List ℕ × ℕ => ∃ a, A p.1 a ∧ decider G V a = p.2 := by
    have := in_answer hG hV
    have := inF_decider hG hV
    simp only [A]
    belongs
  obtain ⟨φ, hφ, -, h⟩ := exists_treeMap (C := fun s y => ∃ a, A s a ∧ decider G V a = y) hC 0
    (fun s _ => by
      obtain ⟨a, h1, h2, h3, h4⟩ :=
        limitAnswer_spec (G := G) (V := V) (s.getD (par s.length) 0) s.length s.length
      exact ⟨_, a, ⟨h2, h3, h1.le, h4⟩, rfl⟩)
    (fun s y _ ⟨a, ⟨h1, h2, h3, _⟩, h5⟩ => ⟨a, h1, h2, h3, h5 ▸ (decider_spec hG.1 a).1⟩)
  -- for `n < m`: the number `φ m` decides `n`, and three statements are equivalent
  have key (m n : ℕ) (hn : n < m) : Decides G V (φ m) n ∧
      (n ∈ limitAnswer G V (φ (par m)) ↔ Confirms G V (φ m) n) ∧
      (Confirms G V (φ m) n ↔ n ∈ limitAnswer G V (φ m)) := by
    have hm : 0 < m := Nat.zero_lt_of_lt hn
    obtain ⟨s, hs, hsi, a, ⟨h1, h2, h3, h4⟩, h5⟩ := h m hm
    rw [hs] at h2 h3 h4
    rw [hsi _ (par_lt hm)] at h2 h4
    have hna : n < a := hn.trans_le h3
    have hdec : Decides G V (φ m) n := h5 ▸ (decider_spec hG.1 a).2 n hna
    refine ⟨hdec, ?_, ?_⟩
    · rw [h4 n hn, Answer, h5]
      exact ⟨fun h => h.2, fun h => ⟨hna, h⟩⟩
    · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := limitAnswer_spec (G := G) (V := V) (φ m) (n + 1) n
      rw [hc4 n (Nat.lt_succ_self n), Answer]
      have hb : Below (φ m) (decider G V c) :=
        (hc3 ▸ Below.par hc2).trans (decider_spec hG.1 c).1
      refine ⟨fun h => ⟨hc1, h.mono hG.1 hb⟩, fun h => ?_⟩
      rcases hdec with h' | h'
      · exact h'
      · exact absurd h.2 (h' _ hb)
  have hB : IsName fun m => limitAnswer G V (φ m) := fun m hm n hn =>
    ((key m n hn).2.1.trans (key m n hn).2.2).symm
  refine ⟨φ, hφ, fun m => limitAnswer G V (φ m), ⟨hB, ?_⟩, fun x hx => ?_⟩
  · have := hφ.2
    unfold InS
    belongs
  · ext n
    obtain ⟨m, hm, hnm⟩ := hx.exists_gt n
    obtain ⟨hdec, h1, h2⟩ := key m n hnm
    have hy := hx.hat hφ.1
    have hmy : φ m ∈ hat φ x := ⟨m, hm, .refl _⟩
    refine (mem_val hB hx hm hnm).trans
      (h2.symm.trans ⟨fun ⟨v, hv, hvG, hVv⟩ => ?_, fun ⟨v, hv, hVv⟩ => ?_⟩)
    · exact ⟨v, (mem_val hG.1 hy hmy hv).2 hvG, hVv⟩
    · obtain ⟨p, hp, hpv⟩ := hy.exists_gt (max v (φ m))
      have hvp : v < p := (le_max_left _ _).trans_lt hpv
      have hc : Confirms G V p n := ⟨v, hvp, (mem_val hG.1 hy hp hvp).1 hv, hVv⟩
      rcases hdec with h' | h'
      · exact h'
      · exact absurd hc (h' p (hy.chain _ hmy _ hp ((le_max_right _ _).trans hpv.le)))

end

end P0027
