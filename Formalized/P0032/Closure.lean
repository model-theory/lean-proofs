module

public import Formalized.P0032.GoodCut
public import Formalized.Common.CountablySaturated

/-!
# P0032: closed sequences over the standard numbers

Let `N` be a countably saturated model of Peano arithmetic with tables `c m u` such that the tables
with standard numbers `m` are definable, have standard values, refine each other and decide all
formulas (`P0032.StdTables`). Then the property `P0032.HasClosure` is true for the set of the
standard numbers (`P0032.StdTables.hasClosure`).

The proof is a recursion over the natural numbers. A stage consists of finitely many sequences of
the same standard length and of the same type. In each step we treat one condition: either we can
add a solution to the sequences, or by countable saturation there is no solution already for one
table. We also add a long table as a common entry. For this we need arbitrarily large elements `w`
that do not change that the sequences have the same type (`P0032.StdTables.exists_common`). They
exist because of a thin set: one chooses the truth values for `x = 0, 1, 2, …` one after the other
in such a way that unboundedly many `w` remain (`P0032.StdTables.exists_limit`).

The paper has the same recursion in the proof of Lemma 7.2. There every condition is treated once,
and it adds one entry, which is a solution or a set of tuples without solutions.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {N : Type} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- What we need about the tables with standard numbers. -/
structure StdTables (c : N → N → N) : Prop where
  defFun (m : ℕ) : DefFun fun v : Fin 1 → N ↦ c m (v 0)
  lt (m : ℕ) : ∃ K : ℕ, ∀ u, c m u < (K : N)
  mono {m m' : ℕ} (h : m ≤ m') {u u' : N} : c m' u = c m' u' → c m u = c m u'
  decides (φ : ArithmeticSemisentence 1) :
    ∃ m : ℕ, ∀ u u', c m u = c m u' → (N ⊧/![u] φ ↔ N ⊧/![u'] φ)

/-- All tables with standard numbers agree. -/
def Same (c : N → N → N) (u u' : N) : Prop := ∀ s : ℕ, c s u = c s u'

variable {c : N → N → N}

namespace StdTables

theorem pred_iff (hc : StdTables c) {P : (Fin 1 → N) → Prop} (hP : DefPred P) {u u' : N}
    (h : Same c u u') : P ![u] ↔ P ![u'] := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨m, hm⟩ := hc.decides φ
  rw [← hφ, ← hφ]
  exact hm u u' (h m)

theorem eq_natCast (hc : StdTables c) {f : N → N} (hf : DefFun fun v : Fin 1 → N ↦ f (v 0))
    {u u' : N} (h : Same c u u') {q : ℕ} (hq : f u = q) : f u' = q :=
  (hc.pred_iff (P := fun v ↦ f (v 0) = (q : N)) (by show_definable [hf.app₁]) h).mp hq

theorem same_map (hc : StdTables c) {f : N → N} (hf : DefFun fun v : Fin 1 → N ↦ f (v 0))
    {u u' : N} (h : Same c u u') : Same c (f u) (f u') := by
  intro s
  obtain ⟨K, hK⟩ := hc.lt s
  obtain ⟨q, hq⟩ := eq_nat_of_lt_nat (hK (f u))
  rw [hq]
  exact (hc.eq_natCast (f := fun u ↦ c s (f u)) ((hc.defFun s).app₁ hf) h hq).symm

/-- **Thin sets.** There is a definable function `θ` such that for every bound `v` there are
arbitrarily large `w` for which the table `c s` of `⟪x, w⟫` is `θ x` for all `x < v`. -/
theorem exists_limit (hc : StdTables c) (s : ℕ) :
    ∃ θ : N → N, (DefFun fun v : Fin 1 → N ↦ θ (v 0)) ∧
      ∀ v z, ∃ w, z < w ∧ ∀ x < v, c s ⟪x, w⟫ = θ x := by
  obtain ⟨K, hK⟩ := hc.lt s
  -- the next value: the least one that is taken unboundedly often
  let Fits (g v w : N) : Prop := ∀ x < v, c s ⟪x, w⟫ = entry g x
  obtain ⟨next, hnext, hnext'⟩ := exists_least (P := fun q : Fin 3 → N ↦
      ∀ z, ∃ w, z < w ∧ Fits (q 1) (q 2) w ∧ c s ⟪q 2, w⟫ = q 0)
    (by show_definable [(hc.defFun s).app₁])
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec (F := fun q : Fin 2 → N ↦ q 0 ⁀' next ![q 0, q 1])
    (by show_definable [hnext.comp]) (z := fun _ ↦ 0) .zero
  let g (v : N) : N := G ![v]
  have hg0 : g 0 = ∅ := (hG0 ![]).trans emptyset_def.symm
  have hgs (v : N) : g (v + 1) = g v ⁀' next ![g v, v] := hGs v ![]
  have dg {n : ℕ} {f : (Fin n → N) → N} (hf : DefFun f) : DefFun fun v ↦ g (f v) :=
    hG.comp (F := fun v ↦ ![f v]) (.vecCons hf .vecEmpty)
  -- pigeonhole, for a standard number of values
  have pigeon (v : N) (h : ∀ z, ∃ w, z < w ∧ Fits (g v) v w) :
      ∃ q, ∀ z, ∃ w, z < w ∧ Fits (g v) v w ∧ c s ⟪v, w⟫ = q := by
    by_contra hcon
    push Not at hcon
    choose z hz using hcon
    have hmax (l : ℕ) : ∃ Z, ∀ q < l, z (q : N) ≤ Z := by
      induction l with
      | zero => exact ⟨0, by simp⟩
      | succ l ih =>
        obtain ⟨Z, hZ⟩ := ih
        refine ⟨max Z (z l), fun q hq ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
        exacts [(hZ q hq).trans (le_max_left _ _), le_max_right _ _]
    obtain ⟨Z, hZ⟩ := hmax K
    obtain ⟨w, hw, hw'⟩ := h Z
    obtain ⟨q, hq⟩ := eq_nat_of_lt_nat (hK ⟪v, w⟫)
    have hqK : q < K := by
      have := hK ⟪v, w⟫
      rw [hq] at this
      exact_mod_cast this
    exact hz q w ((hZ q hqK).trans_lt hw) hw' hq
  have key (v : N) : (Seq (g v) ∧ lh (g v) = v) ∧ ∀ z, ∃ w, z < w ∧ Fits (g v) v w := by
    refine DefPred.ind (P := fun q : Fin 1 → N ↦ (Seq (g (q 0)) ∧ lh (g (q 0)) = q 0) ∧
      ∀ z, ∃ w, z < w ∧ Fits (g (q 0)) (q 0) w) (by show_definable [dg, (hc.defFun s).app₁])
        ![] ?_ (fun v ih ↦ ?_) v
    · change (Seq (g 0) ∧ lh (g 0) = 0) ∧ ∀ z, ∃ w, z < w ∧ Fits (g 0) 0 w
      rw [hg0]
      exact ⟨⟨seq_empty, lh_empty⟩, fun z ↦ ⟨z + 1, by simp, fun x hx ↦ by simp at hx⟩⟩
    · change (Seq (g v) ∧ lh (g v) = v) ∧ ∀ z, ∃ w, z < w ∧ Fits (g v) v w at ih
      change (Seq (g (v + 1)) ∧ lh (g (v + 1)) = v + 1) ∧
        ∀ z, ∃ w, z < w ∧ Fits (g (v + 1)) (v + 1) w
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := ih
      have h₄ : ∀ z, ∃ w, z < w ∧ Fits (g v) v w ∧ c s ⟪v, w⟫ = next ![g v, v] :=
        (hnext' ![g v, v] (pigeon v h₃)).1
      rw [hgs]
      refine ⟨⟨h₁.seqCons _, by rw [Seq.lh_seqCons _ h₁, h₂]⟩, fun z ↦ ?_⟩
      obtain ⟨w, hw, hw', hw''⟩ := h₄ z
      refine ⟨w, hw, fun x hx ↦ ?_⟩
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx | rfl
      · rw [entry, znth_seqCons_of_lt h₁ (h₂.symm ▸ hx), hw' x hx]
      · have h₅ : entry (g x ⁀' next ![g x, x]) x = next ![g x, x] := by
          have h₆ := znth_seqCons_lh (x := next ![g x, x]) h₁
          rwa [h₂] at h₆
        rw [h₅, hw'']
  -- the entries do not change any more
  have hstab (v : N) : ∀ x < v, entry (g v) x = entry (g (x + 1)) x := by
    refine DefPred.ind (P := fun q : Fin 1 → N ↦ ∀ x < q 0, entry (g (q 0)) x =
      entry (g (x + 1)) x) (by show_definable [dg]) ![] (by simp) (fun v ih ↦ ?_) v
    change ∀ x < v, entry (g v) x = entry (g (x + 1)) x at ih
    change ∀ x < v + 1, entry (g (v + 1)) x = entry (g (x + 1)) x
    intro x hx
    rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx | rfl
    · rw [← ih x hx, hgs, entry, znth_seqCons_of_lt (key v).1.1 ((key v).1.2.symm ▸ hx)]
    · rfl
  refine ⟨fun x ↦ entry (g (x + 1)) x, by show_definable [dg], fun v z ↦ ?_⟩
  obtain ⟨w, hw, hw'⟩ := (key v).2 z
  exact ⟨w, hw, fun x hx ↦ (hw' x hx).trans (hstab v x hx)⟩

/-- Elements with the same type keep it after adding a suitable large element to all of them. -/
theorem exists_common (hc : StdTables c) (hsat : CountablySaturated N) {n : ℕ}
    (T : Fin (n + 1) → N) (hT : ∀ k, Same c (T 0) (T k)) (B : N) :
    ∃ w, B < w ∧ ∀ k, Same c ⟪T 0, w⟫ ⟪T k, w⟫ := by
  obtain ⟨w, hw⟩ := hsat (fun s w ↦ B < w ∧ ∀ k, c s ⟪T 0, w⟫ = c s ⟪T k, w⟫)
    (fun s ↦ DefPred.predicate (P := fun q : Fin (n + 3) → N ↦ q 1 < q 0 ∧
      ∀ k : Fin (n + 1), c s ⟪q 2, q 0⟫ = c s ⟪q k.succ.succ, q 0⟫)
        (by show_definable [(hc.defFun s).app₁]) (B :> T)) fun j ↦ by
    obtain ⟨θ, hθ, hθ'⟩ := hc.exists_limit j
    obtain ⟨w, hw, hw'⟩ := hθ' (tup (T 0) T + 1) B
    have h₁ (k : Fin (n + 1)) : c j ⟪T k, w⟫ = θ (T k) :=
      hw' _ (lt_succ_iff_le.mpr ((le_tup (T 0) T).2 k))
    have h₂ (k : Fin (n + 1)) : θ (T 0) = θ (T k) := by
      obtain ⟨K, hK⟩ := hc.lt j
      obtain ⟨q, hq⟩ := eq_nat_of_lt_nat (hK ⟪T 0, w⟫)
      have h₃ : θ (T 0) = q := (h₁ 0).symm.trans hq
      rw [h₃, hc.eq_natCast hθ (hT k) h₃]
    exact ⟨w, fun i hi ↦ ⟨hw, fun k ↦ hc.mono hi (by rw [h₁, h₁, h₂])⟩⟩
  exact ⟨w, (hw 0).1, fun k s ↦ (hw s).2 k⟩

end StdTables

/-! ### Stages of the recursion -/

/-- A stage of the recursion: sequences of the same standard length and of the same type, with given
first entries. -/
structure SeqStage (c : N → N → N) {n : ℕ} (ab : Fin (n + 1) → N) where
  /-- The sequences. -/
  T : Fin (n + 1) → N
  /-- Their length. -/
  len : ℕ
  pos : 0 < len
  seq (k) : Seq (T k)
  lh_eq (k) : lh (T k) = (len : N)
  first (k) : entry (T k) 0 = ab k
  same (k) : Same c (T 0) (T k)

namespace SeqStage

variable {n : ℕ} {ab : Fin (n + 1) → N}

/-- The second stage extends the first one. -/
def Le (S S' : SeqStage c ab) : Prop :=
  S.len ≤ S'.len ∧ ∀ k, ∀ i < (S.len : N), entry (S'.T k) i = entry (S.T k) i

theorem Le.trans {S S' S'' : SeqStage c ab} (h : S.Le S') (h' : S'.Le S'') : S.Le S'' :=
  ⟨h.1.trans h'.1, fun k i hi ↦
    (h'.2 k i (hi.trans_le (by exact_mod_cast h.1))).trans (h.2 k i hi)⟩

/-- One more entry. -/
theorem exists_append (hc : StdTables c) (S : SeqStage c ab) (x : Fin (n + 1) → N)
    (hx : ∀ k, Same c ⟪S.T 0, x 0⟫ ⟪S.T k, x k⟫) :
    ∃ S' : SeqStage c ab, S.Le S' ∧ S'.len = S.len + 1 ∧
      ∀ k, entry (S'.T k) (S.len : N) = x k := by
  have h₁ (k) : ∀ i < (S.len : N), entry (S.T k ⁀' x k) i = entry (S.T k) i := fun i hi ↦
    znth_seqCons_of_lt (S.seq k) ((S.lh_eq k).symm ▸ hi)
  refine ⟨⟨fun k ↦ S.T k ⁀' x k, S.len + 1, by omega, fun k ↦ (S.seq k).seqCons _,
    fun k ↦ by rw [Seq.lh_seqCons _ (S.seq k), S.lh_eq]; push_cast; rfl,
    fun k ↦ (h₁ k 0 (by exact_mod_cast S.pos)).trans (S.first k), fun k ↦ ?_⟩, ⟨by simp, h₁⟩,
    rfl, fun k ↦ ?_⟩
  · have h := hc.same_map (f := fun p ↦ π₁ p ⁀' π₂ p) (by show_definable) (hx k)
    simpa using h
  · have := znth_seqCons_lh (x := x k) (S.seq k)
    rwa [S.lh_eq] at this

/-- The condition of `HasClosure` with the numbers `m`, `i`, `D` is satisfied by the entries of the
stage. -/
def Hit (S : SeqStage c ab) (m i D : ℕ) : Prop :=
  ∃ j < S.len, c m ⟪⟪tup (entry (S.T 0) (j : N)) fun k : Fin n ↦ entry (S.T k.succ) (j : N),
    tup (ab 0) fun k : Fin n ↦ ab k.succ⟫, (i : N)⟫ ∈ (D : N)

/-- We add a solution, or there is no solution at some standard level. -/
theorem exists_solution (hc : StdTables c) (hsat : CountablySaturated N) (S : SeqStage c ab)
    (m i D : ℕ) : ∃ S' : SeqStage c ab, S.Le S' ∧ (S'.Hit m i D ∨
      ∃ s : ℕ, ¬HasSolution n c m i D s (tup (S.T 0) fun k : Fin n ↦ S.T k.succ)) := by
  by_cases h : ∃ s : ℕ, ¬HasSolution n c m i D s (tup (S.T 0) fun k : Fin n ↦ S.T k.succ)
  · exact ⟨S, ⟨le_rfl, fun k i hi ↦ rfl⟩, .inr h⟩
  push Not at h
  simp only [HasSolution, nth_tup_zero, nth_tup_succ, S.first] at h
  -- a common solution for all levels, coded by one element
  obtain ⟨X, hX⟩ := hsat (fun s X ↦
      (∀ k : Fin n, c s ⟪S.T 0, nth X 0⟫ = c s ⟪S.T k.succ, nth X ((k : ℕ) + 1)⟫) ∧
        c m ⟪⟪tup (nth X 0) fun k : Fin n ↦ nth X ((k : ℕ) + 1),
          tup (ab 0) fun k : Fin n ↦ ab k.succ⟫, (i : N)⟫ ∈ (D : N))
    (fun s ↦ DefPred.predicate (P := fun q : Fin (n + 3) → N ↦
      (∀ k : Fin n, c s ⟪q 2, nth (q 0) 0⟫ =
        c s ⟪q k.succ.succ.succ, nth (q 0) ((k : ℕ) + 1)⟫) ∧
        c m ⟪⟪tup (nth (q 0) 0) fun k : Fin n ↦ nth (q 0) ((k : ℕ) + 1), q 1⟫, (i : N)⟫ ∈
          (D : N)) (by show_definable [(hc.defFun s).app₁, (hc.defFun m).app₁])
            ((tup (ab 0) fun k : Fin n ↦ ab k.succ) :> S.T)) fun j ↦ by
    obtain ⟨x, y, hxy, hD⟩ := h j
    refine ⟨tup x y, fun s hs ↦ ?_⟩
    simp only [nth_tup_zero, nth_tup_succ]
    exact ⟨fun k ↦ hc.mono hs (hxy k), hD⟩
  obtain ⟨S', hS', hl, he⟩ := S.exists_append hc
    (nth X 0 :> fun k : Fin n ↦ nth X ((k : ℕ) + 1)) fun k ↦ by
      cases k using Fin.cases with
      | zero => exact fun _ ↦ rfl
      | succ k => exact fun s ↦ by simpa using (hX s).1 k
  refine ⟨S', hS', .inl ⟨S.len, by omega, ?_⟩⟩
  simp only [he]
  simpa using (hX 0).2

/-- We add a long table as a common entry. -/
theorem exists_table (hc : StdTables c) (hsat : CountablySaturated N) (S : SeqStage c ab)
    (m : ℕ) : ∃ S' : SeqStage c ab, S.Le S' ∧ S'.len = S.len + 1 ∧ ∃ δ : N,
      (∀ k, entry (S'.T k) (S.len : N) = δ) ∧
        (tup (S.T 0) fun k : Fin n ↦ S.T k.succ) < lh δ ∧ ∀ u < lh δ, entry δ u = c m u := by
  -- the table on `[0, w)` as a definable function of `w`
  obtain ⟨tab, htab, htab'⟩ := exists_least (P := fun q : Fin 2 → N ↦
    Seq (q 0) ∧ lh (q 0) = q 1 ∧ ∀ u < q 1, entry (q 0) u = c m u)
      (by show_definable [(hc.defFun m).app₁])
  have h₁ (w : N) : Seq (tab ![w]) ∧ lh (tab ![w]) = w ∧ ∀ u < w, entry (tab ![w]) u = c m u :=
    (htab' ![w] ((hc.defFun m).exists_code ![] w)).1
  obtain ⟨w, hw, hw'⟩ := hc.exists_common hsat S.T S.same
    (tup (S.T 0) fun k : Fin n ↦ S.T k.succ)
  obtain ⟨S', hS', hl, he⟩ := S.exists_append hc (fun _ ↦ tab ![w]) fun k ↦ by
    have h := hc.same_map (f := fun p ↦ ⟪π₁ p, tab ![π₂ p]⟫) (by show_definable [htab.comp])
      (hw' k)
    simpa using h
  refine ⟨S', hS', hl, tab ![w], he, by rwa [(h₁ w).2.1], fun u hu ↦ (h₁ w).2.2 u ?_⟩
  rwa [(h₁ w).2.1] at hu

end SeqStage

theorem matrixToVec_mono : ∀ {k : ℕ} {v w : Fin k → N}, (∀ i, v i ≤ w i) →
    matrixToVec v ≤ matrixToVec w
  | 0, _, _, _ => by simp
  | k + 1, v, w, h => by
    rw [matrixToVec_succ, matrixToVec_succ]
    exact adjoin_le_adjoin (h 0) (matrixToVec_mono fun i ↦ h i.succ)

/-! ### The limit -/

/-- **Closure** for the set of the standard numbers in a countably saturated model. -/
theorem StdTables.hasClosure (hc : StdTables c) (hsat : CountablySaturated N) (n : ℕ) :
    HasClosure (Set.range (Nat.cast : ℕ → N)) c n := by
  classical
  intro a b h
  let ab : Fin (n + 1) → N := a :> b
  -- the first stage: sequences of length one
  obtain ⟨S₀⟩ : Nonempty (SeqStage c ab) := by
    have h₁ (x : N) : entry (∅ ⁀' x) 0 = x := by
      simpa using znth_seqCons_lh (M := N) (x := x) seq_empty
    refine ⟨⟨fun k ↦ ∅ ⁀' ab k, 1, one_pos, fun k ↦ seq_empty.seqCons _, fun k ↦ by simp,
      fun k ↦ h₁ _, fun k ↦ ?_⟩⟩
    refine hc.same_map (f := fun x ↦ ∅ ⁀' x) ?_ ?_
    · simp only [emptyset_def]
      show_definable
    · cases k using Fin.cases with
      | zero => exact fun _ ↦ rfl
      | succ k => exact fun s ↦ h s ⟨s, rfl⟩ k
  -- the recursion: stage `r` treats the condition and the table that are coded by `r.unpair.1`
  have hstep (r : ℕ) (S : SeqStage c ab) : ∃ S₁ S₂ : SeqStage c ab, S.Le S₁ ∧ S₁.Le S₂ ∧
      S.len < S₂.len ∧
      (S₁.Hit r.unpair.1.unpair.1 r.unpair.1.unpair.2.unpair.1 r.unpair.1.unpair.2.unpair.2 ∨
        ∃ s : ℕ, ¬HasSolution n c r.unpair.1.unpair.1 r.unpair.1.unpair.2.unpair.1
          r.unpair.1.unpair.2.unpair.2 s (tup (S.T 0) fun k : Fin n ↦ S.T k.succ)) ∧
      ∃ δ : N, ∃ j < S₂.len, (∀ k, entry (S₂.T k) (j : N) = δ) ∧
        (tup (S₁.T 0) fun k : Fin n ↦ S₁.T k.succ) < lh δ ∧
          ∀ u < lh δ, entry δ u = c r.unpair.1 u := by
    obtain ⟨S₁, h₁, h₂⟩ := S.exists_solution hc hsat r.unpair.1.unpair.1
      r.unpair.1.unpair.2.unpair.1 r.unpair.1.unpair.2.unpair.2
    obtain ⟨S₂, h₃, h₄, δ, h₅, h₆, h₇⟩ := S₁.exists_table hc hsat r.unpair.1
    exact ⟨S₁, S₂, h₁, h₃, by have := h₁.1; omega, h₂, δ, S₁.len, by omega, h₅, h₆, h₇⟩
  choose mid next hle₁ hle₂ hlen hhit htab using hstep
  let S : ℕ → SeqStage c ab := fun r ↦ Nat.rec S₀ next r
  have hS (r : ℕ) : (S r).Le (S (r + 1)) := (hle₁ r (S r)).trans (hle₂ r (S r))
  have hSle {r r' : ℕ} (hr : r ≤ r') : (S r).Le (S r') := by
    induction hr with
    | refl => exact ⟨le_rfl, fun k i _ ↦ rfl⟩
    | step _ ih => exact ih.trans (hS _)
  have hSlen (r : ℕ) : r < (S r).len := by
    induction r with
    | zero => exact (S 0).pos
    | succ r ih =>
      have : (S r).len < (S (r + 1)).len := hlen r (S r)
      omega
  -- one element that codes the limit
  obtain ⟨X, hX⟩ := hsat (fun r X ↦ ∀ k : Fin (n + 1),
      (∀ i < ((S r).len : N), entry (nth X ((k : ℕ) : N)) i = entry ((S r).T k) i) ∧
        c r (nth X ((0 : ℕ) : N)) = c r (nth X ((k : ℕ) : N)))
    (fun r ↦ DefPred.predicate (P := fun q : Fin (n + 2) → N ↦ ∀ k : Fin (n + 1),
      (∀ i < ((S r).len : N), entry (nth (q 0) ((k : ℕ) : N)) i = entry (q k.succ) i) ∧
        c r (nth (q 0) ((0 : ℕ) : N)) = c r (nth (q 0) ((k : ℕ) : N)))
          (by show_definable [(hc.defFun r).app₁]) (S r).T) fun j ↦ by
    refine ⟨matrixToVec (S j).T, fun r hr k ↦ ?_⟩
    have h₁ (k : Fin (n + 1)) : nth (matrixToVec (S j).T) ((k : ℕ) : N) = (S j).T k :=
      matrixToVec_nth _ k
    rw [h₁ k]
    refine ⟨(hSle hr).2 k, ?_⟩
    have h₂ := h₁ 0
    simp only [Fin.val_zero] at h₂
    rw [h₂]
    exact (S j).same k r
  let L (k : Fin (n + 1)) : N := nth X ((k : ℕ) : N)
  have hL (r : ℕ) (k) : ∀ i < ((S r).len : N), entry (L k) i = entry ((S r).T k) i := (hX r k).1
  have hLs (k) : Same c (L 0) (L k) := fun r ↦ by simpa [L] using (hX r k).2
  -- the initial segments of the limit
  have hinit (r : ℕ) (k) : init (L k) ((S r).len : N) = (S r).T k :=
    (eq_init_iff.mpr ⟨(S r).seq k, (S r).lh_eq k, fun i hi ↦ (hL r k i hi).symm⟩).symm
  have hL0 (k) : entry (L k) 0 = ab k := by
    rw [hL 0 k 0 (by exact_mod_cast (S 0).pos), (S 0).first]
  refine ⟨L 0, fun k ↦ L k.succ, hL0 0, fun k ↦ hL0 k.succ, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ k
    exact hLs k.succ s
  · rintro _ ⟨m, rfl⟩ _ ⟨i, rfl⟩ _ ⟨D, rfl⟩
    let r := Nat.pair (Nat.pair m (Nat.pair i D)) 0
    have h₁ := hhit r (S r)
    simp only [r, Nat.unpair_pair] at h₁
    rcases h₁ with ⟨j, hj, h₁⟩ | ⟨s, h₁⟩
    · refine .inl ⟨j, ⟨j, rfl⟩, ?_⟩
      have h₂ (k) : entry (L k) (j : N) = entry ((mid r (S r)).T k) (j : N) := by
        have hj' : (j : N) < ((mid r (S r)).len : N) := by exact_mod_cast hj
        have h₃ : (mid r (S r)).Le (S (r + 1)) := hle₂ r (S r)
        rw [hL (r + 1) k _ (hj'.trans_le (by exact_mod_cast h₃.1)), h₃.2 k _ hj']
      simp only [h₂]
      exact h₁
    · refine .inr ⟨((S r).len : N), ⟨_, rfl⟩, by exact_mod_cast (S r).pos, s, ⟨s, rfl⟩, ?_⟩
      simp only [hinit]
      exact h₁
  · rintro _ ⟨m, rfl⟩ _ ⟨j, rfl⟩
    let r := Nat.pair m j
    obtain ⟨δ, i, hi, h₁, h₂, h₃⟩ := htab r (S r)
    simp only [r, Nat.unpair_pair] at h₃
    have h₄ (k) : entry (L k) (i : N) = δ := by
      rw [hL (r + 1) k _ (by exact_mod_cast hi)]
      exact h₁ k
    have h₅ (k) : init (L k) (j : N) ≤ (mid r (S r)).T k := by
      have h₆ : (S r).Le (mid r (S r)) := hle₁ r (S r)
      have h₇ : (mid r (S r)).Le (S (r + 1)) := hle₂ r (S r)
      have hj : j < (mid r (S r)).len :=
        ((Nat.right_le_pair m j).trans_lt (hSlen r)).trans_le h₆.1
      refine init_le ((mid r (S r)).seq k) ?_ fun i hi ↦ ?_
      · rw [(mid r (S r)).lh_eq]
        exact_mod_cast hj.le
      · have hi' : i < ((mid r (S r)).len : N) := hi.trans (by exact_mod_cast hj)
        rw [hL (r + 1) k i (hi'.trans_le (by exact_mod_cast h₇.1)), h₇.2 k i hi']
    refine ⟨i, ⟨i, rfl⟩, fun k ↦ (h₄ k.succ).trans (h₄ 0).symm, ?_, ?_⟩
    · rw [h₄ 0]
      refine lt_of_le_of_lt (matrixToVec_mono fun k ↦ ?_) h₂
      cases k using Fin.cases with
      | zero => exact h₅ 0
      | succ k => exact h₅ k.succ
    · rw [h₄ 0]
      exact h₃

end P0032
