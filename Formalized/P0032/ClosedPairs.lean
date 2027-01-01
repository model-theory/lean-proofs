module

public import Formalized.P0032.Colouring
public import Formalized.P0032.Stabilizer

/-!
# P0032: closed tuples over a good cut

Let `I` be a good cut of a countable recursively saturated model `M`, let `Γ = stab I` be its
pointwise stabilizer, and let `g₁, …, gₙ ∈ Γ` and `a ∈ M`. This file contains the first two steps of
the proof of Proposition 7.6 of the paper.

* `P0032.IsGoodCut.exists_same`: some element of `Γ` moves `a, g₁ a, …, gₙ a` to elements with the
  same tables.
* `P0032.IsGoodCut.exists_entry`: suppose that `a` and `b₁, …, bₙ` have the same tables. Then they
  are the first entries of sequences `a'` and `b'₁, …, b'ₙ` with the same tables such that the
  following holds. If automorphisms `gₖ ∈ Γ` map `a'` to `b'ₖ`, then everything that happens at some
  tuple `(x, g₁ x, …, gₙ x)` happens already at the entries with some number `j ∈ I`. So the
  sequences are existentially closed.

In both steps the colouring lemma is used as follows. Suppose that the tuple that we look for does
not exist. Then the tables `c s` are a colouring that separates all tuples with a certain property.
So there is also such a colouring that is definable with parameters that the `gₖ` fix. But the `gₖ`
preserve a definable colouring, and so `x` and `gₖ x` have the same colour. In the second step the
paper separates a set of tuples that is itself an entry of the sequences. Here this set is defined
with a long table, which is an entry of the sequences.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {I : Set M} {e : M} {c : M → M → M}
  {n : ℕ}

/-- Automorphisms that fix `j` respect the sequence of the first `j` entries. -/
theorem aut_init {g : Equiv.Perm M} (hg : g ∈ aut M) (s : M) {j : M} (hj : g j = j) :
    g (init s j) = init (g s) j := by
  have := DefFun.aut₂ (f := fun s j ↦ init s j) (by show_definable) hg s j
  rwa [hj] at this

namespace IsGoodCut

theorem seq_mem (h : IsGoodCut I e c) {t N : M} (ht : Seq t) (hs : lh t ∈ I) (hN : N ∈ I)
    (hb : ∀ i < lh t, entry t i < N) : t ∈ I := by
  refine h.lt_mem (h.exp_mem (h.pair_mem hs hN)) (lt_exp_iff.2 fun p hp ↦ ?_)
  rw [← pair_unpair p] at hp ⊢
  have hi := ht.lt_lh_of_mem hp
  exact pair_lt_pair hi (ht.znth_eq_of_mem hp ▸ hb _ hi)

/-- The table `c s` as a coded colouring with values below `N`, also outside of its domain. -/
theorem exists_coded_table (h : IsGoodCut I e c) {s N : M} (hs : s ∈ I) (hN : ∀ u, c s u < N)
    (B : M) : ∃ f, (∀ u, entry f u < N) ∧ ∀ u < B, entry f u = c s u := by
  classical
  have hN0 : 0 < N := lt_of_le_of_lt (by simp) (hN 0)
  obtain ⟨f₀, hf₀⟩ := h.exists_code hs B
  obtain ⟨f, hf, hfl, hfe⟩ := DefFun.exists_code (f := fun v : Fin 3 → M ↦
    if entry (v 1) (v 0) < v 2 then entry (v 1) (v 0) else 0) (by show_definable) ![f₀, N] B
  have hf' (u : M) (hu : u < B) : entry f u = if entry f₀ u < N then entry f₀ u else 0 := hfe u hu
  refine ⟨f, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · rcases lt_or_ge u B with hu | hu
    · rw [hf' _ hu]
      split_ifs with h₂
      exacts [h₂, hN0]
    · rw [entry, znth_prop_not (.inr (hfl.le.trans hu))]
      exact hN0
  · rw [hf' _ hu, hf₀ _ hu, ite_eq_left (hN u)]

/-! ### The first step -/

/-- For every standard `m` and every `s ∈ I` there are `x, y₁, …, yₙ` with the same table `c s` such
that the tuple has the same table `c m` as `a` and its images, for the parameters `i < s`. -/
theorem exists_level (h : IsGoodCut I e c) (a : M) (g : Fin n → Equiv.Perm M)
    (hg : ∀ k, g k ∈ stab I) (m : ℕ) {s : M} (hs : s ∈ I) :
    ∃ (x : M) (y : Fin n → M), (∀ k, c s x = c s (y k)) ∧
      ∀ i < s, c m ⟪tup x y, i⟫ = c m ⟪tup a fun k ↦ g k a, i⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Nm, hNm, hcm⟩ := h.exists_lt (h.natCast_mem m)
  obtain ⟨N, hN, hcs⟩ := h.exists_lt hs
  set b : Fin n → M := fun k ↦ g k a with hb
  -- the table of `(a, b)`: an element of `I`
  obtain ⟨t, ht, htl, hte⟩ := DefFun.exists_code (f := fun w : Fin 2 → M ↦ c m ⟪w 1, w 0⟫)
    (by show_definable [(h.invariant m).app₁]) ![tup a b] s
  have htI : t ∈ I := h.seq_mem ht (htl.symm ▸ hs) hNm fun i hi ↦ by
    rw [entry, hte i (htl ▸ hi)]
    exact hcm _
  replace hte : ∀ i < s, entry t i = c m ⟪tup a b, i⟫ := hte
  -- the tuples with the same table; the only parameter is `⟪t, s⟫ ∈ I`
  let R (v : Fin (n + 3) → M) : Prop := ∀ i < π₂ (v 2),
    c m ⟪tup (v 1) fun k ↦ v k.succ.succ.succ, i⟫ = entry (π₁ (v 2)) i
  have eR (z x : M) (y : Fin n → M) :
      R (z :> x :> ⟪t, s⟫ :> y) ↔ ∀ i < s, c m ⟪tup x y, i⟫ = entry t i := by
    change (∀ i < π₂ ⟪t, s⟫, c m ⟪tup x y, i⟫ = entry (π₁ ⟪t, s⟫) i) ↔ _
    rw [pi₁_pair, pi₂_pair]
  obtain ⟨χ, hχd, hχ⟩ := exists_definable_separates (P := fun v ↦ v 0 = 0) (by show_definable)
    (R := R) (by show_definable [(h.invariant m).app₁]) ⟪t, s⟫ N ⟨1, by simp⟩ fun w ↦ by
      -- the coded colouring `c s` separates the solutions
      obtain ⟨f₀, hf₀, hf₀'⟩ := h.exists_coded_table hs hcs w
      obtain ⟨f, -, hfl, hfe⟩ := DefFun.exists_code (f := fun v : Fin 2 → M ↦
        entry (v 1) (π₂ (v 0))) (by show_definable) ![f₀] ⟪0, w⟫
      have hval (x : M) (hx : x < w) : entry f ⟪0, x⟫ = c s x :=
        (hfe _ (pair_lt_pair_right 0 hx)).trans
          ((congrArg (entry f₀) (pi₂_pair 0 x)).trans (hf₀' x hx))
      refine ⟨f, fun t' x ↦ ?_, ?_⟩
      · change entry f ⟪t', x⟫ < N
        rcases lt_or_ge ⟪t', x⟫ ⟪0, w⟫ with hu | hu
        · rw [entry, hfe _ hu]
          exact hf₀ _
        · rw [entry, znth_prop_not (.inr (hfl.le.trans hu))]
          exact lt_of_le_of_lt (by simp) (hcs 0)
      · rintro z (rfl : z = 0) x y hx hy hR
        by_contra hne
        push Not at hne
        obtain ⟨i, hi, h₁⟩ := hcon x y fun k ↦ by
          have := hne k
          simp only [nth_zero_idx] at this
          rwa [hval x hx, hval _ (hy k)] at this
        exact h₁ (((eR _ _ _).mp hR i hi).trans (hte i hi))
  -- `(a, b)` is a solution, and the automorphisms preserve the definable colouring
  obtain ⟨k, hk⟩ := (hχ (tup a b + 1)).2 0 rfl a b (lt_succ_iff_le.mpr (le_tup a b).1)
    (fun k ↦ lt_succ_iff_le.mpr ((le_tup a b).2 k)) ((eR _ _ _).mpr fun i hi ↦ (hte i hi).symm)
  refine hk ?_
  have hv : χ ![0, a, ⟪t, s⟫, N] ∈ I := h.lt_mem hN ((hχ 0).1 0 a)
  have h₁ := hχd.aut (hg k).1 ![0, a, ⟪t, s⟫, N]
  rw [apply_of_mem_stab (hg k) hv] at h₁
  simpa [Matrix.comp_vecCons', aut_zero (hg k).1, apply_of_mem_stab (hg k) hN,
    apply_of_mem_stab (hg k) (h.pair_mem htI hs)] using h₁

/-- **First step.** Conjugate elements can be moved to elements with the same tables. -/
theorem exists_same [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) (h : IsGoodCut I e c) (a : M)
    (g : Fin n → Equiv.Perm M) (hg : ∀ k, g k ∈ stab I) :
    ∃ f ∈ stab I, ∀ s ∈ I, ∀ k, c s (f a) = c s (f (g k a)) := by
  set b : Fin n → M := fun k ↦ g k a with hb
  have he : IsNonstandardElement e := h.isNonstandardElement h.notMem
  obtain ⟨J, hJ⟩ := h.exists_rank n a b
  -- for standard `m` the largest level `J m` is above the cut
  have h₁ (m : ℕ) : entry J m ∉ I := by
    intro hm
    have h₂ : entry J m + 1 ≤ e := succ_le_iff_lt.mpr (h.lt_of_mem_of_notMem hm h.notMem)
    have h₃ := ((hJ m (he m).le).2 _ h₂).mpr (h.exists_level a g hg m (h.succ_mem hm))
    exact absurd h₃ (by simp)
  -- the cut is strong
  obtain ⟨d, hd, hdJ⟩ := h.exists_bound J
  have h₂ (m : ℕ) : d < entry J m := (hdJ m (h.natCast_mem m)).resolve_left (h₁ m)
  -- overspill
  obtain ⟨m, hme, hm, hdm⟩ := DefPred.exists_nonstandard (P := fun v : Fin 3 → M ↦
    v 1 < entry (v 2) (v 0)) (by show_definable) ![d, J] he h₂
  replace hdm : d < entry J m := hdm
  -- a solution at the level `J m`, which is above the cut
  obtain ⟨hJe, hJm⟩ := hJ m hme
  obtain ⟨x, y, hxy, hab⟩ := (hJm _ hJe).mp le_rfl
  have hlt {i : M} (hi : i ∈ I) : i < entry J m := (h.lt_of_mem_of_notMem hi hd).trans hdm
  obtain ⟨f, hf, hfu⟩ := h.exists_stab_of_sameOver hM (u := tup a b) (u' := tup x y)
    fun φ i hi ↦ by
      obtain ⟨φ', hφ'⟩ : DefPred fun v : Fin 1 → M ↦ M ⊧/![π₁ (v 0), π₂ (v 0)] φ := by
        show_definable
      obtain ⟨m', hm'⟩ := h.eval_iff_nat φ'
      have h₃ (u : M) : M ⊧/![⟪u, i⟫] φ' ↔ M ⊧/![u, i] φ := (hφ' _).trans (by simp)
      rw [← h₃, ← h₃]
      exact hm' _ _ (h.mono (hm m').le hme (hab i (hlt hi))).symm
  rw [aut_tup hf.1] at hfu
  obtain ⟨hfa, hfb⟩ := tup_injective hfu
  refine ⟨f, hf, fun s hs k ↦ ?_⟩
  rw [hfa, show f (g k a) = y k from congrFun hfb k]
  exact h.mono (hlt hs).le hJe (hxy k)

/-! ### The second step -/

/-- **Second step.** Elements with the same tables are the first entries of sequences with the same
tables, such that everything that happens at some `x` and its images happens at an entry. -/
theorem exists_entry (h : IsGoodCut I e c) {a : M} {b : Fin n → M}
    (hab : ∀ s ∈ I, ∀ k, c s a = c s (b k)) : ∃ (a' : M) (b' : Fin n → M), entry a' 0 = a ∧
      (∀ k, entry (b' k) 0 = b k) ∧ (∀ s ∈ I, ∀ k, c s a' = c s (b' k)) ∧
        ∀ g : Fin n → Equiv.Perm M, (∀ k, g k ∈ stab I) → (∀ k, g k a' = b' k) →
          ∀ {P : (Fin 3 → M) → Prop}, DefPred P → ∀ (x : M), ∀ i ∈ I,
            P ![tup x fun k ↦ g k x, tup a b, i] →
              ∃ j ∈ I, P ![tup (entry a' j) fun k ↦ entry (b' k) j, tup a b, i] := by
  obtain ⟨a', b', ha', hb', hab', hsol, htab⟩ := h.exists_closed n a b hab
  refine ⟨a', b', ha', hb', hab', fun g hg hgab P hP x i hi hx ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  -- the property `P` as a set `D` of values of one of the standard tables
  obtain ⟨φ, hφ⟩ : DefPred fun v : Fin 1 → M ↦ P ![π₁ (π₁ (v 0)), π₂ (π₁ (v 0)), π₂ (v 0)] := by
    show_definable [hP.comp]
  have eφ (p q i : M) : M ⊧/![⟪⟪p, q⟫, i⟫] φ ↔ P ![p, q, i] := (hφ _).trans (by simp)
  obtain ⟨m, hm⟩ := h.eval_iff_nat φ
  obtain ⟨Nm, hNm, hcm⟩ := h.exists_lt (h.natCast_mem m)
  obtain ⟨D, hD, hDN⟩ : ∃ D, (∀ u, c m u ∈ D ↔ M ⊧/![u] φ) ∧ ∀ v ∈ D, v < Nm := by
    obtain ⟨D, hD⟩ := DefPred.exists_code (P := fun v : Fin 1 → M ↦ ∃ u, c m u = v 0 ∧
      M ⊧/![u] φ) (by show_definable [(h.invariant m).app₁]) ![] Nm
    refine ⟨D, fun u ↦ (hD _).trans ⟨?_, fun hu ↦ ⟨hcm u, u, rfl, hu⟩⟩, fun v hv ↦
      ((hD v).mp hv).1⟩
    rintro ⟨-, u', hu', hφu⟩
    exact (hm u' u hu').mp hφu
  have hDI : D ∈ I := h.lt_mem (h.exp_mem hNm) (lt_exp_iff.mpr hDN)
  rcases hsol m (h.natCast_mem m) i hi D hDI with ⟨j, hj, hjD⟩ | ⟨j, hj, hj0, s, hs, hno⟩
  · exact hcon j hj ((eφ _ _ _).mp ((hD _).mp hjD))
  -- there is no solution over the first `j` entries at the level `s`
  set z₀ : M := tup (init a' j) fun k ↦ init (b' k) j with hz₀
  obtain ⟨q, hq, hqz⟩ := h.exists_decides n m (h.natCast_mem m) i hi D hDI s hs
  obtain ⟨i', hi', hcomm, hlen, htab'⟩ := htab q hq j hj
  set δ : M := entry a' i' with hδ
  obtain ⟨N, hN, hcs⟩ := h.exists_lt hs
  obtain ⟨Nq, hNq, hcq⟩ := h.exists_lt hq
  have hvI : c q z₀ ∈ I := h.lt_mem hNq (hcq z₀)
  -- the tuples `z` that have the same table `c q` as `z₀`, and the solutions over `z`; the only
  -- parameter is `r`
  set r : M := ⟪⟪δ, c q z₀⟫, i⟫ with hr
  let Q (v : Fin 2 → M) : Prop :=
    v 0 < lh (π₁ (π₁ (v 1))) ∧ entry (π₁ (π₁ (v 1))) (v 0) = π₂ (π₁ (v 1))
  have eQ (z : M) : Q ![z, r] ↔ z < lh δ ∧ entry δ z = c q z₀ := by
    change (z < lh (π₁ (π₁ r)) ∧ entry (π₁ (π₁ r)) z = π₂ (π₁ r)) ↔ _
    simp [hr]
  let R (v : Fin (n + 3) → M) : Prop := P ![tup (v 1) fun k ↦ v k.succ.succ.succ,
    tup (entry (nth (v 0) 0) 0) fun k : Fin n ↦ entry (nth (v 0) ((k : ℕ) + 1)) 0, π₂ (v 2)]
  have eR (z x : M) (y : Fin n → M) : R (z :> x :> r :> y) ↔ P ![tup x y,
      tup (entry (nth z 0) 0) fun k : Fin n ↦ entry (nth z ((k : ℕ) + 1)) 0, i] := by
    change P ![tup x y, _, π₂ r] ↔ _
    rw [hr, pi₂_pair]
    rfl
  obtain ⟨χ, hχd, hχ⟩ := exists_definable_separates (P := Q) (by show_definable) (R := R)
    (by show_definable [hP.comp]) r N ⟨lh δ, fun z hz ↦ ((eQ z).mp hz).1⟩ fun w ↦ by
      -- no such `z` has a solution, so the table `c s` separates all solutions
      obtain ⟨f, hfN, hf⟩ := h.exists_coded_table hs hcs ⟪lh δ, w⟫
      refine ⟨f, fun t x ↦ hfN _, fun z hz x y hx hy hR ↦ ?_⟩
      obtain ⟨hz₁, hz₂⟩ := (eQ z).mp hz
      by_contra hne
      push Not at hne
      refine hno ((hqz z z₀ (by rw [← htab' z hz₁, hz₂])).mp ⟨x, y, fun k ↦ ?_, ?_⟩)
      · have h₁ := hne k
        rwa [hf _ (pair_lt_pair ((nth_le _ _).trans_lt hz₁) hx),
          hf _ (pair_lt_pair ((nth_le _ _).trans_lt hz₁) (hy k))] at h₁
      · exact (hD _).mpr ((eφ _ _ _).mpr ((eR _ _ _).mp hR))
  -- the automorphisms fix the parameter
  have hgδ (k : Fin n) : g k δ = δ := by
    rw [hδ, entry, aut_znth (hg k).1, hgab, apply_of_mem_stab (hg k) hi']
    exact hcomm k
  have hgr (k : Fin n) : g k r = r := by
    rw [hr, aut_pair (hg k).1, aut_pair (hg k).1, hgδ, apply_of_mem_stab (hg k) hvI,
      apply_of_mem_stab (hg k) hi]
  -- `x` and its images are a solution over `z₀`
  obtain ⟨k, hk⟩ := (hχ (tup x (fun k ↦ g k x) + 1)).2 z₀ ((eQ _).mpr ⟨hlen, htab' _ hlen⟩) x
    (fun k ↦ g k x) (lt_succ_iff_le.mpr (le_tup x _).1)
      (fun k ↦ lt_succ_iff_le.mpr ((le_tup x fun k ↦ g k x).2 k)) ((eR _ _ _).mpr (by
        simp only [hz₀, nth_tup_zero, nth_tup_succ, (init_spec _ j).2 0 hj0, ha', hb']
        exact hx))
  refine hk ?_
  have hv : χ ![nth z₀ 0, x, r, N] ∈ I := h.lt_mem hN ((hχ 0).1 _ x)
  have h₁ := hχd.aut (hg k).1 ![nth z₀ 0, x, r, N]
  rw [apply_of_mem_stab (hg k) hv] at h₁
  simpa [hz₀, nth_tup_zero, nth_tup_succ, Matrix.comp_vecCons', hgr, apply_of_mem_stab (hg k) hN,
    aut_init (hg k).1 _ (apply_of_mem_stab (hg k) hj), hgab] using h₁

end IsGoodCut

end P0032
