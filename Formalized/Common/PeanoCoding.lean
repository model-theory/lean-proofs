module

public import Formalized.Common.PeanoDefinable
public import Formalized.Common.PeanoInduction
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Model.Basic

/-!
# Induction, codes and recursion for definable functions

Let `M` be a model of Peano arithmetic. In this file definable means definable without parameters
(`Formalized.Common.PeanoDefinable`), and parameters are the entries of a tuple `p`.

* `DefPred.ind`, `DefPred.exists_min`: induction and the least number principle.
* `exists_least`: the least element is a definable function of the parameters.
* `DefPred.exists_code`, `DefFun.exists_code`: every bounded definable set and every definable
  function on a bounded interval is coded by an element.
* `DefFun.exists_bound`: a definable function is bounded on every bounded interval.
* `exists_rec`: recursion.
* `DefPred.exists_nonstandard`: overspill.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k : ℕ}

/-! ### Induction and least elements -/

/-- Induction for definable relations. The first variable runs, the others are parameters. -/
theorem DefPred.ind {P : (Fin (k + 1) → M) → Prop} (hP : DefPred P) (p : Fin k → M)
    (h0 : P (0 :> p)) (hs : ∀ x, P (x :> p) → P ((x + 1) :> p)) : ∀ x, P (x :> p) :=
  definable_induction (hP.predicate p) h0 hs

/-- The least number principle for definable relations. -/
theorem DefPred.exists_min {P : (Fin (k + 1) → M) → Prop} (hP : DefPred P) (p : Fin k → M)
    (h : ∃ x, P (x :> p)) : ∃ x, P (x :> p) ∧ ∀ z < x, ¬P (z :> p) := by
  obtain ⟨x, hx⟩ := h
  exact isInductiveFamily_definable.least_number (P := fun x ↦ P (x :> p)) (hP.predicate p) hx

/-- The least element with a definable property is a definable function of the parameters. -/
theorem exists_least {P : (Fin (k + 1) → M) → Prop} (hP : DefPred P) :
    ∃ f : (Fin k → M) → M, DefFun f ∧ ∀ v, (∃ y, P (y :> v)) →
      P (f v :> v) ∧ ∀ z < f v, ¬P (z :> v) := by
  classical
  let f (v : Fin k → M) : M := if h : ∃ y, P (y :> v) then (hP.exists_min v h).choose else 0
  have hf (v) (h : ∃ y, P (y :> v)) : P (f v :> v) ∧ ∀ z < f v, ¬P (z :> v) := by
    have : f v = (hP.exists_min v h).choose := dite_eq_left h
    rw [this]
    exact (hP.exists_min v h).choose_spec
  refine ⟨f, DefFun.graph (.congr (P := fun w : Fin (k + 1) → M ↦
    (P (w 0 :> fun i ↦ w i.succ) ∧ ∀ z, z < w 0 → ¬P (z :> fun i ↦ w i.succ)) ∨
      (¬∃ z, P (z :> fun i ↦ w i.succ)) ∧ w 0 = 0) ?_ fun w ↦ ?_), hf⟩
  · show_definable [hP.comp]
  · change _ ↔ w 0 = f fun i ↦ w i.succ
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · obtain ⟨h₃, h₄⟩ := hf _ ⟨w 0, h⟩
        rcases lt_trichotomy (w 0) (f fun i ↦ w i.succ) with h₅ | h₅ | h₅
        exacts [absurd h (h₄ _ h₅), h₅, absurd h₃ (h' _ h₅)]
      · rw [h', show (f fun i ↦ w i.succ) = 0 from dite_eq_right h]
    · intro h
      by_cases h' : ∃ z, P (z :> fun i ↦ w i.succ)
      · obtain ⟨h₃, h₄⟩ := hf _ h'
        rw [← h] at h₃ h₄
        exact .inl ⟨h₃, h₄⟩
      · exact .inr ⟨h', h.trans (dite_eq_right h')⟩

/-! ### Codes of sets and of sequences -/

/-- Every bounded part of a definable set is coded. -/
theorem DefPred.exists_code {P : (Fin (k + 1) → M) → Prop} (hP : DefPred P) (p : Fin k → M)
    (b : M) : ∃ s : M, ∀ x, x ∈ s ↔ x < b ∧ P (x :> p) := by
  classical
  refine DefPred.ind (P := fun v : Fin (k + 1) → M ↦ ∃ s : M, ∀ x, x ∈ s ↔ x < v 0 ∧
    P (x :> fun i ↦ v i.succ)) (by show_definable [hP.comp]) p ⟨∅, by simp⟩ ?_ b
  rintro b ⟨s, hs⟩
  replace hs : ∀ x, x ∈ s ↔ x < b ∧ P (x :> p) := by simpa using hs
  by_cases h : P (b :> p)
  · refine ⟨insert b s, fun x ↦ ?_⟩
    simp only [mem_bitInsert_iff, hs, Matrix.cons_val_zero, Matrix.cons_val_succ, lt_succ_iff_le]
    constructor
    · rintro (rfl | ⟨hx, hx'⟩)
      exacts [⟨le_rfl, h⟩, ⟨hx.le, hx'⟩]
    · rintro ⟨hx, hx'⟩
      exact hx.lt_or_eq.symm.imp id fun h ↦ ⟨h, hx'⟩
  · refine ⟨s, fun x ↦ ?_⟩
    simp only [hs, Matrix.cons_val_zero, Matrix.cons_val_succ, lt_succ_iff_le]
    refine and_congr_left fun hx ↦ ⟨le_of_lt, fun hxb ↦ hxb.lt_of_ne ?_⟩
    rintro rfl
    exact h hx

theorem znth_seqCons_of_lt {s x i : M} (hs : Seq s) (hi : i < lh s) :
    znth (s ⁀' x) i = znth s i :=
  (hs.seqCons x).znth_eq_of_mem (mem_seqCons_iff.mpr (.inr (hs.znth hi)))

theorem znth_seqCons_lh {s x : M} (hs : Seq s) : znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (mem_seqCons_iff.mpr (.inl ⟨rfl, rfl⟩))

/-- A definable function is coded on every bounded interval. -/
theorem DefFun.exists_code {f : (Fin (k + 1) → M) → M} (hf : DefFun f) (p : Fin k → M) (b : M) :
    ∃ s, Seq s ∧ lh s = b ∧ ∀ i < b, znth s i = f (i :> p) := by
  refine DefPred.ind (P := fun v : Fin (k + 1) → M ↦ ∃ s : M, Seq s ∧ lh s = v 0 ∧ ∀ i < v 0,
    znth s i = f (i :> fun i ↦ v i.succ)) (by show_definable [hf.comp]) p
      ⟨∅, by simp, by simp, by simp⟩ ?_ b
  rintro b ⟨s, hs, hl, h⟩
  replace hl : lh s = b := hl
  replace h : ∀ i < b, znth s i = f (i :> p) := by simpa using h
  refine ⟨s ⁀' f (b :> p), hs.seqCons _, by simp [hs, hl], fun i hi ↦ ?_⟩
  simp only [Matrix.cons_val_succ]
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
  · rw [znth_seqCons_of_lt hs (hl.symm ▸ hi), h i hi]
  · have := znth_seqCons_lh (x := f (lh s :> p)) hs
    rwa [hl] at this

/-- A definable function is bounded on every bounded interval. -/
theorem DefFun.exists_bound {f : (Fin (k + 1) → M) → M} (hf : DefFun f) (p : Fin k → M) (b : M) :
    ∃ B, ∀ i < b, f (i :> p) ≤ B := by
  obtain ⟨s, hs, hl, h⟩ := hf.exists_code p b
  refine ⟨s, fun i hi ↦ ?_⟩
  rw [← h i hi]
  exact (lt_of_mem_rng (hs.znth (hl.symm ▸ hi))).le

/-- Two sequences with the same entries are equal. -/
theorem Seq.ext_znth {s t : M} (hs : Seq s) (ht : Seq t) (hl : lh s = lh t)
    (h : ∀ i < lh s, znth s i = znth t i) : s = t := by
  have key {s t : M} (hs : Seq s) (ht : Seq t) (hl : lh s = lh t)
      (h : ∀ i < lh s, znth s i = znth t i) (p : M) (hp : p ∈ s) : p ∈ t := by
    rw [← pair_unpair p] at hp ⊢
    have hi := hs.lt_lh_of_mem hp
    have h₁ : znth t (π₁ p) = π₂ p := (h _ hi).symm.trans (hs.znth_eq_of_mem hp)
    exact h₁ ▸ ht.znth (hl ▸ hi)
  exact mem_ext fun p ↦
    ⟨key hs ht hl h p, key ht hs hl.symm (fun i hi ↦ (h i (hl ▸ hi)).symm) p⟩

/-! ### Recursion -/

/-- Recursion for definable functions with parameters. -/
theorem exists_rec {F : (Fin (k + 2) → M) → M} (hF : DefFun F) {z : (Fin k → M) → M}
    (hz : DefFun z) : ∃ G : (Fin (k + 1) → M) → M, DefFun G ∧ (∀ p, G (0 :> p) = z p) ∧
      ∀ w p, G ((w + 1) :> p) = F (G (w :> p) :> w :> p) := by
  let Chain (s w : M) (p : Fin k → M) : Prop :=
    Seq s ∧ lh s = w + 1 ∧ znth s 0 = z p ∧ ∀ i < w, znth s (i + 1) = F (znth s i :> i :> p)
  have hC : DefPred fun v : Fin (k + 2) → M ↦ Chain (v 0) (v 1) fun j ↦ v j.succ.succ := by
    show_definable [hF.comp, hz.comp]
  have hex (p : Fin k → M) (w : M) : ∃ s, Chain s w p := by
    refine DefPred.ind (P := fun v : Fin (k + 1) → M ↦ ∃ s, Chain s (v 0) fun j ↦ v j.succ)
      (by show_definable [hF.comp, hz.comp]) p ⟨∅ ⁀' z p, seq_empty.seqCons _, by simp, ?_, ?_⟩
        ?_ w
    · simpa using znth_seqCons_lh (M := M) (x := z p) seq_empty
    · simp
    · rintro w ⟨s, hs, hl, h0, hstep⟩
      replace hl : lh s = w + 1 := hl
      replace h0 : znth s 0 = z p := h0
      replace hstep : ∀ i < w, znth s (i + 1) = F (znth s i :> i :> p) := hstep
      set y := F (znth s w :> w :> p) with hy
      have h₁ (i : M) (hi : i < w + 1) : znth (s ⁀' y) i = znth s i :=
        znth_seqCons_of_lt hs (hl.symm ▸ hi)
      have h₂ : znth (s ⁀' y) (w + 1) = y := hl ▸ znth_seqCons_lh hs
      refine ⟨s ⁀' y, hs.seqCons _, by simp [hs, hl], (h₁ 0 (by simp)).trans h0, fun i hi ↦ ?_⟩
      change _ = F (_ :> i :> p)
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi' | rfl
      · rw [h₁ _ (by simpa using hi'), h₁ _ hi, hstep i hi']
      · rw [h₂, h₁ _ (by simp)]
  have huniq (p : Fin k → M) {s s' w w' : M} (hs : Chain s w p) (hs' : Chain s' w' p)
      (hw : w ≤ w') : ∀ i ≤ w, znth s i = znth s' i := by
    refine DefPred.ind (P := fun v : Fin 4 → M ↦ v 0 ≤ v 1 → znth (v 2) (v 0) = znth (v 3) (v 0))
      (by show_definable) ![w, s, s'] (fun _ ↦ hs.2.2.1.trans hs'.2.2.1.symm) fun i ih hi ↦ ?_
    have hi' : i < w := succ_le_iff_lt.mp hi
    change znth s (i + 1) = znth s' (i + 1)
    rw [hs.2.2.2 i hi', hs'.2.2.2 i (hi'.trans_le hw), show znth s i = znth s' i from ih hi'.le]
  obtain ⟨S, hS, hSC⟩ := exists_least hC
  have hSC' (w : M) (p : Fin k → M) : Chain (S (w :> p)) w p := by
    simpa using (hSC (w :> p) (by simpa using hex p w)).1
  refine ⟨fun v ↦ znth (S v) (v 0), hS.znth (.proj 0), fun p ↦ (hSC' 0 p).2.2.1, fun w p ↦ ?_⟩
  change znth (S ((w + 1) :> p)) (w + 1) = F (znth (S (w :> p)) w :> w :> p)
  rw [(hSC' (w + 1) p).2.2.2 w (by simp),
    huniq p (hSC' w p) (hSC' (w + 1) p) (by simp) w le_rfl]

/-! ### Standard and nonstandard elements -/

/-- Overspill: a definable property of all standard numbers is true for a nonstandard element, if
there is a nonstandard element. -/
theorem DefPred.exists_nonstandard {P : (Fin (k + 1) → M) → Prop} (hP : DefPred P) (p : Fin k → M)
    {e : M} (he : IsNonstandardElement e) (h : ∀ n : ℕ, P ((n : M) :> p)) :
    ∃ m ≤ e, IsNonstandardElement m ∧ P (m :> p) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm, hmin⟩ := hP.not.exists_min p ⟨e, hcon e le_rfl he⟩
  have hme : m ≤ e := not_lt.mp fun h ↦ hmin e h (hcon e le_rfl he)
  have hm' : IsNonstandardElement m := fun n ↦ by
    by_contra hn
    obtain ⟨n', rfl⟩ := eq_nat_of_le_nat (not_lt.mp hn)
    exact hm (h n')
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
    ⟨m - 1, (sub_add_self_of_le (one_le_of_zero_lt _ (by simpa using hm' 0))).symm⟩
  exact hmin m' (by simp) (hcon m' (le_trans (by simp) hme) fun n ↦ by simpa using hm' (n + 1))

/-- Finitely many given elements are the first entries of a sequence. -/
theorem exists_code_nat (n : ℕ) (f : ℕ → M) :
    ∃ s : M, Seq s ∧ lh s = n ∧ ∀ i < n, znth s (i : M) = f i := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hl, h⟩ := ih
    refine ⟨s ⁀' f n, hs.seqCons _, by simp [hs, hl], fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [znth_seqCons_of_lt hs (by rw [hl]; exact_mod_cast hi), h i hi]
    · have := znth_seqCons_lh (x := f i) hs
      rwa [hl] at this

end FFL.FirstOrder.Arithmetic
