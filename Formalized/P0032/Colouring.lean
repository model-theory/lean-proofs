module

public import Formalized.P0032.GoodCut

/-!
# P0032: the colouring lemma

This file contains the first half of the proof of Lemma 7.5 of the paper. The second half, about
automorphisms, is in `Formalized.P0032.ClosedPairs`, where the lemma is used. Let `P` be a
bounded set of tuples `z = (t₀, …, tₙ)`, and for each `z ∈ P` let a relation between `x` and
`y₁, …, yₙ` be given. A colouring `χ` of pairs with fewer than `N` colours separates the solutions
if for every solution the colours of `(t₀, x)` and of the pairs `(tₖ, yₖ)` are not all the same. If
for every `w` some coded colouring separates all solutions below `w`, then one definable colouring
separates all solutions, and its definition uses only the parameters of the relation and `N`
(`P0032.exists_definable_separates`). So every automorphism that fixes these parameters preserves
the colouring.

The proof is König's lemma inside `M`. A coded colouring of the interval `[0, w)` is good if it
extends to separating colourings of all longer intervals. Every good colouring has a good extension
to `[0, w + 1)`, because the colourings of a bounded interval have bounded codes. We always take the
least good extension.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ}

/-- The colouring `χ` of pairs has colours below `N`, and it separates all solutions
`x, y₁, …, yₙ < w` of `R z`, for `z ∈ P`. -/
def Separates (P : Set M) (R : M → M → (Fin n → M) → Prop) (N w : M) (χ : M → M → M) : Prop :=
  (∀ t x, χ t x < N) ∧ ∀ z ∈ P, ∀ (x : M) (y : Fin n → M), x < w → (∀ k, y k < w) → R z x y →
    ∃ k : Fin n, χ (nth z 0) x ≠ χ (nth z ((k : ℕ) + 1)) (y k)

/-- A bounded part of a sequence with values below `N` has a small code. -/
theorem exists_small_code {f N : M} (hN : ∀ u, entry f u < N) (b : M) :
    ∃ f₀ < Exp.exp ⟪b, N⟫, ∀ u < b, entry f₀ u = entry f u := by
  obtain ⟨⟨hs, hl⟩, h⟩ := init_spec f b
  refine ⟨init f b, lt_exp_iff.2 fun p hp ↦ ?_, h⟩
  rw [← pair_unpair p] at hp ⊢
  have hi : π₁ p < b := hl ▸ hs.lt_lh_of_mem hp
  refine pair_lt_pair hi ?_
  rw [← hs.znth_eq_of_mem hp]
  exact (h _ hi).trans_lt (hN _)

/-- **The colouring lemma** (see Lemma 7.5 of the paper). The set `P` and the relation `R` are
definable with the parameter `r`. If there are coded separating colourings on all bounded parts,
then there is one that is definable with the parameters `r` and `N`. -/
theorem exists_definable_separates {P : (Fin 2 → M) → Prop} (hP : DefPred P)
    {R : (Fin (n + 3) → M) → Prop} (hR : DefPred R) (r N : M) (hb : ∃ b, ∀ z, P ![z, r] → z < b)
    (h : ∀ w, ∃ f, Separates {z | P ![z, r]} (fun z x y ↦ R (z :> x :> r :> y)) N w
      fun t x ↦ entry f ⟪t, x⟫) :
    ∃ χ : (Fin 4 → M) → M, DefFun χ ∧ ∀ w, Separates {z | P ![z, r]}
      (fun z x y ↦ R (z :> x :> r :> y)) N w fun t x ↦ χ ![t, x, r, N] := by
  classical
  have hN0 : 0 < N := by
    obtain ⟨f, hf⟩ := h 0
    exact lt_of_le_of_lt (by simp) (hf.1 0 0)
  -- the least bound of `P`
  obtain ⟨bd, hbd, hbd'⟩ := exists_least (P := fun v : Fin 2 → M ↦ ∀ z, P ![z, v 1] → z < v 0)
    (by show_definable [hP.comp])
  let b : M := bd ![r]
  have hPb (z : M) (hz : P ![z, r]) : z < b := (hbd' ![r] hb).1 z hz
  -- colourings up to `w`, their agreement, and good colourings, for all values of the parameters
  let Sep (r N f w : M) : Prop := (∀ t x, entry f ⟪t, x⟫ < N) ∧ ∀ z, P ![z, r] → ∀ x < w, ∀ Y,
    (∀ k : Fin n, nth Y ((k : ℕ) : M) < w) → R (z :> x :> r :> fun k ↦ nth Y ((k : ℕ) : M)) →
      ∃ k : Fin n, entry f ⟪nth z 0, x⟫ ≠ entry f ⟪nth z ((k : ℕ) + 1), nth Y ((k : ℕ) : M)⟫
  let Agree (r f f' w : M) : Prop := ∀ t < bd ![r], ∀ x < w, entry f ⟪t, x⟫ = entry f' ⟪t, x⟫
  let Good (r N f w : M) : Prop := ∀ W, ∃ f', Sep r N f' W ∧ Agree r f f' w
  have eSep (f w : M) : Sep r N f w ↔ Separates {z | P ![z, r]}
      (fun z x y ↦ R (z :> x :> r :> y)) N w fun t x ↦ entry f ⟪t, x⟫ := by
    refine and_congr Iff.rfl ⟨fun H z hz x y hx hy hρ ↦ ?_,
      fun H z hz x hx Y hY hρ ↦ H z hz x _ hx hY hρ⟩
    have hy' (k : Fin n) : nth (matrixToVec y) ((k : ℕ) : M) = y k := matrixToVec_nth y k
    simpa only [hy'] using H z hz x hx (matrixToVec y) (by simpa only [hy'] using hy)
      (by simpa only [hy'] using hρ)
  have hlt {f w : M} (hf : Sep r N f w) (u : M) : entry f u < N := by
    simpa using hf.1 (π₁ u) (π₂ u)
  have hSepMono {f w w' : M} (hw : w ≤ w') (hf : Sep r N f w') : Sep r N f w :=
    ⟨hf.1, fun z hz x hx Y hY ↦ hf.2 z hz x (hx.trans_le hw) Y fun k ↦ (hY k).trans_le hw⟩
  -- the next colouring: the least good one that extends the given one
  obtain ⟨F, hF, hF'⟩ := exists_least (P := fun v : Fin 5 → M ↦
    Good (v 3) (v 4) (v 0) (v 2 + 1) ∧ Agree (v 3) (v 1) (v 0) (v 2))
      (by show_definable [hP.comp, hR.comp, hbd.comp])
  -- the step of König's lemma
  have step (f w : M) (hf : Good r N f w) : ∃ f', Good r N f' (w + 1) ∧ Agree r f f' w := by
    by_contra hcon
    -- a bound for the failure of each candidate, and one bound for all candidates with small codes
    obtain ⟨W, hW, hW'⟩ := exists_least (P := fun v : Fin 5 → M ↦
      ¬∃ f', Sep (v 3) (v 4) f' (v 0) ∧ Agree (v 3) (v 1) f' (v 2 + 1))
        (by show_definable [hP.comp, hR.comp, hbd.comp])
    have hfail (f' : M) (hff' : Agree r f f' w) :
        ¬∃ f'', Sep r N f'' (W ![f', w, r, N]) ∧ Agree r f' f'' (w + 1) :=
      (hW' ![f', w, r, N] (by
        by_contra hall
        push Not at hall
        exact hcon ⟨f', hall, hff'⟩)).1
    obtain ⟨B, hB⟩ := hW.exists_bound ![w, r, N] (Exp.exp ⟪⟪b, w + 1⟫, N⟫)
    obtain ⟨g, hg, hfg⟩ := hf B
    obtain ⟨g₀, hg₀, hgg₀⟩ := exists_small_code (hlt hg) ⟪b, w + 1⟫
    refine hfail g₀ (fun t ht x hx ↦ ?_) ⟨g, hSepMono (hB g₀ hg₀) hg, fun t ht x hx ↦
      hgg₀ _ (pair_lt_pair ht hx)⟩
    rw [hfg t ht x hx, hgg₀ _ (pair_lt_pair ht (hx.trans (by simp)))]
  have hF₁ (f w : M) (hf : Good r N f w) :
      Good r N (F ![f, w, r, N]) (w + 1) ∧ Agree r f (F ![f, w, r, N]) w :=
    (hF' ![f, w, r, N] (step f w hf)).1
  -- the branch
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec hF (z := fun _ ↦ 0) .zero
  let col (w : M) : M := G ![w, r, N]
  have hcol (w : M) : col (w + 1) = F ![col w, w, r, N] := hGs w ![r, N]
  have hGood (w : M) : Good r N (col w) w := by
    refine DefPred.ind (P := fun v : Fin 3 → M ↦ Good (v 1) (v 2) (G v) (v 0))
      (by show_definable [hP.comp, hR.comp, hbd.comp, hG.comp]) ![r, N] ?_ (fun w ih ↦ ?_) w
    · intro W
      obtain ⟨f, hf⟩ := h W
      exact ⟨f, (eSep _ _).mpr hf, fun t _ x hx ↦ by simp at hx⟩
    · change Good r N (col (w + 1)) (w + 1)
      rw [hcol]
      exact (hF₁ _ _ ih).1
  have hAgree (i w : M) : i ≤ w → Agree r (col i) (col w) i := by
    refine DefPred.ind (P := fun v : Fin 4 → M ↦ v 1 ≤ v 0 →
      Agree (v 2) (G ![v 1, v 2, v 3]) (G ![v 0, v 2, v 3]) (v 1))
        (by show_definable [hbd.comp, hG.comp]) ![i, r, N] (fun hi ↦ ?_) (fun w ih hi ↦ ?_) w
    · obtain rfl : i = 0 := nonpos_iff_eq_zero.mp hi
      exact fun t _ x hx ↦ by simp at hx
    · change Agree r (col i) (col (w + 1)) i
      change i ≤ w + 1 at hi
      rcases hi.lt_or_eq with hi | rfl
      · have hi' : i ≤ w := lt_succ_iff_le.mp hi
        intro t ht x hx
        rw [show entry (col i) ⟪t, x⟫ = entry (col w) ⟪t, x⟫ from ih hi' t ht x hx, hcol]
        exact (hF₁ _ _ (hGood w)).2 t ht x (hx.trans_le hi')
      · exact fun t _ x _ ↦ rfl
  -- the colouring
  let χ (v : Fin 4 → M) : M :=
    if v 0 < bd ![v 2] then entry (G ![v 1 + 1, v 2, v 3]) ⟪v 0, v 1⟫ else 0
  have hχ (w t x : M) (ht : t < b) (hx : x < w) : χ ![t, x, r, N] = entry (col w) ⟪t, x⟫ :=
    (ite_eq_left ht).trans (hAgree (x + 1) w (succ_le_iff_lt.mpr hx) t ht x (by simp))
  refine ⟨χ, by show_definable [hbd.comp, hG.comp], fun w ↦ ⟨fun t x ↦ ?_, ?_⟩⟩
  · change χ ![t, x, r, N] < N
    by_cases ht : t < b
    · obtain ⟨f', h₁, h₂⟩ := hGood (x + 1) 0
      rw [hχ (x + 1) t x ht (by simp), h₂ t ht x (by simp)]
      exact h₁.1 t x
    · rwa [show χ ![t, x, r, N] = 0 from ite_eq_right ht]
  · intro z hz x y hx hy hzR
    obtain ⟨f', h₁, h₂⟩ := hGood w w
    obtain ⟨k, hk⟩ := ((eSep _ _).mp h₁).2 z hz x y hx hy hzR
    have hzb (i : M) : nth z i < b := (nth_le _ _).trans_lt (hPb z hz)
    refine ⟨k, ?_⟩
    change χ ![_, x, r, N] ≠ χ ![_, y k, r, N]
    rw [hχ w _ x (hzb _) hx, hχ w _ (y k) (hzb _) (hy k), h₂ _ (hzb _) x hx,
      h₂ _ (hzb _) _ (hy k)]
    exact hk

end P0032
