module

public import Formalized.P0091.States
import Formalized.Common.SetsPattern
import Mathlib.Data.Rat.Encodable

/-!
# Blocks that alternate

We continue `Formalized.P0091.States` in a monster model of an NTP₂ theory. Let `l` and `N` be lists
of blocks, and let `O₀, Y₀, …, Oᵣ₋₁, Yᵣ₋₁` be blocks such that `l, O₀, Y₀, …, Oᵣ₋₁, Yᵣ₋₁` is a copy.
Suppose that `φ(x; b)` avoids the entries of `N` and of all blocks `Oⱼ` together, but that the same
thick formula is true for `b`, the entries of `N` and the entries of `Oⱼ` and `Yⱼ`, for every `j`.
A theorem of I. Kaplan and P. Simon gives a bound for the number `r` of such alternations.

Now suppose that the theory does not have the property SOPₙ. An allowed pair of lists has a walk
with `n - 1` arrows, but there is no walk without arrows. We show that for every `i` there is an
allowed pair that does not have a walk with `i` arrows, and this is a contradiction. Suppose that
the pair `l`, `N` does not have a walk with `i` arrows, but that all allowed pairs that continue it
have a walk with `i + 1` arrows. We take such a walk `O, O', Y₀, …, Yᵢ₊₁` and put `O, Yᵢ` at the end
of `l`, and `O` at the end of `N`. The new pair is again allowed, because the last block `Yᵢ₊₁` of
the walk and `O'` can play the role of `O` and `O'`. If we repeat this, then we obtain arbitrarily
many alternations.

* `P0091.exists_forall_not_alternation`: the bound for the number of alternations.
* `P0091.exists_isAllowed_not_hasWalk`: allowed pairs without walks of given length.
* `P0091.hasStrongOrderProperty_of_avoids`: if an indiscernible sequence
  is cut by a formula as in `Formalized.P0091.Climb`, then the theory has all properties SOPₙ.
-/

@[expose] public section

universe u v w

open Cardinal Set

open scoped List

namespace P0091

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {n m k i : ℕ}
  {φ : L.Formula (Fin n ⊕ Fin m)} {e : ℚ → Fin n → 𝕄} {b : Fin m → 𝕄} {l N : List (Block 𝕄 n)}

/-! ### Lists of pairs of blocks -/

/-- The list `O₀, Y₀, …, Oᵣ₋₁, Yᵣ₋₁` of the blocks of the first `r` pairs `(Oⱼ, Yⱼ)`. -/
def pairList (U : ℕ → Block 𝕄 n × Block 𝕄 n) (r : ℕ) : List (Block 𝕄 n) :=
  (List.range r).flatMap fun j => [(U j).1, (U j).2]

open Classical in
/-- We keep the pairs `(Oⱼ, Yⱼ)` with `j ∈ K`, and replace the others by two pieces of `Oⱼ`. -/
noncomputable def cutPairs (K : Set ℕ) (U : ℕ → Block 𝕄 n × Block 𝕄 n) (j : ℕ) :
    Block 𝕄 n × Block 𝕄 n :=
  if j ∈ K then U j else
    (fun p => (U j).1 (piece 0 p.1, p.2), fun p => (U j).1 (piece 1 p.1, p.2))

theorem IsCopy.cutPairs {U : ℕ → Block 𝕄 n × Block 𝕄 n} {r : ℕ}
    (h : IsCopy L e (l ++ pairList U r)) (K : Set ℕ) :
    IsCopy L e (l ++ pairList (cutPairs K U) r) := by
  unfold pairList at *
  generalize List.range r = R at *
  induction R generalizing l with
  | nil => exact h
  | cons j R ih =>
    rw [List.flatMap_cons, ← List.append_assoc] at h ⊢
    by_cases hj : j ∈ K
    · rw [show P0091.cutPairs K U j = U j from ite_eq_left hj]
      exact ih h
    · rw [show P0091.cutPairs K U j = _ from ite_eq_right hj]
      refine ih ?_
      have : IsCopy L e (l ++ (U j).1 :: R.flatMap fun j => [(U j).1, (U j).2]) :=
        h.sublist (by simp)
      simpa using this.split zero_lt_one

omit [L.Structure 𝕄] in
theorem of_map_pairList_eq {U U' : ℕ → Block 𝕄 n × Block 𝕄 n} {r : ℕ} {f : Block 𝕄 n → Block 𝕄 n}
    (h : (pairList U r).map f = pairList U' r) {j : ℕ} (hj : j < r) :
    f (U j).1 = (U' j).1 ∧ f (U j).2 = (U' j).2 := by
  unfold pairList at h
  replace hj := List.mem_range.2 hj
  generalize List.range r = R at *
  induction R with
  | nil => simp at hj
  | cons j' R ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    rcases List.mem_cons.1 hj with rfl | hj
    exacts [⟨h.1, h.2.1⟩, ih h.2.2 hj]

/-! ### The number of alternations is bounded -/

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **The number of alternations is bounded.** Let `θ` be a thick formula. Then there is a number
`r` such that there are no blocks `O₀, Y₀, …, Oᵣ₋₁, Yᵣ₋₁` with the following properties:
`l, O₀, Y₀, …, Oᵣ₋₁, Yᵣ₋₁` is a copy, `φ(x; b)` avoids the entries of `N` and of all blocks `Oⱼ`
together, and `θ` is true for `b`, the entries of `N` and the entries of `Oⱼ` and `Yⱼ`, for all `j`.
-/
theorem exists_forall_not_alternation (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    (he : L.IsIndiscernibleSeq ∅ e) {K : ℕ}
    {θ : L.Formula (Fin m ⊕ ((Fin N.length × ℚ × Fin n) ⊕ ((ℚ × Fin n) ⊕ (ℚ × Fin n))))}
    (hθ : φ.IsThick 𝕄 k θ K) :
    ∃ r : ℕ, ∀ U : ℕ → Block 𝕄 n × Block 𝕄 n, IsCopy L e (l ++ pairList U r) →
      φ.Avoids k b (blockEntries (N ++ (List.range r).map fun j => (U j).1)) →
      ¬ ∀ j < r, θ.Realize
        (Sum.elim b (Sum.elim (fun p => N.get p.1 p.2) (Sum.elim (U j).1 (U j).2))) := by
  -- `θ(y; w, z)` as a formula in the variables `z` and `(y, w)`, with finitely many variables
  let ϑ : L.Formula (((ℚ × Fin n) ⊕ (ℚ × Fin n)) ⊕ (Fin m ⊕ (Fin N.length × ℚ × Fin n))) :=
    θ.relabel (Sum.elim (fun j => .inr (.inl j)) (Sum.elim (fun r => .inr (.inr r)) .inl))
  have hϑ (y : Fin m → 𝕄) (w : Fin N.length × ℚ × Fin n → 𝕄)
      (z : (ℚ × Fin n) ⊕ (ℚ × Fin n) → 𝕄) :
      ϑ.Realize (Sum.elim z (Sum.elim y w)) ↔ θ.Realize (Sum.elim y (Sum.elim w z)) := by
    simp only [ϑ, Formula.realize_relabel, Sum.comp_elim]
    rfl
  obtain ⟨n', m', f, g, θ', hf, -, hθ'⟩ := ϑ.exists_fin_sum
  replace hθ' := hθ' 𝕄
  obtain ⟨r, hr⟩ := hT.exists_forall_not_isSetsPattern (𝕄 := 𝕄) θ' K
  refine ⟨r, fun U hU hav h => ?_⟩
  have hdiv := hav.dividesWith (κ := κ)
  -- for every set `J` of numbers an automorphism puts the pairs outside of `J` into the blocks `Oⱼ`
  have hσ (J : Set (Fin r)) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ j < r,
      σ ∘ (cutPairs ((↑) '' J) U j).1 = (U j).1 ∧ σ ∘ (cutPairs ((↑) '' J) U j).2 = (U j).2 := by
    obtain ⟨σ, -, hσ⟩ := (hU.cutPairs ((↑) '' J)).exists_fixes (κ := κ) he hU
      (by simp [pairList])
    exact ⟨σ, fun j hj => of_map_pairList_eq hσ hj⟩
  choose σ hσ using hσ
  refine hr (fun j => Sum.elim (U j).1 (U j).2 ∘ f)
    (fun J => σ J ∘ Sum.elim b (fun p => N.get p.1 p.2) ∘ g) fun J => ⟨fun j hj => ?_, ?_⟩
  · -- the pairs in `J` satisfy the formula
    have h₁ := hσ J j j.2
    rw [show cutPairs ((↑) '' J) U j = U j from ite_eq_left ⟨j, hj, rfl⟩] at h₁
    have h₂ : σ J ∘ Sum.elim (U j).1 (U j).2 ∘ f = Sum.elim (U j).1 (U j).2 ∘ f := by
      rw [← Function.comp_assoc, Sum.comp_elim, h₁.1, h₁.2]
    change θ'.Realize (Sum.elim (Sum.elim (U j).1 (U j).2 ∘ f) _)
    rw [← h₂, ← Sum.comp_elim]
    exact ((σ J).sameType _ θ').1 ((hθ' _ _).1 ((hϑ _ _ _).2 (h j j.2)))
  · -- the formula divides over the other pairs
    refine ((hdiv.of_isThick hθ (c := fun p => N.get p.1 p.2) (fun p => ?_) hf
      (fun y w z hz => (hϑ y w z).1 ((hθ' _ _).2 hz)) fun _ => Classical.arbitrary 𝕄).image
        (σ J)).mono ?_
    · exact mem_blockEntries.2 ⟨N.get p.1, List.mem_append_left _ (List.get_mem N p.1), p.2, rfl⟩
    · rintro _ ⟨j, hj, a, rfl⟩
      have h₁ := hσ J j j.2
      rw [show cutPairs ((↑) '' J) U j = _ from ite_eq_right fun ⟨j', hj', h⟩ =>
        hj (Fin.ext h ▸ hj')] at h₁
      have h₂ (p : ℚ × Fin n) :
          (U j).1 p ∈ blockEntries (N ++ (List.range r).map fun j => (U j).1) :=
        mem_blockEntries.2 ⟨(U j).1, List.mem_append_right _
          (List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩), p, rfl⟩
      rcases hfa : f a with p | p
      · simp only [Function.comp_apply, hfa, Sum.elim_inl]
        exact ⟨_, h₂ _, congrFun h₁.1 p⟩
      · simp only [Function.comp_apply, hfa, Sum.elim_inr]
        exact ⟨_, h₂ _, congrFun h₁.2 p⟩

/-! ### Allowed pairs without walks -/

/-- **One arrow more.** If the allowed pair `l`, `N` does not have a walk with `i` arrows, then
there is an allowed pair that does not have a walk with `i + 1` arrows. -/
theorem IsAllowed.exists_not_hasWalk_succ (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    (he : L.IsIndiscernibleSeq ∅ e) (h : IsAllowed φ k e b l N) (hi : ¬ HasWalk φ k e b i l N) :
    ∃ l' N' : List (Block 𝕄 n), IsAllowed φ k e b l' N' ∧ ¬ HasWalk φ k e b (i + 1) l' N' := by
  by_contra! H
  obtain ⟨θ, K, hθ, hθ'⟩ := exists_isThick_of_not_hasWalk (κ := κ) he hi
  obtain ⟨r, hr⟩ := exists_forall_not_alternation (κ := κ) hT he (l := l) hθ
  -- we continue the lists again and again
  have key (r : ℕ) : ∃ U : ℕ → Block 𝕄 n × Block 𝕄 n, IsAllowed φ k e b (l ++ pairList U r)
      (N ++ (List.range r).map fun j => (U j).1) ∧ ∀ j < r, θ.Realize
        (Sum.elim b (Sum.elim (fun p => N.get p.1 p.2) (Sum.elim (U j).1 (U j).2))) := by
    induction r with
    | zero => exact ⟨fun _ => (h.choose, h.choose), by simpa [pairList] using h, by simp⟩
    | succ r ih =>
      obtain ⟨U, hU, hU'⟩ := ih
      obtain ⟨O, O', Y, hY, hav⟩ := H _ _ hU
      let U₁ : ℕ → Block 𝕄 n × Block 𝕄 n := Function.update U r (O, Y i)
      have h₁ : U₁ r = (O, Y i) := Function.update_self _ _ _
      have h₂ {j : ℕ} (hj : j < r) : U₁ j = U j := Function.update_of_ne hj.ne _ _
      have h₃ : pairList U₁ (r + 1) = pairList U r ++ [O, Y i] := by
        rw [pairList, List.range_succ, List.flatMap_append, List.flatMap_singleton, h₁, pairList]
        exact congrArg (· ++ [O, Y i])
          (List.flatMap_congr fun j hj => by rw [h₂ (List.mem_range.1 hj)])
      have h₄ : (List.range (r + 1)).map (fun j => (U₁ j).1) =
          (List.range r).map (fun j => (U j).1) ++ [O] := by
        rw [List.range_succ, List.map_append, List.map_singleton, h₁]
        exact congrArg (· ++ [O])
          (List.map_congr_left fun j hj => by rw [h₂ (List.mem_range.1 hj)])
      refine ⟨U₁, ⟨Y (i + 1), O', ?_, ?_, hY.1⟩, fun j hj => ?_⟩
      · rw [h₃]
        simpa using hY.2.2 i i.lt_succ_self
      · rw [h₄]
        simpa using hav
      · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
        · rw [h₁]
          exact hθ' O O' Y ((hY.mono i.le_succ).sublist (List.sublist_append_left _ _))
        · rw [h₂ hj]
          exact hU' j hj
  obtain ⟨U, ⟨O, O', hU, hav, -⟩, hU'⟩ := key r
  exact hr U (hU.sublist (List.sublist_append_left _ _))
    (hav.mono (blockEntries_mono (List.subset_append_left _ _))) hU'

/-- **Allowed pairs without walks.** Suppose that `φ(x; b)` avoids the tuples `e q` with `q < 0`,
and that `φ(e q; b)` is true for all `q > 0`. Then for every number `i` there is an allowed pair of
lists that does not have a walk with `i` arrows. -/
theorem exists_isAllowed_not_hasWalk (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    (he : L.IsIndiscernibleSeq ∅ e) (h₀ : φ.Avoids k b (entries e (Iio 0)))
    (h₁ : ∀ q, 0 < q → φ.Realize (Sum.elim (e q) b)) (i : ℕ) :
    ∃ l N : List (Block 𝕄 n), IsAllowed φ k e b l N ∧ ¬ HasWalk φ k e b i l N := by
  induction i with
  | zero =>
    -- the two parts of the sequence
    refine ⟨[], [], ⟨fun p => e (piece 0 p.1 - piece 1 0) p.2,
      fun p => e (piece 2 p.1 - piece 1 0) p.2, ⟨.refl L 𝕄,
        [fun q => piece 0 q - piece 1 0, fun q => piece 2 q - piece 1 0], ?_, ?_, rfl⟩,
        h₀.mono ?_, fun q => h₁ _ (sub_pos.2 (piece_lt_piece one_lt_two _ _))⟩, not_hasWalk_zero⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl)
      exacts [fun q q' h => sub_lt_sub_right (piece_strictMono 0 h) _,
        fun q q' h => sub_lt_sub_right (piece_strictMono 2 h) _]
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact fun q q' => sub_lt_sub_right (piece_lt_piece zero_lt_two _ _) _
    · intro x hx
      obtain ⟨B, hB, p, rfl⟩ := mem_blockEntries.1 hx
      obtain rfl : B = _ := by simpa using hB
      exact ⟨_, sub_neg.2 (piece_lt_piece zero_lt_one _ _), p.2, rfl⟩
  | succ i ih =>
    obtain ⟨l, N, h, hi⟩ := ih
    exact h.exists_not_hasWalk_succ (κ := κ) hT he hi

omit κ

/-- **The strong order properties.** Let `T` be an NTP₂ theory. Suppose that there are, in a monster
model of `T`, an indiscernible sequence `(e q)`, for `q ∈ ℚ`, and a tuple `b` such that `φ(x; b)`
avoids the tuples `e q` with `q < 0`, but `φ(e q; b)` is true for all `q > 0`. Then `T` has the
property SOPₙ for all `n ≥ 1`. -/
theorem hasStrongOrderProperty_of_avoids (hT : T.IsNTP2) {𝕄 : Type (max u v)}
    [L.Structure 𝕄] {κ : Cardinal.{max u v}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [Nonempty 𝕄] [𝕄 ⊨ T] {e : ℚ → Fin n → 𝕄} {b : Fin m → 𝕄} (he : L.IsIndiscernibleSeq ∅ e)
    (h₀ : φ.Avoids k b (entries e (Iio 0))) (h₁ : ∀ q, 0 < q → φ.Realize (Sum.elim (e q) b))
    {r : ℕ} (hr : 1 ≤ r) : T.HasStrongOrderProperty r := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hr
  by_contra hSOP
  obtain ⟨l, N, h, hi⟩ := exists_isAllowed_not_hasWalk (κ := κ) hT he h₀ h₁ i
  exact hi (h.hasWalk (κ := κ) hSOP he)

end P0091
