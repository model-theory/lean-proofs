module

public import Formalized.P0160.ColumnChoice

/-!
# The choice of columns one after the other

Let `φ k` be finitely many functions on a set `X` with values in a field. We choose points
`x 0, x 1, …` of `X` such that the matrix of the values `φ k (x t)` is invertible. Here the point
`x n` has to satisfy a condition that depends on `n` and on the points that were chosen before. This
is possible if no combination of the `φ k` with coefficients that are not all zero vanishes at all
admissible points (`P0160.exists_points_det_ne_zero`).
-/

@[expose] public section

open Matrix Function

namespace P0160

variable {L X κ : Type*} [Field L] [Fintype κ] [DecidableEq κ]

/-- Fewer than `card κ` vectors with coordinates in `κ` are orthogonal to a nonzero vector. -/
theorem exists_orthogonal {n : ℕ} (hn : n < Fintype.card κ) (v : Fin n → κ → L) :
    ∃ c : κ → L, c ≠ 0 ∧ ∀ i, ∑ k, c k * v i k = 0 := by
  have hne : Submodule.span L (Set.range v) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h1 := finrank_range_le_card (R := L) v
    rw [Set.finrank, h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact hn.not_ge h1
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hne inferInstance
  have h1 (w : κ → L) : ∑ k, g (Pi.single k 1) * w k = g w := by
    conv_rhs => rw [pi_eq_sum_univ' w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun k => g (Pi.single k 1), fun h => hg ?_, fun i => ?_⟩
  · refine LinearMap.ext fun w => ?_
    rw [← h1 w]
    simp [fun k => congrFun h k]
  · rw [h1]
    have h3 := Submodule.mem_map_of_mem (f := g)
      (Submodule.subset_span (Set.mem_range_self (f := v) i))
    rwa [hg0, Submodule.mem_bot] at h3

/-- Points `x t` can be chosen one after the other, with conditions that depend on the points that
were chosen before, such that the matrix of the values `φ k (x t)` is invertible. -/
theorem exists_points_det_ne_zero {φ : κ → X → L} (Q : (n : ℕ) → (Fin n → X) → X → Prop)
    (h : ∀ n (x : Fin n → X) (c : κ → L), c ≠ 0 → ∃ y, Q n x y ∧ ∑ k, c k * φ k y ≠ 0)
    (E : κ ≃ Fin (Fintype.card κ)) :
    ∃ x : κ → X, (∀ t, Q (E t) (fun i => x (E.symm ⟨i, i.2.trans (E t).2⟩)) (x t)) ∧
      (Matrix.of fun k t => φ k (x t)).det ≠ 0 := by
  have key : ∀ n ≤ Fintype.card κ, ∃ x : Fin n → X,
      (∀ i : Fin n, Q i (fun j => x ⟨j, j.2.trans i.2⟩) (x i)) ∧
        LinearIndependent L fun (i : Fin n) k => φ k (x i) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, hx, hli⟩ := ih (by omega)
      obtain ⟨c, hc, hcx⟩ := exists_orthogonal (L := L) (by omega) fun i k => φ k (x i)
      obtain ⟨y, hy, hcy⟩ := h n x c hc
      refine ⟨Fin.snoc x y, fun i => ?_, ?_⟩
      · have h1 (j : Fin n) : (Fin.snoc x y : Fin (n + 1) → X) j.castSucc = x j :=
          Fin.snoc_castSucc (α := fun _ => X) y x j
        induction i using Fin.lastCases with
        | last =>
          change Q n (fun j : Fin n => (Fin.snoc x y : Fin (n + 1) → X) j.castSucc) _
          simp only [h1, Fin.snoc_last]
          exact hy
        | cast i =>
          change Q i (fun j : Fin i => (Fin.snoc x y : Fin (n + 1) → X)
            (⟨j, j.2.trans i.2⟩ : Fin n).castSucc) ((Fin.snoc x y : Fin (n + 1) → X) i.castSucc)
          simp only [h1]
          exact hx i
      · have h1 : (fun (i : Fin (n + 1)) k => φ k (Fin.snoc (α := fun _ => X) x y i)) =
            Fin.snoc (fun (i : Fin n) k => φ k (x i)) fun k => φ k y := by
          funext i
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simp
        rw [h1, linearIndependent_finSnoc]
        refine ⟨hli, fun h2 => hcy ?_⟩
        have h3 : ∀ w ∈ Submodule.span L (Set.range fun (i : Fin n) k => φ k (x i)),
            ∑ k, c k * w k = 0 := by
          intro w hw
          induction hw using Submodule.span_induction with
          | mem w hw =>
            obtain ⟨i, rfl⟩ := hw
            exact hcx i
          | zero => simp
          | add v w _ _ hv hw => simp [mul_add, Finset.sum_add_distrib, hv, hw]
          | smul a w _ hw =>
            simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hw,
              mul_zero]
        exact h3 _ h2
  obtain ⟨x, hx, hli⟩ := key _ le_rfl
  refine ⟨fun t => x (E t), fun t => ?_, ?_⟩
  · simpa using hx (E t)
  · have h5 : LinearIndependent L (Matrix.of fun k t => φ k (x (E t))).col :=
      hli.comp E E.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_col_iff_isUnit.1 h5)).ne_zero

/-- Linearly independent vectors can be completed by values of a family of vectors `φ x` to a basis.
The points `x` are chosen one after the other, with conditions that depend on the points that were
chosen before. -/
theorem exists_points_linearIndependent {h : Type*} [Fintype h] {v : h → κ → L}
    (hv : LinearIndependent L v) {φ : X → κ → L} (Q : (n : ℕ) → (Fin n → X) → X → Prop)
    (H : ∀ n (x : Fin n → X) (c : κ → L), c ≠ 0 → ∃ y, Q n x y ∧ ∑ k, c k * φ y k ≠ 0) {m : ℕ}
    (hm : Fintype.card h + m ≤ Fintype.card κ) :
    ∃ x : Fin m → X, (∀ i : Fin m, Q i (fun j => x ⟨j, j.2.trans i.2⟩) (x i)) ∧
      LinearIndependent L (Sum.elim v fun i => φ (x i)) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, by
      refine linearIndependent_sum.2 ⟨by simpa using hv, linearIndependent_empty_type, ?_⟩
      simp⟩
  | succ n ih =>
    obtain ⟨x, hx, hli⟩ := ih (by omega)
    let E := Fintype.equivFin (h ⊕ Fin n)
    obtain ⟨c, hc, hcx⟩ := exists_orthogonal (L := L) (κ := κ) (n := Fintype.card (h ⊕ Fin n))
      (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
      fun i => Sum.elim v (fun i => φ (x i)) (E.symm i)
    obtain ⟨y, hy, hcy⟩ := H n x c hc
    have h1 (j : Fin n) : (Fin.snoc x y : Fin (n + 1) → X) j.castSucc = x j :=
      Fin.snoc_castSucc (α := fun _ => X) y x j
    have h2 : (Fin.snoc x y : Fin (n + 1) → X) (Fin.last n) = y :=
      Fin.snoc_last (α := fun _ => X) y x
    refine ⟨Fin.snoc x y, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        change Q n (fun j : Fin n => (Fin.snoc x y : Fin (n + 1) → X) j.castSucc) _
        simp only [h1, h2]
        exact hy
      | cast i =>
        change Q i (fun j : Fin i => (Fin.snoc x y : Fin (n + 1) → X)
          (⟨j, j.2.trans i.2⟩ : Fin n).castSucc) ((Fin.snoc x y : Fin (n + 1) → X) i.castSucc)
        simp only [h1]
        exact hx i
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc] at hg
      simp only [Sum.elim_inl, Sum.elim_inr, h1, h2] at hg
      -- the coefficient of the new vector vanishes
      have h3 : ∀ s, ∑ k, c k * Sum.elim v (fun i => φ (x i)) s k = 0 := fun s => by
        have := hcx (E s)
        rwa [Equiv.symm_apply_apply] at this
      have h4 : g (.inr (Fin.last n)) = 0 := by
        have h5 := congrArg (fun u : κ → L => ∑ k, c k * u k) hg
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero] at h5
        have h6 (a : L) (u : κ → L) : ∑ k, c k * (a * u k) = a * ∑ k, c k * u k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        have h7 : ∑ k, ∑ i, c k * (g (.inl i) * v i k) = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun i _ => by
            rw [h6]
            exact mul_eq_zero_of_right _ (h3 (.inl i))
        have h8 : ∑ k, ∑ i : Fin n, c k * (g (.inr i.castSucc) * φ (x i) k) = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun i _ => by
            rw [h6]
            exact mul_eq_zero_of_right _ (h3 (.inr i))
        rw [h7, h8, zero_add, zero_add, h6] at h5
        exact (mul_eq_zero.1 h5).resolve_right hcy
      rw [h4, zero_smul, add_zero] at hg
      have h5 := Fintype.linearIndependent_iff.1 hli
        (Sum.elim (fun i => g (.inl i)) fun i => g (.inr i.castSucc)) (by
          rw [Fintype.sum_sum_type]
          simpa using hg)
      rintro (i | i)
      · exact h5 (.inl i)
      · induction i using Fin.lastCases with
        | last => exact h4
        | cast i => exact h5 (.inr i)

end P0160
