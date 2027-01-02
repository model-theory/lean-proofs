module

public import Formalized.P0160.MainEstimate.SmallVectors

/-!
# Copies of copies

Let `σ j`, for `j < n`, give copies of a finite set `P` of positions, and let `σ' i`, for `i < n'`,
give copies of the union of these copies. The compositions give `n' * n` copies of `P`, in the
lexicographic order (`P0160.System.isCopies_compShift`), and the tensor product of the copies of a
matrix `Y` is, up to a renumbering of the words, the tensor product of the copies of the tensor
product of the copies `σ j` of `Y` (`P0160.System.exists_vector_compShift`).
-/

@[expose] public section

open P0102 Matrix

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {b : ℚ} {P : Finset ℚ} {n n' : ℕ}

/-- The composition of two families of shifts. -/
def compShift (σ : Fin n → ℚ ↪o ℚ) (σ' : Fin n' → ℚ ↪o ℚ) : Fin (n' * n) → ℚ ↪o ℚ :=
  fun k => (σ (finProdFinEquiv.symm k).2).trans (σ' (finProdFinEquiv.symm k).1)

theorem compShift_apply (σ : Fin n → ℚ ↪o ℚ) (σ' : Fin n' → ℚ ↪o ℚ) (i : Fin n') (j : Fin n) :
    compShift σ σ' (finProdFinEquiv (i, j)) = (σ j).trans (σ' i) := by
  rw [compShift, Equiv.symm_apply_apply]

theorem isCopies_compShift {σ : Fin n → ℚ ↪o ℚ} {σ' : Fin n' → ℚ ↪o ℚ} (hσ : IsCopies b P σ)
    (hσ' : IsCopies b (copiesOf P σ) σ') : IsCopies b P (compShift σ σ') where
  fix k x hx := by
    change σ' _ (σ _ x) = x
    rw [hσ.fix _ x hx, hσ'.fix _ x hx]
  lt k k' hkk' p hp q hq := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k'
    rw [compShift_apply, compShift_apply]
    change σ' i (σ j p) < σ' i' (σ j' q)
    have hmem (j : Fin n) {p : ℚ} (hp : p ∈ P) : σ j p ∈ copiesOf P σ :=
      Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_map_of_mem _ hp⟩
    have h1 : (j : ℕ) + n * i < j' + n * i' := hkk'
    rcases lt_trichotomy i i' with h | rfl | h
    · exact hσ'.lt i i' h _ (hmem j hp) _ (hmem j' hq)
    · exact (σ' i).strictMono (hσ.lt j j' (Fin.lt_def.2 (by omega)) p hp q hq)
    · exfalso
      have h2 : (i' : ℕ) + 1 ≤ i := h
      have h3 := Nat.mul_le_mul_left n h2
      have h4 := j'.2
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega

theorem copiesOf_compShift (σ : Fin n → ℚ ↪o ℚ) (σ' : Fin n' → ℚ ↪o ℚ) :
    copiesOf P (compShift σ σ') = copiesOf (copiesOf P σ) σ' := by
  ext x
  simp only [copiesOf, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [compShift_apply]
    exact ⟨i, σ j p, ⟨j, p, hp, rfl⟩, rfl⟩
  · rintro ⟨i, _, ⟨j, p, hp, rfl⟩, rfl⟩
    exact ⟨finProdFinEquiv (i, j), p, hp, by rw [compShift_apply]; rfl⟩

/-- **The renumbering of the words.** -/
theorem exists_vector_compShift {ι κ : Type} [Fintype κ] (Y : Matrix ι κ S.L)
    (σ : Fin n → ℚ ↪o ℚ) (σ' : Fin n' → ℚ ↪o ℚ) (y : (Fin n' → Fin n → κ) → S.L) :
    ∃ x : (Fin (n' * n) → κ) → S.L, (y ≠ 0 → x ≠ 0) ∧
      (∀ E : Subfield S.L, (∀ i, y i ∈ E) → ∀ i, x i ∈ E) ∧ ∀ v : S.L → ℝ,
        wnorm v (tpow (S.copyMatrix Y (compShift σ σ')))
          (S.copyWeight (fun _ _ => 0) (compShift σ σ')) x =
            ⨆ s, v ((tpow (S.copyMatrix (tpow (S.copyMatrix Y σ)) σ') *ᵥ y) s) := by
  let W (α : Type) : (Fin (n' * n) → α) ≃ (Fin n' → Fin n → α) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans (Equiv.curry _ _ _)
  have hW {α : Type} (s : Fin (n' * n) → α) (i j) : W α s i j = s (finProdFinEquiv (i, j)) := rfl
  refine ⟨fun i => y (W κ i), fun hy => ?_, fun E hE i => hE _, fun v => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine Function.ne_iff.2 ⟨(W κ).symm i, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hi
  · refine (W ι).iSup_congr fun s => ?_
    simp only [copyWeight, Finset.sum_const_zero, Real.exp_zero, mul_one]
    congr 1
    refine ((W κ).sum_comp _).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    change tpow (S.copyMatrix (tpow (S.copyMatrix Y σ)) σ') (W ι s) (W κ i) =
      tpow (S.copyMatrix Y (compShift σ σ')) s i
    rw [tpow_apply, tpow_apply, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i' _ => ?_
    change S.shift (σ' i') (tpow (S.copyMatrix Y σ) (W ι s i') (W κ i i')) = _
    rw [tpow_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hW, hW]
    change S.shift (σ' i') (S.shift (σ j) _) = S.shift (compShift σ σ' (finProdFinEquiv (i', j))) _
    rw [S.shift_shift, compShift_apply]

end P0160.System
