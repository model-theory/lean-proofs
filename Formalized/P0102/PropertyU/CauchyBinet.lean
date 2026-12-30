module

public import Formalized.P0102.V4.Plucker

/-!
# The height of the minors of a product

Let `Y` be a matrix with `r` independent columns over a globally valued field, and `Θ` a matrix
that can be multiplied with `Y` from the left. Suppose that every row of `Θ` is a short list of
entries of a fixed tuple `w`: the row is a sum of at most `c` vectors, each of which has one entry
of `w` at one place and zeros elsewhere. Then every row of `Θ * Y` is a sum of at most `c` rows of
`Y`, each multiplied by an entry of `w`. The determinant is linear in every row. So a minor of
`Θ * Y` with the rows `g 0, …, g (r-1)` is a sum of at most `∏ t, c (g t)` terms, each a product
of `r` entries of `w` and a minor of `Y`. Hence the height of a family of such minors is at most
`r h(w) + h(Y) + ρ log C`, where `C` bounds the numbers of terms. No absolute value is used.

* `P0102.IsListRow w c v`: the vector `v` is a sum of at most `c` vectors with one entry from `w`.
* `P0102.minors_mul_eq_sum`: the expansion of a minor of `Θ * Y` as a sum over the choices of one
  summand in every row.
* `P0102.GVFHeight.height_minors_mul_le`: the bound.
-/

@[expose] public section

universe w

namespace P0102

open Classical in
/-- The vector `v` is a sum of at most `c` vectors, each with an entry of the tuple `w` at one
place and zeros elsewhere. The list `L` gives the places and the indices of the entries. -/
def IsListRow {K : Type*} [AddCommMonoid K] {ι τ : Type*} (w : τ → K) (c : ℕ) (v : ι → K) : Prop :=
  ∃ L : List (ι × τ), L.length ≤ c ∧
    ∀ i, v i = ((L.filter fun p => p.1 = i).map fun p => w p.2).sum

/-- A short list as a sum over a finite index set: `v` is the sum of `n ≤ c` vectors, of which the
`k`-th has the entry `w (u k)` at the place `f k` and zeros elsewhere. -/
theorem IsListRow.exists_sum_single {K : Type*} [AddCommMonoid K] {ι τ : Type*} [DecidableEq ι]
    {w : τ → K} {c : ℕ} {v : ι → K} (h : IsListRow w c v) :
    ∃ n ≤ c, ∃ (f : Fin n → ι) (u : Fin n → τ), v = ∑ k, Pi.single (f k) (w (u k)) := by
  obtain ⟨L, hL, hv⟩ := h
  refine ⟨L.length, hL, fun k => L[k].1, fun k => L[k].2, funext fun i => ?_⟩
  rw [Finset.sum_apply, hv i]
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem L fun p => (Pi.single p.1 (w p.2) : ι → K) i).symm
  simp only [Pi.single_apply, eq_comm (a := i), List.sum_map_ite, List.map_const',
    List.sum_replicate, smul_zero, add_zero]
  congr!

/-- Suppose that the row `g t` of `Θ` is the sum over `k` of the vectors with the entry `a t k` at
the place `f t k` and zeros elsewhere. Then the minor of `Θ * Y` with the rows `g 0, …, g (r - 1)`
is a sum over all choices of one `k t` for every `t`: the product of the entries `a t (k t)` times
the minor of `Y` with the rows `f t (k t)`. -/
theorem minors_mul_eq_sum {K : Type*} [CommRing K] {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (Θ : Matrix ρ ι K) (Y : Matrix ι (Fin r) K) (g : Fin r → ρ) {n : Fin r → ℕ}
    (f : ∀ t, Fin (n t) → ι) (a : ∀ t, Fin (n t) → K)
    (h : ∀ t, Θ (g t) = ∑ k, Pi.single (f t k) (a t k)) :
    minors (Θ * Y) g = ∑ k : ∀ t, Fin (n t), (∏ t, a t (k t)) * minors Y fun t => f t (k t) := by
  have hrows : ((Θ * Y).submatrix g id : Matrix (Fin r) (Fin r) K) =
      fun t => ∑ k, a t k • Y (f t k) := by
    funext t
    change (Θ * Y) (g t) = _
    rw [Matrix.mul_apply_eq_vecMul, h, Matrix.sum_vecMul]
    exact Finset.sum_congr rfl fun k _ => Matrix.single_vecMul _ _ _
  have hsum := (Matrix.detRowAlternating (R := K) (n := Fin r)).toMultilinearMap.map_sum
    fun t k => a t k • (Y (f t k) : Fin r → K)
  simp only [AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ] at hsum
  rw [minors, hrows]
  exact hsum

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The height of a family of minors of a product `Θ * Y`, if the rows of `Θ` are short lists of
entries of a tuple `w`: at most `r h(w) + h(Y) + ρ log C`, where the minor with the rows
`g x 0, …, g x (r - 1)` is a sum of at most `C` terms. -/
theorem height_minors_mul_le {ι τ ρ σ : Type*} [Fintype ι] [Finite τ] [Finite ρ] [Finite σ]
    {w : τ → K} (hw : w ≠ 0) {r : ℕ} (Θ : Matrix ρ ι K) (c : ρ → ℕ)
    (hΘ : ∀ i, IsListRow w (c i) (Θ i)) (Y : Matrix ι (Fin r) K)
    (hY : LinearIndependent K Y.col) (g : σ → Fin r → ρ) (C : ℕ)
    (hC : ∀ x, ∏ t, c (g x t) ≤ C) :
    H.height (fun x => minors (Θ * Y) (g x)) ≤
      r * H.height w + H.plucker Y + H.rho * Real.log C := by
  classical
  choose n hn f u hv using fun i => (hΘ i).exists_sum_single
  have hw' : (fun q : Fin r → τ => ∏ t, w (q t)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    exact Function.ne_iff.2 ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => hi⟩
  -- every term of the expansion is an entry of the tuple of the products `(∏ t, w (q t)) * minor`
  rw [← H.height_prod_pi hw, plucker, ← H.height_prod hw' (minors_ne_zero hY)]
  refine H.height_le_of_forall_sum_rho fun x =>
    ⟨(Finset.univ : Finset (∀ t, Fin (n (g x t)))).toList.map fun k =>
      (∏ t, w (u (g x t) (k t))) * minors Y fun t => f (g x t) (k t), ?_, fun a ha => ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_le_prod fun t _ => hn (g x t)).trans (hC x)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    exact .inr ⟨(fun t => u (g x t) (k t), fun t => f (g x t) (k t)), .inl rfl⟩
  · rw [Finset.sum_map_toList]
    exact minors_mul_eq_sum Θ Y (g x) (fun t => f (g x t)) (fun t k => w (u (g x t) k))
      fun t => hv (g x t)

end GVFHeight

end P0102
