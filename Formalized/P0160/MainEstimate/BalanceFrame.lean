module

public import Formalized.P0102.HeightDensity
public import Formalized.P0160.MainEstimate.CurveFrame
public import Formalized.P0160.MainEstimate.SmallVectorsBlocks

/-!
# Balancing the heights of the tuples of a frame

Suppose that the field of elements with empty support is algebraically closed and contains an
element of positive height. Its heights are then dense in the nonnegative real numbers. For each
block `i` we can choose `k i` in this field so that the tuples multiplied by `(1, k i)` all have
heights in an interval of arbitrarily small length. We keep the old rows and insert multiples of
them, so the frame still has a left inverse with integral entries.
-/

@[expose] public section

open Matrix P0102

universe w

namespace P0160

variable {e : ℝ} {m : Type*} {r : ℕ}

/-- The tensor product of a tuple with `(1, k)`. -/
def pairWith {L : Type*} [Field L] (x : m → L) (k : L) : m × Fin 2 → L :=
  fun p => x p.1 * ![1, k] p.2

theorem pairWith_ne {L : Type*} [Field L] {x : m → L} (hx : x ≠ 0) (k : L) :
    pairWith x k ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact Function.ne_iff.2 ⟨(j, 0), by simpa [pairWith] using hj⟩

theorem height_pairWith {L : Type w} [Field L] (H : GVFHeight e L)
    [Finite m] {x : m → L} (hx : x ≠ 0) (k : L) :
    H.height (pairWith x k) = H.height x + H.ht k := by
  have h : ![1, k] ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  have hp : ![1, k] = ![k, 1] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> simp
  unfold pairWith
  rw [H.height_prod hx h, hp, H.height_comp_equiv, H.height_pair]

namespace System

variable {S : System.{w} e}

/-- Any nonnegative increment can be approximated from above by the height of an element of
empty support. -/
theorem exists_ht_empty (hS : S.IsClosed) (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c)
    {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) :
    ∃ k ∈ S.supp ∅, u ≤ S.H.ht k ∧ S.H.ht k ≤ u + δ := by
  obtain ⟨c, hc, hc'⟩ := hpos
  have := hS ∅
  let H := S.H.comap (S.supp ∅).subtype
  have h : 0 < H.ht ⟨c, hc⟩ := by
    unfold H
    rwa [GVFHeight.comap_ht]
  obtain ⟨k, hk, hk'⟩ := H.exists_ht_mem_Ioo h hu (lt_add_of_pos_right _ hδ)
  unfold H at hk hk'
  rw [GVFHeight.comap_ht] at hk hk'
  exact ⟨k, k.2, hk.le, hk'.le⟩

/-- The heights of the new tuples lie in an interval of length `δ`. -/
theorem exists_balancing [Finite m] (hS : S.IsClosed)
    (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) {w : Fin r → m → S.L} (hw : ∀ i, w i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : Fin r → S.L) (H : ℝ), (∀ i, k i ∈ S.supp ∅) ∧
      (∀ i, H ≤ S.H.height (pairWith (w i) (k i))) ∧
      (∀ i, S.H.height (pairWith (w i) (k i)) ≤ H + δ) := by
  let H := ⨆ i, S.H.height (w i)
  have h (i) : 0 ≤ H - S.H.height (w i) :=
    sub_nonneg.2 (le_iSup_of_finite (fun j => S.H.height (w j)) i)
  choose k hk hk' using fun i => exists_ht_empty hS hpos (h i) hδ
  refine ⟨k, H, hk, fun i => ?_, fun i => ?_⟩
  · rw [height_pairWith _ (hw i), add_comm]
    exact sub_le_iff_le_add.1 (hk' i).1
  · rw [height_pairWith _ (hw i)]
    linarith [(hk' i).2]

end System

namespace IntegralFrame

section Pair

variable {L : Type*} [Field L] {A : Type*} [CommRing A] [Algebra A L]
  {V : Subfield L} [Fintype m] {Y : Matrix m (Fin r) L} (B : IntegralFrame A V Y)

/-- The frame after enlarging the tuple of each block. -/
def pairRows (k : Fin r → L) : Matrix (Fin r × (m × Fin 2) × m) (Fin r × Fin r) L :=
  Matrix.of fun s i => ![1, k s.1] s.2.1.2 * B.X (s.1, s.2.1.1, s.2.2) i

/-- Keep the columns of the old left inverse and insert zero columns for the new rows. -/
def pairCols : Matrix (Fin r × Fin r) (Fin r × (m × Fin 2) × m) L :=
  Matrix.of fun i s => if s.2.1.2 = 0 then B.Z i (s.1, s.2.1.1, s.2.2) else 0

/-- The old columns act on exactly the old rows. -/
theorem pairCols_mul (k : Fin r → L) : B.pairCols * B.pairRows k = 1 := by
  ext i j
  conv_rhs => rw [← B.Z_mul]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pairCols, pairRows, Matrix.of_apply]
  simp

/-- The change of basis of the columns is the same as before. -/
theorem pairRows_eq (k : Fin r → L) :
    B.pairRows k = HMul.hMul (tupleBlocks (fun i => pairWith (B.w i) (k i)) Y) B.γ := by
  have h : B.X = HMul.hMul (tupleBlocks B.w Y) B.γ := B.X_eq
  ext s i
  rw [pairRows, Matrix.of_apply, h, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : s.1 = j.1
  · simp only [tupleBlocks, Matrix.of_apply, hs, ite_true, pairWith]
    ring
  · simp [tupleBlocks, hs]

theorem pairRows_mem {k : Fin r → L} (hk : ∀ i, k i ∈ V) (s i) :
    B.pairRows k s i ∈ V := by
  refine mul_mem ?_ (B.X_mem _ _)
  have h (i : Fin r) (j : Fin 2) : ![1, k i] j ∈ V := by
    fin_cases j
    · exact one_mem _
    · exact hk i
  exact h _ _

theorem pairCols_mem (i s) : B.pairCols i s ∈ V := by
  unfold pairCols
  rw [Matrix.of_apply]
  split
  · exact B.Z_mem _ _
  · exact zero_mem _

theorem pairRows_integral {k : Fin r → L} (hk : ∀ i, IsIntegral A (k i)) (s i) :
    IsIntegral A (B.pairRows k s i) := by
  have h (i : Fin r) (j : Fin 2) : IsIntegral A (![1, k i] j) := by
    fin_cases j
    · exact isIntegral_one
    · exact hk i
  exact (h _ _).mul (B.X_integral _ _)

theorem pairCols_integral (i s) : IsIntegral A (B.pairCols i s) := by
  unfold pairCols
  rw [Matrix.of_apply]
  split
  · exact B.Z_integral _ _
  · exact isIntegral_zero

end Pair

open P0160.System

variable {S : System.{w} e} [Countable S.L] {R : S.H.Repr} {a b : ℚ} {P : Finset ℚ}
  {F V E : Subfield S.L} {t : S.L} {C : ℝ} [Fintype m] {Y : Matrix m (Fin r) S.L}

/-- **Reduction to matrices with an integral left inverse.** Pass to balanced blocks and
recover the original matrix, at the cost of doubling the constant. -/
theorem hasSmall (B : IntegralFrame (Algebra.adjoin F {t}) V Y) (hS : S.IsClosed)
    (ha : a < 0) (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) (hE : E ≤ S.sector a b {0})
    (hF : S.supp ∅ ≤ F) (hFV : F ≤ V) (hVE : V ≤ E ⊔ S.sector a b P) (hr : 0 < r)
    (hdet : ∃ f, (Y.submatrix f id).det ≠ 0)
    (h : ∀ (X : Matrix (Fin r × (m × Fin 2) × m) (Fin r × Fin r) S.L)
           (Z : Matrix (Fin r × Fin r) (Fin r × (m × Fin 2) × m) S.L),
      Z * X = 1 → (∀ s i, X s i ∈ V) → (∀ i s, Z i s ∈ V) →
      (∀ s i, IsIntegral (Algebra.adjoin F {t}) (X s i)) →
      (∀ i s, IsIntegral (Algebra.adjoin F {t}) (Z i s)) →
      HasSmall R a b E P C X fun _ _ => 0) :
    HasSmall R a b E P (2 * C) Y fun _ _ => 0 := by
  have := Fin.pos_iff_nonempty.1 hr
  refine HasSmall.of_tupleBlocks (α := m × Fin 2) hdet fun δ hδ => ?_
  obtain ⟨k, H, hk, hL, hU⟩ := exists_balancing hS hpos B.w_ne hδ
  have hw (i) := pairWith_ne (B.w_ne i) (k i)
  refine ⟨_, H, hw, hL, hU, ?_⟩
  have hi (i) : IsIntegral (Algebra.adjoin F {t}) (k i) := by
    let u : F := ⟨k i, hF (hk i)⟩
    let v : Algebra.adjoin F {t} := ⟨k i, (Algebra.adjoin F {t}).algebraMap_mem u⟩
    exact isIntegral_algebraMap (x := v)
  refine HasSmall.of_mul_right ha hE (exists_minor_tupleBlocks hdet hw)
    (fun _ => IsHeightFn.zero) (fun i j => hVE (B.γ_mem i j)) B.γ_det ?_
  rw [← B.pairRows_eq k]
  exact h _ _ (B.pairCols_mul k) (B.pairRows_mem fun i => hFV (hF (hk i))) B.pairCols_mem
    (B.pairRows_integral hi) B.pairCols_integral

end IntegralFrame

end P0160
