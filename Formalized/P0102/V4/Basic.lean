module

public import Formalized.P0102.HeightDensity
public import Formalized.P0102.AlgebraicClosure
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Plücker heights, defects and the conditions of the linear criterion

Let `K` be a globally valued field with the height `h`. This file contains the definitions that
the linear criterion for existential closedness and the axioms of the model companion use.

* `P0102.GVFHeight.rho`: the number `ρ = ht 2 / log 2`, the weight of the Archimedean absolute
  values.
* `P0102.minors Y` and `P0102.GVFHeight.plucker Y`: for a matrix `Y` with `r` columns, the tuple of
  all minors of size `r` and its height. If the columns of `Y` are linearly independent, this is the
  Plücker height of the column space of `Y`. The tuple is indexed by all maps from `Fin r` to the
  set of the rows. So every minor occurs with all orders of its rows, and there are zeros for the
  maps that are not injective. This does not change the height.
* `P0102.GVFHeight.colSum Y`: the sum of the heights of the columns of `Y`.
* `P0102.GVFHeight.DefectLE r c`: every subspace of dimension `r` of a space `K ^ m` has, for every
  `ε > 0`, a basis whose heights have a sum of at most the Plücker height of the subspace plus
  `c + ε`. For `c ≥ 0` this says that the defect `Δ_r(K)` is at most `c`. The bases of the column
  space of `Y` are the tuples of the columns of the matrices `Y * C` with invertible `C`.
* `P0102.GVFHeight.HasS`: condition (S), that is, `Δ_r(K) ≤ C r log (r + 1)` for all `r ≥ 1`, with
  a constant `C`.
* `P0102.GVFHeight.SlowGrowth`: for every `κ > 0` there are arbitrarily large `r` with
  `Δ_r(K) ≤ r ^ (1 + κ)`.
* `P0102.GVFHeight.SatB r n`: the bound `ρ r log r` for the subspaces of dimension `r` of
  `K ^ (r + n)` on which the first `r` coordinates are independent. For `r = 2 ^ k` this is the
  condition `(B_{k, r + n})` of the paper, because `ρ r log r = k r ht 2`.
* `P0102.GVFHeight.LinearEC`: a system of linear equations over `K` with a nonzero right side has
  no solutions in an extension that are smaller than all solutions in `K`.
* `P0102.GVFHeight.PropertyU`: property (U). For every tuple `z` in an extension of `K`, every
  tuple `B` of polynomials that is not zero at `z`, and every polynomial `g` with `g(z) ≠ 0` there
  is a point `x` of the locus of `z` over `K`, with coordinates in `K`, such that `g(x) ≠ 0`,
  `B(x) ≠ 0` and `h(B(x)) < h(B(z)) + ε`. The paper states this for a projective variety `X`, a
  height on its function field and an open subset. The locus of `z` is an affine open part of `X`,
  the function field is `K(z)`, and the sets `g ≠ 0` form a basis of the open subsets. So property
  (U) of the paper implies the one here.
-/

@[expose] public section

open FirstOrder GaugedLogic MvPolynomial

universe w w'

namespace P0102

/-- The tuple of all minors of size `r` of a matrix with `r` columns, indexed by the maps from
`Fin r` to the set of the rows. -/
def minors {K : Type*} [CommRing K] {ι : Type*} {r : ℕ} (Y : Matrix ι (Fin r) K) :
    (Fin r → ι) → K :=
  fun f => (Y.submatrix f id).det

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The number `ρ = ht 2 / log 2`. -/
noncomputable def rho : ℝ := H.ht 2 / Real.log 2

/-- The number `ρ` is not negative. -/
theorem rho_nonneg : 0 ≤ H.rho :=
  div_nonneg (H.ht_nonneg 2) (Real.log_nonneg one_le_two)

/-- The number `ρ` does not change in an extension. -/
theorem rho_eq_of_ringHom {L : Type w'} [Field L] {H' : GVFHeight e L} {f : K →+* L}
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) : H'.rho = H.rho := by
  have h : H'.ht (f 2) = H.ht 2 := (H.toEmb H' f hf).gauge_apply (2 : K)
  rw [rho, rho, ← h, map_ofNat]

/-- The height of the tuple of all minors of size `r` of a matrix with `r` columns. -/
noncomputable def plucker {ι : Type*} [Finite ι] {r : ℕ} (Y : Matrix ι (Fin r) K) : ℝ :=
  H.height (minors Y)

/-- The sum of the heights of the columns of a matrix. -/
noncomputable def colSum {ι : Type*} [Finite ι] {r : ℕ} (Y : Matrix ι (Fin r) K) : ℝ :=
  ∑ j, H.height fun i => Y i j

/-- The defect of `K` in rank `r` is at most `c`: every subspace of dimension `r` has bases whose
heights have a sum that is arbitrarily close to the Plücker height plus `c`, or smaller. -/
def DefectLE (r : ℕ) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (Y : Matrix (Fin m) (Fin r) K), LinearIndependent K Y.col → ∀ ε : ℝ, 0 < ε →
    ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧ H.colSum (Y * C) ≤ H.plucker Y + c + ε

variable {H} in
/-- A bound for the defect remains true for larger numbers. -/
theorem DefectLE.mono {r : ℕ} {c c' : ℝ} (h : H.DefectLE r c) (hc : c ≤ c') : H.DefectLE r c' :=
  fun m Y hY ε hε => (h m Y hY ε hε).imp fun _ hC => ⟨hC.1, hC.2.trans (by linarith)⟩

/-- Condition (S): the defects are at most `C r log (r + 1)`, with a constant `C`. -/
def HasS : Prop :=
  ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → H.DefectLE r (C * r * Real.log (r + 1))

/-- The defects have slow growth: for every `κ > 0` there are arbitrarily large `r` such that the
defect in rank `r` is at most `r ^ (1 + κ)`. -/
def SlowGrowth : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ r₀ : ℕ, ∃ r : ℕ, r₀ ≤ r ∧ H.DefectLE r ((r : ℝ) ^ (1 + κ))

/-- The bound `ρ r log r` for the column spaces of the matrices with the identity matrix of size
`r` above an arbitrary matrix with `n` rows. -/
def SatB (r n : ℕ) : Prop :=
  ∀ (B : Matrix (Fin n) (Fin r) K) (ε : ℝ), 0 < ε → ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧
    H.colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C) ≤
      H.plucker (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) + H.rho * r * Real.log r + ε

/-- For the extension `f : K → L`: every solution in `L` of a system of linear equations over `K`
with a nonzero right side is approximated from above, in its height, by solutions in `K`. -/
def LinearEC {L : Type w'} [Field L] (H' : GVFHeight e L) (f : K →+* L) : Prop :=
  ∀ (p n : ℕ) (D : Matrix (Fin p) (Fin n) K) (b : Fin p → K), b ≠ 0 → ∀ x : Fin n → L,
    (D.map f).mulVec x = f ∘ b → ∀ ε : ℝ, 0 < ε →
      ∃ y : Fin n → K, D.mulVec y = b ∧ H.height y < H'.height x + ε

/-- Property (U): the height of one tuple of polynomials at a point of an extension is approximated
from above by its heights at the points over `K` of the locus of this point, outside any given
hypersurface. -/
def PropertyU : Prop :=
  ∀ (L : Type w) [Field L] (H' : GVFHeight e L) (f : K →+* L),
    (∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) →
    ∀ (q n : ℕ) (z : Fin q → L) (B : Fin n → MvPolynomial (Fin q) K) (g : MvPolynomial (Fin q) K)
      (ε : ℝ), 0 < ε → g.eval₂ f z ≠ 0 → (∃ i, (B i).eval₂ f z ≠ 0) →
      ∃ x : Fin q → K, (∀ p : MvPolynomial (Fin q) K, p.eval₂ f z = 0 → p.eval x = 0) ∧
        g.eval x ≠ 0 ∧ (∃ i, (B i).eval x ≠ 0) ∧
          H.height (fun i => (B i).eval x) < H'.height (fun i => (B i).eval₂ f z) + ε

end GVFHeight

end P0102
