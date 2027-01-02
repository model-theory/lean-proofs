module

public import Formalized.P0102.V4.Basic
public import Formalized.P0160.System

/-!
# A lower bound for the heights of linear maps, the statement

Let `U` be a globally valued field and `j : D → U` a subfield. Let `Y` be a matrix over `D` with
`m` rows and `r` linearly independent columns, and let `u 1, …, u r` be elements of `U`. The matrix
gives a norm `λ ↦ log (max i, |(Y λ) i|)` on `D ^ r` at every place, and the `u i` give a linear
map `λ ↦ ∑ i, λ i * u i` from `D ^ r` to `U`. By the rule of Cramer the norm of this map at a place
is the difference of two logarithms: of the largest absolute value of the determinants with `r - 1`
rows of `Y` and the row `u`, and of the largest minor of `Y` of size `r`.

`P0160.HasEstimate j H C` says that the height of every such map, for elements `u i` that are
linearly independent over `D`, is at least `- h / r - C * log r`, where `h` is the covolume, which
is here the height of the tuple of the minors of `Y`. This is the inequality in Theorem 7.1 of the
paper on P0160, multiplied by `r = n + 1` and written with heights of tuples only. The constant does
not depend on the number `m` of the rows.

For a field `D` in which all subspaces have small bases the estimate follows from the product
formula. `P0160.System.HasSmallBases` says that the fields of a system have this property.
-/

@[expose] public section

open P0102

universe w w'

namespace P0160

/-- The lower bound for the heights of linear maps over the subfield `D` of `U`, with the constant
`C`: for every matrix `Y` over `D` with `n + 1` linearly independent columns and all elements
`u 0, …, u n` of `U` that are linearly independent over `D`. -/
def HasEstimate {e : ℝ} {D : Type w} {U : Type w'} [Field D] [Field U] (j : D →+* U)
    (H : GVFHeight e U) (C : ℝ) : Prop :=
  ∀ (n m : ℕ) (Y : Matrix (Fin m) (Fin (n + 1)) D) (u : Fin (n + 1) → U),
    LinearIndependent D Y.col → (∀ c : Fin (n + 1) → D, ∑ i, j (c i) * u i = 0 → c = 0) →
      n * H.plucker (Y.map j) ≤
        (n + 1) * H.height (fun s : Fin n → Fin m =>
          (Matrix.of (Fin.cons u fun k i => j (Y (s k) i)) : Matrix (Fin (n + 1)) _ U).det) +
        C * ((n + 1) * Real.log (n + 1))

/-- The fields of a system have small bases: every subspace of dimension `r` has bases whose heights
have a sum of at most the height of the subspace plus `ρ r log r + ε`, where `ρ = ht 2 / log 2`. -/
def System.HasSmallBases {e : ℝ} (S : System.{w} e) : Prop :=
  ∀ (F : Finset ℚ) (r : ℕ), 1 ≤ r →
    (S.H.comap (S.supp F).subtype).DefectLE r (S.H.rho * r * Real.log r)

end P0160
