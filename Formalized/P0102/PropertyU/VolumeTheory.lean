module

public import Formalized.P0102.PropertyU.Statement

/-!
# Volume theories

Let `K` be a globally valued field, `R` a finitely generated `K`-algebra without zero divisors,
`ℓ` a global height on its field of fractions that extends the height of `K`, `B` a nonzero tuple
of elements of `R` and `g ≠ 0` an element of `R`.

A *volume theory* (`P0102.VolumeTheory`) is the interface between the two halves of the proof of
property (U) with a constant. It consists of a set of metrics with three numbers for every metric
`A`: its height `ℓ(A)`, its volume (in the paper the arithmetic self-intersection number `A^N`,
here the upper limit of the Plücker heights of the spaces of sections of the multiples of `A`)
and its degree `D_A`. It has two main properties.

* `reembed`: a metric can be replaced by metrics whose volume and height are almost those of
  `A - c` for a constant `c` of height `s` (Lemma 5.7 of the paper).
* `move`: a metric can be moved in the direction of `B`, and the volume of the new metric is at
  least a multiple of the height of `B` at a suitable point over `K`. In the paper this place is
  taken by Proposition 4.7 and the positivity of the arithmetic intersection numbers, and the
  inequality has the term `- vol A` on the right side. Here this term is left out. The price is a
  constant in property (U), which is removed at the end.
-/

@[expose] public section

universe w

namespace P0102

open GVFHeight

variable {e : ℝ} {K : Type w} [Field K]

/-- The data and the properties of the volumes of metrics that the proof of property (U) uses,
for one height `ℓ`, one tuple `B` and one element `g`. -/
structure VolumeTheory (H : GVFHeight e K) (R : Type w) [CommRing R] [IsDomain R] [Algebra K R]
    (ℓ : GVFHeight e (FractionRing R)) {n : ℕ} (B : Fin n → R) (g : R) where
  /-- The metrics: the embedding metrics below a fixed one. -/
  Metric : Type w
  /-- The dimension plus one. -/
  N : ℕ
  one_le_N : 1 ≤ N
  /-- The height `ℓ(A)` of a metric. -/
  ht : Metric → ℝ
  /-- The volume of a metric. -/
  vol : Metric → ℝ
  /-- The degree `D_A` of a metric. -/
  deg : Metric → ℝ
  ht_nonneg : ∀ A, 0 ≤ ht A
  deg_pos : ∀ A, 0 < deg A
  deg_bounded : ∃ D, ∀ A, deg A ≤ D
  exists_vol_pos : ∃ A, 0 < vol A
  /-- Re-embedding (Lemma 5.7 of the paper). -/
  reembed : ∀ (A : Metric) (s : ℝ), 0 ≤ s → 0 < vol A - N * s * deg A → ∀ δ : ℝ, 0 < δ →
    ∃ P : Metric, vol A - N * s * deg A - δ ≤ vol P ∧ ht P ≤ ht A - s + δ
  /-- Moving in the direction of `B`: the metric `A' = (A + t B) / (1 + t)` and a point `φ`. -/
  move : ∀ (A : Metric) (t : ℚ), 0 < t → ∀ δ : ℝ, 0 < δ → ∃ (A' : Metric) (φ : R →ₐ[K] K),
    (1 + t) * ht A' = ht A + t * ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) ∧
    φ g ≠ 0 ∧ (∃ i, φ (B i) ≠ 0) ∧
    N * t * deg A * H.height (fun i => φ (B i)) ≤ (1 + t) ^ N * vol A' + δ

end P0102
