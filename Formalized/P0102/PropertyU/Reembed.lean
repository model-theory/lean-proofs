module

public import Formalized.P0102.PropertyU.Tuples
public import Formalized.P0102.PropertyU.Statement
public import Formalized.P0102.PropertyU.Degree
public import Formalized.P0102.PropertyU.Dimension
public import Formalized.P0102.PropertyU.Reembed.Assembly
public import Formalized.P0102.PropertyU.Reembed.Choice

/-!
# Re-embedding

Let `K` be an algebraically closed globally valued field with an element of positive height and
with condition (S), `R` a finitely generated `K`-algebra without zero divisors, `F` its field of
fractions, of transcendence degree `d`, `N = d + 1`, and `ℓ` a global height on `F` that extends
the height of `K`.

* `P0102.reembed`: Lemma 5.7 of the paper on P0102, in terms of arithmetic Hilbert functions. Let
  `a` be an embedding tuple, `s ≥ 0`, and let `v₀` be a number such that
  `v₀ ≤ N! h_a(n) / n ^ N` for infinitely many `n` (so `v₀` is a lower bound for the volume of
  `a`). If `v₀ - N s Deg a > 0`, then for every `δ > 0` there are an embedding tuple `p` and
  `k ≥ 1` such that `p` is below `a ^ ⊗k`, the volume of `p` is at least
  `(v₀ - N s Deg a - δ) k ^ N` in the same sense, and `ℓ(p) / k ≤ ℓ(a) - s + δ`.

In the paper the metric of `p`, divided by `k`, is the metric `A - c` for a constant `c` of
height `s`, made semipositive again: its volume is almost the one of `A - c`, and its height is
almost `ℓ(A) - s`.

The proof has the six steps of the proof of Lemma 5.7, but it uses heights of tuples only: no
absolute values, no norms of sections and no Hilbert-Samuel formula. The weight of a section,
which is a linear form `c` on the space of the families `(φ(m))_m` (`m` the monomials of degree
`n`, `φ` the linear forms on the sections), is the difference of the Plücker heights of this
space and of the kernel of `c` (`Reembed/Compound.lean`). A basis of sections whose weights add
up to the arithmetic Hilbert function comes from condition (S) for the matrix of the adjugates,
the scalars from balancing (`Reembed/Weights.lean`), the bound for the height of the new tuple
from Cramer's rule (`Reembed/Cramer.lean`), the lower bound for its arithmetic Hilbert function
from a projection to coordinates (`Reembed/Diagonal.lean`) and from a count of dimensions with a
valuation ring (`Reembed/Valued.lean`, `Reembed/Flag.lean`, `Reembed/Powers.lean`). The tuple for
one degree `n` is `P0102.Reembed.exists_tuple` (`Reembed/Assembly.lean`), and the degree is chosen
by `P0102.Reembed.exists_degree` (`Reembed/Choice.lean`). The countability of `K` is not used.
-/

@[expose] public noncomputable section

open Filter

universe w

namespace P0102

/-- Re-embedding (Lemma 5.7 of the paper): a tuple whose volume is at least `v₀` can be replaced
by tuples whose volume and height are almost those of the metric minus a constant of height
`s`. -/
theorem reembed {e : ℝ} {K : Type w} [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K)
    (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) (R : Type w) [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
    (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
    {ι : Type*} [Finite ι] {a : ι → FractionRing R} (ha : IsEmb K a) {s : ℝ} (hs : 0 ≤ s)
    {v₀ : ℝ}
    (hv : ∃ᶠ n : ℕ in atTop, v₀ ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
      (n : ℝ) ^ (dimF K (FractionRing R) + 1))
    (h : 0 < v₀ - (dimF K (FractionRing R) + 1 : ℕ) * s * Deg K a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (p : Fin m → FractionRing R) (k : ℕ), 0 < k ∧ IsEmb K p ∧
      Below K p (tpow a k) ∧
      (∃ᶠ n : ℕ in atTop,
        (v₀ - (dimF K (FractionRing R) + 1 : ℕ) * s * Deg K a - δ) *
            (k : ℝ) ^ (dimF K (FractionRing R) + 1) ≤
          (dimF K (FractionRing R) + 1).factorial * secHeight H p n /
            (n : ℝ) ^ (dimF K (FractionRing R) + 1)) ∧
      ℓ.height p / k ≤ ℓ.height a - s + δ := by
  obtain ⟨C, hC, hstep⟩ := Reembed.exists_tuple H hpos hS R ℓ hℓ ha
  have hF := trdeg_fractionRing_lt_aleph0 K R
  obtain ⟨n, -, h1, h2, h3⟩ := Reembed.exists_degree (d := dimF K (FractionRing R))
    (t := dimF K (FractionRing R) + 1) (h := fun n => secHeight H a n)
    (r := fun n => (secRank K a n : ℝ)) (fun n => secHeight_nonneg H a n)
    (fun n => Nat.cast_nonneg _) (D := Deg K a) (fun ε hε => eventually_secRank_le hF a hε) hv hs
    h hδ hC (ℓ.height a)
  obtain ⟨m, p, hemb, hbelow, hht, hfreq⟩ := hstep n (n * s) (by positivity) h1
  refine ⟨m, p, n + (dimF K (FractionRing R) + 1), by omega, hemb, hbelow, ?_, ?_⟩
  · refine hfreq.mono fun l hl => ?_
    refine h2.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  · exact (div_le_div_of_nonneg_right hht (Nat.cast_nonneg _)).trans h3

end P0102
