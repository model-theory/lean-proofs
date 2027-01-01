module

public import Formalized.P0147.Large
public import Formalized.P0147.Literal
public import Mathlib.Analysis.Polynomial.Basic

/-!
# P0147: proper sample compression schemes

Let `C` be a nonempty class of functions from a set `X` to `{0, 1}`, of VC-dimension at most `d`. A
*labelled sample compression scheme* for `C` replaces each finite sample that some member of `C`
realizes by a small labelled subsample and a little extra information, from which a function on `X`
that agrees with the sample can be reconstructed. If the subsamples have at most `k` points and the
extra information ranges over a finite set `I`, then the *total size* of the scheme is
`k + log₂ |I|`. The scheme is *proper* if the reconstructed function always belongs to `C`.

A. Chernikov, *Proper sample compression schemes for VC classes* (2026),
https://arxiv.org/abs/2611.40502, proves that all these classes have proper schemes of total size
`2 ^ O(d)` (Theorem 1.2). Problem 3.16 there asks whether the total size can be bounded by a
polynomial in `d`, or even by `O(d)`.

The answer to both questions is no. This is a theorem of S. Hanneke and A. Shaeiri, *Proper sample
compression requires exponential size* (2026), https://arxiv.org/abs/2612.44200: for some constant
`c > 0` and every large `d` there is a countable class of VC-dimension `d` for which every proper
scheme has `k ≥ 2 ^ (c d)`, however large the finite set `I` is.

## The notions in Lean

The definitions are in `Formalized.P0147.Defs`; they follow the definitions above literally.

* A class is a set `C : Set (X → Bool)`. `P0147.vcDim C` is its VC-dimension, a natural number or
  `∞`. For finite families of finite sets this is the VC-dimension of Mathlib.
* A labelled sample is a finite set of pairs in `X × Bool`. `P0147.Scheme C k I` is the type of the
  labelled sample compression schemes for `C` with subsamples of at most `k` points and with extra
  information in `I`. `P0147.Scheme.IsProper` and `P0147.Scheme.totalSize` are defined as above.
* `P0147.SizeSuffices d t` says that the total size `t` is enough for all nonempty classes of
  VC-dimension at most `d`: each of them has a proper scheme of total size at most `t`.

Chernikov defines a sample as a pair of a finite set and of a function from it to `{0, 1}`, and the
maps of a scheme only for realizable samples (Definition 1.1). The file `Formalized.P0147.Literal`
contains this definition, and a proof that the same classes have proper schemes, with the same `k`
and the same `I` (`P0147.Literal.exists_isProper_iff`).

The set `X` belongs to an arbitrary universe. In `P0147.SizeSuffices` the finite set `I` belongs to
the lowest universe, which is no restriction. In the lower bounds for `k` it belongs to an arbitrary
universe.

## Main results

* `P0147.answer`: there is no polynomial `q` such that the total size `q(d)` is enough for all
  classes of VC-dimension at most `d`, for all `d`, and there is no function `b` with `b(d) = O(d)`
  such that the total size `b(d)` is enough.
* `P0147.two_pow_le_of_sizeSuffices`: if the total size `t` is enough for all classes of
  VC-dimension at most `d`, then `t ≥ 2 ^ (c d)`, for some constant `c > 0` and all large `d`. This
  is the lower bound in Corollary 2 of Hanneke and Shaeiri.
* `P0147.main`: the theorem of Hanneke and Shaeiri for the schemes of the question.
* `P0147.exists_countable_class` and `P0147.exists_finite_class`: parts (i) and (ii) of Theorem 1 of
  Hanneke and Shaeiri, in the strong form that they state. The points that are kept may form a
  sequence, in which points may be repeated. The scheme needs to be correct only for the samples
  with all labels `0` that agree with exactly one member of the class. In part (i) the class is
  countable and does not depend on `I`. In part (ii) the set `X` is finite, and the class depends on
  a bound for the number of elements of `I`. This is necessary, because every finite class has a
  proper scheme with `k = 0` and with the class itself as the set `I`
  (`P0147.Scheme.exists_isProper_zero`).

The proof gives `c = 1 / 100`. Theorem 1.2 of Chernikov, the upper bound, is not proved here.

## The proof

The proof follows the one of Hanneke and Shaeiri, with some simplifications.

* `Formalized.P0147.Names`: names and displays of tests, and Lemma 3 of the source.
* `Formalized.P0147.Patterns`: the counting argument of Lemma 6, as a statement on finite sets.
* `Formalized.P0147.Stage`: the construction of finite classes in rounds, and Lemma 4. After every
  round there are random lists of tests. One concept, the target, passes all tests in the list, and
  every other concept is rejected by exactly one of them.
* `Formalized.P0147.Guess`: Lemma 5, the target is hard to guess from few tests.
* `Formalized.P0147.Round`: Lemma 6, one round adds few patterns.
* `Formalized.P0147.Class`: the union of the finite classes with a cube, its VC-dimension, and the
  lower bound for proper schemes.
* `Formalized.P0147.Large`: the numbers for large `d`.

There are the following differences from the source.

* The tests of a stage form one finite set `X` for all slots, and the indices and the letters of the
  names are elements of `X` itself. For this, `X` gets an arbitrary group structure and an arbitrary
  linear order.
* The source chooses, for every test, a random path on the condition that the marked index is the
  first one whose colour is this test. Here one random seed gives such a path for every test: the
  second sequence is shifted by the test. So all random choices are uniform choices from products of
  finite sets, and all probabilities are replaced by numbers of elements.
* The letters of the words are not indexed by sets of names but by triples of an outcome, a choice
  of seeds and a set of at most `k` slots, each of which gives a set of names.
* In the counting argument, the names are divided into classes by their position with respect to
  finitely many paths. The source counts segments. Here the class of a name is determined by one of
  the paths and by the numbers of elements of four sets that depend monotonically on the index of
  the name. Hoeffding's inequality is replaced by a sum of powers of two.
* The numbers are different: the patterns are counted on `60 ν` tests for `2 ^ ν` rounds.
-/

@[expose] public section

open Filter Asymptotics

universe u v

namespace P0147

/-! ### The theorem of Hanneke and Shaeiri -/

/-- **Theorem 1 (i) of Hanneke and Shaeiri.** For some `c > 0` and every large `d`, there is a
countable class `C` of VC-dimension `d` on a countable set with the following property. Let the map
`κ` replace samples by sequences of at most `k` of their labelled points and by elements of a finite
set `I`, and let the map `ρ` reconstruct members of `C` from these data. If this is correct for all
samples with all labels `0` that agree with exactly one member of `C`, then `k ≥ 2 ^ (c d)`. -/
theorem exists_countable_class : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (X : Type u) (_ : Countable X) (C : Set (X → Bool)), C.Countable ∧ vcDim C = d ∧
      ∀ (k : ℕ) (I : Type v) [Finite I] (κ : Finset (X × Bool) → List (X × Bool) × I)
        (ρ : List (X × Bool) → I → X → Bool),
        (∀ S, (∀ p ∈ S, p.2 = false) → (∃! f, f ∈ C ∧ Agrees f S) → CompressesProperly C k κ ρ S) →
          (2 : ℝ) ^ (c * d) ≤ k := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  filter_upwards [eventually_exists_stages.{u, v}] with d ⟨k, L, hk, h⟩
  obtain ⟨h1, h2⟩ := h (ι := ℕ) id
  refine ⟨_, inferInstance, _, Set.countable_range _, h1, fun K I _ κ ρ hκ => ?_⟩
  have h3 := h2 (L * Nat.card I + 1) I (Nat.lt_succ_self _) K κ ρ hκ
  exact hk.trans (by exact_mod_cast h3)

/-- **Theorem 1 (ii) of Hanneke and Shaeiri.** The same for classes on finite sets. Here the class
may depend on a bound `M` for the number of elements of `I`. -/
theorem exists_finite_class : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ M : ℕ,
    ∃ (X : Type u) (_ : Finite X) (C : Set (X → Bool)), vcDim C = d ∧
      ∀ (k : ℕ) (I : Type v) [Finite I] (κ : Finset (X × Bool) → List (X × Bool) × I)
        (ρ : List (X × Bool) → I → X → Bool), Nat.card I ≤ M →
        (∀ S, (∀ p ∈ S, p.2 = false) → (∃! f, f ∈ C ∧ Agrees f S) → CompressesProperly C k κ ρ S) →
          (2 : ℝ) ^ (c * d) ≤ k := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  filter_upwards [eventually_exists_stages.{u, v}] with d ⟨k, L, hk, h⟩ M
  obtain ⟨h1, h2⟩ := h (ι := Unit) fun _ => L * M + 1
  refine ⟨_, inferInstance, _, h1, fun K I _ κ ρ hM hκ => ?_⟩
  have h3 := h2 PUnit.unit I (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hM)) K κ ρ hκ
  exact hk.trans (by exact_mod_cast h3)

/-! ### The answer to the question -/

/-- **Proper compression needs exponential size** (Hanneke and Shaeiri). For some `c > 0` and every
large `d`, there is a countable class of VC-dimension `d` on a countable set such that every proper
labelled sample compression scheme for it has `k ≥ 2 ^ (c d)`, for every finite set `I` of extra
information. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (X : Type u) (_ : Countable X) (C : Set (X → Bool)), C.Countable ∧ C.Nonempty ∧
      vcDim C = d ∧ ∀ (k : ℕ) (I : Type v) [Finite I] (σ : Scheme C k I), σ.IsProper →
        (2 : ℝ) ^ (c * d) ≤ k := by
  classical
  obtain ⟨c, hc, h⟩ := exists_countable_class.{u, v}
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with d ⟨X, hX, C, hC, hd, h⟩ hd1
  refine ⟨X, hX, C, hC, ?_, hd, fun k I _ σ hσ => ?_⟩
  · refine Set.ne_empty_iff_nonempty.1 ?_
    rintro rfl
    have : vcDim (∅ : Set (X → Bool)) ≤ (0 : ℕ) := vcDim_le_iff.2 fun B hB => by
      obtain ⟨c, hc, -⟩ := hB fun _ => false
      exact absurd hc (Set.notMem_empty c)
    rw [hd] at this
    have : d ≤ 0 := by exact_mod_cast this
    omega
  · refine h k I (fun S => ((σ.compress S).1.toList, (σ.compress S).2))
      (fun l i => σ.reconstruct l.toFinset i) fun S _ ⟨c, hc, _⟩ => ?_
    have hS : Realizable C S := ⟨c, hc⟩
    refine ⟨fun p hp => σ.compress_subset S hS (Finset.mem_toList.1 hp), ?_, ?_, ?_⟩
    · rw [Finset.length_toList]; exact σ.card_compress_le S hS
    · simpa only [Finset.toList_toFinset] using hσ S hS
    · simpa only [Finset.toList_toFinset] using σ.agrees S hS

/-- **The total size has to be exponential.** For some `c > 0` and every large `d`, a total size
that is enough for all nonempty classes of VC-dimension at most `d` is at least `2 ^ (c d)`. -/
theorem two_pow_le_of_sizeSuffices : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ t : ℝ,
    SizeSuffices.{u} d t → (2 : ℝ) ^ (c * d) ≤ t := by
  obtain ⟨c, hc, h⟩ := main.{u, 0}
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with d ⟨X, _, C, _, hne, hd, h1⟩ t ht
  obtain ⟨k, I, _, σ, hσ, hsize⟩ := ht X C hne hd.le
  have h2 := h1 k I σ hσ
  have h3 : Nonempty I := ⟨(σ.compress ∅).2⟩
  have h4 : 0 ≤ Real.logb 2 (Fintype.card I) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  unfold Scheme.totalSize at hsize
  linarith

/-- **The answer to the question.** There is no polynomial `q` such that, for all `d`, every
nonempty class of VC-dimension at most `d` has a proper labelled sample compression scheme of total
size at most `q(d)`. Nor is there a function `b` with `b(d) = O(d)` and this property. -/
theorem answer :
    (¬ ∃ q : Polynomial ℝ, ∀ d : ℕ, SizeSuffices.{u} d (q.eval (d : ℝ))) ∧
      ¬ ∃ b : ℕ → ℝ, b =O[atTop] (fun d => (d : ℝ)) ∧ ∀ d, SizeSuffices.{u} d (b d) := by
  obtain ⟨c, hc, h⟩ := two_pow_le_of_sizeSuffices.{u}
  -- powers of `d` grow more slowly than `2 ^ (c d)`
  have h1 : ∀ n : ℕ, (fun d : ℕ => (d : ℝ) ^ n) =o[atTop] fun d : ℕ => (2 : ℝ) ^ (c * d) :=
    fun n => by
      simp only [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      exact isLittleO_pow_const_const_pow_of_one_lt n (Real.one_lt_rpow (by norm_num) hc)
  have key : ∀ b : ℕ → ℝ, (b =o[atTop] fun d : ℕ => (2 : ℝ) ^ (c * d)) →
      ¬ ∀ d, SizeSuffices.{u} d (b d) := fun b hb H => by
    obtain ⟨d, h2, h3⟩ := (h.and (hb.def (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have h4 : (0 : ℝ) < 2 ^ (c * d) := by positivity
    rw [Real.norm_of_nonneg h4.le] at h3
    linarith [h2 _ (H d), (le_abs_self (b d)).trans h3]
  constructor
  · rintro ⟨q, hq⟩
    refine key _ (IsBigO.trans_isLittleO ?_ (h1 q.natDegree)) hq
    have h2 := (Polynomial.isBigO_atTop_of_degree_le q (Polynomial.X ^ q.natDegree)
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_le_natDegree)).comp_tendsto
        tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h2
  · rintro ⟨b, hb, hb'⟩
    exact key b (hb.trans_isLittleO (by simpa using h1 1)) hb'

end P0147
