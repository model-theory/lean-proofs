module

public import Formalized.P0017.Equivalence
public import Formalized.P0017.Groups
public import Formalized.P0017.KSigma
import Formalized.P0017.Loops
import Formalized.P0017.Product
import Formalized.P0017.Reduction
import Formalized.P0017.Shear

/-!
# Quasi-isometry of finitely generated groups is a universal `K_σ` equivalence relation

An equivalence relation on a Polish space is `K_σ` if it is a union of countably many compact sets
of pairs. S. Thomas proved that quasi-isometry of finitely generated groups is such a relation, and
conjectured that it is a universal one: every `K_σ` equivalence relation on a Polish space is Borel
reducible to it (*On the complexity of the quasi-isometry and virtual isomorphism problems for
finitely generated groups*, Groups Geom. Dyn. 2 (2008), 281-307, Theorem 3.2 and Conjecture 1.9).
The conjecture is a theorem of M. Lupini, *Quasi-isometry of finitely generated groups is universal
among `K_σ` equivalence relations*, Zenodo (2026), https://zenodo.org/records/24614278, Theorem A
and Corollary B. Theorem A there is about the product of the sets `{0, …, i}` and the relation that
the difference of two points is bounded, which is a universal `K_σ` equivalence relation.

The proof here is a different one. Let `f` be a sequence of natural numbers with `f j ≤ j + 1`, and
let `G f` be the group with the generators `a, b, p, q, t` and the relations

* `t` commutes with `a`, `p` and `q`,
* `b` commutes with `e j * b * (e j)⁻¹` for all `j`, where `e j = u j * t ^ (L j * f j)`.

The numbers `L j` grow fast, and `u j` is a product of three conjugates of `a ^ L j` by words in `p`
and `q`, which are different for all the factors of all `u j` (`Formalized/P0017/Groups.lean`).

* If `f - g` is bounded, then `G f` and `G g` are bi-Lipschitz equivalent: replace every letter `a`
  by `a * t ^ m`, where the bounded number `m` depends on the position in such a way that the three
  factors of `u j` together contribute `t ^ (L j * (g j - f j))` (`Formalized/P0017/Shear.lean`).
* If `G f` and `G g` are quasi-isometric, then `g` is bounded on every set of indices on which `f`
  is bounded: the relation with the number `j` is a loop that is not filled by shorter loops, and
  its length is `L j * (1 + f j)` up to a constant factor (`Formalized/P0017/Loops.lean`). This is
  the idea of the taut loops of B. H. Bowditch, *Continuously many quasiisometry classes of
  2-generator groups*, Comment. Math. Helv. 73 (1998), 232-236. Thomas used taut loops in the same
  way for connected 4-regular graphs (Theorem 4.6 of the paper above).
* Every `K_σ` equivalence relation gives sequences `f x` such that `f x - f y` is bounded for
  equivalent `x` and `y`, and for other `x` and `y` there is an infinite set of indices on which
  `f x` is bounded and `f y` is not (`Formalized/P0017/Reduction.lean`, after C. Rosendal). For the
  relation of bounded difference on the product of the sets `{0, …, i}` the sequences are explicit:
  `f x j = 1 + |x i - c|` if `j` codes the pair `(i, c)` (`Formalized/P0017/Product.lean`).

## Main results

* `P0017.isSigmaCompact_quasiIsometry`: quasi-isometry is a `K_σ` relation.
* `P0017.answer`: every `K_σ` equivalence relation on a Polish space is Borel reducible to it.
* `P0017.exists_continuous_reduction`: a continuous map from the product of the sets `{0, …, i}`
  into the space of groups with five marked generators, such that the images of two points are
  quasi-isometric if and only if their difference is bounded, and bi-Lipschitz equivalent in this
  case.
-/

public section

open Set

namespace P0017

/-- Quasi-isometry of finitely generated groups is a `K_σ` equivalence relation. -/
theorem isSigmaCompact_quasiIsometry :
    IsSigmaCompact {p : MarkedGroup × MarkedGroup | quasiIsometry p.1 p.2} :=
  isSigmaCompact_quasiIsometric

/-- Whether a word is trivial in the group of a sequence depends on finitely many terms. -/
theorem exists_mem_ofFin_iff (w : FreeGroup ℕ) : ∃ (J : ℕ) (T : Set (Fin J → ℕ)), ∀ f : ℕ → ℕ,
    w ∈ (MarkedGroup.ofFin (Relators.N f)).ker ↔ (fun j : Fin J => f j) ∈ T := by
  obtain ⟨J, hJ⟩ := Relators.mem_N_iff_of_agree (toFin 5 w)
  refine ⟨J, {v | ∃ g : ℕ → ℕ, (∀ j : Fin J, g j = v j) ∧ toFin 5 w ∈ Relators.N g}, fun f =>
    ⟨fun h => ⟨f, fun _ => rfl, h⟩, ?_⟩⟩
  rintro ⟨g, hg, h⟩
  exact (hJ g f fun j hj => hg ⟨j, hj⟩).1 h

theorem ofFin_mem_withGenerators (f : ℕ → ℕ) :
    MarkedGroup.ofFin (Relators.N f) ∈ MarkedGroup.withGenerators 5 := fun k hk => by
  change toFin 5 (FreeGroup.of k) ∈ Relators.N f
  rw [toFin_of_le hk]
  exact one_mem _

/-- Two sequences give groups that are not quasi-isometric if one of them is bounded and the other
one is not bounded on some infinite set of indices. -/
theorem not_quasiIsometric {f g : ℕ → ℕ} (hf : ∀ j, f j ≤ j + 1) (hg : ∀ j, g j ≤ j + 1) {C : ℕ}
    (h : ∀ M, ∃ j ≥ M, f j ≤ C ∧ M ≤ g j) : ¬ QuasiIsometric (Relators.N f) (Relators.N g) := by
  intro h1
  obtain ⟨C', j₀, h2⟩ := Relators.bounded_of_quasiIsometric hf hg h1 C
  obtain ⟨j, hj, h3, h4⟩ := h (max (C' + 1) j₀)
  have := h2 j ((le_max_right _ _).trans hj) h3
  have := (le_max_left (C' + 1) j₀).trans h4
  omega

/-- **Quasi-isometry of finitely generated groups is a universal `K_σ` equivalence relation.**
Every `K_σ` equivalence relation on a Polish space is Borel reducible to quasi-isometry of finitely
generated groups. Groups with five marked generators suffice. -/
theorem answer {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : IsSigmaCompact {p : X × X | E p.1 p.2}) :
    ∃ F : X → MarkedGroup, Measurable F ∧ (∀ x y, E x y ↔ quasiIsometry (F x) (F y)) ∧
      ∀ x, F x ∈ MarkedGroup.withGenerators 5 := by
  obtain ⟨f, hf, hb, h1, h2⟩ := exists_sequences E hE
  refine ⟨fun x => .ofFin (Relators.N (f x)), MarkedGroup.measurable_iff.2 fun w => ?_,
    fun x y => ?_, fun x => ofFin_mem_withGenerators _⟩
  · obtain ⟨J, T, hT⟩ := exists_mem_ofFin_iff w
    simp only [hT]
    exact (measurable_pi_iff.2 fun j : Fin J => hf j) T.to_countable.measurableSet
  · rw [quasiIsometry_ofFin_iff]
    refine ⟨fun h => ?_, fun h => not_not.1 fun hxy => ?_⟩
    · obtain ⟨D, hD⟩ := h1 x y h
      exact Relators.quasiIsometric_of_bounded hD
    · obtain ⟨C, hC⟩ := h2 x y hxy
      exact not_quasiIsometric (fun j => (hb x j).2) (fun j => (hb y j).2) hC h

/-- **The theorem for the relation of bounded difference.** There is a continuous map from the
product of the sets `{0, …, i}`, `i = 0, 1, 2, …`, into the space of groups with five marked
generators, such that the images of `x` and `y` are quasi-isometric if and only if the difference of
`x` and `y` is bounded. In this case there is also a bi-Lipschitz bijection between the images. -/
theorem exists_continuous_reduction :
    ∃ F : ((i : ℕ) → Fin (i + 1)) → MarkedGroup, Continuous F ∧
      (∀ x, F x ∈ MarkedGroup.withGenerators 5) ∧
      (∀ x y, (∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) ↔ quasiIsometry (F x) (F y)) ∧
      ∀ x y, (∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) →
        BiLipschitzEquivalent (F x).ker (F y).ker := by
  have key : ∀ x y : (i : ℕ) → Fin (i + 1), (∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) →
      BiLipschitzEquivalent (Relators.N (coordSeq x)) (Relators.N (coordSeq y)) := by
    rintro x y ⟨D, hD⟩
    refine Relators.biLipschitzEquivalent_of_bounded (D := D) fun j =>
      ⟨coordSeq_le_add hD j, coordSeq_le_add (fun i => ?_) j⟩
    rw [abs_sub_comm]
    exact hD i
  refine ⟨fun x => .ofFin (Relators.N (coordSeq x)),
    MarkedGroup.continuous_of_isClopen (fun _ => ofFin_mem_withGenerators _) fun w => ?_,
    fun x => ofFin_mem_withGenerators _, fun x y => ?_,
    fun x y h => biLipschitzEquivalent_ofFin_ofFin _ (key x y h)⟩
  · obtain ⟨J, T, hT⟩ := exists_mem_ofFin_iff w
    simp only [hT]
    exact (isClopen_discrete T).preimage
      (continuous_pi fun j : Fin J => continuous_coordSeq (j : ℕ))
  · rw [quasiIsometry_ofFin_iff]
    exact ⟨fun h => (key x y h).quasiIsometric, fun h => not_not.1 fun hxy =>
      not_quasiIsometric (coordSeq_le x) (coordSeq_le y) (exists_coordSeq hxy) h⟩

end P0017
