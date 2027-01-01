module

public import Formalized.P0103.Counting
public import Formalized.P0103.Structure
import Formalized.Common.ElementarilyEquivalentTuples
import Formalized.Common.NTP2
import Formalized.P0103.Compactness
import Formalized.P0103.Example
import Formalized.P0103.Helly

/-!
# The number of partial types in the example

Let `φ(x; y)` be the formula `x ∈ D_y (outer r v)` of the example. We show that the formulas
`φ(x; y₁) ∧ … ∧ φ(x; yₜ)` have polynomial bounds for the number of partial types, as in
`FirstOrder.Language.Theory.HasPolynomialBound`. A. Chernikov and C. Jiang (arXiv:2605.18123v1,
Conjecture 9.25) conjecture this for every formula `φ(x; y)` such that no formula
`φ(x; y₁) ∧ … ∧ φ(x; yₜ)` has the tree property of the second kind. So the example does not refute
this conjecture.

* `P0103.card_le_of_isInconsistentFamily`: the bound is `t ℓ (t ℓ + 1)`, where `ℓ` is the number of
  the parameters. It does not depend on the size `k` of the partial types.
* `P0103.hasPolynomialBound_conjCopies_largeFormula`: the same with the notion of the library.

For the proof we may work in the structure of the example. By `P0103.exists_finset_points` there is
a set `X` with at most `t ℓ (t ℓ + 1)` points such that every partial type in the family is realized
by a point in `X`. One point cannot realize two members of the family.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0103

variable {V : Type} [DecidableEq V] {r : V → V → Prop}

/-- For finitely many elements `c i` of the structure there are at most `ℓ (ℓ + 1)` elements, where
`ℓ` is the number of the indices, such that every set of formulas `φ(x; c i)` that has a solution is
realized by one of them. -/
theorem exists_finset_realize (hr : NoShortCycles r) {I : Type*} [Fintype I] [Nonempty I]
    (c : I → Carrier r) : ∃ X : Finset (Carrier r),
      X.card ≤ Fintype.card I * (Fintype.card I + 1) ∧ ∀ E : Finset I,
        (∃ x, ∀ i ∈ E, Large x (c i)) → ∃ x ∈ X, ∀ i ∈ E, Large x (c i) := by
  classical
  rcases isEmpty_or_nonempty (Par r) with h | ⟨⟨y₀⟩⟩
  · refine ⟨{point 1}, ?_, fun E ⟨x, hx⟩ => ⟨point 1, Finset.mem_singleton_self _, fun i hi => ?_⟩⟩
    · rw [Finset.card_singleton]
      exact Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)
    · obtain ⟨-, y, -⟩ := (hx i hi).exists_eq
      exact isEmptyElim y
  · let y (i : I) : Par r := Sum.elim (fun _ => y₀) id (c i)
    obtain ⟨X, hX, h⟩ := exists_finset_points hr y
    refine ⟨X.image point, Finset.card_image_le.trans hX, fun E ⟨x, hx⟩ => ?_⟩
    have hc {i} (hi : i ∈ E) : c i = param (y i) := by
      obtain ⟨-, z, -, hz, -⟩ := (hx i hi).exists_eq
      have : y i = z := by simp only [y, hz, Sum.elim_inr, id]
      rw [this, hz]
    have hx' (i) (hi : i ∈ E) : Large x (param (y i)) := hc hi ▸ hx i hi
    obtain ⟨x', hx', h'⟩ := h E (by
      rcases x with x | x
      exacts [⟨x, hx'⟩, ⟨1, fun i hi => (hx' i hi).elim⟩])
    exact ⟨point x', Finset.mem_image_of_mem _ hx', fun i hi => by
      rw [hc hi]
      exact h' i hi⟩

/-- **The number of partial types in the example.** Let `ψ` be the formula
`φ(x; y₁) ∧ … ∧ φ(x; yₜ)` with `t ≥ 1`. In every model of the theory of the example the families of
pairwise `1`-inconsistent consistent sets of formulas `ψ(x; a)`, where `a` belongs to a set with
`ℓ ≥ 1` elements, have at most `t ℓ (t ℓ + 1)` members. -/
theorem card_le_of_isInconsistentFamily (hr : NoShortCycles r) {ι : Type} [Fintype ι] [Nonempty ι]
    {k : ℕ} {M : Type} [lang.Structure M] [Nonempty M] [M ⊨ lang.completeTheory (Carrier r)]
    {A : Finset (ι × Fin 1 → M)} (hA : A.Nonempty) {Q : Finset (Finset (ι × Fin 1 → M))}
    (hQ : (largeFormula.conjCopies ι).IsInconsistentFamily k A Q) :
    Q.card ≤ Fintype.card ι * A.card * (Fintype.card ι * A.card + 1) := by
  classical
  have : Nonempty A := hA.to_subtype
  -- the entries of the parameters, and elements `d i` of the example with the same properties
  let ψ (E : Finset (ι × A)) : lang.Formula ((ι × A) × Fin 1) :=
    (largeFormula.commonSolution E).relabel fun q => (q.1.1, q.2)
  have hψ {M : Type} [lang.Structure M] (E) (c : (ι × A) × Fin 1 → M) : (ψ E).Realize c ↔
      ∃ x : Fin 1 → M, ∀ i ∈ E, largeFormula.Realize (Sum.elim x fun l => c (i, l)) := by
    refine Formula.realize_relabel.trans (Formula.realize_commonSolution.trans
      (exists_congr fun x => ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩))
  obtain ⟨d, hd⟩ := ((completeTheory.isComplete lang (Carrier r)).elementarilyEquivalent
    (Carrier r) M).exists_forall_realize_iff ψ fun p => p.1.2.1 (p.1.1, p.2)
  obtain ⟨X, hX, h⟩ := exists_finset_realize hr fun i : ι × A => d (i, 0)
  rw [Fintype.card_prod, Fintype.card_coe] at hX
  -- every member `q` of the family is realized by an element `f q` of `X`
  have hf (q : Finset (ι × Fin 1 → M)) (hq : q ∈ Q) :
      ∃ x ∈ X, ∀ i : ι × A, i.2.1 ∈ q → Large x (d (i, 0)) := by
    obtain ⟨x, hx⟩ := hQ.consistent q hq
    obtain ⟨x', hx'⟩ := (hψ {i | i.2.1 ∈ q} d).1 ((hd _).2 ((hψ _ _).2 ⟨x, fun i hi =>
      Formula.realize_conjCopies.1 (hx _ (Finset.mem_filter.1 hi).2) i.1⟩))
    obtain ⟨x'', hX'', h''⟩ := h {i | i.2.1 ∈ q} ⟨x' 0, fun i hi =>
      realize_largeFormula.1 (hx' i hi)⟩
    exact ⟨x'', hX'', fun i hi => h'' i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
  choose! f hfX hf using hf
  refine (Finset.card_le_card_of_injOn f hfX fun q hq q' hq' hqq' => ?_).trans hX
  by_contra hne
  obtain ⟨b, hb, b', hb', hbb'⟩ := hQ.inconsistent q hq q' hq' hne
  -- the same element realizes `ψ(x; b)` and `ψ(x; b')`
  let E : Finset (ι × A) := {i | i.2.1 = b ∨ i.2.1 = b'}
  obtain ⟨x, hx⟩ := (hψ E _).1 ((hd E).1 ((hψ E d).2 ⟨fun _ => f q, fun i hi => by
    refine realize_largeFormula.2 ?_
    rcases (Finset.mem_filter.1 hi).2 with h | h
    · exact hf q hq i (h ▸ hb)
    · rw [hqq']
      exact hf q' hq' i (h ▸ hb')⟩))
  refine hbb' ⟨x, Formula.realize_conjCopies.2 fun s => ?_,
    Formula.realize_conjCopies.2 fun s => ?_⟩
  · exact hx (s, ⟨b, hQ.subset q hq hb⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl rfl⟩)
  · exact hx (s, ⟨b', hQ.subset q' hq' hb'⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr rfl⟩)

/-- **The example has polynomial bounds** for the number of partial types, for the formula
`φ(x; y)` and for all formulas `φ(x; y₁) ∧ … ∧ φ(x; yₜ)`. -/
theorem hasPolynomialBound_conjCopies_largeFormula (hr : NoShortCycles r) (ι : Type) [Finite ι] :
    (lang.completeTheory (Carrier r)).HasPolynomialBound (largeFormula.conjCopies ι) := by
  classical
  cases nonempty_fintype ι
  refine ⟨2, fun k => ⟨Fintype.card ι * (Fintype.card ι + 1) + 1, fun M _ _ _ A Q hA hQ => ?_⟩⟩
  have hA' : 1 ≤ A.card := Finset.card_pos.2 hA
  rcases isEmpty_or_nonempty ι with h | h
  · -- the empty conjunction is true for all elements
    have h₁ : Q.card ≤ 1 := Finset.card_le_one.2 fun q hq q' hq' => by
      by_contra hne
      obtain ⟨b, -, b', -, hbb'⟩ := hQ.inconsistent q hq q' hq' hne
      exact hbb' ⟨fun _ => Classical.arbitrary M,
        Formula.realize_conjCopies.2 fun s => isEmptyElim s,
        Formula.realize_conjCopies.2 fun s => isEmptyElim s⟩
    exact h₁.trans (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hA'))
  · refine (card_le_of_isInconsistentFamily hr hA hQ).trans ?_
    calc Fintype.card ι * A.card * (Fintype.card ι * A.card + 1)
        ≤ Fintype.card ι * A.card * (Fintype.card ι * A.card + A.card) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hA' _)
      _ = Fintype.card ι * (Fintype.card ι + 1) * A.card ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

end P0103
