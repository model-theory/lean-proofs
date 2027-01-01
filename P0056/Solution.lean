module

public import Formalized.P0056

/-!
# Ramsey numbers and the Erdős–Hajnal property in NIP structures

The theorems of `P0056.Challenge` with their proofs. The definitions come from
`Formalized.Common.IndependenceProperty` and `Formalized.P0056.Graph`, and the proofs from
`Formalized.P0056` and the files that it imports.
-/

@[expose] public section

universe u v u₁ u₂ w

open FirstOrder Language

namespace P0056

theorem exists_homogeneous_subsequence {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] (hM : (L.completeTheory M).IsNIP) {d m : ℕ}
    (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ c : ℕ, ∀ (n : ℕ) (b : Fin m → M) (N : ℕ), n ^ c ≤ N → ∀ a : Fin N → Fin d → M,
      ∃ s : Fin n ↪o Fin N,
        (∀ i j, i < j → φ.Realize (Sum.elim (Sum.elim (a (s i)) (a (s j))) b)) ∨
          ∀ i j, i < j → ¬ φ.Realize (Sum.elim (Sum.elim (a (s i)) (a (s j))) b) :=
  answer hM φ

theorem erdosHajnal_of_isNIP {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hM : (L.completeTheory M).IsNIP) {d m : ℕ} (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : Fin m → M) (V : Finset (Fin d → M)),
      (∀ x ∈ V, ∀ y ∈ V, φ.Realize (Sum.elim (Sum.elim x y) b) →
        φ.Realize (Sum.elim (Sum.elim y x) b)) →
      ∃ S ⊆ V, (V.card : ℝ) ^ δ ≤ S.card ∧
        ((∀ x ∈ S, ∀ y ∈ S, x ≠ y → φ.Realize (Sum.elim (Sum.elim x y) b)) ∨
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ φ.Realize (Sum.elim (Sum.elim x y) b)) :=
  exists_rpow_card_le_card hM φ

theorem erdosHajnal_of_vcDim_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k : ℕ), vcDim G ≤ k →
      (Fintype.card V : ℝ) ^ (c / max 1 k) ≤ max G.cliqueNum G.indepNum :=
  exists_forall_rpow_le_max_cliqueNum_indepNum

theorem exponent_le_div {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), vcDim G ≤ k →
      (n : ℝ) ^ δ ≤ max G.cliqueNum G.indepNum) : δ ≤ 12 / k :=
  le_div_of_forall_rpow_le hk h

end P0056
