module

public import Formalized.P0046.StrictLimits
public import Formalized.P0046.RowPattern
public import Formalized.P0046.Selection
import Formalized.Common.Supersimple

/-!
# Types over sets and over models of singular size

Let `T` be an NTP₂ theory, and let `μ` be a singular cardinal such that the size of `T` is less than
the cofinality of `μ`. We work in a monster model of `T`.

* `FirstOrder.Language.Theory.IsNTP2.exists_subset_not_typeDivides`: for every type over a set `A`
  of size `μ` there is a subset `B` of `A` of size less than `μ` such that the type does not divide
  over `B`.
* `FirstOrder.Language.Theory.IsNTP2.exists_le_not_typeForks`: for every type over a model `M` of
  size `μ` there is an elementary submodel `N` of `M` of size less than `μ` such that the type does
  not fork over `N`.

They answer the two parts of Question 5.2 in I. Kaplan and P. Simon, *Some NIP-like phenomena in
NTP₂*, Münster Lectures in Mathematics 5, EMS Press, 2026, 171–191 (arXiv:1707.05087).

The proof of the first theorem is as follows. If the statement is false, then there is one formula
`φ(x; y)` and one number `k` such that for every subset `B` of `A` of size less than `μ` some
formula `φ(x; b)` in the type `k`-divides over `B`. By the selection lemma there are arbitrarily
many tuples `b₀, …, bᵣ₋₁` such that the formulas `φ(x; bᵢ)` belong to the type and each of them
`k`-divides over the other tuples. This is not possible in an NTP₂ theory.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ μ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ]

/-- The number of formulas `φ(x; y)`, for a given finite tuple `x`, together with a number `k`, is
less than the cofinality of `μ` if the size of the language is. -/
theorem lift_mk_formula_prod_nat_lt (hμ₀ : ℵ₀ < μ.ord.cof)
    (hL : lift.{w} L.card < lift.{max u v} μ.ord.cof) (n : ℕ) :
    lift.{w} #((Σ m : ℕ, L.Formula (Fin n ⊕ Fin m)) × ℕ) < lift.{max u v} μ.ord.cof := by
  refine (lift_le.2 (mk_formula_prod_nat_le L n)).trans_lt ?_
  rw [lift_max, lift_aleph0]
  exact max_lt (aleph0_lt_lift.2 hμ₀) hL

include κ

/-- **Types over sets of singular size.** Let `𝕄` be a monster model of the NTP₂ theory `T`, and let
`μ` be a singular cardinal such that the size of `T` is less than the cofinality of `μ`. Let `A` be
a small set of size at most `μ`, and let `a` be a finite tuple. Then there is a subset `B` of `A` of
size less than `μ` such that the type of `a` over `A` does not divide over `B`. -/
theorem Theory.IsNTP2.exists_subset_not_typeDivides (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    (hμ : μ.IsSingular) (hμ₀ : ℵ₀ < μ.ord.cof) (hL : lift.{w} L.card < lift.{max u v} μ.ord.cof)
    {A : Set 𝕄} [SmallerThan κ A] (hA : #A ≤ μ) {n : ℕ} (a : Fin n → 𝕄) :
    ∃ B ⊆ A, #B < μ ∧ ¬ L.TypeDivides a A B := by
  classical
  by_contra! H
  -- one formula and one number for all small sets
  obtain ⟨⟨⟨m, φ⟩, k⟩, hφ⟩ := exists_forall_of_lt_cof_ord (A := A) hμ.aleph0_le
    (lift_mk_formula_prod_nat_lt hμ₀ hL n)
    (P := fun p B => ∃ b : Fin p.1.1 → A, p.1.2.Realize (Sum.elim a fun i => (b i : 𝕄)) ∧
      p.1.2.DividesWith p.2 (fun i => (b i : 𝕄)) ((↑) '' B))
    (fun p B B' hB ⟨b, hb, hd⟩ => ⟨b, hb, hd.mono (image_mono hB)⟩) fun B hB => by
      have : SmallerThan κ ((↑) '' B : Set 𝕄) := .of_subset (Subtype.coe_image_subset A B)
      obtain ⟨m, φ, b, hb, ha, hd⟩ := H ((↑) '' B) (Subtype.coe_image_subset A B)
        (mk_image_le.trans_lt hB)
      obtain ⟨k, hk⟩ := Formula.divides_iff_exists_dividesWith.1 hd
      exact ⟨⟨⟨m, φ⟩, k⟩, fun i => ⟨b i, hb i⟩, ha, hk⟩
  -- select formulas that divide over the parameters of the other formulas
  obtain ⟨r, hr⟩ := hT.exists_forall_not_dividesWith (𝕄 := 𝕄) (κ := κ) φ k
  let F := {b : Fin m → A // φ.Realize (Sum.elim a fun i => (b i : 𝕄))}
  have hF : #F ≤ μ := by
    refine (mk_subtype_le _).trans ?_
    rw [mk_pi, prod_const, mk_fin, lift_uzero, lift_natCast]
    exact (power_le_power_right hA).trans (power_nat_le hμ.aleph0_le)
  obtain ⟨f, hf⟩ := hμ.exists_forall_erase_mem hF
    (D := fun b => {B : Set A | φ.DividesWith k (fun i => (b.1 i : 𝕄)) ((↑) '' B)})
    (fun b B hB B' hB' => Formula.DividesWith.mono hB (image_mono hB')) (fun B hB => by
      obtain ⟨b, hb, hd⟩ := hφ B hB
      exact ⟨⟨b, hb⟩, hd⟩)
    (fun H => ⋃ b ∈ H, range b.1) (fun H => by
      refine (Set.Countable.le_aleph0 ?_).trans hμ₀.le
      exact H.countable_toSet.biUnion fun b _ => countable_range _) r
  obtain ⟨i, hi⟩ := hr (fun i j => ((f i).1 j : 𝕄)) ⟨a, fun i => (f i).2⟩
  refine hi (Formula.DividesWith.mono (hf i) ?_)
  rintro _ ⟨j, hj, l, rfl⟩
  exact ⟨(f j).1 l, mem_biUnion (Finset.mem_image_of_mem f (Finset.mem_erase.2
    ⟨hj, Finset.mem_univ j⟩)) ⟨l, rfl⟩, rfl⟩

/-- **Types over models of singular size.** Let `𝕄` be a monster model of the NTP₂ theory `T`, and
let `μ` be a singular cardinal such that the size of `T` is less than the cofinality of `μ`. Let `M`
be a small elementary substructure of size at most `μ`, and let `a` be a finite tuple. Then there is
an elementary substructure `N ≼ M` of size less than `μ` such that the type of `a` over `M` does not
fork over `N`. -/
theorem Theory.IsNTP2.exists_le_not_typeForks (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    (hμ : μ.IsSingular) (hμ₀ : ℵ₀ < μ.ord.cof) (hL : lift.{w} L.card < lift.{max u v} μ.ord.cof)
    (M : L.ElementarySubstructure 𝕄) [SmallerThan κ (M : Set 𝕄)] (hM : #M ≤ μ) {n : ℕ}
    (a : Fin n → 𝕄) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧ ¬ L.TypeForks a M N := by
  obtain ⟨B, hBM, hB, hdiv⟩ := hT.exists_subset_not_typeDivides hμ hμ₀ hL (A := M) hM a
  obtain ⟨ν, hν, hLν⟩ := lt_lift_iff.1 hL
  obtain ⟨N, hNM, hBN, hN⟩ := M.exists_le_of_card_le hBM (ν := max ℵ₀ (max ν #B))
    (le_max_left _ _) (hLν ▸ lift_le.2 (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_right _ _))
  refine ⟨N, hNM, hN.trans_lt (max_lt (hμ₀.trans hμ.cof_ord_lt)
    (max_lt (hν.trans hμ.cof_ord_lt) hB)), ?_⟩
  -- a type that does not divide over `B` does not divide over `N`, and so it does not fork
  rintro ⟨m, φ, b, hb, ha, hf⟩
  have : SmallerThan κ (N : Set 𝕄) := .of_subset (SetLike.coe_subset_coe.2 hNM)
  have : IsModelSet L (N : Set 𝕄) := ⟨N, rfl⟩
  exact hdiv ⟨m, φ, b, hb, ha, (hf.divides hT).mono hBN⟩

end FirstOrder.Language
