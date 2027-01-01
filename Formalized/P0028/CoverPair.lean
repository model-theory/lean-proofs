module

public import Formalized.Common.EndExtension
public import Formalized.P0028.GenericModel

/-!
# P0028: the countable pair

This file proves Proposition 6.1 of the paper for arithmetic theories, with sequences of `e` entries
in the place of sets with at most `e` elements: there is a countable pair `(A,B)` with the covering
property that has a proper elementary end extension. In the place of the end extension the theorem
states the collection scheme, which follows from it and is all that the next step needs.

Let `K` be a countable model with many automorphisms, and let `K₀` be its submodel. By Baire's
theorem there is a point `x` of the space `P0028.GenericSpace` of generic extensions of `K` that has
all properties of the file `Formalized.P0028.GenericPair`. Let `M` be a model at the point `x`. Then
`A` is the submodel of `M` that consists of the values of the small terms, and `B` is `K₀`. The pair
`(M,K)` is a proper elementary end extension of `(A,B)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language P0028.GenericSpace

namespace P0028

variable {L : Language.{0, 0}} [L.IsOrdered] [Countable (Σ l, L.Functions l)]
  [Countable (Σ l, L.Relations l)] {T : L.Theory} {app : L.Functions 2}

/-- Let `K` be a countable model with an elementary submodel `K₀` as in
`P0028.IsArithmetic.exists_isHomogeneousPair`, and suppose that `K` does not code `S`. There is a
countable model `A` with an elementary submodel `B` such that the pair `(A,B)` has the covering
property and satisfies the collection scheme, and such that `A` does not code `S`. -/
theorem IsArithmetic.exists_isCoverPair (hT : IsArithmetic T app) {K : Type} [L.Structure K]
    [LinearOrder K] [L.OrderedStructure K] [K ⊨ T] [Countable K] {K₀ : L.Substructure K}
    (hK : IsHomogeneousPair K K₀) {S : Set ℕ} (hS : ¬ Codes L K S) :
    ∃ (A : Type) (_ : L.Structure A) (_ : LinearOrder A) (_ : L.OrderedStructure A)
      (B : L.Substructure A), A ⊨ T ∧ Countable A ∧ IsCoverPair app A B ∧ ¬ Codes L A S ∧
        @Collection (pairLang L) A (pairStructure (B : Set A)) _ := by
  classical
  -- a generic point `x` and its model `M`
  have : Nonempty (GenericSpace app hT.bound K) := (nonempty_basicOpen (p := ⊤) fun F =>
    (hT.exists_isSolution F).imp fun d hd => ⟨hd, Formula.realize_top.2 trivial⟩).to_type
  obtain ⟨x, hx₁, hx₂, hx₃, hx₄⟩ := (dense_of_mem_residual
    ((eventually_residual_not_codes hT hS).and ((eventually_residual_not_gap hT).and
      ((eventually_residual_initial hT hK).and (eventually_residual_exists_small hT hK))))).nonempty
  obtain ⟨M, _, v, _, hv⟩ := exists_isModelAt hT x
  have := models_linearOrderTheory hT M
  let := L.linearOrderOfModels M
  -- the small submodel
  have hinit : ∀ a ∈ smallModel K₀ v, ∀ b ≤ a, b ∈ smallModel K₀ v :=
    fun a ha b hb => mem_smallModel_of_le hK hv hx₃ ha hb
  let A : L.ElementarySubstructure M := ⟨smallModel K₀ v, isElementary_of_isArithmetic hT _⟩
  have hstd {k : K} (hk : k ∈ K₀) :
      IsStandard (⟨v (Sum.inl k), inl_mem_smallModel hk⟩ : smallModel K₀ v) ↔ IsStandard k :=
    (isStandard_and_ncard_smallModel hinit _).1.trans ⟨isStandard_of_map
      (f := fun k => v (Sum.inl k)) (strictMono_inl hv), fun h =>
        (isStandard_and_ncard_inl hv h).1⟩
  refine ⟨smallModel K₀ v, inferInstance, inferInstance, inferInstance, smallBase hv,
    A.theory_model, ?_, ⟨?_, ?_, ?_, ?_⟩, not_codes_smallModel hK hv hinit hx₁, ?_⟩
  · -- the small submodel is countable
    have := countable_index (K := K)
    have : Countable M :=
      Function.Surjective.countable (f := fun t : L.Term (K ⊕ Index K) => t.realize v)
        hv.exists_realize_eq
    exact Subtype.countable
  · -- `K₀` is cofinal
    intro a
    obtain ⟨m, hm, ham⟩ := exists_lt_of_mem_smallModel hK hv a.2
    exact ⟨⟨v (Sum.inl m), inl_mem_smallModel hm⟩, ⟨m, hm, rfl⟩, ham.le⟩
  · -- `K₀` contains a nonstandard element
    obtain ⟨e, he, hes⟩ := hK.exists_nonstandard
    exact ⟨⟨v (Sum.inl e), inl_mem_smallModel he⟩, ⟨e, he, rfl⟩, fun h => hes ((hstd he).1 h)⟩
  · -- the covering property
    rintro b ⟨b₀, hb₀, hb : v (Sum.inl b₀) = b⟩ e ⟨e₀, he₀, he : v (Sum.inl e₀) = e⟩ hes
    obtain rfl : ⟨v (Sum.inl e₀), inl_mem_smallModel he₀⟩ = e := Subtype.ext he
    let i : Index K := ⟨(b₀, e₀), fun h => hes ((hstd he₀).2 h)⟩
    refine ⟨⟨v (Sum.inr i), Substructure.subset_closure ⟨Sum.inr ⟨i, hb₀, he₀⟩, rfl⟩⟩, ?_⟩
    rintro k ⟨k₀, -, hk : v (Sum.inl k₀) = k⟩ hkb
    have hlt : v (Sum.inl k₀) < v (Sum.inl b₀) := by rwa [hk, hb]
    obtain ⟨j, hj, hjk⟩ := exists_ap_eq hv i ((strictMono_inl hv).lt_iff_lt.1 hlt)
    refine ⟨⟨j, hinit _ (inl_mem_smallModel he₀) j hj.le⟩, hj, Subtype.ext ?_⟩
    refine .trans (congrArg (Structure.funMap app) (funext fun l => ?_)) (hjk.trans hk)
    fin_cases l <;> rfl
  · -- there are no new elements between the standard and the nonstandard elements
    intro a ha
    obtain ⟨t, ht⟩ := hv.exists_realize_eq a
    obtain ⟨k, hk, h⟩ | ⟨k, hk, h⟩ := hx₂ t
    · have h₁ : v (Sum.inl k) = a :=
        (Formula.realize_equal.1 ((hv.realize_iff _).2 h)).symm.trans ht
      exact absurd ((isStandard_and_ncard_smallModel hinit a).1.2
        (h₁ ▸ (isStandard_and_ncard_inl hv hk).1)) ha
    · have h₁ : v (Sum.inl k) ≤ a := ((realize_le _ _ _).1 ((hv.realize_iff _).2 h)).trans_eq ht
      have hk₀ := (inl_mem_smallModel_iff hK hv).1 (hinit a a.2 _ h₁)
      exact ⟨⟨_, inl_mem_smallModel hk₀⟩, ⟨k, hk₀, rfl⟩, fun h => hk ((hstd hk₀).1 h), h₁⟩
  · -- the collection scheme
    obtain ⟨f, hf⟩ := exists_pairEmbedding hK hv hx₄
    let _ := pairStructure (L := L) (smallBase (K₀ := K₀) hv : Set (smallModel K₀ v))
    let _ := pairStructure (L := L) (Set.range fun k => v (Sum.inl k))
    have := orderedStructure_pairStructure (L := L)
      (smallBase (K₀ := K₀) hv : Set (smallModel K₀ v))
    have := orderedStructure_pairStructure (L := L) (Set.range fun k => v (Sum.inl k))
    intro α
    refine collection_of_endExtension f
      (fun a b hb => ⟨⟨b, hinit a a.2 b (hb.trans_eq (hf a))⟩, hf _⟩) fun hs => hK.ne_top ?_
    refine eq_top_iff.2 fun k _ => (inl_mem_smallModel_iff hK hv).1 ?_
    obtain ⟨a, ha⟩ := hs (v (Sum.inl k))
    rw [← ha, hf a]
    exact a.2

end P0028
