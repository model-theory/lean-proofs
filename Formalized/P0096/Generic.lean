module

public import Formalized.P0096.StarClosed

/-!
# P0096: generic points in ultrapowers, and density

Lemma 5.5 and Corollary 5.6 of the paper on P0096.

## Main statements

* `P0096.IsModel.exists_generic`: every admissible hypersurface over `K` has in some ultrapower `N`
  a point that is generic over the composite of `K` and the field `B` of `N`, such that the
  ultrapower is an admissible extension of the field that it generates.
* `P0096.IsModel.exists_point`: every admissible hypersurface over `K` has points in `K` outside of
  given proper subvarieties.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

namespace IsModel

variable {G : GeneralTypeFacts} {n : ℕ} {Ω : Type} [Field Ω] {k₀ : Subfield Ω} {M : HField n Ω}

/-- Corollary 5.6 of the paper. -/
theorem exists_point (h : IsModel G k₀ M) {r d s : ℕ} {α : Fin s → Fin r → ℕ}
    {κ : Fin s → Fin d} {e : Fin s → Ω} (hd : 0 < d) (he : ∀ j, e j ∈ M.K)
    (hA : G.AdmHyp α κ e) {δ : MvPolynomial (Fin r) Ω} (hδ : δ ≠ 0) (hδK : ∀ m, δ.coeff m ∈ M.K) :
    ∃ (t : Fin r → Ω) (w : Ω), (∀ i, t i ∈ M.K) ∧ w ∈ M.K ∧ hyp α κ e t w = 0 ∧ eval t δ ≠ 0 := by
  classical
  obtain ⟨F, t, w, -, hX, -, -, ht, hw, hti, h0, -⟩ := h.rich (δ.support.image fun m ↦ δ.coeff m)
    (by
      intro x hx
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      exact hδK m) α κ e hd he hA
  refine ⟨t, w, ht, hw, h0, fun h1 ↦ hδ ?_⟩
  have h2 : ∀ m, δ.coeff m ∈ F := by
    intro m
    by_cases hm : m ∈ δ.support
    · exact hX (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.1 hm]
      exact F.zero_mem
  have h3 : ∃ δ' : MvPolynomial (Fin r) F, MvPolynomial.map F.subtype δ' = δ := by
    refine ⟨∑ m ∈ δ.support, monomial m ⟨δ.coeff m, h2 m⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← support_sum_monomial_coeff δ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_monomial]
    rfl
  obtain ⟨δ', rfl⟩ := h3
  have h4 : δ' = 0 := by
    refine hti.eq_zero_of_aeval_eq_zero _ ?_
    rw [← h1, eval_map]
    rfl
  rw [h4, map_zero]

variable [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀]

/-- Lemma 5.5 of the paper. -/
theorem exists_generic (h : IsModel G k₀ M) {r d s : ℕ} {α : Fin s → Fin r → ℕ}
    {κ : Fin s → Fin d} {e : Fin s → Ω} (hd : 0 < d) (he : ∀ j, e j ∈ M.K)
    (hA : G.AdmHyp α κ e) :
    ∃ (ι : Type) (U : Ultrafilter ι) (t : Fin r → UP U Ω) (w : UP U Ω),
      GenPt (M.K.map (cst U) ⊔ (M.up U).B) α κ (fun j ↦ cst U (e j)) t w ∧
      G.Adm ((M.K.map (cst U) ⊔ (M.up U).B) ⊔ Subfield.closure (insert w (Set.range t)))
        (M.up U).K := by
  classical
  let U : Ultrafilter (Finset M.K) := Ultrafilter.of atTop
  have hU : ∀ x : M.K, ∀ᶠ X in (U : Filter (Finset M.K)), x ∈ X := by
    intro x
    have h1 : ∀ᶠ X : Finset M.K in atTop, {x} ≤ X := eventually_ge_atTop {x}
    exact (h1.filter_mono (Ultrafilter.of_le _)).mono fun X hX ↦ hX (Finset.mem_singleton_self x)
  choose F t w hB hX heF hFK ht hw hti h0 hadm using fun X : Finset M.K ↦
    h.rich (X.image fun x : M.K ↦ (x : Ω)) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact y.2) α κ e hd he hA
  have hkF : ∀ X, k₀ ≤ F X := fun X ↦ (h.k₀_le.trans (k_le_B M)).trans (hB X)
  let A := prodField U F
  have hKA : M.K.map (cst U) ≤ A := map_cst_le fun x hx ↦ (hU ⟨x, hx⟩).mono fun X hX' ↦
    hX X (Finset.mem_image_of_mem _ hX')
  have hBA : (M.up U).B ≤ A :=
    (HField.up_B_le h.edge).trans (prodField_mono (Eventually.of_forall fun X ↦ hB X))
  have heA : ∀ j, cst U (e j) ∈ A := fun j ↦ hKA ⟨e j, he j, rfl⟩
  let t' : Fin r → UP U Ω := fun j ↦ germ U fun X ↦ t X j
  let w' : UP U Ω := germ U w
  have h0' : hyp α κ (fun j ↦ cst U (e j)) t' w' = 0 := by
    have h1 := hyp_germ (U := U) α κ (fun j _ ↦ e j) (fun j X ↦ t X j) w
    exact h1.trans (germ_eq_zero.2 (Eventually.of_forall h0))
  have hti' : AlgebraicIndependent A t' :=
    algebraicIndependent_germ (Eventually.of_forall fun X ↦ hti X)
  have h1 : G.Adm (A ⊔ Subfield.closure (insert w' (Set.range t'))) (M.up U).K :=
    (GeneralTypeCore.adm_prod_hyp (Eventually.of_forall hkF) heA (t := fun j X ↦ t X j)
      (Eventually.of_forall fun X ↦ hti X) h0').trans
      (GeneralTypeCore.Adm.prod (k₀ := k₀) (Eventually.of_forall fun X ↦
        (hkF X).trans le_sup_left) (Eventually.of_forall fun X ↦ hadm X))
  have h2 := GeneralTypeCore.adm_of_admHyp heA ((GeneralTypeCore.admHyp_hom (cst U)).2 hA) hti'
    h0'
  let L := M.K.map (cst U) ⊔ (M.up U).B
  have hLA : L ≤ A := sup_le hKA hBA
  have h3 : ∀ j, cst U (e j) ∈ L := fun j ↦
    (le_sup_left : M.K.map (cst U) ≤ L) ⟨e j, he j, rfl⟩
  refine ⟨_, U, t', w', h2.1.mono hLA h3, ?_⟩
  have h4 : G.Adm L A := (strong_cst U h).adm.of_le hLA (le_sup_left.trans h1.1)
  have h5 := h4.sup (L := L ⊔ Subfield.closure (insert w' (Set.range t'))) le_sup_left
    ((h2.1.linDisj hLA h3).symm le_sup_left hLA)
  rw [← sup_assoc, sup_eq_left.2 hLA] at h5
  exact h5.trans h1

end IsModel

end P0096
