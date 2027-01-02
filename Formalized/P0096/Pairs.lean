module

public import Formalized.P0096.Closure
public import Formalized.P0096.Germs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# P0096: admissible extensions and ultraproducts

Fact 2.5 and Lemma 5.2 of the paper on P0096. Here `k₀` is an algebraically closed subfield of the
field `Ω`, which plays the role of the field of algebraic numbers.

## Main statements

* `P0096.GeneralTypeCore.GT.eventually`: if a tuple in an ultrapower is of general type over the
  constants, then almost all its entries are. This is the place where the geometric Lang
  conjecture is used.
* `P0096.GeneralTypeCore.Adm.prod`: an ultraproduct of admissible extensions is admissible.
* `P0096.GeneralTypeCore.adm_prod_independent` and
  `P0096.GeneralTypeCore.Adm.adjoin_algebraic`: Lemma 5.2 of the paper.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {ι : Type} {Ω : Type} [Field Ω] {U : Ultrafilter ι}

instance isAlgClosed_map {Ω' : Type} [Field Ω'] (k : Subfield Ω) [IsAlgClosed k] (j : Ω →+* Ω') :
    IsAlgClosed (k.map j) := by
  let f : k →+* k.map j := (j.comp k.subtype).codRestrict (k.map j) fun x ↦ ⟨x, x.2, rfl⟩
  have hf : Function.Bijective f :=
    ⟨f.injective, fun ⟨_, x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  exact IsAlgClosed.of_ringEquiv k (k.map j) (RingEquiv.ofBijective f hf)

/-- A tuple has a finitely generated field of definition over `L`. -/
theorem exists_finset_linDisj [CharZero Ω] {k₀ L : Subfield Ω} (hk : k₀ ≤ L) (S : Finset Ω) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ L ∧ LinDisj (k₀ ⊔ Subfield.closure (T : Set Ω))
      ((k₀ ⊔ Subfield.closure (T : Set Ω)) ⊔ Subfield.closure (S : Set Ω)) L := by
  classical
  obtain ⟨r, d, s, α, κ, e, t, w, hg, hgen⟩ := exists_genPt L S
  have h1 : (S : Set Ω) ⊆ Subfield.closure ((L : Set Ω) ∪ insert w (Set.range t)) := by
    rw [Subfield.closure_union, Subfield.closure_eq, hgen]
    exact closure_le_sup
  obtain ⟨T₁, hT₁, hST⟩ := exists_finset_subset_closure S.finite_toSet h1
  let T : Finset Ω := T₁.filter (· ∈ L) ∪ Finset.univ.image e
  have hT : (T : Set Ω) ⊆ L := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_filter.1 hx).2
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hg.coef j
  have hF : k₀ ⊔ Subfield.closure (T : Set Ω) ≤ L := sup_closure_le.2 ⟨hk, hT⟩
  refine ⟨T, hT, (hg.linDisj hF fun j ↦ mem_sup_closure ?_).mono_left ?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ j))
  · refine sup_le le_sup_left ((Subfield.closure_le.2 hST).trans (Subfield.closure_le.2 ?_))
    intro x hx
    rcases hT₁ hx with hx' | hx'
    · exact (le_sup_left : k₀ ⊔ Subfield.closure (T : Set Ω) ≤ _) (mem_sup_closure
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hx'⟩)))
    · exact mem_sup_closure hx'

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem transcendental_of_algebraicIndependent {σ : Type*} {F : Subfield Ω} {t : σ → Ω}
    (ht : AlgebraicIndependent F t) {s : Set σ} {j : σ} (hj : j ∉ s) :
    Transcendental ↥(F ⊔ Subfield.closure (t '' s)) (t j) := by
  intro h
  refine ht.transcendental_adjoin hj ?_
  have h1 : IsAlgebraic (IntermediateField.adjoin F (t '' s)) (t j) :=
    isAlgebraic_subfield (F := (IntermediateField.adjoin F (t '' s)).toSubfield)
      Subtype.val_injective (fun a ↦ by rw [← sup_closure_eq]; exact a.2) h
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin F (t '' s))
    (IntermediateField.adjoin F (t '' s)) Ω).2 h1

namespace GeneralTypeCore

variable {G : GeneralTypeCore} [CharZero Ω]

/-! ### Tuples of general type over the constants -/

/-- If a tuple in an ultrapower is of general type over the constants, then almost all its entries
are of general type. -/
theorem GT.eventually {k₀ : Subfield Ω} [IsAlgClosed k₀] {σ : Type*} [Finite σ] {a : σ → ι → Ω}
    (h : G.GT (k₀.map (cst U))
      (k₀.map (cst U) ⊔ Subfield.closure (Set.range fun j ↦ germ U (a j)))) :
    ∀ᶠ i in U, G.GT k₀ (k₀ ⊔ Subfield.closure (Set.range fun j ↦ a j i)) := by
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin σ
  let _ : Algebra k₀ (UP U Ω) := ((cst U).comp k₀.subtype).toAlgebra
  have e1 : (algebraMap k₀ (UP U Ω)).fieldRange = k₀.map (cst U) := by
    ext x
    rw [RingHom.mem_fieldRange, Subfield.mem_map]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.2, hy⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx⟩⟩
  have e2 : (algebraMap k₀ Ω).fieldRange = k₀ := k₀.fieldRange_subtype
  have h1 : Set.range (fun j ↦ germ U (a j)) = Set.range (fun j : Fin m ↦ germ U (a (f.symm j))) :=
    (f.symm.surjective.range_comp fun j ↦ germ U (a j)).symm
  have h2 : ∀ i, Set.range (fun j ↦ a j i) = Set.range (fun j : Fin m ↦ a (f.symm j) i) := fun i ↦
    (f.symm.surjective.range_comp fun j ↦ a j i).symm
  rw [h1] at h
  obtain ⟨c, hc, hopen⟩ := G.isOpen (k := k₀) (Ω := UP U Ω) (fun j : Fin m ↦ germ U (a (f.symm j)))
    (by rw [e1]; exact h)
  have h3 : ∀ p : MvPolynomial (Fin m) k₀, aeval (fun j ↦ germ U (a (f.symm j))) p =
      germ U (fun i ↦ aeval (fun j ↦ a (f.symm j) i) p) := fun p ↦ eval₂_germ _ p
  have h4 : ∀ᶠ i in U, Holds c (fun j : Fin m ↦ a (f.symm j) i) := by
    have hc1 := hc.1
    have hc2 := hc.2
    simp only [h3, germ_eq_zero] at hc1
    rw [h3, germ_ne_zero] at hc2
    exact ((Filter.eventually_all_finset c.1).2 hc1).and hc2
  filter_upwards [h4] with i hi
  have := hopen Ω _ hi
  rw [e2] at this
  rwa [h2]

/-- Every finite set of elements can be extended by roots to a set that generates a field of
general type. -/
theorem gt_closure_union {k₀ : Subfield Ω} [IsAlgClosed k₀] {f : Ω → Ω}
    (hf : ∀ x, f x ^ 2 = x ^ 5 - 1) (T : Finset Ω) :
    G.GT k₀ (k₀ ⊔ Subfield.closure ((T : Set Ω) ∪ f '' T)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using gt_self k₀
  | insert x T _ ih =>
    have h1 := ih.sup (G.curve₅ k₀ x (f x) (hf x))
    convert h1 using 1
    rw [sup_sup_sup_comm, sup_idem, ← Subfield.closure_union, Finset.coe_insert,
      Set.image_insert_eq]
    congr 2
    ext y
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-! ### Ultraproducts of admissible extensions -/

/-- Fact 2.5 of the paper: an ultraproduct of admissible extensions is an admissible extension. -/
theorem Adm.prod [IsAlgClosed Ω] {k₀ : Subfield Ω} [IsAlgClosed k₀] {F M : ι → Subfield Ω}
    (hk : ∀ᶠ i in U, k₀ ≤ F i) (h : ∀ᶠ i in U, G.Adm (F i) (M i)) :
    G.Adm (prodField U F) (prodField U M) := by
  classical
  refine ⟨prodField_mono (h.mono fun i hi ↦ hi.1), fun E hE hG ↦ ?_⟩
  obtain ⟨S, rfl⟩ := G.fg hG
  have hkF : k₀.map (cst U) ≤ prodField U F := map_cst_le fun x hx ↦ hk.mono fun i hi ↦ hi hx
  have hk₀ : IsAlgClosed (k₀.map (cst U)) := isAlgClosed_map k₀ (cst U)
  obtain ⟨T, hT, hTS⟩ := exists_finset_linDisj hkF S
  let F₀ := k₀.map (cst U) ⊔ Subfield.closure (T : Set (UP U Ω))
  have hF₀ : F₀ ≤ prodField U F := sup_closure_le.2 ⟨hkF, hT⟩
  have hG₀ : G.GT F₀ (F₀ ⊔ Subfield.closure (S : Set (UP U Ω))) := by
    refine G.descend hF₀ le_sup_left hTS ?_
    rwa [← sup_assoc, sup_eq_left.2 hF₀]
  -- square roots
  choose f hf using fun x : UP U Ω ↦
    IsAlgClosed.exists_pow_nat_eq (x ^ 5 - 1) (n := 2) (by norm_num)
  let E₁ := k₀.map (cst U) ⊔ Subfield.closure ((T : Set (UP U Ω)) ∪ f '' T)
  have hE₁ : G.GT (k₀.map (cst U)) E₁ := gt_closure_union hf T
  have hFE : F₀ ≤ E₁ := sup_le_sup_left (Subfield.closure_mono Set.subset_union_left) _
  have h1 : G.GT (k₀.map (cst U)) (E₁ ⊔ (F₀ ⊔ Subfield.closure (S : Set (UP U Ω)))) :=
    G.fibre _ hE₁ (G.mono hFE hG₀)
  let σ := (T ⊕ T) ⊕ S
  choose u hu huT using fun x : T ↦ exists_rep (hT x.2)
  choose z hz hzS using fun x : S ↦ exists_rep (hE (mem_sup_closure x.2))
  let a : σ → ι → Ω := Sum.elim (Sum.elim u (fun x ↦ rep (f x))) z
  have ha : Set.range (fun j ↦ germ U (a j)) = ((T : Set (UP U Ω)) ∪ f '' T) ∪ S := by
    ext x
    simp [a, huT, hzS, Set.mem_range, σ]
  have h2 : G.GT (k₀.map (cst U))
      (k₀.map (cst U) ⊔ Subfield.closure (Set.range fun j ↦ germ U (a j))) := by
    rw [ha]
    convert h1 using 1
    rw [Subfield.closure_union _ (S : Set (UP U Ω)), ← sup_assoc, ← sup_assoc, sup_eq_left.2 hFE]
  have h3 : ∀ᶠ i in U, ∀ x : T, rep (f x) i ^ 2 = u x i ^ 5 - 1 := by
    refine eventually_forall.2 fun x ↦ ?_
    have h4 : germ U (rep (f x) ^ 2) = germ U (u x ^ 5 - 1) := by
      rw [map_pow, germ_rep, map_sub, map_pow, map_one, huT, hf]
    exact germ_eq.1 h4
  refine sup_closure_le.2 ⟨le_rfl, fun x hx ↦ ?_⟩
  have hx' : germ U (z ⟨x, hx⟩) = x := hzS ⟨x, hx⟩
  rw [SetLike.mem_coe, ← hx', germ_mem_prodField]
  filter_upwards [h2.eventually, h3, hk, h] with i h4 h5 h6 h7
  let F' := F i ⊔ Subfield.closure (Set.range fun x : T ↦ rep (f x) i)
  have hF' : ∀ y ∈ F', IsAlgebraic (F i) y := by
    intro y hy
    refine isAlgebraic_sup_closure ?_ hy
    rintro _ ⟨x, rfl⟩
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    dsimp only
    rw [h5]
    exact isAlgebraic_algebraMap (⟨u x i ^ 5 - 1, (F i).sub_mem ((F i).pow_mem (hu x i) 5)
      (F i).one_mem⟩ : F i)
  have h8 : G.Adm F' (M i ⊔ F') := h7.sup_algebraic le_sup_left hF'
  have h9 : k₀ ⊔ Subfield.closure (Set.range fun j ↦ a j i) ≤ F' := by
    refine h8.le_of_gt (h6.trans le_sup_left) h4 (sup_closure_le.2
      ⟨h6.trans (h7.1.trans le_sup_left), ?_⟩)
    rintro _ ⟨(x | x) | x, rfl⟩
    · exact (le_sup_left : M i ≤ M i ⊔ F') (h7.1 (hu x i))
    · exact (le_sup_right : F' ≤ M i ⊔ F') (mem_sup_closure ⟨x, rfl⟩)
    · exact (le_sup_left : M i ≤ M i ⊔ F') (hz x i)
  exact h7.mem_of_isAlgebraic (hz _ i)
    (hF' _ (h9 (mem_sup_closure ⟨Sum.inr ⟨x, hx⟩, rfl⟩)))

end GeneralTypeCore

end P0096
