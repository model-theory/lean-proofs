module

public import Formalized.P0096.BaseChange
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# P0096: generic points and ultraproducts

Lemma 5.2 of the paper on P0096. Let `A i` be subfields of `Ω` that contain the algebraically closed
field `k₀`, and let `t i` be tuples of a fixed length that are algebraically independent over `A i`.
Let `A` be the ultraproduct of the fields `A i`, and let `t` be the germ of the tuples `t i`. Then
`A(t)` is in general smaller than the ultraproduct of the fields `A i (t i)`, because the degrees of
rational functions need not be bounded. But the extension is admissible
(`P0096.GeneralTypeCore.adm_prod_independent`), and it stays so if finitely many elements are added
that are algebraic over `A(t)` (`P0096.GeneralTypeCore.adm_prod_tuple`).
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {ι : Type} {Ω : Type} [Field Ω] {U : Ultrafilter ι}

/-- A polynomial whose coefficients lie in a subring `R` comes from a polynomial over `R`. -/
theorem exists_polynomial_lift {σ : Type*} {A : Subfield Ω} {R : Subring Ω} (p : MvPolynomial σ A)
    (h : ∀ m, (p.coeff m : Ω) ∈ R) :
    ∃ q : MvPolynomial σ R, (∀ m, (q.coeff m : Ω) = p.coeff m) ∧
      ∀ t : σ → Ω, eval₂ R.subtype t q = aeval t p := by
  classical
  refine ⟨∑ m ∈ p.support, monomial m ⟨p.coeff m, h m⟩, fun m ↦ ?_, fun t ↦ ?_⟩
  · simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq p.support m]
    split_ifs with hm
    · rfl
    · rw [notMem_support_iff.1 hm]
      rfl
  · rw [eval₂_sum, aeval_def, eval₂_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval₂_monomial]
    rfl

namespace GeneralTypeCore

variable {G : GeneralTypeCrit} [CharZero Ω]

/-- Adjoining algebraically independent elements gives an admissible extension. -/
theorem adm_adjoin_independent {m : ℕ} {F : Subfield Ω} {t : Fin m → Ω}
    (ht : AlgebraicIndependent F t) : G.Adm F (F ⊔ Subfield.closure (Set.range t)) := by
  classical
  have h1 : ∀ Δ : Finset (Fin m), G.Adm F (F ⊔ Subfield.closure (t '' Δ)) := by
    intro Δ
    induction Δ using Finset.induction_on with
    | empty => simpa using Adm.refl F
    | insert j Δ hj ih =>
      refine ih.trans ?_
      have h2 := G.line _ _ (transcendental_of_algebraicIndependent ht (s := Δ) (j := j) hj)
      rwa [Finset.coe_insert, Set.image_insert_eq, sup_closure_insert]
  simpa using h1 Finset.univ

theorem solutionsDescend_prod [IsAlgClosed Ω] {k₀ : Subfield Ω} [IsAlgClosed k₀]
    {A : ι → Subfield Ω} (hk : ∀ᶠ i in U, k₀ ≤ A i) {m : ℕ} {t : Fin m → ι → Ω}
    (ht : ∀ᶠ i in U, AlgebraicIndependent (A i) (fun j ↦ t j i)) :
    SolutionsDescend (prodField U fun i ↦ A i ⊔ Subfield.closure (Set.range fun j ↦ t j i))
      (prodField U A)
      (k₀.map (cst U) ⊔ Subfield.closure (Set.range fun j ↦ germ U (t j)))
      (k₀.map (cst U)) := by
  classical
  intro r s q P a u z ha hu hz hP
  -- the coefficients are rational functions over `k₀`
  let φ : k₀ →+* k₀.map (cst U) := ((cst U).comp k₀.subtype).codRestrict _ fun x ↦ ⟨x, x.2, rfl⟩
  have hφ : Function.Surjective φ := fun ⟨_, x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext h⟩
  obtain ⟨N', D', hD', hND'⟩ := exists_common_aeval ha
  choose N hN using fun j ↦ MvPolynomial.map_surjective φ hφ (N' j)
  obtain ⟨D, hD⟩ := MvPolynomial.map_surjective φ hφ D'
  have hval : ∀ p : MvPolynomial (Fin m) k₀, aeval (fun j ↦ germ U (t j)) (MvPolynomial.map φ p) =
      germ U (fun i ↦ aeval (fun j ↦ t j i) p) := by
    intro p
    rw [← eval₂_germ, aeval_def, eval₂_map]
    rfl
  rw [← hD, hval] at hD'
  simp only [← hD, ← hN, hval] at hND'
  -- representatives
  choose u' hu' huu using fun j ↦ exists_rep (hu j)
  choose z' hz' hzz using fun j ↦ exists_rep (hz j)
  have h1 : ∀ᶠ i in U, ∀ j,
      rep (a j) i * aeval (fun j ↦ t j i) D = aeval (fun j ↦ t j i) (N j) := by
    refine eventually_forall.2 fun j ↦ ?_
    have h2 := hND' j
    conv_lhs at h2 => rw [← germ_rep (a j), ← map_mul]
    exact germ_eq.1 h2
  have h2 : ∀ᶠ i in U, ∀ p ∈ P, aeval (Sum.elim (fun j ↦ rep (a j) i)
      (Sum.elim (fun j ↦ u' j i) (fun j ↦ z' j i))) p = 0 := by
    refine (Filter.eventually_all_finset P).2 fun p hp ↦ ?_
    have h3 := hP p hp
    have h4 : Sum.elim a (Sum.elim u z) =
        fun j ↦ germ U (Sum.elim (fun j ↦ rep (a j)) (Sum.elim u' z') j) := by
      funext j
      rcases j with j | j | j
      · exact (germ_rep _).symm
      · exact (huu j).symm
      · exact (hzz j).symm
    rw [h4, aeval_germ, germ_eq_zero] at h3
    filter_upwards [h3] with i hi
    rw [← hi]
    congr 2
    funext j
    rcases j with j | j | j <;> rfl
  obtain ⟨i, hki, hti, hDi, h1, h2⟩ :=
    (hk.and (ht.and ((germ_ne_zero.1 hD').and (h1.and h2)))).exists
  -- common denominators at the index `i`
  obtain ⟨p, δ, hδ, hpδ⟩ := exists_common_aeval (fun j ↦ hz' j i)
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hδ
  obtain ⟨m₀, hm₀⟩ := Finset.ne_empty_iff_nonempty.1 (fun h ↦ hδ0 (support_eq_empty.1 h))
  have hm₀ := mem_support_iff.1 hm₀
  let W : Finset Ω := Finset.univ.image (fun j ↦ u' j i) ∪
    (Finset.univ.biUnion fun j ↦ (p j).support.image fun m ↦ ((p j).coeff m : Ω)) ∪
    δ.support.image fun m ↦ (δ.coeff m : Ω)
  have hWA : (W : Set Ω) ⊆ A i := by
    intro x hx
    simp only [W, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨j, rfl⟩ | ⟨j, m, -, rfl⟩) | ⟨m, -, rfl⟩
    · exact hu' j i
    · exact Subtype.prop _
    · exact Subtype.prop _
  let R : Subalgebra k₀ Ω := Algebra.adjoin k₀ (W : Set Ω)
  have hW : ∀ x ∈ W, x ∈ R := fun x hx ↦ Algebra.subset_adjoin hx
  have hRA : ∀ x ∈ R, x ∈ A i := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hWA hx
    | algebraMap x => exact hki x.2
    | add x y _ _ hx hy => exact (A i).add_mem hx hy
    | mul x y _ _ hx hy => exact (A i).mul_mem hx hy
  have hcp : ∀ j m, ((p j).coeff m : Ω) ∈ R.toSubring := by
    intro j m
    by_cases hm : m ∈ (p j).support
    · refine hW _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩
    · rw [notMem_support_iff.1 hm]
      exact R.zero_mem
  have hcδ : ∀ m, (δ.coeff m : Ω) ∈ R.toSubring := by
    intro m
    by_cases hm : m ∈ δ.support
    · exact hW _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨m, hm, rfl⟩))
    · rw [notMem_support_iff.1 hm]
      exact R.zero_mem
  have hfin : Algebra.FiniteType k₀ R :=
    (Subalgebra.fg_iff_finiteType R).1 ⟨W, rfl⟩
  obtain ⟨σ, hσ⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := k₀) (K := k₀)
    (x := (⟨δ.coeff m₀, hcδ m₀⟩ : R)) (fun h ↦ hm₀ (Subtype.ext (congrArg (fun x : R ↦ (x : Ω)) h)))
  -- the specialization
  let j₀ : R →+* UP U Ω := ((cst U).comp k₀.subtype).comp (σ : R →+* k₀)
  let ev : MvPolynomial (Fin m) R →+* Ω := eval₂Hom R.toSubring.subtype (fun j ↦ t j i)
  let ev' : MvPolynomial (Fin m) R →+* UP U Ω := eval₂Hom j₀ (fun j ↦ germ U (t j))
  have hker : ∀ p, ev p = 0 → ev' p = 0 := by
    intro p hp
    let inc : R →+* A i := R.toSubring.subtype.codRestrict (A i) fun x ↦ hRA x x.2
    have hinc : Function.Injective inc := fun x y h ↦
      Subtype.ext (congrArg (fun x : A i ↦ (x : Ω)) h)
    have h3 : MvPolynomial.map inc p = 0 := by
      refine hti.eq_zero_of_aeval_eq_zero _ ?_
      rw [← hp, aeval_def, eval₂_map]
      rfl
    rw [(map_eq_zero_iff _ (map_injective inc hinc)).1 h3, map_zero]
  obtain ⟨R', ψ, hψ, hR', hev⟩ := exists_homOn_frac (P := MvPolynomial (Fin m) R) ev ev' hker
  have hev1 : ∀ p, ev p ∈ R' ∧ ψ (ev p) = ev' p := by
    intro p
    have h3 := hev p 1 (by simp)
    rw [map_one, map_one, div_one, div_one] at h3
    exact ⟨(hR' _).2 ⟨p, 1, by simp, by simp⟩, h3⟩
  have hk₀' : ∀ x : k₀, cst U (x : Ω) ∈ k₀.map (cst U) := fun x ↦ ⟨x, x.2, rfl⟩
  have hev'mem : ∀ p, ev' p ∈ k₀.map (cst U) ⊔
      Subfield.closure (Set.range fun j ↦ germ U (t j)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show ev' (C a) = j₀ a from eval₂Hom_C _ _ _]
      exact (le_sup_left : k₀.map (cst U) ≤ _) (hk₀' _)
    | add p q hp hq => rw [map_add]; exact Subfield.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul, show ev' (X j) = germ U (t j) from eval₂Hom_X' _ _ _]
      exact Subfield.mul_mem _ hp (mem_sup_closure ⟨j, rfl⟩)
  have hind : AlgebraicIndependent (k₀.map (cst U)) (fun j ↦ germ U (t j)) :=
    algebraicIndependent_mono (map_cst_le fun x hx ↦ hk.mono fun i hi ↦ hi hx)
      (algebraicIndependent_germ ht)
  -- the coefficients `a`
  have haN : ∀ j, rep (a j) i ∈ R' ∧ ψ (rep (a j) i) = a j := by
    intro j
    let inc : k₀ →+* R := algebraMap k₀ R
    have h3 : ∀ p : MvPolynomial (Fin m) k₀, ev (MvPolynomial.map inc p) =
        aeval (fun j ↦ t j i) p ∧ ev' (MvPolynomial.map inc p) =
        germ U (fun i ↦ aeval (fun j ↦ t j i) p) := by
      intro p
      constructor
      · change eval₂ _ _ _ = _
        rw [eval₂_map, aeval_def]
        rfl
      · change eval₂ _ _ _ = _
        rw [eval₂_map, ← eval₂_germ]
        congr 1
        ext x
        change cst U ((σ (algebraMap k₀ R x) : k₀) : Ω) = _
        rw [σ.commutes]
        rfl
    have h4 : ev' (MvPolynomial.map inc D) ≠ 0 := by rw [(h3 D).2]; exact hD'
    have h5 : rep (a j) i = ev (MvPolynomial.map inc (N j)) / ev (MvPolynomial.map inc D) := by
      rw [(h3 _).1, (h3 _).1, ← h1 j]
      field_simp
    refine ⟨(hR' _).2 ⟨_, _, h4, h5⟩, ?_⟩
    rw [h5, hev _ _ h4, (h3 _).2, (h3 _).2, ← hND' j]
    field_simp
  -- the solutions
  have huR : ∀ j, u' j i ∈ R' ∧ ψ (u' j i) ∈ k₀.map (cst U) := by
    intro j
    have h3 : u' j i ∈ R := hW _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    have h4 := hev1 (C ⟨u' j i, h3⟩)
    rw [show ev (C ⟨u' j i, h3⟩) = u' j i from eval₂Hom_C _ _ _] at h4
    refine ⟨h4.1, ?_⟩
    rw [h4.2, show ev' (C ⟨u' j i, h3⟩) = j₀ _ from eval₂Hom_C _ _ _]
    exact hk₀' _
  have hzR : ∀ j, z' j i ∈ R' ∧ ψ (z' j i) ∈ k₀.map (cst U) ⊔
      Subfield.closure (Set.range fun j ↦ germ U (t j)) := by
    intro j
    obtain ⟨p', hp', hpe⟩ := exists_polynomial_lift (p j) (hcp j)
    obtain ⟨δ', hδ', hδe⟩ := exists_polynomial_lift δ hcδ
    have h3 : ev' δ' ≠ 0 := by
      intro h4
      have h5 : MvPolynomial.map (φ.comp (σ : R →+* k₀)) δ' = 0 := by
        refine hind.eq_zero_of_aeval_eq_zero _ ?_
        rw [← h4, aeval_def, eval₂_map]
        rfl
      have h6 := congrArg (fun p ↦ p.coeff m₀) h5
      simp only [coeff_map, AddMonoidAlgebra.coeff_zero, zero_apply] at h6
      have h7 : δ'.coeff m₀ = (⟨δ.coeff m₀, hcδ m₀⟩ : R) := Subtype.ext (hδ' m₀)
      rw [h7] at h6
      exact hσ ((map_eq_zero φ).1 h6)
    have h4 : z' j i = ev p' / ev δ' := by
      rw [show ev p' = _ from hpe _, show ev δ' = _ from hδe _, ← hpδ j]
      field_simp
    refine ⟨(hR' _).2 ⟨_, _, h3, h4⟩, ?_⟩
    rw [h4, hev _ _ h3]
    exact Subfield.div_mem _ (hev'mem _) (hev'mem _)
  refine ⟨fun j ↦ ψ (u' j i), fun j ↦ ψ (z' j i), fun j ↦ (huR j).2, fun j ↦ (hzR j).2,
    fun p hp ↦ ?_⟩
  have h3 := hψ.aeval_eq (x := Sum.elim (fun j ↦ rep (a j) i)
    (Sum.elim (fun j ↦ u' j i) (fun j ↦ z' j i))) (by
      rintro (j | j | j)
      · exact (haN j).1
      · exact (huR j).1
      · exact (hzR j).1) p
  rw [h2 p hp, hψ.zero] at h3
  rw [← h3]
  congr 2
  funext j
  rcases j with j | j | j
  · exact (haN j).2.symm
  · rfl
  · rfl

/-- The main part of Lemma 5.2 of the paper: for tuples `t i` that are algebraically independent
over `A i`, the ultraproduct of the fields `A i (t i)` is an admissible extension of `A(t)`. -/
theorem adm_prod_independent [IsAlgClosed Ω] {k₀ : Subfield Ω} [IsAlgClosed k₀]
    {A : ι → Subfield Ω} (hk : ∀ᶠ i in U, k₀ ≤ A i) {m : ℕ} {t : Fin m → ι → Ω}
    (ht : ∀ᶠ i in U, AlgebraicIndependent (A i) (fun j ↦ t j i)) :
    G.Adm (prodField U A ⊔ Subfield.closure (Set.range fun j ↦ germ U (t j)))
      (prodField U fun i ↦ A i ⊔ Subfield.closure (Set.range fun j ↦ t j i)) := by
  have h1 : G.Adm (prodField U A)
      (prodField U fun i ↦ A i ⊔ Subfield.closure (Set.range fun j ↦ t j i)) :=
    Adm.prod hk (ht.mono fun i hi ↦ adm_adjoin_independent hi)
  have hkA : k₀.map (cst U) ≤ prodField U A := map_cst_le fun x hx ↦ hk.mono fun i hi ↦ hi hx
  have htQ : ∀ j, germ U (t j) ∈
      prodField U fun i ↦ A i ⊔ Subfield.closure (Set.range fun j ↦ t j i) := fun j ↦
    germ_mem_prodField.2 (Eventually.of_forall fun i ↦ mem_sup_closure ⟨j, rfl⟩)
  have h2 := (G.criterion _ _ _ _ (sup_closure_le.2 ⟨hkA.trans h1.1, by
    rintro _ ⟨j, rfl⟩
    exact htQ j⟩) le_sup_left hkA h1 (solutionsDescend_prod hk ht)).2
  have e : (k₀.map (cst U) ⊔ Subfield.closure (Set.range fun j ↦ germ U (t j))) ⊔ prodField U A =
      prodField U A ⊔ Subfield.closure (Set.range fun j ↦ germ U (t j)) := by
    rw [sup_right_comm, sup_eq_right.2 hkA]
  rwa [e] at h2

/-- Adjoining an algebraic element to both sides of an admissible extension of this kind. -/
theorem Adm.adjoin_algebraic {F : Subfield (UP U Ω)} {Q : ι → Subfield Ω}
    (h : G.Adm F (prodField U Q)) {y : ι → Ω} (hy : IsAlgebraic F (germ U y)) :
    G.Adm (F ⊔ Subfield.closure {germ U y}) (prodField U fun i ↦ Q i ⊔ Subfield.closure {y i}) := by
  have hF' : ∀ x ∈ F ⊔ Subfield.closure {germ U y}, IsAlgebraic F x := fun x hx ↦
    isAlgebraic_sup_closure (by rintro _ rfl; exact hy) hx
  have h1 := h.sup le_sup_left (linDisj_of_isAlgebraic h.1 le_sup_left
    (fun x hx hx' ↦ h.mem_of_isAlgebraic hx hx') hF')
  refine h1.of_le (sup_closure_le.2 ⟨h.1.trans (prodField_mono (Eventually.of_forall fun i ↦
    le_sup_left)), ?_⟩) fun x hx ↦ ?_
  · rintro _ rfl
    exact germ_mem_prodField.2 (Eventually.of_forall fun i ↦ mem_sup_closure rfl)
  -- the minimal polynomial bounds the degree
  let q := minpoly F (germ U y)
  have hq : q.Monic := minpoly.monic hy.isIntegral
  choose c hc hcq using fun k : Fin q.natDegree ↦ exists_rep (h.1 (q.coeff k).2)
  have h2 : ∀ᶠ i in U, y i ^ q.natDegree + ∑ k, c k i * y i ^ (k : ℕ) = 0 := by
    have h3 := minpoly.aeval F (germ U y)
    change Polynomial.aeval (germ U y) q = 0 at h3
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, one_smul,
      Finset.sum_range] at h3
    refine germ_eq_zero.1 (Eq.trans ?_ h3)
    have h4 : (fun i ↦ y i ^ q.natDegree + ∑ k, c k i * y i ^ (k : ℕ)) =
        y ^ q.natDegree + ∑ k, c k * y ^ (k : ℕ) := by
      funext i
      simp
    rw [h4, map_add, map_pow, map_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hcq, map_pow]
    rfl
  obtain ⟨x', hx', rfl⟩ := exists_rep hx
  have h3 : ∀ i, ∃ g : Fin q.natDegree → Ω, (∀ k, g k ∈ Q i) ∧
      (y i ^ q.natDegree + ∑ k, c k i * y i ^ (k : ℕ) = 0 → x' i = ∑ k, g k * y i ^ (k : ℕ)) := by
    intro i
    by_cases h4 : y i ^ q.natDegree + ∑ k, c k i * y i ^ (k : ℕ) = 0
    · obtain ⟨g, hg, hgx⟩ := (mem_sup_closure_singleton (fun k ↦ hc k i) h4).1 (hx' i)
      exact ⟨g, hg, fun _ ↦ hgx⟩
    · exact ⟨0, fun k ↦ (Q i).zero_mem, fun h5 ↦ absurd h5 h4⟩
  choose g hg hgx using h3
  have h4 : germ U x' = ∑ k, germ U (fun i ↦ g i k) * germ U y ^ (k : ℕ) := by
    have h5 : germ U x' = germ U (fun i ↦ ∑ k, g i k * y i ^ (k : ℕ)) :=
      germ_eq.2 (h2.mono fun i hi ↦ hgx i hi)
    have h6 : (fun i ↦ ∑ k, g i k * y i ^ (k : ℕ)) =
        ∑ k : Fin q.natDegree, (fun i ↦ g i k) * y ^ (k : ℕ) := by
      funext i
      simp
    rw [h5, h6, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow]
  rw [h4]
  refine Subfield.sum_mem _ fun k _ ↦ Subfield.mul_mem _ ?_ (Subfield.pow_mem _ ?_ _)
  · exact (le_sup_left : prodField U Q ≤ _)
      (germ_mem_prodField.2 (Eventually.of_forall fun i ↦ hg i k))
  · exact (le_sup_right : F ⊔ Subfield.closure {germ U y} ≤ prodField U Q ⊔ _) (mem_sup_closure rfl)

/-- Lemma 5.2 of the paper, for tuples with the index sets `Fin m` and `Fin l`. -/
theorem adm_prod_tuple_fin [IsAlgClosed Ω] {k₀ : Subfield Ω} [IsAlgClosed k₀]
    {A : ι → Subfield Ω} (hk : ∀ᶠ i in U, k₀ ≤ A i) {m l : ℕ} {t : Fin m → ι → Ω}
    (ht : ∀ᶠ i in U, AlgebraicIndependent (A i) (fun j ↦ t j i)) {y : Fin l → ι → Ω}
    (hy : ∀ j, IsAlgebraic ↥(prodField U A ⊔ Subfield.closure (Set.range fun j ↦ germ U (t j)))
      (germ U (y j))) :
    G.Adm (prodField U A ⊔ Subfield.closure
        ((Set.range fun j ↦ germ U (y j)) ∪ Set.range fun j ↦ germ U (t j)))
      (prodField U fun i ↦ A i ⊔ Subfield.closure
        ((Set.range fun j ↦ y j i) ∪ Set.range fun j ↦ t j i)) := by
  classical
  have h1 : ∀ Δ : Finset (Fin l), G.Adm (prodField U A ⊔ Subfield.closure
        (((fun j ↦ germ U (y j)) '' Δ) ∪ Set.range fun j ↦ germ U (t j)))
      (prodField U fun i ↦ A i ⊔ Subfield.closure
        (((fun j ↦ y j i) '' Δ) ∪ Set.range fun j ↦ t j i)) := by
    intro Δ
    induction Δ using Finset.induction_on with
    | empty => simpa using adm_prod_independent hk ht
    | insert j Δ _ ih =>
      have h2 := ih.adjoin_algebraic (y := y j)
        (isAlgebraic_mono (sup_le_sup_left (Subfield.closure_mono Set.subset_union_right) _) (hy j))
      rw [← sup_closure_insert] at h2
      simp_rw [← sup_closure_insert] at h2
      simpa only [Finset.coe_insert, Set.image_insert_eq, Set.insert_union] using h2
  simpa using h1 Finset.univ

/-- Lemma 5.2 of the paper. -/
theorem adm_prod_tuple [IsAlgClosed Ω] {k₀ : Subfield Ω} [IsAlgClosed k₀]
    {A : ι → Subfield Ω} (hk : ∀ᶠ i in U, k₀ ≤ A i) {σ τ : Type*} [Finite σ] [Finite τ]
    {t : σ → ι → Ω} (ht : ∀ᶠ i in U, AlgebraicIndependent (A i) (fun j ↦ t j i)) {y : τ → ι → Ω}
    (hy : ∀ j, IsAlgebraic ↥(prodField U A ⊔ Subfield.closure (Set.range fun j ↦ germ U (t j)))
      (germ U (y j))) :
    G.Adm (prodField U A ⊔ Subfield.closure
        ((Set.range fun j ↦ germ U (y j)) ∪ Set.range fun j ↦ germ U (t j)))
      (prodField U fun i ↦ A i ⊔ Subfield.closure
        ((Set.range fun j ↦ y j i) ∪ Set.range fun j ↦ t j i)) := by
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin σ
  obtain ⟨l, ⟨g⟩⟩ := Finite.exists_equiv_fin τ
  have e1 : (Set.range fun j ↦ germ U (t (f.symm j))) = Set.range fun j ↦ germ U (t j) :=
    f.symm.surjective.range_comp fun j ↦ germ U (t j)
  have e2 : (Set.range fun j ↦ germ U (y (g.symm j))) = Set.range fun j ↦ germ U (y j) :=
    g.symm.surjective.range_comp fun j ↦ germ U (y j)
  have e3 : ∀ i, (Set.range fun j ↦ t (f.symm j) i) = Set.range fun j ↦ t j i := fun i ↦
    f.symm.surjective.range_comp fun j ↦ t j i
  have e4 : ∀ i, (Set.range fun j ↦ y (g.symm j) i) = Set.range fun j ↦ y j i := fun i ↦
    g.symm.surjective.range_comp fun j ↦ y j i
  have h := adm_prod_tuple_fin (G := G) hk (t := fun j ↦ t (f.symm j)) (y := fun j ↦ y (g.symm j))
    (ht.mono fun i hi ↦ hi.comp _ f.symm.injective) (fun j ↦ by rw [e1]; exact hy _)
  rw [e1, e2] at h
  simpa only [e3, e4] using h

/-- Lemma 5.2 of the paper for points of hypersurfaces. -/
theorem adm_prod_hyp [IsAlgClosed Ω] {k₀ : Subfield Ω} [IsAlgClosed k₀] {F : ι → Subfield Ω}
    (hk : ∀ᶠ i in U, k₀ ≤ F i) {r d s : ℕ} {α : Fin s → Fin r → ℕ} {κ : Fin s → Fin d}
    {e : Fin s → UP U Ω} (he : ∀ j, e j ∈ prodField U F) {t : Fin r → ι → Ω} {w : ι → Ω}
    (ht : ∀ᶠ i in U, AlgebraicIndependent (F i) (fun j ↦ t j i))
    (h0 : hyp α κ e (fun j ↦ germ U (t j)) (germ U w) = 0) :
    G.Adm (prodField U F ⊔ Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j))))
      (prodField U fun i ↦ F i ⊔ Subfield.closure (insert (w i) (Set.range fun j ↦ t j i))) := by
  have h4 := adm_prod_tuple (G := G) hk (y := fun (_ : Unit) ↦ w) ht (fun _ ↦ by
    obtain ⟨c, hc, hcw⟩ := GenPt.exists_coeff he h0
    exact isAlgebraic_of_root hc hcw)
  have e1 : ∀ i, (Set.range fun _ : Unit ↦ w i) ∪ (Set.range fun j ↦ t j i) =
      insert (w i) (Set.range fun j ↦ t j i) := fun i ↦ by
    rw [Set.range_const, Set.singleton_union]
  have e2 : (Set.range fun _ : Unit ↦ germ U w) ∪ (Set.range fun j ↦ germ U (t j)) =
      insert (germ U w) (Set.range fun j ↦ germ U (t j)) := by
    rw [Set.range_const, Set.singleton_union]
  simpa only [e1, e2] using h4

end GeneralTypeCore

end P0096
