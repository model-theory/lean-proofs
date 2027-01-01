module

public import Formalized.Common.ValuedFieldEmbedding
public import Formalized.Common.HahnField.FrobeniusLift
import Formalized.Common.HahnField.Existential
import Formalized.Common.HahnField.NewValue

/-!
# Relatively algebraically closed subfields of the fixed field of a Frobenius lift

Let `A` be an algebraically closed field of characteristic `p` with a valuation ring `V`, and let
`σ` be a `q`-Frobenius lift of `A`, where `q` is a power of `p`. We consider fields `K` that are
embedded into the fixed field of `σ`, are relatively algebraically closed in this field, and are not
contained in `V` (`HahnField.IsRelClosed`). Let `F` be the field with `q` elements, and let `Γ` be a
divisible ordered abelian group that is not zero, for example `ℚ`. Then the models of the theory of
the valued field `F⟦Γ⟧` have embeddings of this kind.

## Main results

* `HahnField.IsRelClosed.exists_realize`: the valued field `K` is existentially closed in the fixed
  field of `σ`. This is `HahnField.exists_forall_valuation_le_iff`, stated for quantifier-free
  formulas instead of polynomials. It is stated for finitely many formulas with different
  parameters.
* `HahnField.IsRelClosed.of_isFrobeniusLift`: if `τ` is another `q`-Frobenius lift of `(A, V)`, and
  `τ` fixes the elements of `K`, then `K` is also relatively algebraically closed in the fixed field
  of `τ`.
-/

@[expose] public section

open MvPolynomial FirstOrder FirstOrder.Language TauCeti

universe u

namespace HahnField

/-- The field `K` is embedded into the fixed field of the automorphism `σ` of `A`, it is relatively
algebraically closed in this fixed field, and it is not contained in the valuation ring `V`. -/
structure IsRelClosed (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A]
    (V : ValuationSubring A) (σ : A ≃+* A) : Prop where
  /-- The automorphism `σ` fixes the elements of `K`. -/
  apply_algebraMap (x : K) : σ (algebraMap K A x) = algebraMap K A x
  /-- Every fixed point of `σ` that is algebraic over `K` lies in `K`. -/
  mem_range (x : A) : IsAlgebraic K x → σ x = x → x ∈ Set.range (algebraMap K A)
  /-- The restriction of the valuation to `K` is nontrivial. -/
  exists_notMem : ∃ x : K, algebraMap K A x ∉ V

/-- A homomorphism of rings commutes with the evaluation of polynomials with integer
coefficients. -/
theorem map_aeval_int {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : ι → R)
    (P : MvPolynomial ι ℤ) : φ (aeval z P) = aeval (φ ∘ z) P :=
  comp_aeval_apply z φ.toIntAlgHom P

/-- An element is algebraic over the image of `K` if and only if it is algebraic over `K`. -/
theorem isAlgebraic_fieldRange_iff {K A : Type*} [Field K] [Field A] [Algebra K A] {x : A} :
    IsAlgebraic (algebraMap K A).fieldRange x ↔ IsAlgebraic K x :=
  isAlgebraic_ringHom_iff_of_comp_eq (algebraMap K A).rangeRestrictFieldEquiv (RingHom.id A)
    Function.injective_id (by ext; rfl)

namespace IsRelClosed

variable {A : Type u} [Field A] [IsAlgClosed A] {p f : ℕ} [Fact p.Prime] [CharP A p]
  {V : ValuationSubring A} {σ : A ≃+* A} {K : Type*} [Field K] [Algebra K A]

/-! ### Existential closedness -/

section Transfer

variable {ε : Type*} [Finite ε] {e : ε → A}

/-- Let `e` be a finite tuple of fixed points of `σ`, and let `P k` and `Q k` be finitely many pairs
of polynomials over `K`. Then there is a tuple `e'` in `K` such that the values of `P k` and `Q k`
are compared at `e'` in the same way as at `e`, for all `k`. -/
theorem exists_valuation_le_iff (hK : IsRelClosed K V σ) (hf : 0 < f)
    (hσ : IsFrobeniusLift (p ^ f) V σ) (he : ∀ i, σ (e i) = e i) {κ : Type*} [Finite κ]
    (P Q : κ → MvPolynomial ε K) :
    ∃ e' : ε → K, ∀ k, V.valuation (aeval e (P k)) ≤ V.valuation (aeval e (Q k)) ↔
      V.valuation (algebraMap K A (aeval e' (P k))) ≤
        V.valuation (algebraMap K A (aeval e' (Q k))) := by
  classical
  -- we replace `ε` by `Fin n`, and `K` by its image `κ₀` in `A`
  obtain ⟨n, ⟨ν⟩⟩ := Finite.exists_equiv_fin ε
  have := Fintype.ofFinite κ
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : K ≃+* (algebraMap K A).fieldRange, ∀ x, (κ₀ x : A) = algebraMap K A x :=
    ⟨(algebraMap K A).rangeRestrictFieldEquiv, fun x => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial ε K → MvPolynomial (Fin n) (algebraMap K A).fieldRange,
      ∀ R, F R = rename ν (map (κ₀ : K →+* _) R) := ⟨_, fun R => rfl⟩
  obtain ⟨e₁, he₁⟩ := exists_forall_valuation_le_iff p f hf V hσ (algebraMap K A).fieldRange
    (by rintro _ ⟨x, rfl⟩; exact hK.apply_algebraMap x)
    (fun x hx hσx => hK.mem_range x (isAlgebraic_fieldRange_iff.1 hx) hσx)
    (hK.exists_notMem.imp' _ fun x hx => ⟨⟨x, rfl⟩, hx⟩) (e ∘ ν.symm) (fun i => he _)
    (Finset.univ.image (F ∘ P) ∪ Finset.univ.image (F ∘ Q))
  have h₁ (R : MvPolynomial ε K) : aeval (e ∘ ν.symm) (F R) = aeval e R := by
    rw [hF, aeval_rename, Function.comp_assoc, ν.symm_comp_self, Function.comp_id, aeval_def,
      aeval_def, eval₂_map]
    congr 1
    ext x
    exact hκ₀ x
  have h₂ (R : MvPolynomial ε K) : ((aeval e₁ (F R) : (algebraMap K A).fieldRange) : A) =
      algebraMap K A (aeval (κ₀.symm ∘ e₁ ∘ ν) R) := by
    have h := map_aeval_eq_aeval_map (κ₀ : K →+* (algebraMap K A).fieldRange)
      (κ₀ : K →+* (algebraMap K A).fieldRange) (by ext; rfl) R (κ₀.symm ∘ e₁ ∘ ν)
    rw [hF, aeval_rename, ← hκ₀]
    refine congrArg Subtype.val (Eq.trans ?_ h.symm)
    congr 1
    ext i
    simp
  refine ⟨κ₀.symm ∘ e₁ ∘ ν, fun k => ?_⟩
  have h₃ := he₁ (F (P k)) (Finset.mem_union_left _ (Finset.mem_image_of_mem (F ∘ P)
    (Finset.mem_univ k))) (F (Q k)) (Finset.mem_union_right _ (Finset.mem_image_of_mem (F ∘ Q)
    (Finset.mem_univ k)))
  rwa [h₁, h₁, h₂, h₂] at h₃

/-- **Existential closedness.** Let `e` be a finite tuple of fixed points of `σ`, and let `θ j` be
finitely many quantifier-free formulas. The map `r j` assigns to every variable of `θ j` an element
of `K` or an entry of `e`. If every formula `θ j` holds for this assignment in the valued field
`(A, V)`, then there is a tuple `e'` in `K` such that every `θ j` holds in the valued field `K` if
the entries of `e` are replaced by the entries of `e'`. -/
theorem exists_realize (hK : IsRelClosed K V σ) (hf : 0 < f) (hσ : IsFrobeniusLift (p ^ f) V σ)
    (he : ∀ i, σ (e i) = e i) {J ι : Type*} [Finite J] {θ : J → valLang.Formula ι}
    (hθ : ∀ j, (θ j).IsQF) (r : J → ι → K ⊕ ε)
    (h : ∀ j, V.Realize (θ j) (Sum.elim (algebraMap K A) e ∘ r j)) :
    ∃ e' : ε → K, ∀ j, (V.comap (algebraMap K A)).Realize (θ j) (Sum.elim id e' ∘ r j) := by
  choose m P Q Θ hΘ using fun j => (hθ j).exists_realize_iff_valuation_le.{u}
  -- we substitute the parameters into the polynomials that occur in the formulas `θ j`
  let F (R : ∀ j, Fin (m j) → MvPolynomial ι ℤ) (x : Σ j, Fin (m j)) : MvPolynomial ε K :=
    aeval (Sum.elim C X ∘ r x.1) (R x.1 x.2)
  obtain ⟨e', he'⟩ := hK.exists_valuation_le_iff hf hσ he (F P) (F Q)
  have h₁ (R) (x : Σ j, Fin (m j)) : aeval e (F R x) =
      aeval (Sum.elim (algebraMap K A) e ∘ r x.1) (R x.1 x.2) := by
    refine (map_aeval_int (aeval e : MvPolynomial ε K →ₐ[K] A).toRingHom _ _).trans ?_
    congr 2
    rw [← Function.comp_assoc, Sum.comp_elim]
    congr 2 <;> ext <;> simp
  have h₂ (R) (x : Σ j, Fin (m j)) : algebraMap K A (aeval e' (F R x)) =
      aeval (algebraMap K A ∘ Sum.elim id e' ∘ r x.1) (R x.1 x.2) := by
    refine (congrArg (algebraMap K A) (map_aeval_int
      (aeval e' : MvPolynomial ε K →ₐ[K] K).toRingHom _ _)).trans ?_
    rw [map_aeval_int]
    congr 3
    rw [← Function.comp_assoc, Sum.comp_elim]
    congr 2 <;> ext <;> simp
  refine ⟨e', fun j => ?_⟩
  rw [V.realize_comap_iff _ (hθ j)]
  refine (hΘ j A V _).2 ?_
  have h₃ := (hΘ j A V _).1 (h j)
  convert h₃ using 2
  ext k
  have h₄ := he' ⟨j, k⟩
  rw [h₁, h₁, h₂, h₂] at h₄
  exact h₄.symm

end Transfer

/-! ### Change of the Frobenius lift -/

/-- If `K` is relatively algebraically closed in the fixed field of the `q`-Frobenius lift `σ` of
`(A, V)`, then also in the fixed field of every other `q`-Frobenius lift `τ` of `(A, V)` that fixes
the elements of `K`. In fact, `σ` and `τ` agree on the algebraic closure of `K` in `A`. -/
theorem of_isFrobeniusLift {τ : A ≃+* A} (hK : IsRelClosed K V σ) (hf : 0 < f)
    (hσ : IsFrobeniusLift (p ^ f) V σ) (hτ : IsFrobeniusLift (p ^ f) V τ)
    (hτK : ∀ x : K, τ (algebraMap K A x) = algebraMap K A x) : IsRelClosed K V τ := by
  refine ⟨hτK, fun x hx hτx => hK.mem_range x hx ?_, hK.exists_notMem⟩
  let E := algebraicClosure K A
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : CharP E p := (algebraMap E A).charP (algebraMap E A).injective p
  let σ₁ : E ≃ₐ[K] E := (AlgEquiv.ofCommutes σ hK.apply_algebraMap).restrictNormal E
  let τ₁ : E ≃ₐ[K] E := (AlgEquiv.ofCommutes τ hτK).restrictNormal E
  have hσ₁ (y : E) : (σ₁ y : A) = σ y := AlgEquiv.restrictNormal_commutes _ E y
  have hτ₁ (y : E) : (τ₁ y : A) = τ y := AlgEquiv.restrictNormal_commutes _ E y
  have key : (σ₁ : E ≃+* E) = τ₁ := by
    refine ringEquiv_eq_of_fixed (p := p) hf (fun y => exists_iterate_eq_of_isAlgebraic _
      σ₁.commutes (Algebra.IsAlgebraic.isAlgebraic y)) (fun y hy => ?_) (fun n ζ hn hζ => ?_)
      fun n ζ hn hζ => ?_
    · obtain ⟨w, hw⟩ := hK.mem_range y (mem_algebraicClosure_iff.1 y.2)
        ((hσ₁ y).symm.trans (congrArg Subtype.val hy))
      refine Subtype.ext ((hτ₁ y).trans ?_)
      rw [← hw, hτK]
    · exact Subtype.ext ((hσ₁ ζ).trans (hσ.apply_eq_pow hn (congrArg Subtype.val hζ)))
    · exact Subtype.ext ((hτ₁ ζ).trans (hτ.apply_eq_pow hn (congrArg Subtype.val hζ)))
  have h := congrArg Subtype.val (RingEquiv.congr_fun key ⟨x, mem_algebraicClosure_iff.2 hx⟩)
  exact (hσ₁ _).symm.trans (h.trans ((hτ₁ _).trans hτx))

end IsRelClosed

end HahnField
