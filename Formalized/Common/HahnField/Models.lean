module

public import Formalized.Common.HahnField.Defs
public import Formalized.Common.HahnField.FrobeniusLift
public import Mathlib.GroupTheory.Divisible
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.ModelTheory.Ultraproducts
public import TauCeti.RingTheory.HahnSeries.Map
import Formalized.Common.HahnValuation
import Formalized.Common.ValuedFieldEmbedding
import Formalized.Common.HahnField.NewValue
import Mathlib.FieldTheory.AlgebraicClosure
import PaperLib.ModelTheory.Saturation.Frayne
import PaperLib.RingTheory.NovikovSeries.HahnEmbedding
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# The models of the theory of `F⟦Γ⟧` and Frobenius lifts

Let `F` be a finite field with `q` elements, and let `Γ` be a divisible ordered abelian group that
is not zero, for example `ℚ`. Let `HahnField.hahnSeriesTheory Γ F` be the theory of the valued field
`F⟦Γ⟧` of Hahn series. We describe its models as subfields of algebraically closed valued fields
with a `q`-Frobenius lift.

## Main results

* `HahnField.exists_isFrobeniusLift`: every model `U` of the theory is a valued subfield of an
  algebraically closed valued field `A` with a `q`-Frobenius lift `σ` that fixes the elements of
  `U`. Moreover, all fixed points of `σ` that are algebraic over `U` lie in `U`.
* `HahnField.mem_fieldRange_of_isAlgebraic`: the last statement holds for *every* embedding of a
  model into the fixed field of a `q`-Frobenius lift of an algebraically closed valued field.

## Idea of the proof

Let `k` be an algebraic closure of `F`. By a theorem of Mac Lane, which is proved in the library
PaperLib, the field `k⟦Γ⟧` is algebraically closed, because `Γ` is divisible. The automorphism of
`k⟦Γ⟧` that maps every coefficient `c` to `c ^ q` is a `q`-Frobenius lift, and `F⟦Γ⟧` is its fixed
field. By Frayne's theorem, `U` has an elementary embedding into an ultrapower of `F⟦Γ⟧`. This
ultrapower is the fixed field of the Frobenius lift that is induced on the ultrapower `A` of
`k⟦Γ⟧`. Let a fixed point be algebraic over `U`. Then its minimal polynomial over `U` has a root in
the ultrapower of `F⟦Γ⟧`, hence also in `U`. So it is linear, and the fixed point lies in `U`.

For the second result we compare the given embedding of `U` into a field `A'` with the embedding
into `A`. The algebraic closures of `U` in `A'` and in `A` are isomorphic over `U`. So the algebraic
closure in `A'` has two automorphisms, the restriction of the given Frobenius lift and the one that
comes from `A`. They agree by `HahnField.ringEquiv_eq_of_fixed`, and the fixed field of the second
one is `U`.
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language TauCeti
open scoped HahnSeries

universe u v w

namespace HahnField

/-! ### Ultrapowers of valued fields -/

/-- **Ultrapowers of valued fields.** Let `V` be a valuation ring of `K`. The ultrapower of `K`, as
a structure for the language of valued fields, is the field of germs with the valuation ring
`V.germ D`. -/
theorem valStructure_germ {K : Type*} [Field K] (V : ValuationSubring K) {I : Type*}
    (D : Ultrafilter I) :
    (V.germ D).valStructure =
      @Ultraproduct.structure I (fun _ => K) D valLang (fun _ => V.valStructure) := by
  let := V.valStructure
  refine Structure.ext ?_ ?_
  · funext n g x
    choose y hy using fun i => Quotient.exists_rep (x i)
    obtain rfl := funext hy
    rcases g with g | g
    · refine Eq.trans ?_ (Ultraproduct.funMap_cast (M := fun _ => K) (u := D) (L := valLang)
        (.inl g) y).symm
      refine Eq.trans ?_ (congrArg (fun z : I → K => (z : (D : Filter I).Germ K)) (funext fun a =>
        congrFun (V.valStructure_funMap g).symm fun i => y i a))
      rw [ValuationSubring.valStructure_funMap]
      cases g <;> rfl
    · exact g.elim
  · funext n r x
    choose y hy using fun i => Quotient.exists_rep (x i)
    obtain rfl := funext hy
    rcases r with r | r
    · exact r.elim
    · cases r
      refine propext (((V.germ D).valStructure_relMap_valDvd_iff_exists _).trans ⟨?_, fun h => ?_⟩)
      · rintro ⟨a, ha, h⟩
        revert ha h
        refine a.inductionOn fun a ha h => ?_
        have h' : ∀ᶠ i in (D : Filter I), a i * y 0 i = y 1 i := Quotient.exact h
        filter_upwards [ha, h'] with i ha h using
          (V.valStructure_relMap_valDvd_iff_exists _).2 ⟨a i, ha, h⟩
      · have h' : ∀ᶠ i in (D : Filter I), ∃ a, a ∈ V ∧ a * y 0 i = y 1 i :=
          h.mono fun i hi => (V.valStructure_relMap_valDvd_iff_exists _).1 hi
        obtain ⟨a, ha⟩ := h'.choice
        exact ⟨((a : I → K) : (D : Filter I).Germ K), ha.mono fun i hi => hi.1,
          Quotient.sound (ha.mono fun i hi => hi.2)⟩

/-! ### Elementary embeddings of valued fields -/

/-- The sentence of the language of valued fields that says that the valuation ring is not the whole
field. -/
def notTopSentence : valLang.Sentence :=
  ∃' ∼(valDvd.boundedFormula₂ (Term.func (.inl Ring.oneFunc) ![]) &0)

theorem realize_notTopSentence {K : Type*} [Field K] (V : ValuationSubring K) :
    letI := V.valStructure
    K ⊨ notTopSentence ↔ ∃ x, x ∉ V := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have h (x : Fin 0 → K) : Structure.funMap (L := valLang) (.inl Ring.oneFunc) x = 1 := by
    rw [V.valStructure_funMap]
    exact Ring.CompatibleRing.funMap_one x
  simp only [notTopSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_rel₂, Term.realize, h]
  refine exists_congr fun x => not_congr ?_
  rw [← V.valStructure_relMap_valDvd_one_iff]
  rfl

/-- The formula of the language of valued fields that says that the monic polynomial of degree `n`
with the coefficients `x 0, …, x (n - 1)` has a root. -/
noncomputable def hasRootFormula (n : ℕ) : valLang.BoundedFormula Empty n :=
  (LHom.sumInl : Language.ring →ᴸ valLang).onBoundedFormula
    (∃' ((Ring.termOfFreeCommRing (Field.genericMonicPoly n)).relabel Sum.inr =' 0))

theorem realize_hasRootFormula {K : Type*} [Field K] (V : ValuationSubring K) {n : ℕ}
    (v : Empty → K) (c : Fin n → K) :
    letI := V.valStructure
    (hasRootFormula n).Realize v c ↔ ∃ y, y ^ n + ∑ i : Fin n, c i * y ^ (i : ℕ) = 0 := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  rw [hasRootFormula, LHom.realize_onBoundedFormula]
  simp [Field.genericMonicPoly]

/-- The value of a monic polynomial in terms of its other coefficients. -/
theorem eval_eq_pow_add_sum {R : Type*} [Semiring R] {P : R[X]} (hP : P.Monic) (y : R) :
    P.eval y = y ^ P.natDegree + ∑ i : Fin P.natDegree, P.coeff i * y ^ (i : ℕ) := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, add_comm,
    Finset.sum_range]

/-- **Elementary embeddings of valued fields.** An elementary embedding of a field `K` with a
valuation ring `W` into a field `L` with a valuation ring `V` is a homomorphism of rings, `W` is the
preimage of `V`, and a monic polynomial over `K` that has a root in `L` has a root in `K`. -/
theorem exists_ringHom_of_elementaryEmbedding {K L : Type*} [Field K] [Field L]
    {W : ValuationSubring K} {V : ValuationSubring L}
    (j : @ElementaryEmbedding valLang K L W.valStructure V.valStructure) :
    ∃ e : K →+* L, (∀ x, e x = j x) ∧ V.comap e = W ∧
      ∀ P : K[X], P.Monic → (∃ y, (P.map e).eval y = 0) → ∃ x, P.eval x = 0 := by
  let := W.valStructure
  let := V.valStructure
  obtain ⟨e, he, hW⟩ := W.exists_ringHom_eq V j.toEmbedding
  refine ⟨e, he, hW, fun P hP ⟨y, hy⟩ => ?_⟩
  have h := j.map_boundedFormula (hasRootFormula P.natDegree) default fun i => P.coeff i
  rw [realize_hasRootFormula, realize_hasRootFormula] at h
  obtain ⟨x, hx⟩ := h.1 ⟨y, by
    rw [eval_eq_pow_add_sum (hP.map e), hP.natDegree_map] at hy
    simpa [he] using hy⟩
  exact ⟨x, by rwa [eval_eq_pow_add_sum hP]⟩

/-- Let `e : K →+* L` be a homomorphism of fields, and let `y` be algebraic over the image of `K`.
If every monic polynomial over `K` with the root `y` has a root in `K`, then `y` lies in the image
of `K`. -/
theorem mem_fieldRange_of_forall_exists_root {K L : Type*} [Field K] [Field L] {e : K →+* L} {y : L}
    (hy : IsAlgebraic e.fieldRange y)
    (h : ∀ P : K[X], P.Monic → (P.map e).eval y = 0 → ∃ x, P.eval x = 0) : y ∈ e.fieldRange := by
  let := e.toAlgebra
  have hy' : IsAlgebraic K y :=
    (isAlgebraic_ringHom_iff_of_comp_eq e.rangeRestrictFieldEquiv (RingHom.id L)
      Function.injective_id rfl).1 hy
  obtain ⟨x, hx⟩ := h (minpoly K y) (minpoly.monic hy'.isIntegral) (by
    rw [eval_map]; exact minpoly.aeval K y)
  exact minpoly.degree_eq_one_iff.1
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hy'.isIntegral) hx)

/-! ### The Frobenius lift of the Hahn field -/

variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Hahn

variable {k : Type*} [Field k]

/-- **Mac Lane's theorem.** Let `Γ` be divisible, and let `k` be an algebraically closed field. Then
the field `k⟦Γ⟧` of Hahn series is algebraically closed. -/
instance isAlgClosed_hahnSeries [IsDivisibleBy Γ ℕ] [IsAlgClosed k] : IsAlgClosed k⟦Γ⟧ :=
  HahnSeries.isAlgClosed_of_isAlgClosed_of_divisibleBy

/-- An automorphism that is applied to the coefficients of a series does not change its value. -/
theorem valuation_mapRingEquiv (φ : k ≃+* k) (x : k⟦Γ⟧) :
    HahnSeries.valuation Γ k (HahnSeries.mapRingEquiv φ x) = HahnSeries.valuation Γ k x := by
  have h : (HahnSeries.mapRingEquiv φ x : k⟦Γ⟧).orderTop = x.orderTop := by
    rw [HahnSeries.mapRingEquiv_apply]
    exact HahnSeries.orderTop_mapRingHom_of_injective x φ.injective
  exact le_antisymm (HahnSeries.valuation_le_valuation_iff.2 h.ge)
    (HahnSeries.valuation_le_valuation_iff.2 h.le)

/-- **The Frobenius lift of the Hahn field.** If the map `c ↦ c ^ q` is an automorphism `φ` of `k`,
then the automorphism of `k⟦Γ⟧` that applies `φ` to the coefficients is a `q`-Frobenius lift. -/
theorem isFrobeniusLift_mapRingEquiv {p f : ℕ} [Fact p.Prime] [CharP k p] {φ : k ≃+* k}
    (hφ : ∀ c, φ c = c ^ p ^ f) :
    IsFrobeniusLift (p ^ f) (hahnSeriesRing Γ k) (HahnSeries.mapRingEquiv φ) where
  mem_iff x := by
    rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff,
      valuation_mapRingEquiv]
  lt_one x hx := by
    rw [← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
    -- `x` is the sum of a constant `c` and a series `y` with positive exponents
    obtain ⟨c, hc⟩ : ∃ c : k, HahnSeries.valuation Γ k (x - HahnSeries.C c) < 1 :=
      HahnSeries.exists_valuation_sub_lt_one ((Valuation.mem_valuationSubring_iff _ x).1 hx)
    obtain ⟨y, rfl⟩ : ∃ y, x = HahnSeries.C c + y := ⟨_, (add_sub_cancel _ x).symm⟩
    rw [add_sub_cancel_left] at hc
    have h : HahnSeries.mapRingEquiv φ (HahnSeries.C c : k⟦Γ⟧) = HahnSeries.C c ^ p ^ f := by
      rw [← map_pow, ← hφ, HahnSeries.mapRingEquiv_apply, HahnSeries.mapRingHom_apply]
      exact HahnSeries.map_C c (φ : k →+* k)
    rw [map_add, h, add_pow_char_pow, add_sub_add_left_eq_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rwa [valuation_mapRingEquiv]
    · rw [map_pow]
      exact pow_lt_one₀ zero_le hc (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

variable {F : Type*} [Field F]

/-- Let `φ` be an automorphism of `k` whose fixed points lie in the image of a field `F`. Then the
fixed points of the automorphism of `k⟦Γ⟧` that applies `φ` to the coefficients lie in the image of
`F⟦Γ⟧`. -/
theorem exists_mapRingHom_eq_of_apply_eq {i : F →+* k} {φ : k ≃+* k}
    (hφ : ∀ c, φ c = c → ∃ a, i a = c) {x : k⟦Γ⟧} (hx : HahnSeries.mapRingEquiv φ x = x) :
    ∃ y : F⟦Γ⟧, HahnSeries.mapRingHom i y = x := by
  refine HahnSeries.mem_map_rangeS.2 fun g => hφ _ ?_
  have h := congrArg (fun z : k⟦Γ⟧ => z.coeff g) hx
  rwa [HahnSeries.mapRingEquiv_apply, HahnSeries.coeff_mapRingHom] at h

/-- For a subfield `F` of `k`, the valuation ring of `F⟦Γ⟧` is the restriction of the valuation ring
of `k⟦Γ⟧`. -/
theorem mapRingHom_mem_hahnSeriesRing_iff (i : F →+* k) (x : F⟦Γ⟧) :
    HahnSeries.mapRingHom i x ∈ hahnSeriesRing Γ k ↔ x ∈ hahnSeriesRing Γ F := by
  have h₁ := HahnSeries.valuation_le_exp_neg_iff (x := (HahnSeries.mapRingHom i x : k⟦Γ⟧)) 0
  have h₂ := HahnSeries.valuation_le_exp_neg_iff (x := x) 0
  rw [neg_zero, WithZero.exp_zero] at h₁ h₂
  rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff, h₁, h₂,
    HahnSeries.orderTop_mapRingHom_of_injective x i.injective]

/-- For a subfield `F` of `k`, the valuation ring of `F⟦ℚ⟧` is the restriction of the valuation ring
of `k⟦ℚ⟧`. -/
theorem mapRingHom_mem_hahnRing_iff (i : F →+* k) (x : F⟦ℚ⟧) :
    HahnSeries.mapRingHom i x ∈ hahnRing k ↔ x ∈ hahnRing F :=
  mapRingHom_mem_hahnSeriesRing_iff i x

end Hahn

/-! ### Models as subfields of fixed fields of Frobenius lifts -/

variable [IsDivisibleBy Γ ℕ] [Nontrivial Γ]

/-- A version of `HahnField.exists_isFrobeniusLift` for a model that is given as a field `U` with a
valuation ring `W`. -/
theorem exists_isFrobeniusLift_of_valuationSubring (F : Type u) [Field F] [Finite F] (p : ℕ)
    [CharP F p] {U : Type w} [Field U] (W : ValuationSubring U)
    (hU : letI := W.valStructure; U ⊨ hahnSeriesTheory Γ F) :
    ∃ (A : Type (max u v w)) (_ : Field A) (_ : IsAlgClosed A) (_ : CharP A p)
      (V : ValuationSubring A) (σ : A ≃+* A) (e : U →+* A),
      IsFrobeniusLift (Nat.card F) V σ ∧ (∃ x, e x ∉ V) ∧ (∀ x, σ (e x) = e x) ∧
      (∀ x, IsAlgebraic e.fieldRange x → σ x = x → x ∈ e.fieldRange) ∧ V.comap e = W := by
  let := W.valStructure
  let := (hahnSeriesRing Γ F).valStructure
  -- Frayne's theorem: `U` has an elementary embedding into an ultrapower of `F⟦Γ⟧`
  have : U ⊨ valLang.completeTheory F⟦Γ⟧ := hU
  have hUF : U ≅[valLang] F⟦Γ⟧ :=
    elementarilyEquivalent_iff.2 fun φ => realize_iff_of_model_completeTheory F⟦Γ⟧ U φ
  obtain ⟨I, D, ⟨j⟩⟩ := hUF.exists_ultrapower_elementaryEmbedding
  obtain ⟨e₀, -, hW, hroot⟩ := exists_ringHom_of_elementaryEmbedding (W := W)
    (V := (hahnSeriesRing Γ F).germ D) (by rw [valStructure_germ]; exact j)
  obtain ⟨u, hu⟩ : ∃ u, u ∉ W := (realize_notTopSentence W).1
    ((hUF.realize_sentence notTopSentence).2
      ((realize_notTopSentence (hahnSeriesRing Γ F)).2 (exists_notMem_hahnSeriesRing Γ F)))
  -- the Frobenius automorphism of an algebraic closure `k` of `F`
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨f, hp, hf⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card] at hf
  have : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure F
  have : CharP k p := charP_of_injective_algebraMap (algebraMap F k).injective p
  let φ : k ≃+* k := (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv
  have hφ (c : k) : φ c = c ^ p ^ (f : ℕ) := by
    rw [← hf, Nat.card_eq_fintype_card]
    rfl
  have hφF (c : k) : φ c = c ↔ ∃ a, algebraMap F k a = c := by
    rw [hφ, ← hf]
    exact FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap c
  -- the ultrapower of `F⟦Γ⟧` is a valued subfield of the ultrapower of `k⟦Γ⟧`
  let i : F⟦Γ⟧ →+* k⟦Γ⟧ := HahnSeries.mapRingHom (algebraMap F k)
  let i' : (D : Filter I).Germ F⟦Γ⟧ →+* (D : Filter I).Germ k⟦Γ⟧ := i.mapGerm (D : Filter I)
  have hi' : Function.Injective i' := i.mapGerm_injective _ i.injective
  have hic (g : I → F⟦Γ⟧) : i' g = ((fun a => i (g a) : I → k⟦Γ⟧) : (D : Filter I).Germ k⟦Γ⟧) :=
    i.mapGerm_coe _ g
  have hV : ((hahnSeriesRing Γ k).germ D).comap i' = (hahnSeriesRing Γ F).germ D := by
    ext x
    refine x.inductionOn fun g => ?_
    rw [ValuationSubring.mem_comap, hic]
    exact Filter.eventually_congr
      (.of_forall fun a => mapRingHom_mem_hahnSeriesRing_iff (algebraMap F k) (g a))
  -- it is the fixed field of the Frobenius lift `σ`
  let σ := (HahnSeries.mapRingEquiv φ : k⟦Γ⟧ ≃+* k⟦Γ⟧).mapGerm (D : Filter I)
  have hσ : IsFrobeniusLift (p ^ (f : ℕ)) ((hahnSeriesRing Γ k).germ D) σ :=
    (isFrobeniusLift_mapRingEquiv hφ).germ D
  have hσc (g : I → k⟦Γ⟧) : σ g =
      ((fun a => HahnSeries.mapRingEquiv φ (g a) : I → k⟦Γ⟧) : (D : Filter I).Germ k⟦Γ⟧) :=
    (HahnSeries.mapRingEquiv φ).mapGerm_coe _ g
  have hσi (z : (D : Filter I).Germ F⟦Γ⟧) : σ (i' z) = i' z := by
    refine z.inductionOn fun g => ?_
    rw [hic, hσc]
    refine congrArg _ (funext fun a => HahnSeries.ext (funext fun n => ?_))
    rw [HahnSeries.mapRingEquiv_apply, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom]
    exact (hφF _).2 ⟨_, rfl⟩
  have hfix {x : (D : Filter I).Germ k⟦Γ⟧} (hx : σ x = x) : ∃ z, i' z = x := by
    revert hx
    refine x.inductionOn fun g hx => ?_
    rw [hσc] at hx
    have h : ∀ᶠ a in (D : Filter I), ∃ y, i y = g a := (Filter.Germ.coe_eq.1 hx).mono fun a ha =>
      exists_mapRingHom_eq_of_apply_eq (fun c => (hφF c).1) ha
    obtain ⟨y, hy⟩ := h.choice
    exact ⟨(y : I → F⟦Γ⟧), (hic y).trans (Filter.Germ.coe_eq.2 hy)⟩
  have hVe : ((hahnSeriesRing Γ k).germ D).comap (i'.comp e₀) = W := by
    rw [← ValuationSubring.comap_comap, hV, hW]
  refine ⟨(D : Filter I).Germ k⟦Γ⟧, inferInstance, inferInstance, inferInstance,
    (hahnSeriesRing Γ k).germ D, σ, i'.comp e₀, hf ▸ hσ, ⟨u, fun h => hu ?_⟩, fun x => hσi _,
    fun x hx hσx => mem_fieldRange_of_forall_exists_root hx fun P hP hPx => hroot P hP ?_, hVe⟩
  · rw [← hVe]
    exact h
  · obtain ⟨z, rfl⟩ := hfix hσx
    refine ⟨z, hi' ?_⟩
    rw [map_zero, ← hPx, ← Polynomial.map_map, eval_map_apply]

/-- **Models lie in fixed fields of Frobenius lifts, relatively algebraically closed.** Let `F` be a
finite field with `q` elements, let `Γ` be a divisible ordered abelian group that is not zero, and
let `U` be a model of the theory of the valued field `F⟦Γ⟧`. Then `U` is a subfield of an
algebraically closed valued field `A` with a `q`-Frobenius lift `σ` such that the structure of `U`
is the restriction of the structure of `A`, the valuation is not trivial on `U`, `σ` fixes the
elements of `U`, and all fixed points of `σ` that are algebraic over `U` lie in `U`. -/
theorem exists_isFrobeniusLift (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p]
    (U : Type w) [S : valLang.Structure U] [Nonempty U] (hU : U ⊨ hahnSeriesTheory Γ F) :
    ∃ (A : Type (max u v w)) (_ : Field A) (_ : IsAlgClosed A) (_ : CharP A p)
      (V : ValuationSubring A) (σ : A ≃+* A) (_ : Field U) (e : U →+* A),
      IsFrobeniusLift (Nat.card F) V σ ∧ (∃ x, e x ∉ V) ∧ (∀ x, σ (e x) = e x) ∧
      (∀ x, IsAlgebraic e.fieldRange x → σ x = x → x ∈ e.fieldRange) ∧
      (V.comap e).valStructure = S := by
  have : U ⊨ Theory.valuedField := by
    let := (hahnSeriesRing Γ F).valStructure
    exact hU.mono (Theory.completeTheory.subset (M := F⟦Γ⟧))
  obtain ⟨hF, W, rfl⟩ := exists_valStructure_eq U
  obtain ⟨A, hA₁, hA₂, hA₃, V, σ, e, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_isFrobeniusLift_of_valuationSubring F p W hU
  exact ⟨A, hA₁, hA₂, hA₃, V, σ, hF, e, h₁, h₂, h₃, h₄, by rw [h₅]⟩

/-- **Models are relatively algebraically closed in all fixed fields of Frobenius lifts.** Let `F`
be a finite field with `q` elements, let `Γ` be a divisible ordered abelian group that is not zero,
and let `U` be a model of the theory of the valued field `F⟦Γ⟧`. Let `U` be embedded, as a valued
field, into the fixed field of a `q`-Frobenius lift `σ` of an algebraically closed valued field.
Then all fixed points of `σ` that are algebraic over `U` lie in `U`. -/
theorem mem_fieldRange_of_isAlgebraic {F : Type u} [Field F] [Finite F] {p : ℕ} [CharP F p]
    {U : Type w} [S : valLang.Structure U] [Nonempty U] (hU : U ⊨ hahnSeriesTheory Γ F) {A : Type*}
    [Field A] [IsAlgClosed A] [CharP A p] {V : ValuationSubring A} {σ : A ≃+* A}
    (hσ : IsFrobeniusLift (Nat.card F) V σ) [Field U] (e : U →+* A)
    (he : (V.comap e).valStructure = S) (hσe : ∀ x, σ (e x) = e x) {x : A}
    (hx : IsAlgebraic e.fieldRange x) (hσx : σ x = x) : x ∈ e.fieldRange := by
  subst he
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨f, hp, hf⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card] at hf
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A₀, _, _, _, V₀, σ₀, e₀, hσ₀, -, hσe₀, hfix, -⟩ :=
    exists_isFrobeniusLift_of_valuationSubring F p (V.comap e) hU
  rw [hf] at hσ hσ₀
  let := e.toAlgebra
  let := e₀.toAlgebra
  have hC {y : A} : IsAlgebraic e.fieldRange y ↔ IsAlgebraic U y :=
    isAlgebraic_ringHom_iff_of_comp_eq e.rangeRestrictFieldEquiv (RingHom.id A)
      Function.injective_id rfl
  have hC₀ {y : A₀} : IsAlgebraic e₀.fieldRange y ↔ IsAlgebraic U y :=
    isAlgebraic_ringHom_iff_of_comp_eq e₀.rangeRestrictFieldEquiv (RingHom.id A₀)
      Function.injective_id rfl
  -- the algebraic closures of `U` in `A` and in `A₀`, and the automorphisms induced on them
  let B := algebraicClosure U A
  let B₀ := algebraicClosure U A₀
  let ψ : B ≃ₐ[U] B₀ := IsAlgClosure.equiv U B B₀
  let τ : B ≃ₐ[U] B := (AlgEquiv.ofCommutes σ hσe).algebraicClosure
  let τ₀ : B₀ ≃ₐ[U] B₀ := (AlgEquiv.ofCommutes σ₀ hσe₀).algebraicClosure
  let ρ : B ≃ₐ[U] B := (ψ.trans τ₀).trans ψ.symm
  have hψρ (y : B) : ψ (ρ y) = τ₀ (ψ y) := ψ.apply_symm_apply _
  have hτ₀ (y : B₀) : ((τ₀ y : B₀) : A₀) = σ₀ y := rfl
  -- the fixed points of `ρ` lie in `U`
  have hρ {y : B} (hy : ρ y = y) : ∃ a, algebraMap U B a = y := by
    have h : σ₀ (ψ y) = ψ y := by rw [← hτ₀, ← hψρ, hy]
    obtain ⟨a, ha⟩ := hfix _ (hC₀.2 (mem_algebraicClosure_iff.1 (ψ y).2)) h
    exact ⟨a, ψ.injective ((ψ.commutes a).trans (Subtype.ext ha))⟩
  -- so `ρ` is the restriction `τ` of `σ`
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed U
  have : CharP B p := (algebraMap B A).charP (algebraMap B A).injective p
  have hρτ : ρ.toRingEquiv = τ.toRingEquiv := by
    refine ringEquiv_eq_of_fixed (p := p) (f := f) f.pos (fun y => ?_) (fun y hy => ?_)
      (fun n ζ hn hζ => ψ.injective (Subtype.ext ?_)) (fun n ζ hn hζ => Subtype.ext ?_)
    · exact exists_iterate_eq_of_isAlgebraic ρ.toRingEquiv ρ.commutes
        (Algebra.IsAlgebraic.isAlgebraic (R := U) y)
    · obtain ⟨a, rfl⟩ := hρ hy
      exact τ.commutes a
    · have h : ((ψ ζ : B₀) : A₀) ^ p ^ n = ψ ζ := by
        rw [← SubmonoidClass.coe_pow, ← map_pow, hζ]
      refine (congrArg Subtype.val (hψρ ζ)).trans ((hσ₀.apply_eq_pow hn h).trans ?_)
      rw [map_pow, SubmonoidClass.coe_pow]
    · have h : (ζ : A) ^ p ^ n = ζ := by rw [← SubmonoidClass.coe_pow, hζ]
      exact hσ.apply_eq_pow hn h
  let y : B := ⟨x, mem_algebraicClosure_iff.2 (hC.1 hx)⟩
  have hy : τ y = y := Subtype.ext hσx
  obtain ⟨a, ha⟩ := hρ ((DFunLike.congr_fun hρτ y).trans hy)
  exact ⟨a, congrArg Subtype.val ha⟩

end HahnField
