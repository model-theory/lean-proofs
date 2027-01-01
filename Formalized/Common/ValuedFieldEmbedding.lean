module

public import Formalized.Common.RingHomTerm
public import Formalized.Common.ValuedFieldNIP
import Formalized.Vendor.TauCeti.ModelTheory.Supplement

/-!
# Embeddings of valued fields as embeddings of structures

A field `K` with a valuation ring `V` is a structure for the language `TauCeti.valLang` of valued
fields, see `ValuationSubring.valStructure`. We show that the embeddings of these structures are the
homomorphisms of fields that are compatible with the valuation rings. So quantifier-free formulas
can be transferred along such homomorphisms.

## Main definitions and results

* `ValuationSubring.Realize`: a tuple of elements of `K` satisfies a formula in the field `K` with
  the valuation ring `V`.
* `ValuationSubring.isExpansionOn_valStructure`: the structure of a valued field expands every
  compatible structure of a ring.
* `ValuationSubring.comapEmbedding`: a homomorphism `e : K →+* L` of fields is an embedding of
  structures if `K` carries the restriction `V.comap e` of the valuation ring `V` of `L`.
* `ValuationSubring.realize_comap_iff`, `ValuationSubring.realize_iff_of_valStructure_comap_eq`: the
  transfer of quantifier-free formulas.
* `ValuationSubring.exists_ringHom_eq`: every embedding of structures between valued fields is given
  by such a homomorphism of fields.
* `ValuationSubring.exists_isQF_realize_iff_valuation_le`: the comparison of the values of two
  polynomials is expressed by a quantifier-free formula. This is a converse of
  `FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_valuation_le`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure TauCeti

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

/-- The tuple `z` satisfies the formula `θ` in the field `K` with the valuation ring `V`. -/
def Realize (V : ValuationSubring K) {ι : Type*} (θ : valLang.Formula ι) (z : ι → K) : Prop :=
  letI := V.valStructure
  θ.Realize z

/-- The structure of a valued field expands every structure of the language of rings that is
compatible with the ring operations of the field. -/
theorem isExpansionOn_valStructure (V : ValuationSubring K) [S : Ring.CompatibleRing K] :
    @LHom.IsExpansionOn Language.ring valLang LHom.sumInl K S.toStructure V.valStructure := by
  let := V.valStructure
  refine ⟨fun {n} f x => (congrFun (V.valStructure_funMap f) x).trans ?_,
    fun {n} r => isEmptyElim r⟩
  cases f with
  | add => exact ((Ring.compatibleRingOfRing K).funMap_add x).trans (S.funMap_add x).symm
  | mul => exact ((Ring.compatibleRingOfRing K).funMap_mul x).trans (S.funMap_mul x).symm
  | neg => exact ((Ring.compatibleRingOfRing K).funMap_neg x).trans (S.funMap_neg x).symm
  | zero => exact ((Ring.compatibleRingOfRing K).funMap_zero x).trans (S.funMap_zero x).symm
  | one => exact ((Ring.compatibleRingOfRing K).funMap_one x).trans (S.funMap_one x).symm

/-- For the restriction of a valuation ring, divisibility is tested in the larger field. -/
theorem relMap_valDvd_comap_iff (V : ValuationSubring L) (e : K →+* L) (x : Fin 2 → K) :
    @RelMap valLang L V.valStructure 2 valDvd (e ∘ x) ↔
      @RelMap valLang K (V.comap e).valStructure 2 valDvd x := by
  rw [valStructure_relMap_valDvd_iff, valStructure_relMap_valDvd_iff]
  simp [mem_comap]

/-- A homomorphism `e : K →+* L` of fields and a valuation ring `V` of `L` give an embedding of
valued fields, if `K` carries the restriction of `V`. -/
def comapEmbedding (V : ValuationSubring L) (e : K →+* L) :
    @Embedding valLang K L (V.comap e).valStructure V.valStructure :=
  letI := (V.comap e).valStructure
  letI := V.valStructure
  { toFun := e
    inj' := e.injective
    map_fun' := fun {n} f x => by
      let := Ring.compatibleRingOfRing K
      let := Ring.compatibleRingOfRing L
      rcases f with f | f
      · rw [valStructure_funMap, valStructure_funMap]
        exact (FirstOrder.Ring.homOfRingHom e).map_fun f x
      · exact f.elim
    map_rel' := fun {n} r x => by
      rcases r with r | r
      · exact r.elim
      · cases r
        exact V.relMap_valDvd_comap_iff e x }

/-- A quantifier-free formula holds for a tuple of a subfield if and only if it holds in the larger
valued field. -/
theorem realize_comap_iff (V : ValuationSubring L) (e : K →+* L) {ι : Type*}
    {θ : valLang.Formula ι} (hθ : θ.IsQF) (z : ι → K) :
    (V.comap e).Realize θ z ↔ V.Realize θ (e ∘ z) :=
  letI := (V.comap e).valStructure
  letI := V.valStructure
  (hθ.realize_formula_embedding (V.comapEmbedding e)).symm

/-- If the structure of `K` is given by the restriction of `V`, then a quantifier-free formula holds
at a tuple in `K` if and only if it holds at the image of the tuple in the valued field `(L, V)`. -/
theorem realize_iff_of_valStructure_comap_eq [S : valLang.Structure K] (V : ValuationSubring L)
    (e : K →+* L) (h : (V.comap e).valStructure = S) {ι : Type*} {θ : valLang.Formula ι}
    (hθ : θ.IsQF) (z : ι → K) : θ.Realize z ↔ V.Realize θ (e ∘ z) := by
  rw [← V.realize_comap_iff e hθ z, Realize, h]

/-- Every embedding of structures between valued fields is a homomorphism of fields, and the smaller
field carries the restriction of the valuation ring. -/
theorem exists_ringHom_eq (V : ValuationSubring K) (W : ValuationSubring L)
    (f : @Embedding valLang K L V.valStructure W.valStructure) :
    ∃ e : K →+* L, (∀ x, e x = f x) ∧ W.comap e = V := by
  let := Ring.compatibleRingOfRing K
  let := Ring.compatibleRingOfRing L
  let := V.valStructure
  let := W.valStructure
  have hf {n : ℕ} (g : Language.ring.Functions n) (x : Fin n → K) :
      f (funMap g x) = funMap g (f ∘ x) := by
    have h := f.map_fun (.inl g : valLang.Functions n) x
    rwa [valStructure_funMap, valStructure_funMap] at h
  have h1 : f 1 = 1 := by simpa using hf Ring.oneFunc ![]
  have h0 : f 0 = 0 := by simpa using hf Ring.zeroFunc ![]
  have hmul (x y : K) : f (x * y) = f x * f y := by simpa using hf Ring.mulFunc ![x, y]
  have hadd (x y : K) : f (x + y) = f x + f y := by simpa using hf Ring.addFunc ![x, y]
  refine ⟨⟨⟨⟨f, h1⟩, hmul⟩, h0, hadd⟩, fun x => rfl, ?_⟩
  ext x
  have h := f.map_rel (valDvd : valLang.Relations 2) ![1, x]
  rw [show f ∘ ![1, x] = ![1, f x] by ext i; fin_cases i <;> simp [h1],
    valStructure_relMap_valDvd_one_iff, valStructure_relMap_valDvd_one_iff] at h
  exact h

/-- The comparison of the values of two polynomials with integer coefficients is expressed by a
quantifier-free formula, which does not depend on the valued field. -/
theorem exists_isQF_realize_iff_valuation_le {ι : Type*} (P Q : MvPolynomial ι ℤ) :
    ∃ θ : valLang.Formula ι, θ.IsQF ∧ ∀ (K : Type*) [Field K] (V : ValuationSubring K) (z : ι → K),
      V.Realize θ z ↔ V.valuation (MvPolynomial.aeval z P) ≤
        V.valuation (MvPolynomial.aeval z Q) := by
  obtain ⟨s, rfl⟩ := Term.toMvPolynomial_surjective (L := ⟨fun _ => Empty, ValDvdRel⟩) P
  obtain ⟨t, rfl⟩ := Term.toMvPolynomial_surjective (L := ⟨fun _ => Empty, ValDvdRel⟩) Q
  refine ⟨valDvd.formula₂ t s, (BoundedFormula.IsAtomic.rel _ _).isQF, fun K _ V z => ?_⟩
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  rw [← s.realize_eq_aeval_toMvPolynomial_of_isExpansionOn,
    ← t.realize_eq_aeval_toMvPolynomial_of_isExpansionOn, V.valuation_le_iff]
  refine Formula.realize_rel₂.trans ((V.valStructure_relMap_valDvd_iff_exists _).trans ?_)
  simp

end ValuationSubring
