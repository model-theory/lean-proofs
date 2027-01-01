module

public import Formalized.Common.DCF.Existence
public import Formalized.Common.DCF.QuantifierElimination
public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness.Companion
import Mathlib.Algebra.CharP.Algebra

/-!
# Embeddings into saturated differentially closed fields

* `DCF.elementaryEmbedding`: a homomorphism between differentially closed fields that commutes with
  the derivations is an elementary embedding.
* `DCF.sameType`: the elements of a differential ring have the same type in all differentially
  closed fields into which it embeds.
* `DCF.exists_algHom`: let `L` and `N` be differential fields that contain the differential field
  `K`. If `N` is differentially closed and `κ`-saturated and `L` has fewer than `κ` elements, then
  `L` embeds into `N` over `K`.
* `DCF.exists_isSaturated`: every differentially closed field has, for every cardinal `κ`, a
  differentially closed extension that is `κ`-saturated. In `DCF.exists_isSaturated_linear` the
  derivations are linear over a given ring of constants.
* `FirstOrder.Language.Theory.isModelCompanion_dcf`: the theory of differentially closed fields of
  characteristic zero is the model companion of the theory of differential fields of characteristic
  zero.
* `FirstOrder.Language.Theory.isComplete_dcf`: it is complete.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace DCF

universe u v w

variable {K : Type u} {L : Type v} {N : Type w} [Field K] [Field L] [Field N]
  {δK : Derivation ℤ K K} {δL : Derivation ℤ L L} {δN : Derivation ℤ N N}

/-- A homomorphism between differentially closed fields that commutes with the derivations is an
elementary embedding. -/
noncomputable def elementaryEmbedding (hL : IsDifferentiallyClosed δL)
    (hN : IsDifferentiallyClosed δN) (f : L →+* N) (hf : ∀ x, δN (f x) = f (δL x)) :
    letI := diffStructure δL
    letI := diffStructure δN
    L ↪ₑ[diffLang] N :=
  letI := diffStructure δL
  letI := diffStructure δN
  haveI := (model_dcf δL).2 hL
  haveI := (model_dcf δN).2 hN
  Theory.hasQuantifierElimination_dcf.{0}.toElementaryEmbedding
    (diffEmbedding δL δN f f.injective hf)

theorem coe_elementaryEmbedding (hL : IsDifferentiallyClosed δL) (hN : IsDifferentiallyClosed δN)
    (f : L →+* N) (hf : ∀ x, δN (f x) = f (δL x)) :
    letI := diffStructure δL
    letI := diffStructure δN
    ⇑(elementaryEmbedding hL hN f hf) = f := by
  let := diffStructure δL
  let := diffStructure δN
  have := (model_dcf δL).2 hL
  have := (model_dcf δN).2 hN
  exact Theory.hasQuantifierElimination_dcf.{0}.coe_toElementaryEmbedding _

/-- Let `f` and `g` be embeddings of a differential ring `A` into differentially closed fields `L`
and `N`. Then the elements of `A` satisfy the same formulas in `L` and in `N`. -/
theorem sameType {A : Type*} [CommRing A] {δA : Derivation ℤ A A} (hL : IsDifferentiallyClosed δL)
    (hN : IsDifferentiallyClosed δN) (f : A →+* L) (hf : Function.Injective f)
    (hfδ : ∀ x, δL (f x) = f (δA x)) (g : A →+* N) (hg : Function.Injective g)
    (hgδ : ∀ x, δN (g x) = g (δA x)) :
    letI := diffStructure δL
    letI := diffStructure δN
    diffLang.SameType f g := by
  let := diffStructure δA
  let := diffStructure δL
  let := diffStructure δN
  have := (model_dcf δL).2 hL
  have := (model_dcf δN).2 hN
  exact fun φ => Theory.hasQuantifierElimination_dcf.{0}.realize_comp_iff_realize_comp
    (diffEmbedding δA δL f hf hfδ) (diffEmbedding δA δN g hg hgδ) φ id

/-- If `c` is an embedding of a structure `A` and `d` is a family of elements of another structure
with the same type as `c`, then `d` is an embedding. -/
def embeddingOfSameType {L : Language} {A M N : Type*} [L.Structure A] [L.Structure M]
    [L.Structure N] (c : A ↪[L] M) (d : A → N) (h : L.SameType c d) : A ↪[L] N where
  toFun := d
  inj' x y hxy := c.injective (h.eq_iff.2 hxy)
  map_fun' {n} f x := by
    have := (h ((Term.func f fun i => .var (x i)).equal (.var (Structure.funMap f x)))).1
      (Formula.realize_equal.2 (c.map_fun f x).symm)
    exact (Formula.realize_equal.1 this).symm
  map_rel' {n} r x := by
    have := h (r.formula fun i => .var (x i))
    simp only [Formula.realize_rel, Term.realize_var] at this
    exact this.symm.trans (c.map_rel r x)

/-- **Embeddings into a saturated differentially closed field.** Let `L` and `N` be differential
fields that contain the differential field `K`. If `N` is differentially closed and `κ`-saturated,
and `L` has fewer than `κ` elements, then there is an embedding of `L` into `N` over `K` that
commutes with the derivations. -/
theorem exists_algHom [Algebra K L] [Algebra K N]
    (hL : ∀ a, δL (algebraMap K L a) = algebraMap K L (δK a))
    (hN : ∀ a, δN (algebraMap K N a) = algebraMap K N (δK a)) (h : IsDifferentiallyClosed δN)
    {κ : Cardinal.{w}} (hsat : letI := diffStructure δN; diffLang.IsSaturated κ N) (hκ : ℵ₀ ≤ κ)
    (hcard : lift.{w} #L < lift.{v} κ) :
    ∃ ψ : L →ₐ[K] N, ∀ x, δN (ψ x) = ψ (δL x) := by
  have := h.charZero
  have : CharZero K := (algebraMap K N).charZero
  have : CharZero L := charZero_of_injective_ringHom (algebraMap K L).injective
  -- a differentially closed field `L'` that contains `L`
  obtain ⟨L', _, _, δL', hL', hLL'⟩ := exists_isDifferentiallyClosed δL
  let := diffStructure δL
  let := diffStructure δL'
  let := diffStructure δN
  have hK : lift.{w} #K < lift.{u} κ := by
    have h1 : lift.{v} #K ≤ lift.{u} #L := lift_mk_le'.2 ⟨⟨_, (algebraMap K L).injective⟩⟩
    rw [← lift_lt.{_, v}, lift_lift, lift_lift]
    calc lift.{max w v} #K = lift.{w} (lift.{v} #K) := by rw [lift_lift]
      _ ≤ lift.{w} (lift.{u} #L) := lift_le.2 h1
      _ = lift.{u} (lift.{w} #L) := by rw [lift_lift, lift_lift]
      _ < lift.{u} (lift.{v} κ) := lift_lt.2 hcard
      _ = lift.{max u v} κ := by rw [lift_lift]
  -- the elements of `K` have the same type in `L'` and `N`, so the type of `L` is realized in `N`
  obtain ⟨d, hd⟩ := hsat.exists_sameType_sumElim hκ hK hcard
    (sameType hL' h ((algebraMap L L').comp (algebraMap K L)) (RingHom.injective _)
      (fun x => by rw [RingHom.comp_apply, hLL', hL]; rfl) (algebraMap K N)
      (algebraMap K N).injective hN) (algebraMap L L')
  let ψ := embeddingOfSameType
    (diffEmbedding δL δL' (algebraMap L L') (algebraMap L L').injective hLL') d (hd.comp Sum.inr)
  exact ⟨{ diffRingHom ψ with
    commutes' := fun a => ((hd.eq_iff (i := Sum.inl a) (j := Sum.inr (algebraMap K L a))).1
      rfl).symm }, diffRingHom_deriv ψ⟩

/-- Every differentially closed field `K` has, for every cardinal `κ`, a differentially closed
extension that is `κ`-saturated. By `DCF.elementaryEmbedding` it is an elementary extension. -/
theorem exists_isSaturated (h : IsDifferentiallyClosed δK) (κ : Cardinal.{max u v}) :
    ∃ (M : Type (max u v)) (_ : Field M) (_ : Algebra K M) (δM : Derivation ℤ M M),
      IsDifferentiallyClosed δM ∧ (∀ a, δM (algebraMap K M a) = algebraMap K M (δK a)) ∧
      letI := diffStructure δM
      diffLang.IsSaturated κ M := by
  let := diffStructure δK
  obtain ⟨M, iM, ⟨e⟩, hsat, -⟩ :=
    exists_isSaturated_and_exists_equiv.{0, 0, u, v} (L := diffLang) K κ
  have hM : M ⊨ Theory.dcf := (e.theory_model_iff Theory.dcf).1 ((model_dcf δK).2 h)
  obtain ⟨_, δM, hδM, rfl⟩ := model_dcf_iff.1 hM
  let := diffStructure δM
  exact ⟨M, inferInstance, (diffRingHom e.toEmbedding).toAlgebra, δM, hδM,
    diffRingHom_deriv e.toEmbedding, hsat⟩

/-- The same as `DCF.exists_isSaturated` for a derivation that is linear over a ring `k` of
constants: the derivation of the extension is linear over `k`, too. -/
theorem exists_isSaturated_linear {k : Type*} [CommRing k] [Algebra k K] {δ : Derivation k K K}
    (h : IsDifferentiallyClosed (δ.restrictScalars ℤ)) (κ : Cardinal.{max u v}) :
    ∃ (M : Type (max u v)) (_ : Field M) (_ : Algebra k M) (_ : Algebra K M)
      (_ : IsScalarTower k K M) (δM : Derivation k M M),
      IsDifferentiallyClosed (δM.restrictScalars ℤ) ∧
      (∀ a, δM (algebraMap K M a) = algebraMap K M (δ a)) ∧
      letI := diffStructure (δM.restrictScalars ℤ)
      diffLang.IsSaturated κ M := by
  obtain ⟨M, _, _, δM, hM, h1, hsat⟩ := exists_isSaturated.{u, v} h κ
  let : Algebra k M := ((algebraMap K M).comp (algebraMap k K)).toAlgebra
  obtain ⟨δ', rfl⟩ := exists_restrictScalars_eq (k := k) δM fun a =>
    (h1 _).trans ((congrArg (algebraMap K M) (δ.map_algebraMap a)).trans (map_zero _))
  exact ⟨M, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun _ => rfl, δ', hM, h1,
    hsat⟩

end DCF

namespace FirstOrder.Language.Theory

universe u

/-- There are differentially closed fields of characteristic zero. -/
theorem isSatisfiable_dcf : Theory.dcf.IsSatisfiable := by
  obtain ⟨U, _, _, δ, h, -⟩ := DCF.exists_isDifferentiallyClosed (K := ℚ) 0
  let := diffStructure δ
  have := (model_dcf δ).2 h
  exact Model.isSatisfiable U

/-- **Completeness**: any two differentially closed fields of characteristic zero satisfy the same
sentences. -/
theorem isComplete_dcf : Theory.dcf.IsComplete := by
  let := diffStructure (0 : Derivation ℤ ℤ ℤ)
  refine hasQuantifierElimination_dcf.{0}.isComplete_of_embedding isSatisfiable_dcf ℤ
    fun M _ hM _ => ?_
  obtain ⟨_, δ, h, rfl⟩ := model_dcf_iff.1 hM
  have := h.charZero
  exact ⟨diffEmbedding 0 δ (Int.castRingHom M) Int.cast_injective fun x => by simp⟩

/-- Every model of the theory of differential fields of characteristic zero embeds into a
differentially closed field. -/
theorem exists_embedding_dcf (M : Type u) [T : diffLang.Structure M] (hM : M ⊨ Theory.diffField) :
    ∃ N : ModelType.{0, 0, u} Theory.dcf, Nonempty (M ↪[diffLang] N) := by
  obtain ⟨_, δ, _, rfl⟩ := model_diffField_iff.1 hM
  obtain ⟨U, _, _, δU, h, hU⟩ := DCF.exists_isDifferentiallyClosed δ
  let := diffStructure δU
  have := (model_dcf δU).2 h
  exact ⟨ModelType.of Theory.dcf U,
    ⟨diffEmbedding δ δU (algebraMap M U) (algebraMap M U).injective hU⟩⟩

/-- The theory of differentially closed fields of characteristic zero is the **model companion** of
the theory of differential fields of characteristic zero. -/
theorem isModelCompanion_dcf : Theory.dcf.IsModelCompanion Theory.diffField where
  isModelComplete := isModelComplete_dcf
  exists_embedding_companion M := exists_embedding_dcf M M.is_model
  exists_embedding_original M :=
    have : M ⊨ Theory.diffField := M.is_model.mono Set.subset_union_left
    ⟨ModelType.of Theory.diffField M, ⟨Embedding.refl _ _⟩⟩

end FirstOrder.Language.Theory
