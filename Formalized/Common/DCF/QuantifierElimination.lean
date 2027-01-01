module

public import Formalized.Common.DCF.Step
public import Formalized.Common.Monster.Construction
public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness
public import TauCeti.ModelTheory.QuantifierElimination.Embeddings
import Mathlib.RingTheory.Localization.Cardinality
import TauCeti.RingTheory.Derivation.Localization

/-!
# Quantifier elimination for differentially closed fields

* `FirstOrder.Language.Theory.hasQuantifierElimination_dcf`: the theory of differentially closed
  fields of characteristic zero has quantifier elimination.
* `FirstOrder.Language.Theory.isModelComplete_dcf`: it is model complete.

We use the criterion that a solution of a quantifier-free formula with parameters from a common
substructure `A` of two models can be transferred from one model to the other. A substructure `A` of
a differential field is a differential ring without zero divisors, and its derivation extends to the
field of fractions `K` of `A` (`DCF.exists_derivation_algebraMap_eq`). The second model has a
saturated elementary extension, and there the extension theorem for one element applies
(`DCF.exists_hasCommonField`).
-/

@[expose] public section

open Cardinal

namespace DCF

section FractionRing

variable {A K M : Type*} [CommRing A] [Field K] [Field M] [Algebra A K] [IsFractionRing A K]

variable (K) in
/-- The derivation of an integral domain extends to the field of fractions. -/
theorem exists_derivation_algebraMap_eq (δ : Derivation ℤ A A) :
    ∃ δ' : Derivation ℤ K K, ∀ a, δ' (algebraMap A K a) = algebraMap A K (δ a) :=
  ⟨((Algebra.linearMap A K).compDer δ).extendOfIsLocalization (nonZeroDivisors A),
    fun a => Derivation.extendOfIsLocalization_algebraMap _ _ a⟩

/-- An embedding of a differential domain `A` into a differential field commutes with the derivation
on the field of fractions of `A`. -/
theorem deriv_lift [IsDomain A] {δ : Derivation ℤ A A} {δ' : Derivation ℤ K K}
    (hδ : ∀ a, δ' (algebraMap A K a) = algebraMap A K (δ a)) {δM : Derivation ℤ M M} {f : A →+* M}
    (hf : Function.Injective f) (h : ∀ a, δM (f a) = f (δ a)) (x : K) :
    δM (IsFractionRing.lift hf x) = IsFractionRing.lift hf (δ' x) := by
  let : Algebra K M := (IsFractionRing.lift hf).toAlgebra
  refine congrFun (IsLocalization.eq_of_leibniz (nonZeroDivisors A)
    (δ₁ := fun x => δM (IsFractionRing.lift hf x)) (δ₂ := fun x => IsFractionRing.lift hf (δ' x))
    (fun x y => ?_) (fun x y => ?_) fun a => ?_) x
  · rw [map_mul, δM.leibniz]
    rfl
  · rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    rfl
  · rw [hδ, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, h]

end FractionRing

open FirstOrder FirstOrder.Language

universe u v w

/-- If `m` and `b` have a common differential field over `K`, then they satisfy the same
quantifier-free formulas with parameters from `K`. -/
theorem HasCommonField.realize_iff {K : Type u} {L : Type v} {N : Type w} [Field K] [Field L]
    [Field N] [Algebra K L] [Algebra K N] {δL : Derivation ℤ L L} {δN : Derivation ℤ N N} {m : L}
    {b : N} (h : HasCommonField K δL δN m b) {α β : Type*} {φ : diffLang.Formula (α ⊕ β)}
    (hφ : φ.IsQF) (a : α → K) :
    letI := diffStructure δL
    letI := diffStructure δN
    φ.Realize (Sum.elim (algebraMap K L ∘ a) fun _ => m) ↔
      φ.Realize (Sum.elim (algebraMap K N ∘ a) fun _ => b) := by
  obtain ⟨T, _, δT, j, i, ψ, t, hi, hψ, hij, hψj, rfl, rfl⟩ := h
  let := diffStructure δL
  let := diffStructure δN
  let := diffStructure δT
  let v : α ⊕ β → T := Sum.elim (j ∘ a) fun _ => t
  have h1 : Sum.elim (algebraMap K L ∘ a) (fun _ => i t) =
      diffEmbedding δT δL i i.injective hi ∘ v := by
    funext x
    rcases x with x | x
    · exact (hij _).symm
    · rfl
  have h2 : Sum.elim (algebraMap K N ∘ a) (fun _ => ψ t) =
      diffEmbedding δT δN ψ ψ.injective hψ ∘ v := by
    funext x
    rcases x with x | x
    · exact (hψj _).symm
    · rfl
  rw [h1, h2, hφ.realize_formula_embedding, hφ.realize_formula_embedding]

/-- **Transfer of solutions.** Let `f` and `g` be embeddings of a differential ring `A` into
differential fields `M` and `N`, where `N` is differentially closed and `κ`-saturated and `A` has
fewer than `κ` elements. If a quantifier-free formula with parameters from `A` has a solution in
`M`, then it has a solution in `N`. -/
theorem exists_realize_of_embedding {A : Type u} {M : Type v} {N : Type w} [CommRing A] [Field M]
    [Field N] [CharZero M] {δA : Derivation ℤ A A} {δM : Derivation ℤ M M} {δN : Derivation ℤ N N}
    (hN : IsDifferentiallyClosed δN) {κ : Cardinal.{w}}
    (hsat : letI := diffStructure δN; diffLang.IsSaturated κ N) (hκ : ℵ₀ ≤ κ)
    (hA : lift.{w} #A < lift.{u} κ) (f : A →+* M) (hf : Function.Injective f)
    (hfδ : ∀ a, δM (f a) = f (δA a)) (g : A →+* N) (hg : Function.Injective g)
    (hgδ : ∀ a, δN (g a) = g (δA a)) {α β : Type*} {φ : diffLang.Formula (α ⊕ β)} (hφ : φ.IsQF)
    (a : α → A) (m : M)
    (hm : letI := diffStructure δM; φ.Realize (Sum.elim (f ∘ a) fun _ => m)) :
    letI := diffStructure δN
    ∃ b : N, φ.Realize (Sum.elim (g ∘ a) fun _ => b) := by
  have : IsDomain A := hf.isDomain _
  obtain ⟨δK, hK⟩ := exists_derivation_algebraMap_eq (FractionRing A) δA
  let : Algebra (FractionRing A) M := (IsFractionRing.lift hf).toAlgebra
  let : Algebra (FractionRing A) N := (IsFractionRing.lift hg).toAlgebra
  have : CharZero (FractionRing A) := (algebraMap (FractionRing A) M).charZero
  have hcard : lift.{w} #(FractionRing A) < lift.{u} κ :=
    (lift_le.2 (IsLocalization.cardinalMk_le (nonZeroDivisors A))).trans_lt hA
  obtain ⟨b, hb⟩ := exists_hasCommonField (δK := δK) (δL := δM) hN hsat hκ hcard
    (deriv_lift hK hf hfδ) (deriv_lift hK hg hgδ) m
  refine ⟨b, ?_⟩
  have h1 : f ∘ a = algebraMap (FractionRing A) M ∘ (algebraMap A (FractionRing A) ∘ a) :=
    funext fun x => (IsFractionRing.lift_algebraMap hf (a x)).symm
  have h2 : g ∘ a = algebraMap (FractionRing A) N ∘ (algebraMap A (FractionRing A) ∘ a) :=
    funext fun x => (IsFractionRing.lift_algebraMap hg (a x)).symm
  rw [h2]
  exact (hb.realize_iff hφ _).1 (h1 ▸ hm)

end DCF

namespace FirstOrder.Language.Theory

universe w

/-- **Quantifier elimination** for the theory of differentially closed fields of characteristic
zero. -/
theorem hasQuantifierElimination_dcf : HasQuantifierElimination.{w} Theory.dcf := by
  refine hasQuantifierElimination_of_exists_realize_of_embeddings
    fun {α} _ φ hφ M N A iM iN iA hM hN _ _ f g a ⟨m, hm⟩ => ?_
  rw [Fin.snoc_zero] at hm
  simp only [Fin.snoc_zero]
  -- a saturated elementary extension `N'` of `N`
  obtain ⟨N', iN', ⟨e⟩, hsat, -⟩ :=
    exists_isSaturated_and_exists_equiv.{0, 0, 0, 0} (L := diffLang) N (Order.succ (max #A ℵ₀))
  suffices h : ∃ b : N', φ.Realize (Sum.elim (e ∘ g ∘ a) fun _ => b) by
    obtain ⟨b, hb⟩ := h
    obtain ⟨c, hc⟩ := Formula.realize_iExs.1 ((e.map_formula (φ.iExs (Fin 1)) (g ∘ a)).1
      (Formula.realize_iExs.2 ⟨fun _ => b, hb⟩))
    refine ⟨c 0, ?_⟩
    rwa [show (fun _ => c 0) = c from funext fun i => congrArg c (Subsingleton.elim 0 i)]
  have hN' : N' ⊨ Theory.dcf := (e.theory_model_iff Theory.dcf).1 hN
  obtain ⟨_, δM, hδM, rfl⟩ := model_dcf_iff.1 hM
  obtain ⟨_, δN, hδN, rfl⟩ := model_dcf_iff.1 hN'
  obtain ⟨_, δA, rfl⟩ := exists_diffStructure_eq_of_embedding f
  let := diffStructure δN
  let := diffStructure δA
  have := hδM.charZero
  exact DCF.exists_realize_of_embedding hδN hsat ((le_max_right _ _).trans (Order.le_succ _))
    (lift_lt.2 (Order.lt_succ_of_le (le_max_left _ _))) (diffRingHom f) (diffRingHom_injective f)
    (diffRingHom_deriv f) (diffRingHom (e.toEmbedding.comp g)) (diffRingHom_injective _)
    (diffRingHom_deriv _) hφ a m hm

/-- The theory of differentially closed fields of characteristic zero is **model complete**: every
embedding between its models is elementary. -/
theorem isModelComplete_dcf : IsModelComplete Theory.dcf :=
  hasQuantifierElimination_dcf.{0}.isModelComplete

end FirstOrder.Language.Theory
