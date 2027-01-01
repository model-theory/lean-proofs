module

public import Formalized.P0086.Tame.BoundedElementary
import Formalized.Common.HahnField.Models
import Formalized.Common.Monster.Size
import Formalized.Common.ValuedFieldNIP
import Formalized.P0086.General.Rows
import Formalized.P0086.Tame.BoundedCopies
import Formalized.P0086.Tame.EmbeddingImmediate
import Formalized.P0086.Tame.RelativeClosure
import Formalized.P0086.Tame.Transfer
import Mathlib.ModelTheory.Skolem
import TauCeti.RingTheory.Henselian.RootCriterion

/-!
# P0086: saturated models of the theory of a bounded field

Let `(K, V)` be a perfect henselian field of characteristic `p` with a finite residue field and a
nontrivial divisible archimedean value group, and let `K` be bounded. Let `(U, W)` be a saturated
valued field that is elementarily equivalent to `K`. We show that `U` is a bounded field in the
sense of `P0086.Tame.IsBoundedField` (`P0086.Tame.isBoundedField_of_elementarilyEquivalent`).

There is a countable elementary subfield `K₀` of `K`. It is relatively algebraically closed, and so
it has the same properties as `K`. Since `U` is saturated, `K₀` has an elementary embedding into
`U`. The image is an elementary subfield with an archimedean value group.
-/

@[expose] public section

open Cardinal Filter FirstOrder FirstOrder.Language HahnField IsLocalRing TauCeti ValuationSubring

universe u w

namespace P0086.Tame

/-- The value group is archimedean if and only if every value is at most a power of every given
value that is larger than `1`. -/
theorem mulArchimedean_valueGroup_iff {K : Type*} [Field K] {V : ValuationSubring K} :
    MulArchimedean V.ValueGroup ↔
      ∀ x y : K, 1 < V.valuation y → ∃ n : ℕ, V.valuation x ≤ V.valuation y ^ n := by
  refine ⟨fun h x y hy => h.arch _ hy, fun h => ⟨fun γ δ hδ => ?_⟩⟩
  obtain ⟨x, rfl⟩ := V.valuation_surjective γ
  obtain ⟨y, rfl⟩ := V.valuation_surjective δ
  exact h x y hδ

/-- The value group of a subfield of a valued field with an archimedean value group is
archimedean. -/
theorem mulArchimedean_comap {K L : Type*} [Field K] [Field L] {V : ValuationSubring L}
    (h : MulArchimedean V.ValueGroup) (f : K →+* L) : MulArchimedean (V.comap f).ValueGroup := by
  rw [mulArchimedean_valueGroup_iff] at h ⊢
  intro x y hy
  have h1 := V.valuation_comap_lt_iff f (x := 1) (y := y)
  rw [map_one, map_one, map_one] at h1
  obtain ⟨n, hn⟩ := h (f x) (f y) (h1.1 hy)
  refine ⟨n, ?_⟩
  rw [← map_pow, V.valuation_comap_le_iff, map_pow, map_pow]
  exact hn

/-- **Henselian valued fields.** A valued field is henselian if and only if the polynomials
`X ^ n * (X - 1) + ∑ i, a i * X ^ i` with coefficients `a i` in the maximal ideal have a root with
the residue `1`. -/
theorem henselianLocalRing_iff_forall {K : Type*} [Field K] {V : ValuationSubring K} :
    HenselianLocalRing V ↔ ∀ n : ℕ, 1 ≤ n → ∀ a : Fin (n + 1) → K, (∀ i, V.valuation (a i) < 1) →
      ∃ y : K, V.valuation (y - 1) < 1 ∧ y ^ n * (y - 1) + ∑ i, a i * y ^ (i : ℕ) = 0 := by
  have hlt (x : V) : x ∈ maximalIdeal V ↔ V.valuation (x : K) < 1 := V.valuation_lt_one_iff x
  have hV {x : K} (hx : V.valuation x < 1) : x ∈ V := (V.valuation_le_one_iff x).1 hx.le
  constructor
  · intro _ n hn a ha
    let p : Polynomial V :=
      ∑ i : Fin (n + 1), Polynomial.C ⟨a i, hV (ha i)⟩ * Polynomial.X ^ (i : ℕ)
    have hp (i : ℕ) : p.coeff i ∈ maximalIdeal V := by
      rw [Polynomial.finsetSum_coeff]
      refine Ideal.sum_mem _ fun k _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact (hlt _).2 (ha k)
      · exact Ideal.zero_mem _
    have hpn : p.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)
    obtain ⟨y, hy, hy1⟩ := (henselianRing_iff_forall_exists_isRoot_X_pow_mul_X_sub_one_add.1
      (inferInstance : HenselianRing V (maximalIdeal V))).2 n hn p hpn hp
    refine ⟨y, (hlt _).1 hy1, ?_⟩
    have h1 := congrArg Subtype.val (show _ = (0 : V) from hy)
    simpa [p, Polynomial.eval_finsetSum] using h1
  · intro H
    have h1 : HenselianRing V (maximalIdeal V) :=
      henselianRing_iff_forall_exists_isRoot_X_pow_mul_X_sub_one_add.2
        ⟨(IsLocalRing.ringJacobson_eq_maximalIdeal V).ge, fun n hn p hpn hp => by
          obtain ⟨y, hy1, hy⟩ := H n hn (fun i => (p.coeff i : K)) fun i => (hlt _).1 (hp i)
          have hyV : y ∈ V := by
            have h2 := V.toSubring.add_mem (hV hy1) V.one_mem
            rwa [sub_add_cancel] at h2
          refine ⟨⟨y, hyV⟩, Subtype.ext ?_, (hlt _).2 hy1⟩
          rw [Polynomial.eval_add, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpn),
            Finset.sum_range]
          simpa using hy⟩
    exact ⟨fun f hf a₀ h2 h3 => h1.is_henselian f hf a₀ h2 (h3.map _)⟩

/-- Valued fields with a henselian elementary subfield are henselian. -/
theorem IsElementarySubfield.henselianLocalRing {U : Type w} [Field U] {W : ValuationSubring U}
    {A₁ : Subfield U} (hA : IsElementarySubfield W A₁)
    [h : HenselianLocalRing (W.comap A₁.subtype)] : HenselianLocalRing W := by
  rw [henselianLocalRing_iff_forall] at h ⊢
  intro n hn a ha
  let σ := (Empty ⊕ Fin (n + 1)) ⊕ Unit
  let P : MvPolynomial σ ℤ := MvPolynomial.X (.inr ()) ^ n * (MvPolynomial.X (.inr ()) - 1) +
    ∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inr i)) * MvPolynomial.X (.inr ()) ^ (i : ℕ)
  have hP : ValuedFieldType.Definable.{w} (α := Empty) fun F _ => ∀ a : Fin (n + 1) → F.carrier,
      (∀ i, F.ring.valuation (a i) < 1) → ∃ y : Unit → F.carrier,
        F.ring.valuation (y () - 1) < 1 ∧
          y () ^ n * (y () - 1) + ∑ i, a i * y () ^ (i : ℕ) = 0 := by
    have h1 := (ValuedFieldType.definable_valuation_lt.{w}
      (MvPolynomial.X (.inr ()) - 1 : MvPolynomial σ ℤ) 1).and
        (ValuedFieldType.definable_valuation_le.{w} P 0)
    have h2 := UniformlyDefinableOver.forall_finite fun i : Fin (n + 1) =>
      ValuedFieldType.definable_valuation_lt.{w}
        (MvPolynomial.X (.inr i) : MvPolynomial (Empty ⊕ Fin (n + 1)) ℤ) 1
    refine (h2.imp h1.exists_tuple).forall_tuple.congr fun F v => ?_
    simp [P]
  obtain ⟨y, hy⟩ := (hA.definable_iff hP Empty.elim).1 (fun a ha => by
    obtain ⟨y, hy⟩ := h n hn a ha
    exact ⟨fun _ => y, hy⟩) a ha
  exact ⟨y (), hy⟩

/-- Valued fields of characteristic `p` with a perfect elementary subfield are perfect. -/
theorem IsElementarySubfield.perfectField {U : Type w} [Field U] {W : ValuationSubring U}
    {A₁ : Subfield U} (hA : IsElementarySubfield W A₁) (p : ℕ) [Fact p.Prime] [CharP U p]
    [PerfectField A₁] : PerfectField U := by
  have : CharP A₁ p := (RingHom.charP_iff A₁.subtype A₁.subtype.injective p).2 inferInstance
  have hP : ValuedFieldType.Definable.{w} (α := Empty) fun F _ => ∀ x : Unit → F.carrier,
      ∃ y : Unit → F.carrier, F.ring.valuation (y () ^ p - x ()) ≤ 0 :=
    (ValuedFieldType.definable_valuation_le.{w}
      (MvPolynomial.X (.inr ()) ^ p - MvPolynomial.X (.inl (.inr ())) :
        MvPolynomial ((Empty ⊕ Unit) ⊕ Unit) ℤ) 0).exists_tuple.forall_tuple.congr
        fun F v => by simp
  have h1 := (hA.definable_iff hP Empty.elim).1 fun x => by
    obtain ⟨y, hy⟩ := surjective_frobenius A₁ p (x ())
    rw [frobenius_def] at hy
    exact ⟨fun _ => y, by rw [hy, sub_self, map_zero]⟩
  have : PerfectRing U p := PerfectRing.ofSurjective _ p fun x => by
    obtain ⟨y, hy⟩ := h1 fun _ => x
    refine ⟨y (), ?_⟩
    rw [nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at hy
    exact hy
  exact PerfectRing.toPerfectField U p

/-- The value group of a valued field with an elementary subfield with a divisible value group is
divisible. -/
theorem IsElementarySubfield.exists_valuation_pow_eq {U : Type w} [Field U]
    {W : ValuationSubring U} {A₁ : Subfield U} (hA : IsElementarySubfield W A₁) {n : ℕ}
    (h : ∀ x : A₁, ∃ y : A₁, W.valuation ((y : U) ^ n) = W.valuation (x : U)) (x : U) :
    ∃ y : U, W.valuation (y ^ n) = W.valuation x := by
  let P : MvPolynomial ((Empty ⊕ Unit) ⊕ Unit) ℤ := MvPolynomial.X (.inr ()) ^ n
  let Q : MvPolynomial ((Empty ⊕ Unit) ⊕ Unit) ℤ := MvPolynomial.X (.inl (.inr ()))
  have hP : ValuedFieldType.Definable.{w} (α := Empty) fun F _ => ∀ x : Unit → F.carrier,
      ∃ y : Unit → F.carrier, F.ring.valuation (y () ^ n) = F.ring.valuation (x ()) :=
    ((ValuedFieldType.definable_valuation_le.{w} P Q).and
      (ValuedFieldType.definable_valuation_le.{w} Q P)).exists_tuple.forall_tuple.congr
        fun F v => by simp [P, Q, le_antisymm_iff]
  obtain ⟨y, hy⟩ := (hA.definable_iff hP Empty.elim).1 (fun x => by
    obtain ⟨y, hy⟩ := h (x ())
    refine ⟨fun _ => y, ?_⟩
    exact (W.valuation_comap_eq_iff A₁.subtype).2 hy) fun _ => x
  exact ⟨y (), hy⟩

/-- The henselian property passes to isomorphic valued fields. -/
theorem henselianLocalRing_of_ringEquiv {K K' : Type*} [Field K] [Field K'] {V : ValuationSubring K}
    {V' : ValuationSubring K'} [HenselianLocalRing V] (e : K ≃+* K')
    (h : V'.comap (e : K →+* K') = V) : HenselianLocalRing V' := by
  let _ : Algebra K K' := (e : K →+* K').toAlgebra
  have : Algebra.IsAlgebraic K K' := ⟨fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact isAlgebraic_algebraMap y⟩
  exact henselianLocalRing_of_comap_eq V h

/-- A field with a nontrivial valuation is infinite. -/
theorem infinite_of_ne_top {K : Type*} [Field K] {V : ValuationSubring K} (hV : V ≠ ⊤) :
    Infinite K := by
  by_contra hK
  rw [not_infinite_iff_finite] at hK
  refine hV (ValuationSubring.ext _ _ fun x => iff_of_true ?_ trivial)
  rcases eq_or_ne x 0 with rfl | hx
  · exact V.zero_mem
  obtain ⟨n, hn, h1⟩ := (isOfFinOrder_of_finite (Units.mk0 x hx)).exists_pow_eq_one
  have h2 : x ^ n = 1 := congrArg Units.val h1
  refine (V.valuation_le_one_iff x).1 ((pow_le_one_iff_of_nonneg zero_le hn.ne').1 ?_)
  rw [← map_pow, h2, map_one]

/-- **Saturated models.** Let `(K, V)` be a perfect henselian field of characteristic `p` with a
finite residue field and a nontrivial divisible archimedean value group, and let `K` be bounded.
Then every `κ`-saturated valued field `(U, W)` with an uncountable `κ` that is elementarily
equivalent to `K` is a bounded field in the sense of `P0086.Tame.IsBoundedField`, and its valuation
is not trivial. -/
theorem isBoundedField_of_elementarilyEquivalent {K : Type u} [Field K] {V : ValuationSubring K}
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K] [HenselianLocalRing V]
    [Finite (ResidueField V)] [hVa : MulArchimedean V.ValueGroup] (hV : V ≠ ⊤)
    (hdiv : ∀ (x : K) (n : ℕ), n ≠ 0 → ∃ y : K, V.valuation (y ^ n) = V.valuation x)
    (hb : IsBoundedOver K K) {U : Type w} [Field U] {W : ValuationSubring U} {κ : Cardinal.{w}}
    (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ < κ)
    (h : @ElementarilyEquivalent valLang K U V.valStructure W.valStructure) :
    IsBoundedField W p ∧ W ≠ ⊤ := by
  let := V.valStructure
  let := W.valStructure
  -- a countable elementary subfield
  have := infinite_of_ne_top hV
  obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq valLang (∅ : Set K) (ℵ₀ : Cardinal.{u})
    le_rfl (by simp) (by simpa using card_valLang_le) (by simp)
  obtain ⟨K₀, hK₀S, hK₀⟩ := exists_subfield_eq_of_isModelSet (W := V) (S := S) ⟨S, rfl⟩
  have hK₀card : #K₀ = ℵ₀ := by
    have h1 : #(K₀ : Set K) = #(S : Set K) := by rw [hK₀S]
    exact h1.trans (by simpa using hS)
  have hK₀c := hK₀.isClosedIn
  let V₀ := V.comap K₀.subtype
  let := V₀.valStructure
  have : PerfectField K₀ := hK₀c.perfectField
  have : HenselianLocalRing V₀ := hK₀c.henselianLocalRing
  have : CharP K₀ p := (RingHom.charP_iff K₀.subtype K₀.subtype.injective p).2 inferInstance
  have hK₀b : IsBoundedOver K₀ K₀ := hb.of_elementarilyEquivalent (V := V) (W := V₀)
    hK₀.elementarilyEquivalent.symm
  -- the embedding into the saturated model
  have hK₀U : K₀ ≅[valLang] U := hK₀.elementarilyEquivalent.trans h
  obtain ⟨f⟩ := IsSaturated.exists_elementaryEmbedding hU hκ.le (N := K₀)
    (by rw [hK₀card]; simpa using hκ) hK₀U
  obtain ⟨e, he, heW, -⟩ := exists_ringHom_of_elementaryEmbedding f
  let A₁ : Subfield U := e.fieldRange
  let ε : K₀ ≃+* A₁ := RingEquiv.ofBijective e.rangeRestrictField
    ⟨e.rangeRestrictField.injective, by rintro ⟨_, z, rfl⟩; exact ⟨z, rfl⟩⟩
  have hε : (W.comap A₁.subtype).comap (ε : K₀ →+* A₁) = V₀ := heW
  have hA₁ : IsElementarySubfield W A₁ := by
    intro n φ x
    obtain ⟨x, rfl⟩ : ∃ x' : Fin n → K₀, x = ε ∘ x' :=
      ⟨ε.symm ∘ x, funext fun i => (ε.apply_symm_apply _).symm⟩
    rw [realize_ringEquiv_comp_iff ε hε]
    have h1 := f.map_formula φ x
    rw [show ⇑f ∘ x = A₁.subtype ∘ (ε ∘ x) from funext fun i => (he _).symm] at h1
    exact h1.symm
  have : CharP U p := (RingHom.charP_iff e e.injective p).1 inferInstance
  have : PerfectField A₁ := perfectField_of_ringEquiv ε
  have : HenselianLocalRing (W.comap A₁.subtype) := henselianLocalRing_of_ringEquiv ε hε
  have heval (x y : K₀) : W.valuation (e x) = W.valuation (e y) ↔
      V.valuation (x : K) = V.valuation (y : K) := by
    rw [← W.valuation_comap_eq_iff, heW]
    exact V.valuation_comap_eq_iff K₀.subtype
  refine ⟨⟨inferInstance, hA₁.perfectField p, hA₁.henselianLocalRing, ?_, fun x n hn => ?_,
    ⟨A₁, hA₁, ?_, hK₀b.of_ringEquiv ε⟩⟩, fun hW => ?_⟩
  · -- the residue field
    have h1 : Finite (ResidueField V₀) := Finite.of_injective
      (residueFieldMap (rfl : V.comap (algebraMap K₀ K) = V₀)) (RingHom.injective _)
    have h2 : Finite (ResidueField (W.comap A₁.subtype)) := by
      let _ : Algebra A₁ K₀ := (ε.symm : A₁ →+* K₀).toAlgebra
      refine Finite.of_injective (residueFieldMap (K := A₁) (L := K₀) (A := W.comap A₁.subtype)
        (B := V₀) ?_) (RingHom.injective _)
      rw [← hε]
      ext x
      have h3 : (ε : K₀ →+* A₁) (algebraMap A₁ K₀ x) = x := ε.apply_symm_apply x
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, h3]
    let := Ring.compatibleRingOfRing (ResidueField W)
    let := Ring.compatibleRingOfRing (ResidueField (W.comap A₁.subtype))
    have h3 := elementarilyEquivalent_residueField (W := W) hA₁.elementarilyEquivalent
    rw [← not_infinite_iff_finite] at h2 ⊢
    exact fun h4 => h2 (h3.infinite_iff.2 h4)
  · refine hA₁.exists_valuation_pow_eq (fun x => ?_) x
    obtain ⟨y, rfl⟩ := ε.surjective x
    obtain ⟨z, hz⟩ := hK₀c.exists_valuation_pow_eq p hdiv y hn
    refine ⟨ε z, ?_⟩
    change W.valuation (e z ^ n) = W.valuation (e y)
    rw [← map_pow, heval]
    exact hz
  · have h1 : MulArchimedean (V₀.comap (ε.symm : A₁ →+* K₀)).ValueGroup :=
      mulArchimedean_comap (mulArchimedean_comap hVa K₀.subtype) _
    have h2 : V₀.comap (ε.symm : A₁ →+* K₀) = W.comap A₁.subtype := by
      rw [← hε]
      ext x
      have h3 : (ε : K₀ →+* A₁) ((ε.symm : A₁ →+* K₀) x) = x := ε.apply_symm_apply x
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, h3]
    rwa [h2] at h1
  · refine hK₀.comap_ne_top hV (heW.symm.trans ?_)
    rw [hW]
    exact ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial

end P0086.Tame
