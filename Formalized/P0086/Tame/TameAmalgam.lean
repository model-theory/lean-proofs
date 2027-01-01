module

public import Formalized.P0086.Tame.Amalgam
public import Formalized.P0086.Tame.ImmediateCopies
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.GermSubfield
import Formalized.P0086.Tame.ImmediateGerm
import Formalized.P0086.Tame.Subfield
import Formalized.P0086.Tame.Tower
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.RingTheory.Henselian.IntegrallyClosed

/-!
# P0086: amalgamation with a tame field

Let `E` be a valued field of characteristic `p` with a nontrivial valuation, let `(F, V)` be a
perfect henselian extension of `E` with the same residue field in which `E` is relatively
algebraically closed, and let `(L, W)` be a tame extension of `E` that is algebraic over `E(Y)`, for
a family `Y` of elements whose residues are algebraically independent over the residue field of `E`.
We construct a tame field that contains `F` and `L` over `E` and has the same residue field as `L`
(`P0086.Tame.exists_isTame_amalgam`).
-/

@[expose] public section

open Filter IntermediateField IsLocalRing ValuationSubring

universe u

namespace P0086.Tame

/-! ### Invariant residues -/

/-- Let `L` be a tame field, and let `b` be an integral element of the algebraic closure of `L`
whose residue is not moved by the automorphisms over `L`. Then `b` has the same residue as an
element of `L`. -/
theorem exists_valuation_sub_lt_one_of_forall {L Ω : Type u} [Field L] [Field Ω] [Algebra L Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] {O : ValuationSubring Ω}
    (hL : (O.comap (algebraMap L Ω)).IsTame) {b : Ω} (hb : b ∈ O)
    (h : ∀ σ : Ω ≃ₐ[L] Ω, O.valuation (σ b - b) < 1) :
    ∃ e : L, O.valuation (b - algebraMap L Ω e) < 1 := by
  classical
  obtain ⟨hh, hd, hpd⟩ := isTame_iff.1 hL
  have : PerfectField L := hd.isAlgebraicallyMaximal.perfectField_field hpd
  have := hpd.perfectField
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : Normal L Ω := IsAlgClosure.normal L Ω
  obtain ⟨N, _, _, hN⟩ := exists_isGalois_forall_mem (C := L) (Set.finite_singleton b)
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let B := O.comap (algebraMap N Ω)
  have hB : B.comap (algebraMap L N) = O.comap (algebraMap L Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hR : B.ramificationGroup L = ⊥ := hL.ramificationGroup_eq_bot hB
  let b₀ : N := ⟨b, hN rfl⟩
  have hb₀ : b₀ ∈ B := hb
  have hlt (x y : N) : B.valuation x < B.valuation y ↔ O.valuation (x : Ω) < O.valuation (y : Ω) :=
    O.valuation_comap_lt_iff (algebraMap N Ω)
  have hlt1 (x : N) : B.valuation x < 1 ↔ O.valuation (x : Ω) < 1 := by
    have h1 := hlt x 1
    rwa [map_one, show O.valuation ((1 : N) : Ω) = 1 from map_one _] at h1
  have hgB (g : N ≃ₐ[L] N) (x : N) (hx : x ∈ B) : g x ∈ B := (algEquiv_mem_iff hB g).2 hx
  have hgb (g : N ≃ₐ[L] N) : B.valuation (g b₀ - b₀) < 1 := by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E := Ω) g
    have h1 := h σ
    rw [hlt1]
    have h2 : ((AlgEquiv.restrictNormalHom N σ b₀ : N) : Ω) = σ b :=
      AlgEquiv.restrictNormal_commutes σ N b₀
    change O.valuation ((AlgEquiv.restrictNormalHom N σ b₀ : N) - b : Ω) < 1
    rwa [h2]
  -- an element with the residue trace `1`
  have : Fintype ((N ≃ₐ[L] N) ⧸ B.ramificationGroup L) := Fintype.ofFinite _
  obtain ⟨z, hz⟩ := exists_sum_residueAutHom_eq_one hB
  obtain ⟨z, rfl⟩ := residue_surjective z
  have hbij : Function.Bijective
      (fun t : (N ≃ₐ[L] N) ⧸ B.ramificationGroup L => (t.out : N ≃ₐ[L] N)) := by
    refine ⟨Quotient.out_injective, fun g => ⟨QuotientGroup.mk g, ?_⟩⟩
    have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk (s := B.ramificationGroup L) g)) :
        (N ≃ₐ[L] N) ⧸ B.ramificationGroup L) = QuotientGroup.mk g := QuotientGroup.out_eq' _
    exact inv_mul_eq_one.1 (Subgroup.mem_bot.1 (hR.le (QuotientGroup.eq.1 h1)))
  have hz' : B.valuation (∑ g : N ≃ₐ[L] N, g z - 1) < 1 := by
    have h1 : ∑ g : N ≃ₐ[L] N, residueAutHom hB g (residue B z) = 1 := by
      rw [← hz]
      exact (Fintype.sum_bijective _ hbij _ _ fun _ => rfl).symm
    have h2 : residue B (∑ g : N ≃ₐ[L] N, ⟨g z, hgB g z z.2⟩ - 1) = 0 := by
      rw [map_sub, map_sum, map_one, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun g _ => (residueAutHom_residue hB g z).symm
    have h3 := (B.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 h2)
    convert h3 using 2
    simp
  -- the trace of the product with this element
  refine ⟨Algebra.trace L N (z * b₀), ?_⟩
  have h1 : algebraMap L N (Algebra.trace L N (z * b₀)) = ∑ g : N ≃ₐ[L] N, g (z * b₀) :=
    trace_eq_sum_automorphisms _
  have h2 : b₀ - algebraMap L N (Algebra.trace L N (z * b₀)) =
      -((∑ g : N ≃ₐ[L] N, g z - 1) * b₀ + ∑ g : N ≃ₐ[L] N, g z * (g b₀ - b₀)) := by
    rw [h1, sub_mul, Finset.sum_mul, one_mul, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    rw [neg_sub]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul]
    ring
  have h3 : B.valuation (b₀ - algebraMap L N (Algebra.trace L N (z * b₀))) < 1 := by
    have hmul {x y : N} (hx : x ∈ B) (hy : B.valuation y < 1) : B.valuation (x * y) < 1 := by
      rw [mul_comm, map_mul]
      exact mul_lt_one_of_lt_of_le hy ((B.valuation_le_one_iff x).2 hx)
    rw [h2, Valuation.map_neg]
    refine Valuation.map_add_lt _ (by rw [mul_comm]; exact hmul hb₀ hz') ?_
    exact Valuation.map_sum_lt _ one_ne_zero fun g _ => hmul (hgB g z z.2) (hgb g)
  rw [hlt1] at h3
  exact h3

/-! ### Residues of algebraic elements -/

/-- Elements that are integral over an algebraically closed field lie in this field. -/
theorem mem_of_isIntegralElem {k₀ k : Type*} [Field k₀] [Field k] {k₁ : Subfield k} [IsAlgClosed k₁]
    {f : k₀ →+* k} (hf : ∀ x, f x ∈ k₁) {z : k} (hz : f.IsIntegralElem z) : z ∈ k₁ := by
  obtain ⟨q, hq, hqz⟩ := hz
  have h1 : IsAlgebraic k₁ z := by
    refine ⟨q.map (f.codRestrict k₁ hf), (hq.map _).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hqz
  obtain ⟨w, hw⟩ := mem_range_of_isAlgebraic h1
  exact hw ▸ w.2

/-- Algebraic independence does not change in an integral extension of the field of coefficients. -/
theorem eval₂_eq_zero_imp_of_isIntegral {k₀ k₁ k I : Type*} [Field k₀] [Field k₁] [Field k]
    {a : k₀ →+* k₁} (ha : a.IsIntegral) {b : k₁ →+* k} {y : I → k}
    (h : ∀ Q : MvPolynomial I k₀, Q.eval₂ (b.comp a) y = 0 → Q = 0) (Q : MvPolynomial I k₁)
    (hQ : Q.eval₂ b y = 0) : Q = 0 := by
  let _ : Algebra k₀ k₁ := a.toAlgebra
  let _ : Algebra k₁ k := b.toAlgebra
  let _ : Algebra k₀ k := (b.comp a).toAlgebra
  have : IsScalarTower k₀ k₁ k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic k₀ k₁ := ⟨fun x => IsIntegral.isAlgebraic (R := k₀) (ha x)⟩
  have h1 : AlgebraicIndependent k₀ y := algebraicIndependent_iff.2 h
  exact algebraicIndependent_iff.1 (h1.extendScalars k₁) Q hQ

section Residues

variable {V G I : Type*} [Field V] [Field G] [Algebra V G] {O : ValuationSubring G} {y : I → G}
  (hy : ∀ k, y k ∈ O)
  (hind : ∀ Q : MvPolynomial I (ResidueField (O.comap (algebraMap V G))),
    Q.eval₂ (residueFieldMap rfl) (fun k => residue O ⟨y k, hy k⟩) = 0 → Q = 0)
  {k₁ : Subfield (ResidueField O)}
  (hk : ∀ r : ResidueField (O.comap (algebraMap V G)), residueFieldMap rfl r ∈ k₁)
  (hk' : ∀ k, residue O ⟨y k, hy k⟩ ∈ k₁)

include hind hk hk'

/-- A polynomial at `y` is the product of an element of `V` and a unit with a residue in `k₁`. -/
theorem exists_eval₂_eq_mul {P : MvPolynomial I V} (hP : P.eval₂ (algebraMap V G) y ≠ 0) :
    ∃ c : V, c ≠ 0 ∧ ∃ u : O, P.eval₂ (algebraMap V G) y = algebraMap V G c * u ∧
      residue O u ≠ 0 ∧ residue O u ∈ k₁ := by
  classical
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hP (MvPolynomial.eval₂_zero _ _)
  obtain ⟨ν, hν, hmax⟩ := P.support.exists_max_image
    (fun μ => O.valuation (algebraMap V G (P.coeff μ))) (MvPolynomial.support_nonempty.2 hP0)
  have hν' : P.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.1 hν
  refine ⟨P.coeff ν, hν', (valuation_eval₂_eq hy hind hν' (fun μ => ?_) hk hk').2⟩
  by_cases hμ : μ ∈ P.support
  · exact hmax μ hμ
  · rw [MvPolynomial.notMem_support_iff.1 hμ, map_zero, map_zero]
    exact zero_le

/-- **Residues of algebraic elements.** Let `k₁` be an algebraically closed field of residues that
contains the residues of `V` and of `y`. Then it contains the residues of all elements that are
algebraic over the field generated by `V` and `y`. -/
theorem residue_mem_of_isAlgebraic [IsAlgClosed k₁] {z : G}
    (hz : IsAlgebraic (Subfield.closure (Set.range (algebraMap V G) ∪ Set.range y)) z)
    (hzO : z ∈ O) : residue O ⟨z, hzO⟩ ∈ k₁ := by
  let K₀ := Subfield.closure (Set.range (algebraMap V G) ∪ Set.range y)
  let f : MvPolynomial I V →+* G := MvPolynomial.eval₂Hom (algebraMap V G) y
  have hK₀ : Subring.closure (Set.range (algebraMap V G) ∪ Set.range y) ≤ f.range := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨v, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨MvPolynomial.C v, MvPolynomial.eval₂_C _ _ _⟩
    · exact ⟨MvPolynomial.X k, MvPolynomial.eval₂_X _ _ _⟩
  -- the residues of the generated field
  have hres (r : ResidueField (O.comap (algebraMap K₀ G))) :
      residueFieldMap (rfl : O.comap (algebraMap K₀ G) = _) r ∈ k₁ := by
    obtain ⟨⟨⟨x, hxK⟩, hxO⟩, rfl⟩ := residue_surjective r
    rw [residueFieldMap_residue]
    change residue O ⟨x, hxO⟩ ∈ k₁
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [show (⟨0, hxO⟩ : O) = 0 from rfl, map_zero]
      exact k₁.zero_mem
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hxK
    obtain ⟨P, rfl⟩ := hK₀ ha
    obtain ⟨Q, rfl⟩ := hK₀ hb
    obtain ⟨c, hc, u, hu, hu0, huk⟩ := exists_eval₂_eq_mul hy hind hk hk' (div_ne_zero_iff.1 hx0).1
    obtain ⟨d, hd, v, hv, hv0, hvk⟩ := exists_eval₂_eq_mul hy hind hk hk' (div_ne_zero_iff.1 hx0).2
    have hunit {u : O} (hu0 : residue O u ≠ 0) : O.valuation (u : G) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 u.2) (not_lt.1 fun h => hu0
        ((residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff u).2 h)))
    have hv' : (v : G) ≠ 0 := fun h => by
      have h1 := hunit hv0
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    have hd' : algebraMap V G d ≠ 0 := (_root_.map_ne_zero _).2 hd
    have hmul : f P / f Q * v = algebraMap V G (c / d) * u := by
      change P.eval₂ (algebraMap V G) y / Q.eval₂ (algebraMap V G) y * v = _
      rw [hu, hv, map_div₀]
      field_simp
    have hcd : algebraMap V G (c / d) ∈ O := by
      have h1 := congrArg O.valuation hmul
      rw [map_mul, map_mul, hunit hv0, hunit hu0, mul_one, mul_one] at h1
      rw [← O.valuation_le_one_iff, ← h1]
      exact (O.valuation_le_one_iff _).2 hxO
    have h1 : residue O ⟨f P / f Q, hxO⟩ * residue O v =
        residue O ⟨algebraMap V G (c / d), hcd⟩ * residue O u := by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (Subtype.ext hmul)
    rw [eq_div_of_mul_eq hv0 h1]
    refine k₁.div_mem (k₁.mul_mem ?_ huk) hvk
    have h2 := hk (residue (O.comap (algebraMap V G)) ⟨c / d, hcd⟩)
    rwa [residueFieldMap_residue] at h2
  -- the residue of `z` is algebraic over `k₁`
  exact mem_of_isIntegralElem hres (isIntegralElem_residue (V := O.comap (algebraMap K₀ G)) (W := O)
    rfl (y := ⟨z, hzO⟩) hz)

end Residues

/-! ### The amalgam -/

/-- **Amalgamation with a tame field.** Let `E` be a valued field of characteristic `p` with a
nontrivial valuation. Let `(F, V)` be a perfect henselian extension of `E` with the same residue
field in which `E` is relatively algebraically closed. Let `(L, W)` be a tame extension of `E` that
is algebraic over `E(Y)`, where the residues of `Y` are algebraically independent over the residue
field of `E`. Then `F` and `L` have embeddings over `E` into a tame field `M` such that every
residue of `M` is the residue of an element of `L`. -/
theorem exists_isTame_amalgam {E F L : Type u} [Field E] [Field F] [Field L] [Algebra E F]
    [Algebra E L] [PerfectField E] [PerfectField F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {V : ValuationSubring F} {W : ValuationSubring L} [HenselianLocalRing V]
    (hVW : V.comap (algebraMap E F) = W.comap (algebraMap E L))
    (hE : V.comap (algebraMap E F) ≠ ⊤)
    (hrel : ∀ y : F, IsAlgebraic E y → ∃ c : E, algebraMap E F c = y)
    (hres : ∀ x ∈ V, ∃ c : E, V.valuation (x - algebraMap E F c) < 1) (hW : W.IsTame) {I : Type*}
    {Y : I → L} (hYW : ∀ k, Y k ∈ W)
    (hY : ∀ Q : MvPolynomial I (ResidueField (W.comap (algebraMap E L))),
      Q.eval₂ (residueFieldMap rfl) (fun k => residue W ⟨Y k, hYW k⟩) = 0 → Q = 0)
    (hL : ∀ y : L, IsAlgebraic (adjoin E (Set.range Y)) y) :
    ∃ (M : Type u) (_ : Field M) (X : ValuationSubring M) (f : F →+* M) (g : L →+* M),
      X.IsTame ∧ f.comp (algebraMap E F) = g.comp (algebraMap E L) ∧ X.comap f = V ∧
        X.comap g = W ∧ ∀ z ∈ X, ∃ b : L, X.valuation (z - g b) < 1 := by
  classical
  have : HenselianLocalRing W := (isTame_iff.1 hW).1
  -- the algebraic closures
  let V' := AlgebraicClosure F
  let Ω := AlgebraicClosure L
  let O : ValuationSubring V' := V.algebraicExtension V'
  let O' : ValuationSubring Ω := W.algebraicExtension Ω
  have hO : O.comap (algebraMap F V') = V := comap_algebraicExtension _
  have hO' : O'.comap (algebraMap L Ω) = W := comap_algebraicExtension _
  have : HenselianLocalRing (O.comap (algebraMap F V')) := by rw [hO]; infer_instance
  have : HenselianLocalRing (O'.comap (algebraMap L Ω)) := by rw [hO']; infer_instance
  let A := algebraicClosure E V'
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  have hOE : (O.comap (algebraMap A V')).comap (algebraMap E A) = O'.comap (algebraMap E Ω) := by
    have h1 : (O.comap (algebraMap F V')).comap (algebraMap E F) =
        (O'.comap (algebraMap L Ω)).comap (algebraMap E L) := by rw [hO, hO', hVW]
    rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap] at h1
    rw [ValuationSubring.comap_comap, IsScalarTower.algebraMap_eq E L Ω, ← h1]
    exact congrArg O.comap (RingHom.ext fun e => rfl)
  -- the embedding of the algebraic closure of `E`
  have : Algebra.IsAlgebraic (algebraMap E A).fieldRange A := ⟨fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := E) a).ringHom_of_comp_eq
      (algebraMap E A).rangeRestrictField (RingHom.id A) (RingHom.injective _) rfl⟩
  obtain ⟨ι₀, hι₀, hι₀O⟩ := (O.comap (algebraMap A V')).exists_ringHom_comap_eq O' (algebraMap E A)
    (algebraMap E Ω) (fun r s => by
      rw [← (O.comap (algebraMap A V')).valuation_comap_le_iff, hOE, O'.valuation_comap_le_iff])
    (algebraMap E A).fieldRange (by
      rintro _ ⟨e, rfl⟩
      exact ⟨e, 1, by rw [map_one, div_one]⟩)
  let ι : A →ₐ[E] Ω := { ι₀ with commutes' := hι₀ }
  have hA : O.comap A.toSubfield.subtype ≠ ⊤ := by
    intro h
    refine hE ?_
    rw [hVW, ← hO', ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, ← hOE]
    have h1 : O.comap (algebraMap A V') = ⊤ := h
    rw [h1]
    exact ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial
  have : IsAlgClosed A.toSubfield := ‹IsAlgClosed A›
  obtain ⟨J, D, j, hj, hjO, hjh⟩ := exists_ringHom_germ_of_isAlgClosed (A₁ := A.toSubfield) hA
    (ι := ι₀) hι₀O
  let G := (D : Filter J).Germ Ω
  let κ : Ω →+* G := Germ.constRingHom Ω (D : Filter J)
  let X₀ : ValuationSubring G := O'.germ D
  have hκO : X₀.comap κ = O' := germ_comap_constRingHom O' D
  have hjE (e : E) : j (algebraMap E V' e) = κ (algebraMap E Ω e) :=
    (hj (algebraMap E A e)).trans (congrArg κ (hι₀ e))
  let _ : Algebra V' G := j.toAlgebra
  let _ : Algebra Ω G := κ.toAlgebra
  let _ : Algebra L G := (κ.comp (algebraMap L Ω)).toAlgebra
  have hLG : X₀.comap (algebraMap L G) = W := by
    have h1 : (X₀.comap κ).comap (algebraMap L Ω) = W := by rw [hκO, hO']
    exact h1
  let y (k : I) : G := κ (algebraMap L Ω (Y k))
  have hyO (k : I) : y k ∈ X₀ := by
    have h1 : Y k ∈ X₀.comap (algebraMap L G) := hLG ▸ hYW k
    exact h1
  -- the residues of the constants
  have : IsAlgClosed (ResidueField O') := TauCeti.ValuationRing.isAlgClosed_residueField O' Ω
  let e : ResidueField O' →+* ResidueField X₀ := residueFieldMap (K := Ω) (L := G) hκO
  let kΩ : Subfield (ResidueField X₀) := e.fieldRange
  have : IsAlgClosed kΩ := IsAlgClosed.of_ringEquiv (ResidueField O') kΩ
    (RingEquiv.ofBijective e.rangeRestrictField ⟨e.rangeRestrictField.injective, by
      rintro ⟨_, z, rfl⟩
      exact ⟨z, rfl⟩⟩)
  have hkκ (b : Ω) (hb : κ b ∈ X₀) : residue X₀ ⟨κ b, hb⟩ ∈ kΩ := by
    have hb' : b ∈ O' := by rw [← hκO]; exact hb
    exact ⟨residue O' ⟨b, hb'⟩, residueFieldMap_residue _ _⟩
  -- the residues of `V'` are algebraic over the residues of `E`
  have hVE : (X₀.comap (algebraMap V' G)).comap (algebraMap E V') = W.comap (algebraMap E L) := by
    have h1 : (O.comap (algebraMap F V')).comap (algebraMap E F) = W.comap (algebraMap E L) := by
      rw [hO, hVW]
    rw [show X₀.comap (algebraMap V' G) = O from hjO]
    exact h1
  let a := residueFieldMap hVE
  have ha : a.IsIntegral := by
    have hVF : (X₀.comap (algebraMap V' G)).comap (algebraMap F V') = V := by
      rw [show X₀.comap (algebraMap V' G) = O from hjO, hO]
    have h1 : (residueFieldMap hVF).IsIntegral := fun r => by
      obtain ⟨v, rfl⟩ := residue_surjective r
      exact isIntegralElem_residue hVF (Algebra.IsAlgebraic.isAlgebraic (v : V'))
    have h2 : Function.Surjective (residueFieldMap hVW) := fun r => by
      obtain ⟨x, rfl⟩ := residue_surjective r
      obtain ⟨c, hc⟩ := hres x x.2
      have hcV : algebraMap E F c ∈ V := by
        have h3 := V.toSubring.sub_mem x.2 ((V.valuation_le_one_iff _).1 hc.le)
        rwa [sub_sub_cancel] at h3
      have hcW : c ∈ W.comap (algebraMap E L) := hVW ▸ hcV
      refine ⟨residue _ ⟨c, hcW⟩, ?_⟩
      rw [residueFieldMap_residue, eq_comm, residue_eq_residue_iff]
      exact hc
    have h3 : a = (residueFieldMap hVF).comp (residueFieldMap hVW) := by
      refine RingHom.ext fun r => ?_
      obtain ⟨x, rfl⟩ := residue_surjective r
      rfl
    rw [h3]
    exact (RingHom.isIntegral_of_surjective _ h2).trans _ _ h1
  let b : ResidueField (X₀.comap (algebraMap V' G)) →+* ResidueField X₀ := residueFieldMap rfl
  have hba (r : ResidueField (W.comap (algebraMap E L))) :
      b (a r) = residueFieldMap hLG (residueFieldMap rfl r) := by
    obtain ⟨x, rfl⟩ := residue_surjective r
    exact congrArg (residue X₀) (Subtype.ext (hjE x))
  have hind (Q : MvPolynomial I (ResidueField (X₀.comap (algebraMap V' G))))
      (hQ : Q.eval₂ b (fun k => residue X₀ ⟨y k, hyO k⟩) = 0) : Q = 0 := by
    refine eval₂_eq_zero_imp_of_isIntegral ha (fun Q hQ => hY Q ?_) Q hQ
    refine (residueFieldMap hLG).injective ?_
    rw [map_zero, ← hQ]
    refine (MvPolynomial.eval₂_comp_left (residueFieldMap hLG) _ _ Q).trans ?_
    congr 1
    exact RingHom.ext fun r => (hba r).symm
  have hk (r : ResidueField (X₀.comap (algebraMap V' G))) : b r ∈ kΩ := by
    obtain ⟨q, hq, hqr⟩ := ha r
    refine mem_of_isIntegralElem (f := b.comp a) (fun x => ?_) ⟨q, hq, ?_⟩
    · obtain ⟨x, rfl⟩ := residue_surjective x
      have h1 : κ (algebraMap E Ω x) ∈ X₀ := by
        have h2 : (x : E) ∈ (X₀.comap (algebraMap V' G)).comap (algebraMap E V') := by
          rw [hVE]
          exact x.2
        rw [← hjE]
        exact h2
      have h2 := hkκ _ h1
      convert h2 using 1
      exact congrArg (residue X₀) (Subtype.ext (hjE x))
    · rw [← Polynomial.hom_eval₂, hqr, map_zero]
  have hk' (k : I) : residue X₀ ⟨y k, hyO k⟩ ∈ kΩ := hkκ _ (hyO k)
  -- the field between the images and the ultrapower
  let K₀ : Subfield G := Subfield.closure (Set.range j ∪ Set.range y)
  let Ω₁ := algebraicClosure K₀ G
  have : IsAlgClosed Ω₁ := IsAlgClosure.isAlgClosed K₀
  let i₁ : Ω₁ →+* G := algebraMap Ω₁ G
  have hjK (v : V') : j v ∈ K₀ := Subfield.subset_closure (Or.inl ⟨v, rfl⟩)
  let jV : V' →+* Ω₁ := j.codRestrict Ω₁ fun v => Ω₁.algebraMap_mem ⟨j v, hjK v⟩
  have hκM (x : L) (hx : x ∈ adjoin E (Set.range Y)) : κ (algebraMap L Ω x) ∈ K₀ := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply E L Ω, ← hjE]
      exact hjK _
    | add x z _ _ hx hz => rw [map_add, map_add]; exact K₀.add_mem hx hz
    | inv x _ hx => rw [map_inv₀, map_inv₀]; exact K₀.inv_mem hx
    | mul x z _ _ hx hz => rw [map_mul, map_mul]; exact K₀.mul_mem hx hz
  have : Algebra.IsAlgebraic (adjoin E (Set.range Y)) L := ⟨hL⟩
  let c₁ : Ω →+* Ω₁ := κ.codRestrict Ω₁ fun w => mem_algebraicClosure_iff.2
    (((Algebra.IsAlgebraic.isAlgebraic (R := L) w).restrictScalars
      (adjoin E (Set.range Y))).ringHom_of_comp_eq
        ((κ.comp ((algebraMap L Ω).comp (algebraMap (adjoin E (Set.range Y)) L))).codRestrict K₀
          fun x => hκM x x.2) κ (RingHom.injective _) rfl)
  have hΩ₁ (z : Ω₁) : IsAlgebraic (Subfield.closure
      (Set.range jV ∪ Set.range fun k => c₁ (algebraMap L Ω (Y k)))) z := by
    let K₁ := Subfield.closure (Set.range jV ∪ Set.range fun k => c₁ (algebraMap L Ω (Y k)))
    have h1 : K₁.map i₁ = K₀ := by
      rw [RingHom.map_field_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp]
      rfl
    have h2 (x : K₁) : i₁ x ∈ K₀ := h1.le ⟨x, x.2, rfl⟩
    refine (mem_algebraicClosure_iff.1 z.2).of_ringHom_of_comp_eq
      ((i₁.comp (algebraMap K₁ Ω₁)).codRestrict K₀ h2) i₁ ?_ i₁.injective rfl
    rintro ⟨x, hx⟩
    obtain ⟨x', hx', rfl⟩ := h1.ge hx
    exact ⟨⟨x', hx'⟩, rfl⟩
  -- the field that is fixed by all embeddings that are trivial on the images of `F` and `L`
  let O₁ : ValuationSubring Ω₁ := X₀.comap i₁
  let S : Set (Ω₁ →+* G) := {ψ | X₀.comap ψ = X₀.comap i₁ ∧
    (∀ x : F, ψ (jV (algebraMap F V' x)) = i₁ (jV (algebraMap F V' x))) ∧
      ∀ w : L, ψ (c₁ (algebraMap L Ω w)) = i₁ (c₁ (algebraMap L Ω w))}
  let N := fixedByHoms i₁ S
  have hFN (x : F) : jV (algebraMap F V' x) ∈ N := mem_fixedByHoms.2 fun ψ hψ => hψ.2.1 x
  have hLN (w : L) : c₁ (algebraMap L Ω w) ∈ N := mem_fixedByHoms.2 fun ψ hψ => hψ.2.2 w
  have : PerfectField N := perfectField_fixedByHoms
  have : HenselianLocalRing (O₁.comap (algebraMap N Ω₁)) :=
    henselianLocalRing_fixedByHoms fun ψ hψ => hψ.1
  have : CharP Ω₁ p := charP_of_injective_ringHom (jV.comp (algebraMap F V')).injective p
  have : CharP N p := (RingHom.charP_iff N.subtype N.subtype.injective p).2 inferInstance
  have hNpd := isPerfectDivisible_of_perfectField p (O₁.comap (algebraMap N Ω₁))
  have : Algebra.IsAlgebraic N Ω₁ := ⟨fun z => by
    refine isAlgebraic_of_forall_isAlgebraic (fun x hx => ?_) (hΩ₁ z)
    have h1 : Subfield.closure (Set.range jV ∪ Set.range fun k => c₁ (algebraMap L Ω (Y k))) ≤
        (algebraicClosure N Ω₁).toSubfield := by
      refine Subfield.closure_le.2 ?_
      rintro _ (⟨v, rfl⟩ | ⟨k, rfl⟩)
      · exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := F) v)
          |>.ringHom_of_comp_eq ((jV.comp (algebraMap F V')).codRestrict N hFN) jV
            (RingHom.injective _) rfl)
      · exact (algebraicClosure N Ω₁).algebraMap_mem ⟨_, hLN (Y k)⟩
    exact mem_algebraicClosure_iff.1 (h1 hx)⟩
  -- its residues are the residues of `L`
  have hclaim (n : N) (hn : (n : Ω₁) ∈ O₁) :
      ∃ w : L, O₁.valuation (n - c₁ (algebraMap L Ω w)) < 1 := by
    have hlt (z : Ω₁) : O₁.valuation z < 1 ↔ X₀.valuation (i₁ z) < 1 := by
      have h1 := X₀.valuation_comap_lt_iff i₁ (x := z) (y := 1)
      rwa [map_one, map_one, map_one] at h1
    obtain ⟨r, hr⟩ : residue X₀ ⟨i₁ n, hn⟩ ∈ kΩ :=
      residue_mem_of_isAlgebraic hyO hind hk hk' (mem_algebraicClosure_iff.1 (n : Ω₁).2) hn
    obtain ⟨b₀, rfl⟩ := residue_surjective r
    have h2 : X₀.valuation (κ b₀ - i₁ n) < 1 := by
      have h3 : residue X₀ (restrictAlgebraMap (K := Ω) (L := G) hκO b₀) =
          residue X₀ ⟨i₁ n, hn⟩ := (residueFieldMap_residue _ _).symm.trans hr
      exact (residue_eq_residue_iff _ _).1 h3
    have h3 (σ : Ω ≃ₐ[L] Ω) : O'.valuation (σ b₀ - b₀) < 1 := by
      obtain ⟨ψ, hψO, hψF, hψc⟩ := exists_twist (E := E) (F := F) (V := V') (O := O) (O' := O')
        hrel (ι := ι) (j := j) hj hjO hjh hL hyO hind (i₁ := i₁) (jV := jV) (fun _ => rfl)
          (c₁ := c₁) (fun _ => rfl) hΩ₁ σ
      have h4 : ψ n = i₁ n := mem_fixedByHoms.1 n.2 ψ
        ⟨hψO, hψF, fun w => by rw [hψc, σ.commutes]⟩
      have h5 : X₀.valuation (ψ (c₁ b₀ - n)) < 1 := by
        have h6 : (X₀.comap ψ).valuation (c₁ b₀ - n) < (X₀.comap ψ).valuation 1 := by
          rw [hψO, map_one, hlt, map_sub]
          exact h2
        rwa [X₀.valuation_comap_lt_iff, map_one, map_one] at h6
      rw [map_sub, h4, hψc] at h5
      have h6 := Valuation.map_sub_lt X₀.valuation h5 h2
      rw [sub_sub_sub_cancel_right] at h6
      have h7 : (X₀.comap κ).valuation (σ b₀ - b₀) < (X₀.comap κ).valuation 1 := by
        rw [X₀.valuation_comap_lt_iff, map_one, map_one, map_sub]
        exact h6
      rwa [hκO, map_one] at h7
    obtain ⟨w, hw⟩ := exists_valuation_sub_lt_one_of_forall (O := O') (by rw [hO']; exact hW)
      b₀.2 h3
    refine ⟨w, ?_⟩
    have h4 : X₀.valuation (κ (b₀ - algebraMap L Ω w)) < 1 := by
      have h5 : (X₀.comap κ).valuation (b₀ - algebraMap L Ω w) < (X₀.comap κ).valuation 1 := by
        rw [hκO, map_one]
        exact hw
      rwa [X₀.valuation_comap_lt_iff, map_one, map_one] at h5
    have h5 := Valuation.map_sub_lt X₀.valuation h4 h2
    rw [map_sub κ, sub_sub_sub_cancel_left] at h5
    rw [hlt, map_sub]
    exact h5
  -- a maximal immediate algebraic extension
  obtain ⟨M, -, hM, hMT⟩ := exists_isTame_of_forall_exists (K := N) (O := O₁) hNpd (F₁ := ⊥)
    fun x hx hx0 => by
      obtain ⟨n, rfl⟩ := IntermediateField.mem_bot.1 hx
      refine ⟨n, ?_⟩
      rw [sub_self, map_zero]
      exact pos_iff_ne_zero.2 (O₁.valuation.ne_zero_iff.2 hx0)
  refine ⟨M, inferInstance, O₁.comap (algebraMap M Ω₁),
    (jV.comp (algebraMap F V')).codRestrict M fun x => M.algebraMap_mem ⟨_, hFN x⟩,
    (c₁.comp (algebraMap L Ω)).codRestrict M fun w => M.algebraMap_mem ⟨_, hLN w⟩, hMT,
    RingHom.ext fun x => Subtype.ext (i₁.injective ?_), ?_, hLG, fun z hz => ?_⟩
  · refine (hjE x).trans (congrArg κ ?_)
    exact IsScalarTower.algebraMap_apply E L Ω x
  · have h1 : (X₀.comap j).comap (algebraMap F V') = V := by rw [hjO, hO]
    exact h1
  · have hlt (z z' : M) : (O₁.comap (algebraMap M Ω₁)).valuation z <
        (O₁.comap (algebraMap M Ω₁)).valuation z' ↔
          O₁.valuation (z : Ω₁) < O₁.valuation (z' : Ω₁) :=
      O₁.valuation_comap_lt_iff (algebraMap M Ω₁)
    have h1 : ∃ w : L, O₁.valuation ((z : Ω₁) - c₁ (algebraMap L Ω w)) < 1 := by
      rcases eq_or_ne (z : Ω₁) 0 with hz0 | hz0
      · exact ⟨0, by rw [hz0, map_zero, map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
      obtain ⟨n, hn⟩ := hM z z.2 hz0
      have hz1 : O₁.valuation (z : Ω₁) ≤ 1 := (O₁.valuation_le_one_iff _).2 hz
      have h2 : O₁.valuation ((z : Ω₁) - n) < 1 := hn.trans_le hz1
      have h3 : (n : Ω₁) ∈ O₁ := by
        have h4 := O₁.toSubring.sub_mem ((O₁.valuation_le_one_iff _).1 hz1)
          ((O₁.valuation_le_one_iff _).1 h2.le)
        rwa [sub_sub_cancel] at h4
      obtain ⟨w, hw⟩ := hclaim n h3
      refine ⟨w, ?_⟩
      have h4 := Valuation.map_add_lt O₁.valuation h2 hw
      rwa [sub_add_sub_cancel] at h4
    obtain ⟨w, hw⟩ := h1
    refine ⟨w, ?_⟩
    have h2 := (hlt (z - ⟨c₁ (algebraMap L Ω w), M.algebraMap_mem ⟨_, hLN w⟩⟩) 1).2 (by
      rw [show ((1 : M) : Ω₁) = 1 from rfl, map_one]
      exact hw)
    rwa [map_one] at h2

end P0086.Tame
