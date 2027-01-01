module

public import Formalized.P0117.ZeroCurve.Valuation
public import Mathlib.GroupTheory.Divisible
import Formalized.P0117.HahnClosed
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PaperLib.RingTheory.HahnSeries.Closure

/-!
# P0117: the valuation step for vector fields that vanish along a curve

* `P0117.ZeroExpansion.valuationStep`: if the vector field `D` on a surface has an expansion along a
  curve of zeros (`P0117.ZeroExpansion`) such that the exponent `e` of the eigenvalue `s ^ e` is
  negative, then `D` has the property `P0117.ValuationStep`.

## The proof

Let the solution `a` be generic over `B`, let `K` be algebraic over `B(a)` with all its constants in
`B`, and suppose that `a` is not algebraic over `K B`. We embed the algebraic closure of `B(a)` in
the field of iterated series over `B` such that `a` goes to the expansion. Let the *order* of an
element be its order in the outer variable, and let the *residue* of an element without negative
exponents be its constant coefficient, which is a series in `s`.

* All elements `z ≠ 0` that are algebraic over `K B` have the order zero. Otherwise let `γ` be the
  order of `z`, and let `u` be its leading coefficient. The residue of `δ z / z` is
  `δ u / u + w(γ) s ^ e`. This series has the order `e < 0`, so it is transcendental over `B`.
  Therefore `z` and `δ z / z` are algebraically independent over `B`, and `a` is algebraic over the
  field that they generate. This contradicts the assumption.
* Let `f` be an element of `F` whose expansion has an order `γ ≠ 0`. The residue of `a(D f / f)` is
  `w(γ) s ^ e`. If it is transcendental over the residues of `K`, then `a f` and `a(D f / f)` are
  algebraically independent over `K`, and `a` is generic over `K`.
* Otherwise it is the residue of an element `m` of `K`, because `K` is algebraically closed. The
  residue map is injective on `K` and compatible with the derivations, and `w(γ) s ^ e` is a
  constant. So `m` is a constant, and hence `m` is in `B`. But the residue of an element of `B` is
  this element, and `s ^ e` is not in `B`.
-/

@[expose] public section

open HahnSeries

namespace P0117

/-! ### Two lemmas on series -/

section Series

variable {Γ K k : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]
  [CharZero K] [Field k] [Algebra k K]

/-- If `v u = δ(u) + r s ^ e u` with a rational number `r ≠ 0` and `e < 0`, then the order of `v` is
`e`. Here `δ` acts on the coefficients, and `s` is the variable. -/
theorem orderTop_eq_of_mul_eq {δ : Derivation k K K} {u v : K⟦Γ⟧} (hu : u ≠ 0) {e : Γ} (he : e < 0)
    {r : ℚ} (hr : r ≠ 0)
    (h : v * u = coeffDerivation δ u + single e 1 * ((r : K⟦Γ⟧) * u)) : v.orderTop = e := by
  have h1 (γ : Γ) : (v * u).coeff γ = δ (u.coeff γ) + (r : K) * u.coeff (γ - e) := by
    rw [h, coeff_add, coeff_coeffDerivation, coeff_single_mul_ratCast_mul]
  have h2 {γ : Γ} (hγ : γ ≤ u.order + e) : (v * u).coeff γ = (r : K) * u.coeff (γ - e) := by
    rw [h1, coeff_eq_zero_of_lt_order (hγ.trans_lt (add_lt_of_neg_right _ he)), map_zero, zero_add]
  have h3 : (v * u).orderTop = (u.order + e : Γ) := by
    refine orderTop_eq_of_le ?_ fun γ hγ => ?_
    · rw [mem_support, h2 le_rfl, add_sub_cancel_right]
      exact mul_ne_zero (Rat.cast_ne_zero.2 hr) (coeff_order_eq_zero.not.2 hu)
    · by_contra hlt
      rw [not_le] at hlt
      refine hγ ?_
      rw [h2 hlt.le, coeff_eq_zero_of_lt_order (sub_lt_iff_lt_add.2 hlt), mul_zero]
  have hv : v ≠ 0 := fun hv => by
    rw [hv, zero_mul, orderTop_zero] at h3
    exact WithTop.top_ne_coe h3
  rw [orderTop_mul, ← order_eq_orderTop_of_ne_zero hu, ← order_eq_orderTop_of_ne_zero hv,
    ← WithTop.coe_add, WithTop.coe_eq_coe, add_comm, add_right_inj] at h3
  rw [← order_eq_orderTop_of_ne_zero hv, h3]

end Series

/-! ### Transcendence degrees -/

section Trdeg

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
  {a : F →ₐ[k] Ω} {B K : IntermediateField k Ω}

/-- An element that is algebraic over a ring `R` of elements of `Ω` is algebraic over every ring
that contains `R`. -/
theorem _root_.IsAlgebraic.of_forall_mem {R S Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]
    [SetLike S Ω] [SubringClass S Ω] {T : S} (hR : Function.Injective (algebraMap R Ω))
    (h : ∀ r : R, algebraMap R Ω r ∈ T) {x : Ω} (hx : IsAlgebraic R x) : IsAlgebraic T x :=
  hx.ringHom_of_comp_eq ((algebraMap R Ω).codRestrict T h) (RingHom.id Ω)
    (fun _ _ h => hR (congrArg Subtype.val h)) rfl

/-- Let `F` have transcendence degree two over `k`, and let `Ω` be algebraic over `B(a)`. Then `Ω`
has transcendence degree at most two over `B`. -/
theorem trdeg_le_two [IsAlgClosed Ω] (hF : Algebra.trdeg k F = 2)
    (hΩ : ∀ z : Ω, IsAlgebraic ↥(B ⊔ a.fieldRange) z) : Algebra.trdeg B Ω ≤ 2 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k F
  have hs2 : Cardinal.mk s = 2 := by rw [← hF, hs.cardinalMk_eq_trdeg]
  have hsF := hs.isAlgebraic
  rw [Subtype.range_coe] at hsF
  have hcard : Cardinal.mk (a '' s) ≤ 2 := by
    have h1 := Cardinal.mk_image_le_lift (f := a) (s := s)
    rw [hs2, Cardinal.lift_ofNat, Cardinal.lift_le_ofNat_iff] at h1
    exact h1
  let M := B ⊔ IntermediateField.adjoin k (a '' s)
  have h1 : a.fieldRange ≤ acl M := by
    rintro _ ⟨f, rfl⟩
    have h2 := (isAlgebraic_adjoin_image_iff a a.injective s f).2 (hsF.isAlgebraic f)
    refine mem_acl.2 (h2.of_forall_mem Subtype.val_injective fun r => ?_)
    exact (le_sup_right : IntermediateField.adjoin k (a '' s) ≤ M)
      (IntermediateField.algebra_adjoin_le_adjoin k _ r.2)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin B (a '' s)) Ω := ⟨fun z => by
    have h2 : z ∈ acl M := acl_le (sup_le (le_sup_left.trans le_acl) h1) (mem_acl.2 (hΩ z))
    have h3 : M = IntermediateField.adjoin k (B ∪ a '' s : Set Ω) := by
      rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]
    rw [mem_acl, h3] at h2
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have h4 : IsAlgebraic (Algebra.adjoin k (B ∪ a '' s : Set Ω)) z :=
      (IsFractionRing.isAlgebraic_iff _
        (IntermediateField.adjoin k (B ∪ a '' s : Set Ω)) Ω).2 h2
    refine h4.of_forall_mem Subtype.val_injective fun r => ?_
    refine (Algebra.adjoin_le (S := (Algebra.adjoin B (a '' s)).restrictScalars k) ?_ r.2 :)
    rintro x (hx | hx)
    · exact (Algebra.adjoin B (a '' s)).algebraMap_mem ⟨x, hx⟩
    · exact Algebra.subset_adjoin hx⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk B (a '' s)).trans hcard

/-- Let `F` have transcendence degree two over `k`, and let `Ω` be algebraic over `B(a)`. If the
algebraically closed field `K` contains `B` and two elements that are algebraically independent over
`B`, then it contains all elements of `Ω`. -/
theorem mem_of_transcendental [IsAlgClosed Ω] (hF : Algebra.trdeg k F = 2)
    (hΩ : ∀ z : Ω, IsAlgebraic ↥(B ⊔ a.fieldRange) z) [IsAlgClosed K] (hBK : B ≤ K) {g z : Ω}
    (hg : g ∈ K) (hz : z ∈ K) (h1 : Transcendental B g)
    (h2 : Transcendental (Algebra.adjoin B {g}) z) (x : Ω) : x ∈ K := by
  by_contra hx
  -- the three elements `g`, `z`, `x` are algebraically independent over `B`
  have h3 : AlgebraicIndependent B fun o : Option Unit => o.elim z fun _ => g :=
    ((algebraicIndependent_unique_type_iff.2 h1 :
      AlgebraicIndependent B fun _ : Unit => g).option_iff_transcendental z).2
      (by rwa [Set.range_const])
  have h4 : AlgebraicIndependent B fun o : Option (Option Unit) =>
      o.elim x fun o => o.elim z fun _ => g := by
    refine (h3.option_iff_transcendental x).2 fun h => hx (acl_le le_rfl (mem_acl.2 ?_))
    have hle : ∀ y ∈ Algebra.adjoin B (Set.range fun o : Option Unit => o.elim z fun _ => g),
        y ∈ K := by
      refine fun y hy => (Algebra.adjoin_le
        (S := (IntermediateField.extendScalars hBK).toSubalgebra) ?_ hy :)
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact hz
      | some _ => exact hg
    exact IsAlgebraic.of_forall_mem
      (R := Algebra.adjoin B (Set.range fun o : Option Unit => o.elim z fun _ => g)) (T := K)
      Subtype.val_injective (fun y => hle y y.2) h
  have h6 := h4.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.2 (trdeg_le_two hF hΩ))
  rw [Cardinal.mk_fintype, Cardinal.lift_ofNat, Cardinal.lift_natCast,
    show Fintype.card (Option (Option Unit)) = 3 from rfl] at h6
  exact absurd (Nat.cast_le.1 (show ((3 : ℕ) : Cardinal) ≤ (2 : ℕ) from h6)) (by norm_num)

end Trdeg

/-! ### Subfields of a field of series -/

section Transfer

variable {k Ω κ Γ : Type*} [Field k] [Field Ω] [Algebra k Ω] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [Field κ]

/-- The statement of `P0117.transcendental_of_residue` for a subfield `M` of a field `Ω` that is
embedded in the field of series. -/
theorem transcendental_of_residue' (Φ : Ω →+* κ⟦Γ⟧) {M : IntermediateField k Ω}
    {φ : M →+* nonneg Γ κ} (hφ : ∀ m : M, (φ m : κ⟦Γ⟧) = Φ m) {g z : Ω}
    (hg : Φ g ∈ nonneg Γ κ) (hres : ∀ p : Polynomial M, p ≠ 0 →
      p.eval₂ (seriesResidue.comp φ) (seriesResidue ⟨Φ g, hg⟩) ≠ 0)
    (hz0 : z ≠ 0) (hz : (Φ z).orderTop ≠ 0) :
    Transcendental M g ∧ Transcendental (Algebra.adjoin M {g}) z := by
  let _ : Algebra M κ⟦Γ⟧ := (Φ.comp (algebraMap M Ω)).toAlgebra
  let Ψ : Ω →ₐ[M] κ⟦Γ⟧ := { Φ with commutes' := fun _ => rfl }
  obtain ⟨h1, h2⟩ := transcendental_of_residue (fun m => (hφ m).symm) hg hres
    ((map_ne_zero Φ).2 hz0) hz
  refine ⟨fun h => h1 (h.algHom Ψ), fun h => h2 ?_⟩
  have h3 := (isAlgebraic_adjoin_image_iff Ψ Φ.injective {g} z).2 h
  rwa [Set.image_singleton] at h3

end Transfer

/-! ### The valuation step -/

section Step

variable {k F Γ : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : Derivation k F F} {w : Γ →+ ℚ}

/-- The valuation step, if `Ω` is algebraic over `B(a)`. The field `κ` is an extension of `B` with a
derivation `d`, and `y` is a solution in the field of series over `κ` with the derivation `d + l E`,
such that the coefficients of its values are constants. -/
theorem false_of_isAlgebraic (hw : ∀ γ, w γ = 0 → γ = 0) (hF : Algebra.trdeg k F = 2) {Ω : Type*}
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {δ : Derivation k Ω Ω} {B K : IntermediateField k Ω}
    [IsAlgClosed B] [IsAlgClosed K] (hB : Stable δ B) (hK : Stable δ K) {a : F →ₐ[k] Ω}
    (ha : IsSolution D δ a) (hg : Generic a B) (hΩ : ∀ z : Ω, IsAlgebraic ↥(B ⊔ a.fieldRange) z)
    (hconst : ∀ x ∈ K, δ x = 0 → x ∈ B) (hn : ¬ a.fieldRange ≤ acl (K ⊔ B))
    (hgK : ¬ Generic a K) {κ : Type*} [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosed κ⟦Γ⟧]
    (d : Derivation k κ κ) (l : κ) (c : B →ₐ[k] κ) (hc : ∀ b, d (c b) = c (hB.deriv b))
    (hl : ∀ (r : ℚ) (u v : κ), r ≠ 0 → u ≠ 0 → v * u = d u + l * ((r : κ) * u) →
      ∀ p : Polynomial B, p ≠ 0 → p.eval₂ (c : B →+* κ) v ≠ 0)
    (hl0 : d l = 0) (hlB : ∀ (r : ℚ) (b : B), r ≠ 0 → c b ≠ l * r) (y : F →ₐ[k] κ⟦Γ⟧)
    (hyc : ∀ f γ, d ((y f).coeff γ) = 0) (hyD : ∀ f, curveDeriv d l w (y f) = y (D f))
    (hyB : ∀ (s : Finset (Module.Basis.ofVectorSpaceIndex k F))
      (g : Module.Basis.ofVectorSpaceIndex k F → B),
      ∑ i ∈ s, C (c (g i)) * y (Module.Basis.ofVectorSpace k F i) = 0 → ∀ i ∈ s, g i = 0)
    (hyo : ∃ f, f ≠ 0 ∧ (y f).order ≠ 0) : False := by
  let _ : Algebra B κ⟦Γ⟧ := ((C : κ →+* κ⟦Γ⟧).comp (c : B →+* κ)).toAlgebra
  have _ : IsScalarTower k B κ⟦Γ⟧ := .of_algebraMap_eq fun r => by
    change _ = C (c (algebraMap k B r))
    rw [c.commutes]
    rfl
  obtain ⟨Φ, hΦB, hΦa, hΦd⟩ := exists_embedding (H := κ⟦Γ⟧) (Δ := curveDeriv d l w) (y := y)
    (linearIndependent_iff'.2 hyB) hyD hB (fun b => (curveDeriv_C d l w (c b)).trans
      (congrArg C (hc b))) ha hg (AlgHom.id k Ω) (d := δ)
    (fun z => rfl) (fun b => ⟨b, rfl⟩) (fun f => ⟨a f, rfl⟩) hΩ
  have hlog {z : Ω} (hz : z ≠ 0) : Φ (δ z / z) * Φ z = curveDeriv d l w (Φ z) := by
    rw [← map_mul, div_mul_cancel₀ _ hz, hΦd]
  have hK₂ : Stable δ (acl (K ⊔ B)) := (hK.sup hB).acl
  have hBK₂ : B ≤ acl (K ⊔ B) := le_sup_right.trans le_acl
  have hKK₂ : K ≤ acl (K ⊔ B) := le_sup_left.trans le_acl
  -- all elements of the algebraic closure of `K B` have the order zero
  have key (z : Ω) (hz : z ∈ acl (K ⊔ B)) (hz0 : z ≠ 0) : (Φ z).orderTop = 0 := by
    by_contra hne
    have hy : Φ z ≠ 0 := (map_ne_zero Φ).2 hz0
    obtain ⟨h1, h2⟩ := logDeriv_mem _ _ _ hy (hlog hz0)
    have hr : w (Φ z).order ≠ 0 := fun h => hne (by
      rw [← order_eq_orderTop_of_ne_zero hy, hw _ h, WithTop.coe_zero])
    have h3 := hl _ _ _ hr (coeff_order_eq_zero.not.2 hy) h2
    let φB : B →+* nonneg Γ κ := ((C : κ →+* κ⟦Γ⟧).comp (c : B →+* κ)).codRestrict _
      fun b => C_mem_nonneg (c b)
    have hφB : seriesResidue.comp φB = (c : B →+* κ) :=
      RingHom.ext fun b => seriesResidue_C (c b)
    obtain ⟨h4, h5⟩ := transcendental_of_residue' Φ.toRingHom (φ := φB)
      (fun b => (hΦB b b rfl).symm) (g := δ z / z) h1 (fun p hp => by
        rw [hφB]
        exact h3 p hp) hz0 hne
    exact hn fun x _ =>
      mem_of_transcendental hF hΩ hBK₂ (div_mem (hK₂ z hz) hz) hz h4 h5 x
  -- an element of `F` whose order is not zero
  obtain ⟨f, hf0, hfo⟩ := hyo
  have haf : a f ≠ 0 := (map_ne_zero a).2 hf0
  have hy : Φ (a f) ≠ 0 := (map_ne_zero Φ).2 haf
  have hΦf : Φ (a f) = y f := hΦa _ f rfl
  have hne : (Φ (a f)).orderTop ≠ 0 := by
    rw [← order_eq_orderTop_of_ne_zero hy, hΦf]
    exact fun h => hfo (WithTop.coe_eq_zero.1 h)
  have hr : w (Φ (a f)).order ≠ 0 := fun h => hfo (by rw [← hΦf]; exact hw _ h)
  obtain ⟨h1, h2⟩ := logDeriv_mem _ _ _ hy (hlog haf)
  have hu : d ((Φ (a f)).coeff (Φ (a f)).order) = 0 := by rw [hΦf, hyc]
  rw [hu, zero_add, ← mul_assoc] at h2
  have h3 : (Φ (δ (a f) / a f)).coeff 0 = l * (w (Φ (a f)).order : κ) :=
    mul_right_cancel₀ (coeff_order_eq_zero.not.2 hy) h2
  have hKn (m : K) : Φ m ∈ nonneg Γ κ := by
    by_cases hm : (m : Ω) = 0
    · rw [hm, map_zero]; exact zero_mem _
    · exact (key m (hKK₂ m.2) hm).ge
  let φK : K →+* nonneg Γ κ := (Φ.toRingHom.comp (algebraMap K Ω)).codRestrict _ hKn
  by_cases hres : ∀ p : Polynomial K, p ≠ 0 →
      p.eval₂ (seriesResidue.comp φK) (seriesResidue ⟨_, h1⟩) ≠ 0
  · obtain ⟨h4, h5⟩ := transcendental_of_residue' Φ.toRingHom (φ := φK) (fun _ => rfl) h1 hres
      haf hne
    have h6 : δ (a f) / a f = a (D f / f) := by rw [ha, map_div₀]
    rw [h6] at h4 h5
    exact hgK (generic_of_transcendental hF h4 h5)
  · push Not at hres
    obtain ⟨p, hp, hp0⟩ := hres
    -- the residue is algebraic over the field `K`, so it is the residue of an element of `K`
    obtain ⟨m, hm⟩ : ∃ m : K, seriesResidue (φK m) = seriesResidue ⟨_, h1⟩ := by
      refine mem_range_of_isIntegralElem (seriesResidue.comp φK) (f := seriesResidue.comp φK)
        (fun r => ⟨r, rfl⟩) ⟨p * Polynomial.C p.leadingCoeff⁻¹,
          Polynomial.monic_mul_leadingCoeff_inv hp, ?_⟩
      rw [Polynomial.eval₂_mul, hp0, zero_mul]
    have h7 : seriesResidue (φK ⟨δ m, hK m m.2⟩) = 0 := by
      have h : φK ⟨δ m, hK m m.2⟩ =
          ⟨curveDeriv d l w (φK m), curveDeriv_mem d l w (φK m).2⟩ :=
        Subtype.ext (hΦd m).symm
      rw [h, seriesResidue_curveDeriv, hm, seriesResidue_apply]
      change d ((Φ (δ (a f) / a f)).coeff 0) = 0
      rw [h3, ← map_ratCast (algebraMap k κ), d.leibniz, d.map_algebraMap, hl0, smul_zero,
        smul_zero, add_zero]
    have h8 : δ m = 0 := by
      have h := (seriesResidue.comp φK).injective (h7.trans (map_zero (seriesResidue.comp φK)).symm)
      exact congrArg Subtype.val h
    have h9 := hconst m m.2 h8
    refine hlB _ ⟨m, h9⟩ hr (Eq.trans ?_ (hm.trans h3))
    have h10 : φK m = ⟨C (c ⟨m, h9⟩), C_mem_nonneg _⟩ := Subtype.ext (hΦB m ⟨m, h9⟩ rfl)
    rw [h10, seriesResidue_C]

/-! ### The field of the iterated series -/

section Iterated

variable {B : Type*} [Field B] [CharZero B] [Algebra k B] {e : Γ}

omit [IsAlgClosed k] [CharZero k] in
/-- The first hypothesis of the last theorem, for the field `B⟦Γ⟧`. -/
theorem eval₂_ne_zero_of_mul_eq {δ : Derivation k B B} (he : e < 0) {r : ℚ} {u v : B⟦Γ⟧}
    (hr : r ≠ 0) (hu : u ≠ 0)
    (h : v * u = coeffDerivation δ u + single e 1 * ((r : B⟦Γ⟧) * u)) {p : Polynomial B}
    (hp : p ≠ 0) : p.eval₂ (C : B →+* B⟦Γ⟧) v ≠ 0 := fun hp0 => by
  have h1 := orderTop_eq_of_mul_eq hu he hr h
  let _ : Algebra B B⟦Γ⟧ := (C : B →+* B⟦Γ⟧).toAlgebra
  have h2 := orderTop_eq_zero_of_isAlgebraic (R := B)
    (fun b hb => (orderTop_single hb : (single (0 : Γ) b).orderTop = _)) ⟨p, hp, hp0⟩ (by
      rintro rfl
      rw [orderTop_zero] at h1
      exact WithTop.top_ne_coe h1)
  rw [h1] at h2
  exact he.ne (WithTop.coe_eq_zero.1 h2)

omit [IsAlgClosed k] [CharZero k] [Algebra k B] in
theorem C_ne_single_mul (he : e < 0) {r : ℚ} (hr : r ≠ 0) (b : B) :
    (C b : B⟦Γ⟧) ≠ single e 1 * (r : B⟦Γ⟧) := fun h => by
  have h1 : (C b : B⟦Γ⟧).coeff e = (single e 1 * (r : B⟦Γ⟧)).coeff e := congrArg (coeff · e) h
  rw [← mul_one ((r : ℚ) : B⟦Γ⟧), coeff_single_mul_ratCast_mul, sub_self, coeff_one,
    ite_eq_left rfl, mul_one, C_apply, coeff_single_of_ne he.ne] at h1
  exact hr (Rat.cast_eq_zero.1 h1.symm)

/-- The valuation step for a vector field with an expansion along a zero curve, if `Ω` is algebraic
over `B(a)`. -/
theorem ZeroExpansion.false_of_isAlgebraic [IsDivisibleBy Γ ℕ] (X : ZeroExpansion D w e)
    (he : e < 0) (hw : ∀ γ, w γ = 0 → γ = 0) (hF : Algebra.trdeg k F = 2) {Ω : Type*}
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {δ : Derivation k Ω Ω} {B K : IntermediateField k Ω}
    [IsAlgClosed B] [IsAlgClosed K] (hB : Stable δ B) (hK : Stable δ K) {a : F →ₐ[k] Ω}
    (ha : IsSolution D δ a) (hg : Generic a B) (hΩ : ∀ z : Ω, IsAlgebraic ↥(B ⊔ a.fieldRange) z)
    (hconst : ∀ x ∈ K, δ x = 0 → x ∈ B) (hn : ¬ a.fieldRange ≤ acl (K ⊔ B))
    (hgK : ¬ Generic a K) : False := by
  have _ : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  have hser (f : F) : (X.series B f).order = (X.hom f).order :=
    order_mapAlgHom_of_injective _ (RingHom.injective _)
  refine P0117.false_of_isAlgebraic (κ := B⟦Γ⟧) hw hF hB hK ha hg hΩ hconst hn hgK
    (coeffDerivation hB.deriv) (single e 1)
    { (C : B →+* B⟦Γ⟧) with commutes' := fun _ => rfl } (fun b => coeffDerivation_C _ _)
    (fun r u v hr hu h p hp => eval₂_ne_zero_of_mul_eq he hr hu h hp) ?_
    (fun r b hr => C_ne_single_mul he hr b) (X.series B) (fun f γ => ?_)
    (X.curveDeriv_series hB.deriv)
    (X.eq_zero_of_sum_eq_zero (Module.Basis.ofVectorSpace k F).linearIndependent) ?_
  · rw [coeffDerivation_single, Derivation.map_one_eq_zero, single_eq_zero]
  · ext γ'
    rw [coeff_coeffDerivation, X.coeff_series, hB.deriv.map_algebraMap]
    rfl
  · obtain ⟨f, hf, hfo⟩ := X.exists_order_ne
    exact ⟨f, hf, by rwa [hser]⟩

end Iterated

/-- **The valuation step** holds for every vector field that has an expansion along a zero curve. -/
theorem ZeroExpansion.valuationStep.{u} [IsDivisibleBy Γ ℕ] {e : Γ} (X : ZeroExpansion D w e)
    (he : e < 0) (hw : ∀ γ, w γ = 0 → γ = 0) (hF : Algebra.trdeg k F = 2) :
    ValuationStep.{u} D := by
  intro Ω _ _ _ δ B K _ _ hB hK a ha hg hKE hconst hn
  by_contra hgK
  have hE : Stable δ (acl (B ⊔ a.fieldRange)) := (hB.sup ha.stable_fieldRange).acl
  have hBE : B ≤ acl (B ⊔ a.fieldRange) := le_sup_left.trans le_acl
  have haE : a.fieldRange ≤ acl (B ⊔ a.fieldRange) := le_sup_right.trans le_acl
  have hEalg (z : acl (B ⊔ a.fieldRange)) : IsAlgebraic ↥(B ⊔ a.fieldRange) (z : Ω) :=
    mem_acl.1 z.2
  have _ : IsAlgClosed (acl (B ⊔ a.fieldRange)) := inferInstance
  -- restrict everything to the field `E`
  generalize acl (B ⊔ a.fieldRange) = E at *
  have hmap {L : IntermediateField k Ω} (hL : L ≤ E) : (L.comap E.val).map E.val = L := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, hL hx⟩, hx, rfl⟩⟩
  have hcl {L : IntermediateField k Ω} (_ : IsAlgClosed L) (hL : L ≤ E) :
      IsAlgClosed (L.comap E.val) := by
    have _ : IsAlgClosed ((L.comap E.val).map E.val) := by rwa [hmap hL]
    exact IsAlgClosed.of_ringEquiv _ _ ((L.comap E.val).equivMap E.val).symm.toRingEquiv
  have hst {L : IntermediateField k Ω} (hL : Stable δ L) : Stable hE.deriv (L.comap E.val) :=
    fun x hx => hL x hx
  have halg {L : IntermediateField k E} {x : E} :
      IsAlgebraic (L.map E.val) (x : Ω) ↔ IsAlgebraic L x :=
    isAlgebraic_ringHom_iff_of_comp_eq (L.equivMap E.val) E.val E.val.injective
      (RingHom.ext fun _ => rfl)
  let a' : F →ₐ[k] E := a.codRestrict E.toSubalgebra fun f => haE ⟨f, rfl⟩
  have haa : E.val.comp a' = a := AlgHom.ext fun _ => rfl
  have _ := hcl ‹_› hBE
  have _ := hcl ‹_› hKE
  refine X.false_of_isAlgebraic he hw hF (δ := hE.deriv) (B := B.comap E.val)
    (K := K.comap E.val) (hst hB) (hst hK) (a := a') (fun f => Subtype.ext (ha f))
    (Generic.comap (by rwa [haa])) (fun z => ?_) (fun x hx h0 => hconst x hx ?_) (fun h => ?_)
    fun h => hgK ?_
  · rw [← halg, IntermediateField.map_sup, hmap hBE, AlgHom.map_fieldRange, haa]
    exact hEalg z
  · exact congrArg Subtype.val h0
  · refine hn ?_
    rintro _ ⟨f, rfl⟩
    have h1 := halg.2 (mem_acl.1 (h ⟨f, rfl⟩))
    rw [IntermediateField.map_sup, hmap hBE, hmap hKE] at h1
    exact mem_acl.2 h1
  · have h1 := h.map E.val
    rwa [hmap hKE, haa] at h1

end Step

end P0117
