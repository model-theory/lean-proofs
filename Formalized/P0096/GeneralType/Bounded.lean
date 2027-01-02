module

public import Formalized.P0096.GeneralType.Line
public import Formalized.P0096.Free
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# P0096: bounds for the degrees of regular forms on curves

Let `τ` be transcendental over `B`, and let `w` be a root of a monic polynomial `P` of degree `d`
with coefficients in `B[τ]` that is irreducible over `B(τ)`. Let `K = B(τ, w)`. The element
`P'(w) * x` belongs to `B[τ, w]` for every element `x` of `K` that is integral over `B[τ]`; this is
the classical theorem on the dual of `B[τ, w]` with respect to the trace. It follows that the
derivation `P'(w) ^ 2 * d/dτ` preserves every valuation ring of `K` over `B` that contains `τ`. The
same is true for `1/τ` in place of `τ`. So if `c * (dτ) ^ m` is a regular form on `K` over `B`, then
`P'(w) ^ (2 * m + 1) * c` is a polynomial in `τ` and `w` with a degree in `τ` that is bounded in
terms of `m`, `d` and the degree of the coefficients of `P`.

## Main statements

* `P0096.derivative_mul_mem_adjoin`: the theorem on the dual.
* `P0096.CurveEq.exists_polynomials`: the statement on integral elements.
* `P0096.CurveEq.stable`: the statement on derivations.
* `P0096.CurveEq.exists_bounded` and `P0096.CurveEq.regForm_bounded`: the bounds.
-/

@[expose] public section

namespace P0096

open Polynomial

/-- Let `A` be an integrally closed domain with the field of fractions `K`, and let `w` generate the
separable extension `L` of `K` and be integral over `A`. For every element `x` of `L` that is
integral over `A`, the product `P'(w) * x` belongs to `A[w]`, where `P` is the minimal polynomial of
`w`. -/
theorem derivative_mul_mem_adjoin (A K : Type*) {L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsDomain A]
    [IsFractionRing A K] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegrallyClosed A]
    {w : L} (hw : Algebra.adjoin K {w} = ⊤) (hwA : IsIntegral A w) {x : L} (hx : IsIntegral A x) :
    aeval w (derivative (minpoly K w)) * x ∈ Algebra.adjoin A {w} := by
  have h1 : x ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {w})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    have hyA : IsIntegral A y := IsIntegral.of_mem_of_fg _
      ((Algebra.adjoin_singleton_eq_range_aeval A w ▸ hwA.fg_adjoin_singleton :
        (Subalgebra.toSubmodule (Algebra.adjoin A {w})).FG)) y hy
    have h2 : IsIntegral A (Algebra.trace K L (x * y)) := Algebra.isIntegral_trace (hx.mul hyA)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    rw [Algebra.traceForm_apply, ← ha, Submodule.mem_one]
    exact ⟨a, rfl⟩
  rw [traceForm_dualSubmodule_adjoin A K hw hwA] at h1
  obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
  have h0 : aeval w (derivative (minpoly K w)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K w).aeval_derivative_ne_zero (minpoly.aeval K w)
  rw [← hzx, smul_eq_mul, mul_inv_cancel_left₀ h0]
  exact hz

/-! ### The equation of a curve -/

section Curve

open scoped IntermediateField

variable {Ω : Type} [Field Ω]

/-- The element `τ` is transcendental over `B`, and `w` is a root of the monic polynomial with the
coefficients `c k`, evaluated at `τ`, which is irreducible over `B(τ)`. -/
structure CurveEq (B : Subfield Ω) {d : ℕ} (c : Fin d → B[X]) (τ w : Ω) : Prop where
  trans : Transcendental B τ
  root : w ^ d + ∑ k, aeval τ (c k) * w ^ (k : ℕ) = 0
  irr : LinearIndependent ↥(B ⊔ Subfield.closure {τ}) fun k : Fin d ↦ w ^ (k : ℕ)

/-- The value `P'(w)` of the derivative of the polynomial `P` with the coefficients `c k`, evaluated
at `τ`. -/
noncomputable def derivP {B : Subfield Ω} {d : ℕ} (c : Fin d → B[X]) (τ w : Ω) : Ω :=
  d * w ^ (d - 1) + ∑ k : Fin d, aeval τ (c k) * ((k : ℕ) * w ^ ((k : ℕ) - 1))

theorem derivP_mem {B : Subfield Ω} {d : ℕ} (c : Fin d → B[X]) (τ w : Ω) :
    derivP c τ w ∈ (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w} := by
  have hw : w ∈ (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w} := mem_sup_closure rfl
  refine Subfield.add_mem _ (Subfield.mul_mem _ (natCast_mem _ _) (Subfield.pow_mem _ hw _))
    (Subfield.sum_mem _ fun k _ ↦ Subfield.mul_mem _ ?_ (Subfield.mul_mem _ (natCast_mem _ _)
      (Subfield.pow_mem _ hw _)))
  exact (le_sup_left : B ⊔ Subfield.closure {τ} ≤ _) (aeval_mem_sup (c k))

namespace CurveEq

variable [CharZero Ω] {B : Subfield Ω} {d : ℕ} {c : Fin d → B[X]} {τ w : Ω}
  (h : CurveEq B c τ w)

include h

/-- If `x` in `B(τ, w)` is integral over `B[τ]`, then `P'(w) * x` belongs to `B[τ, w]`. -/
theorem exists_polynomials {x : Ω} (hx : x ∈ (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w})
    (hi : IsIntegral (Algebra.adjoin B {τ}) x) :
    ∃ a : Fin d → B[X], derivP c τ w * x = ∑ k, aeval τ (a k) * w ^ (k : ℕ) := by
  let K₀ := B ⊔ Subfield.closure {τ}
  let f : B[X] →+* K₀ := (aeval τ : B[X] →ₐ[B] Ω).toRingHom.codRestrict K₀ fun p ↦
    aeval_mem_sup p
  have hf : ∀ p, (f p : Ω) = aeval τ p := fun _ ↦ rfl
  have hinj : Function.Injective f := fun p q hpq ↦
    transcendental_iff_injective.1 h.trans (congrArg Subtype.val hpq)
  let _ : Algebra B[X] K₀ := f.toAlgebra
  have hfr : IsFractionRing B[X] K₀ := by
    have : FaithfulSMul B[X] K₀ := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    refine IsFractionRing.of_field _ _ fun z ↦ ?_
    obtain ⟨p, q, hq, hz, -⟩ := exists_fraction z.2
    refine ⟨p, q, Subtype.ext ?_⟩
    exact (eq_div_of_mul_eq hq hz)
  let c' : Fin d → K₀ := fun k ↦ f (c k)
  obtain ⟨hm, hdeg, hmin⟩ := minpoly_eq_of_linearIndependent (c := c') h.root h.irr
  have hwK : IsIntegral K₀ w := ⟨_, hm, by rw [hmin, ← aeval_def, minpoly.aeval]⟩
  let L : IntermediateField K₀ Ω := K₀⟮w⟯
  have hfin : FiniteDimensional K₀ L := IntermediateField.adjoin.finiteDimensional hwK
  let _ : Algebra B[X] L := ((algebraMap K₀ L).comp (algebraMap B[X] K₀)).toAlgebra
  have htow : IsScalarTower B[X] K₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hBL : ∀ p : B[X], ((algebraMap B[X] L p : L) : Ω) = aeval τ p := fun _ ↦ rfl
  let w' : L := IntermediateField.AdjoinSimple.gen K₀ w
  have hw' : (w' : Ω) = w := IntermediateField.AdjoinSimple.coe_gen K₀ w
  have hgen : Algebra.adjoin K₀ {w'} = ⊤ := by
    have h1 := (IntermediateField.adjoin.powerBasis hwK).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at h1
  -- the polynomial with coefficients in `B[X]`
  let P : B[X][X] := X ^ d + ∑ k : Fin d, C (c k) * X ^ (k : ℕ)
  have hPm : P.Monic := by
    refine monic_X_pow_add ((degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun k _ ↦
        (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 k.2)))
  have hevz : ∀ (z : L) (q : B[X][X]), ((aeval z q : L) : Ω) =
      q.eval₂ (aeval τ : B[X] →ₐ[B] Ω).toRingHom z := by
    intro z q
    rw [aeval_def, ← IntermediateField.algebraMap_apply L, hom_eval₂]
    congr 1
  have hev : ∀ q : B[X][X], ((aeval w' q : L) : Ω) =
      q.eval₂ (aeval τ : B[X] →ₐ[B] Ω).toRingHom w := fun q ↦ by rw [hevz, hw']
  have hP0 : aeval w' P = 0 := by
    refine Subtype.ext ?_
    rw [hev]
    change P.eval₂ (aeval τ : B[X] →ₐ[B] Ω).toRingHom w = 0
    rw [← h.root]
    simp [P, eval₂_finsetSum]
  have hwA : IsIntegral B[X] w' := ⟨P, hPm, by rw [← aeval_def, hP0]⟩
  have hxL : x ∈ L := by
    have h1 := hx
    rw [sup_closure_eq] at h1
    exact h1
  let x' : L := ⟨x, hxL⟩
  have hxA : IsIntegral B[X] x' := by
    obtain ⟨q, hq, hqx⟩ := hi
    let g : B[X] →+* Algebra.adjoin B {τ} := ((aeval τ : B[X] →ₐ[B] Ω).codRestrict
      (Algebra.adjoin B {τ}) fun p ↦ mem_adjoin_iff.2 ⟨p, rfl⟩).toRingHom
    have hg : Function.Surjective g := fun z ↦ by
      obtain ⟨p, hp⟩ := mem_adjoin_iff.1 z.2
      exact ⟨p, Subtype.ext hp⟩
    obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic
      ((lifts_iff_coeffs_subset_range q).2 fun z _ ↦ hg z) hq
    refine ⟨Q, hQm, Subtype.ext ?_⟩
    rw [← aeval_def, hevz]
    rw [← hQ, eval₂_map] at hqx
    exact hqx
  have key := derivative_mul_mem_adjoin B[X] K₀ hgen hwA hxA
  rw [Algebra.adjoin_singleton_eq_range_aeval] at key
  obtain ⟨q, hq⟩ := key
  have hq' := congrArg Subtype.val hq
  have hder : ((aeval w' (derivative (minpoly K₀ w')) : L) : Ω) = derivP c τ w := by
    have h1 : minpoly K₀ w' = minpoly K₀ w := IntermediateField.minpoly_gen K₀ w
    rw [h1, ← hmin, aeval_def, ← IntermediateField.algebraMap_apply L, hom_eval₂]
    simp only [derivP, map_add, derivative_X_pow, map_sum, derivative_C_mul, eval₂_add,
      eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_finsetSum]
    have h2 : (algebraMap L Ω) w' = w := hw'
    rw [h2]
    congr 1
  refine ⟨fun k ↦ (q %ₘ P).coeff k, ?_⟩
  have h2 : (derivP c τ w) * x = q.eval₂ (aeval τ : B[X] →ₐ[B] Ω).toRingHom w := by
    rw [← hder, ← hev]
    exact hq'.symm
  have hlt : (q %ₘ P).natDegree < d ∨ d = 0 := by
    have h3 : P.natDegree = d := by
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun k _ ↦
        (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 k.2))
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact Or.inr h0
    · left
      have h4 := natDegree_modByMonic_lt q hPm (fun h5 ↦ by rw [h5, natDegree_one] at h3; omega)
      rwa [h3] at h4
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h3 := h.root
    simp at h3
  have h3 : q.eval₂ (aeval τ : B[X] →ₐ[B] Ω).toRingHom w =
      (q %ₘ P).eval₂ (aeval τ : B[X] →ₐ[B] Ω).toRingHom w := by
    conv_lhs => rw [← modByMonic_add_div q P]
    rw [eval₂_add, eval₂_mul, ← hev P, hP0]
    simp
  rw [h2, h3, eval₂_eq_sum_range' _ (hlt.resolve_right hd0), Finset.sum_range]
  rfl

omit [CharZero Ω] in
theorem tau_ne_zero : τ ≠ 0 := by
  rintro rfl
  exact h.trans isAlgebraic_zero

omit [CharZero Ω] in
theorem pos : 0 < d := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  have h1 := h.root
  simp at h1

omit [CharZero Ω] in
theorem isAlgebraic {x : Ω} (hx : x ∈ (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}) :
    IsAlgebraic ↥(B ⊔ Subfield.closure {τ}) x :=
  isAlgebraic_sup_closure (by
    rintro _ rfl
    exact isAlgebraic_of_root (fun k ↦ aeval_mem_sup (c k)) h.root) hx

theorem derivP_ne_zero : derivP c τ w ≠ 0 := by
  let K₀ := B ⊔ Subfield.closure {τ}
  let c' : Fin d → K₀ := fun k ↦ ⟨aeval τ (c k), aeval_mem_sup (c k)⟩
  obtain ⟨hm, -, hmin⟩ := minpoly_eq_of_linearIndependent (c := c') h.root h.irr
  have hwK : IsIntegral K₀ w := ⟨_, hm, by rw [hmin, ← aeval_def, minpoly.aeval]⟩
  have h1 := (minpoly.irreducible hwK).separable.aeval_derivative_ne_zero (minpoly.aeval K₀ w)
  rw [← hmin] at h1
  convert h1 using 1
  simp only [derivP, map_add, derivative_X_pow, map_sum, derivative_C_mul, map_mul, aeval_C,
    map_pow, aeval_X, map_natCast]
  rfl

/-- The derivation `P'(w) ^ 2 * d/dτ` preserves the valuation rings over `B` that contain `τ`. -/
theorem stable {V : Subring Ω}
    (hV : IsValRing ((B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}) V) (hB : ∀ x ∈ B, x ∈ V)
    (hτ : τ ∈ V) {δ : Ω → Ω}
    (hδ : IsDer B ((B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}) δ) (hδτ : δ τ = 1) :
    ∀ v ∈ V, derivP c τ w ^ 2 * δ v ∈ V := by
  let K := (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}
  let q := derivP c τ w
  have hwK : w ∈ K := mem_sup_closure rfl
  have hB0 : B ≤ B ⊔ Subfield.closure {τ} := le_sup_left
  have hK0 : B ⊔ Subfield.closure {τ} ≤ K := le_sup_left
  have hqK : q ∈ K := derivP_mem c τ w
  have hδB : ∀ x ∈ B, δ x ∈ V := fun x hx ↦ by rw [hδ.const x hx]; exact V.zero_mem
  have hpol : ∀ p : B[X], aeval τ p ∈ V ∧ δ (aeval τ p) ∈ V := fun p ↦
    hV.der_aeval_mem hB hτ hδ hδB (by rw [hδτ]; exact V.one_mem) p
  have hcK : ∀ p : B[X], aeval τ p ∈ K := fun p ↦ hK0 (aeval_mem_sup p)
  have hwV : w ∈ V := hV.mem_of_monic (fun k ↦ (hpol (c k)).1) hwK h.root
  have hqV : q ∈ V := V.add_mem (V.mul_mem (natCast_mem _ _) (V.pow_mem hwV _))
    (V.sum_mem fun k _ ↦ V.mul_mem (hpol (c k)).1 (V.mul_mem (natCast_mem _ _) (V.pow_mem hwV _)))
  -- the derivative of `w`
  have hδw : q * δ w ∈ V := by
    have h1 : δ (w ^ d + ∑ k : Fin d, aeval τ (c k) * w ^ (k : ℕ)) = 0 := by
      rw [h.root, hδ.zero]
    rw [hδ.add _ (K.pow_mem hwK _) _ (K.sum_mem fun k _ ↦ K.mul_mem (hcK _) (K.pow_mem hwK _)),
      hδ.sum _ fun k _ ↦ K.mul_mem (hcK _) (K.pow_mem hwK _), hδ.pow hwK] at h1
    have h2 : q * δ w = -∑ k : Fin d, w ^ (k : ℕ) * δ (aeval τ (c k)) := by
      have h3 : ∀ k : Fin d, δ (aeval τ (c k) * w ^ (k : ℕ)) =
          aeval τ (c k) * ((k : ℕ) * w ^ ((k : ℕ) - 1)) * δ w +
            w ^ (k : ℕ) * δ (aeval τ (c k)) := by
        intro k
        rw [hδ.mul _ (hcK _) _ (K.pow_mem hwK _), hδ.pow hwK]
        ring
      simp_rw [h3, Finset.sum_add_distrib, ← Finset.sum_mul] at h1
      change (d * w ^ (d - 1) + ∑ k : Fin d, aeval τ (c k) * ((k : ℕ) * w ^ ((k : ℕ) - 1))) * δ w =
        _
      linear_combination h1
    rw [h2]
    exact V.neg_mem (V.sum_mem fun k _ ↦ V.mul_mem (V.pow_mem hwV _) (hpol (c k)).2)
  -- the elements `x` of `V` with `q * δ x ∈ V` form a ring
  let T : Subring Ω :=
    { carrier := {x | x ∈ V ∧ q * δ x ∈ V}
      mul_mem' := fun {x y} hx hy ↦ ⟨V.mul_mem hx.1 hy.1, by
        rw [hδ.mul x (hV.le x hx.1) y (hV.le y hy.1), mul_add]
        refine V.add_mem ?_ ?_
        · rw [mul_left_comm]
          exact V.mul_mem hx.1 hy.2
        · rw [mul_left_comm]
          exact V.mul_mem hy.1 hx.2⟩
      one_mem' := ⟨V.one_mem, by rw [hδ.one, mul_zero]; exact V.zero_mem⟩
      add_mem' := fun {x y} hx hy ↦ ⟨V.add_mem hx.1 hy.1, by
        rw [hδ.add x (hV.le x hx.1) y (hV.le y hy.1), mul_add]
        exact V.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨V.zero_mem, by rw [hδ.zero, mul_zero]; exact V.zero_mem⟩
      neg_mem' := fun {x} hx ↦ ⟨V.neg_mem hx.1, by
        rw [hδ.neg (hV.le x hx.1), mul_neg]
        exact V.neg_mem hx.2⟩ }
  have hwT : w ∈ T := ⟨hwV, hδw⟩
  have hpT : ∀ p : B[X], aeval τ p ∈ T := fun p ↦ ⟨(hpol p).1, V.mul_mem hqV (hpol p).2⟩
  have hqT : q ∈ T := T.add_mem (T.mul_mem (natCast_mem _ _) (T.pow_mem hwT _))
    (T.sum_mem fun k _ ↦ T.mul_mem (hpT (c k)) (T.mul_mem (natCast_mem _ _) (T.pow_mem hwT _)))
  refine hV.stable_of_integral (D := fun x ↦ q ^ 2 * δ x) hB hτ (fun _ hx ↦ h.isAlgebraic hx)
    (hδ.smul (q ^ 2)) fun x hx hi ↦ ?_
  obtain ⟨a, ha⟩ := h.exists_polynomials hx hi
  have h1 : q * x ∈ T := by
    rw [ha]
    exact T.sum_mem fun k _ ↦ T.mul_mem (hpT (a k)) (T.pow_mem hwT _)
  have hxV : x ∈ V := hV.mem_of_isIntegral (B := (Algebra.adjoin B {τ}).toSubring) (fun y hy ↦ by
    obtain ⟨p, rfl⟩ := mem_adjoin_iff.1 hy
    exact (hpol p).1) hx hi
  have h2 : q ^ 2 * δ x = q * δ (q * x) - x * (q * δ q) := by
    rw [hδ.mul q hqK x hx]
    ring
  rw [h2]
  exact V.sub_mem h1.2 (V.mul_mem hxV hqT.2)

omit [CharZero Ω] h in
theorem closure_inv (B : Subfield Ω) (τ : Ω) :
    B ⊔ Subfield.closure {τ⁻¹} = B ⊔ Subfield.closure {τ} := by
  have key : ∀ x : Ω, B ⊔ Subfield.closure {x⁻¹} ≤ B ⊔ Subfield.closure {x} := fun x ↦
    sup_closure_le.2 ⟨le_sup_left, by
      rintro _ rfl
      exact Subfield.inv_mem _ (mem_sup_closure rfl)⟩
  refine le_antisymm (key τ) ?_
  have h1 := key τ⁻¹
  rwa [inv_inv] at h1

omit [CharZero Ω] h in
theorem closure_inv₂ (B : Subfield Ω) {τ : Ω} (hτ : τ ≠ 0) (w : Ω) (M : ℕ) :
    (B ⊔ Subfield.closure {τ⁻¹}) ⊔ Subfield.closure {w * τ⁻¹ ^ M} =
      (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w} := by
  rw [closure_inv]
  have hu : τ⁻¹ ^ M ∈ B ⊔ Subfield.closure {τ} :=
    Subfield.pow_mem _ (Subfield.inv_mem _ (mem_sup_closure rfl)) M
  refine le_antisymm (sup_closure_le.2 ⟨le_sup_left, Set.singleton_subset_iff.2 ?_⟩)
    (sup_closure_le.2 ⟨le_sup_left, Set.singleton_subset_iff.2 ?_⟩)
  · exact Subfield.mul_mem _ (mem_sup_closure (Set.mem_singleton w))
      ((le_sup_left : B ⊔ Subfield.closure {τ} ≤ _) hu)
  · have h1 : (w * τ⁻¹ ^ M) * (τ⁻¹ ^ M)⁻¹ ∈
        (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w * τ⁻¹ ^ M} :=
      Subfield.mul_mem _ (mem_sup_closure (Set.mem_singleton _)) (Subfield.inv_mem _
        ((le_sup_left : B ⊔ Subfield.closure {τ} ≤ _) hu))
    rwa [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hτ)), mul_one] at h1

omit [CharZero Ω] h in
theorem aeval_reflect (hτ : τ ≠ 0) {N : ℕ} {p : B[X]} (hp : p.natDegree ≤ N) :
    aeval τ⁻¹ (reflect N p) = τ⁻¹ ^ N * aeval τ p := by
  let _ : Invertible τ := invertibleOfNonzero hτ
  have h1 := eval₂_reflect_mul_pow (algebraMap B Ω) τ N p hp
  rw [invOf_eq_inv] at h1
  rw [aeval_def, aeval_def, ← h1, mul_comm _ (τ ^ N), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hτ,
    one_pow, one_mul]

/-- The same curve with the coordinate `1/τ`. Here `M` is a bound for the degrees of the
coefficients. -/
theorem inv {M : ℕ} (hM : ∀ k, (c k).natDegree ≤ M) :
    CurveEq B (fun k : Fin d ↦ reflect (M * (d - k)) (c k)) τ⁻¹ (w * τ⁻¹ ^ M) := by
  have hτ := h.tau_ne_zero
  have hdeg : ∀ k : Fin d, (c k).natDegree ≤ M * (d - k) := fun k ↦
    (hM k).trans (Nat.le_mul_of_pos_right M (by have := k.2; omega))
  refine ⟨fun h1 ↦ h.trans (by simpa using h1.inv), ?_, ?_⟩
  · have h1 : ∀ k : Fin d, aeval τ⁻¹ (reflect (M * (d - k)) (c k)) * (w * τ⁻¹ ^ M) ^ (k : ℕ) =
        (τ⁻¹ ^ M) ^ d * (aeval τ (c k) * w ^ (k : ℕ)) := by
      intro k
      rw [aeval_reflect hτ (hdeg k), mul_pow, pow_mul]
      have h2 : (τ⁻¹ ^ M) ^ d = (τ⁻¹ ^ M) ^ (d - (k : ℕ)) * (τ⁻¹ ^ M) ^ (k : ℕ) := by
        rw [← pow_add]
        congr 1
        have := k.2
        omega
      rw [h2]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, mul_pow]
    linear_combination (τ⁻¹ ^ M) ^ d * h.root
  · rw [closure_inv, linInd_iff]
    intro g hg hs k
    have hτK : ∀ n : ℕ, τ⁻¹ ^ n ∈ B ⊔ Subfield.closure {τ} := fun n ↦
      Subfield.pow_mem _ (Subfield.inv_mem _ (mem_sup_closure rfl)) n
    have h1 := (linInd_iff _ _).1 h.irr (fun k ↦ g k * (τ⁻¹ ^ M) ^ (k : ℕ))
      (fun k ↦ Subfield.mul_mem _ (hg k) (by rw [← pow_mul]; exact hτK _)) (by
        rw [← hs]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring) k
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hτ)))

omit [CharZero Ω] in
theorem derivP_inv {M : ℕ} (hM : ∀ k, (c k).natDegree ≤ M) :
    derivP (fun k : Fin d ↦ reflect (M * (d - k)) (c k)) τ⁻¹ (w * τ⁻¹ ^ M) =
      τ⁻¹ ^ (M * (d - 1)) * derivP c τ w := by
  have hτ := h.tau_ne_zero
  rw [derivP, derivP, mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, pow_mul]
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [aeval_reflect hτ ((hM k).trans (Nat.le_mul_of_pos_right M (by have := k.2; omega))),
      mul_pow, pow_mul, pow_mul]
    rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
    · rw [h0]
      simp
    · have h2 : (τ⁻¹ ^ M) ^ (d - 1) = (τ⁻¹ ^ M) ^ (d - (k : ℕ)) * (τ⁻¹ ^ M) ^ ((k : ℕ) - 1) := by
        rw [← pow_add]
        congr 1
        have := k.2
        omega
      rw [h2]
      ring

omit [CharZero Ω] h in
/-- If a polynomial in `τ` is the product of `τ ^ n` and a polynomial in `1/τ`, then its degree is
at most `n`. -/
theorem natDegree_le_of_inv (hτ : Transcendental B τ) {a b : B[X]} {n : ℕ}
    (hab : aeval τ a = τ ^ n * aeval τ⁻¹ b) : a.natDegree ≤ n := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    exact hτ isAlgebraic_zero
  by_cases ha : a = 0
  · rw [ha, natDegree_zero]
    exact Nat.zero_le n
  have h1 := aeval_reflect (τ := τ⁻¹) (inv_ne_zero hτ0) (le_refl b.natDegree)
  rw [inv_inv] at h1
  have h2 : X ^ b.natDegree * a = X ^ n * reflect b.natDegree b := by
    refine transcendental_iff_injective.1 hτ ?_
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, h1, hab]
    ring
  have h3 : reflect b.natDegree b ≠ 0 := by
    intro h4
    rw [h4, mul_zero] at h2
    exact ha ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ X_ne_zero))
  have h4 := congrArg natDegree h2
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ha, natDegree_mul (pow_ne_zero _ X_ne_zero) h3,
    natDegree_X_pow, natDegree_X_pow] at h4
  have h5 : (reflect b.natDegree b).natDegree ≤ b.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_reflect, revAt_eq_self_of_lt hN]
    exact coeff_eq_zero_of_natDegree_lt hN
  omega

/-- If the poles of `y` lie over `τ = ∞` and have bounded order, then `P'(w) * y` is a polynomial in
`τ` and `w` of bounded degree. -/
theorem exists_bounded {M N : ℕ} (hM : ∀ k, (c k).natDegree ≤ M) {y : Ω}
    (hy : y ∈ (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w})
    (hV : ∀ V, IsValRing ((B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}) V →
      (∀ x ∈ B, x ∈ V) → (τ ∈ V → y ∈ V) ∧ (τ⁻¹ ∈ V → y * τ⁻¹ ^ N ∈ V)) :
    ∃ a : Fin d → B[X], (∀ k, (a k).natDegree ≤ M * (d - 1) + N) ∧
      derivP c τ w * y = ∑ k, aeval τ (a k) * w ^ (k : ℕ) := by
  let K := (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}
  have hτ := h.tau_ne_zero
  have hB0 : B ≤ B ⊔ Subfield.closure {τ} := le_sup_left
  have hK0 : B ⊔ Subfield.closure {τ} ≤ K := le_sup_left
  have hτK : τ ∈ K := hK0 (mem_sup_closure rfl)
  have hint : ∀ (σ : Ω), σ ∈ K → ∀ z ∈ K, (∀ V, IsValRing K V → (∀ x ∈ B, x ∈ V) → σ ∈ V → z ∈ V) →
      IsIntegral (Algebra.adjoin B {σ}) z := by
    intro σ hσ z hz hzV
    refine isIntegral_of_forall (E := K) (S := (B : Set Ω) ∪ {σ})
      (B := (Algebra.adjoin B {σ}).toSubring) ?_ ?_ hz fun V hV hSV ↦
        hzV V hV (fun x hx ↦ hSV (Or.inl hx)) (hSV (Or.inr rfl))
    · rintro x (hx | rfl)
      · exact hK0 (hB0 hx)
      · exact hσ
    · rintro x (hx | rfl)
      · exact (Algebra.adjoin B {σ}).algebraMap_mem ⟨x, hx⟩
      · exact Algebra.subset_adjoin rfl
  obtain ⟨a, ha⟩ := h.exists_polynomials hy (hint τ hτK y hy fun V h1 h2 ↦ (hV V h1 h2).1)
  refine ⟨a, ?_, ha⟩
  -- the coordinate `1/τ`
  have hK' : (B ⊔ Subfield.closure {τ⁻¹}) ⊔ Subfield.closure {w * τ⁻¹ ^ M} = K :=
    closure_inv₂ B hτ w M
  have hy' : y * τ⁻¹ ^ N ∈ K := K.mul_mem hy (K.pow_mem (K.inv_mem hτK) N)
  obtain ⟨b, hb⟩ := (h.inv hM).exists_polynomials (x := y * τ⁻¹ ^ N) (by rw [hK']; exact hy')
    (hint τ⁻¹ (K.inv_mem hτK) _ hy' fun V h1 h2 ↦ (hV V h1 h2).2)
  rw [h.derivP_inv hM] at hb
  have hd := h.pos
  have h1 : ∀ k : Fin d, aeval τ (a k) = τ ^ (M * (d - 1) + N - M * k) * aeval τ⁻¹ (b k) := by
    have h2 : ∑ k : Fin d, (aeval τ (a k) -
        τ ^ (M * (d - 1) + N - M * k) * aeval τ⁻¹ (b k)) * w ^ (k : ℕ) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← ha, sub_eq_zero]
      have h3 : derivP c τ w * y = τ ^ (M * (d - 1) + N) *
          (τ⁻¹ ^ (M * (d - 1)) * derivP c τ w * (y * τ⁻¹ ^ N)) := by
        have h4 : τ ^ (M * (d - 1) + N) * (τ⁻¹ ^ (M * (d - 1)) * τ⁻¹ ^ N) = 1 := by
          rw [← pow_add, ← mul_pow, mul_inv_cancel₀ hτ, one_pow]
        linear_combination (-(derivP c τ w * y)) * h4
      rw [h3, hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h4 : M * (k : ℕ) ≤ M * (d - 1) := Nat.mul_le_mul_left M (by have := k.2; omega)
      have h5 : τ ^ (M * (d - 1) + N) = τ ^ (M * (d - 1) + N - M * k) * τ ^ (M * (k : ℕ)) := by
        rw [← pow_add]
        congr 1
        omega
      have h6 : τ ^ (M * (k : ℕ)) * (τ⁻¹ ^ M) ^ (k : ℕ) = 1 := by
        rw [← pow_mul, ← mul_pow, mul_inv_cancel₀ hτ, one_pow]
      rw [h5, mul_pow]
      linear_combination (τ ^ (M * (d - 1) + N - M * k) * aeval τ⁻¹ (b k) * w ^ (k : ℕ)) * h6
    intro k
    refine sub_eq_zero.1 ((linInd_iff _ _).1 h.irr _ (fun k ↦ ?_) h2 k)
    refine Subfield.sub_mem _ (aeval_mem_sup (a k)) (Subfield.mul_mem _
      (Subfield.pow_mem _ (mem_sup_closure rfl) _) ?_)
    rw [← closure_inv]
    exact aeval_mem_sup (b k)
  exact fun k ↦ (natDegree_le_of_inv h.trans (h1 k)).trans (Nat.sub_le _ _)

/-- If `g * (dτ) ^ m` is a regular form on `B(τ, w)` over `B`, then `P'(w) ^ (2 * m) * g` has its
poles over `τ = ∞`, and they have bounded order. -/
theorem regForm_bounded {M : ℕ} (hM : ∀ k, (c k).natDegree ≤ M) {δ : Fin 1 → Ω → Ω}
    (hδ : Coord B ((B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}) (fun _ ↦ τ) δ) {m : ℕ} {g : Ω}
    (hg : RegForm B ((B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}) δ m g) :
    ∀ V, IsValRing ((B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}) V → (∀ x ∈ B, x ∈ V) →
      (τ ∈ V → derivP c τ w ^ (2 * m) * g ∈ V) ∧
      (τ⁻¹ ∈ V → derivP c τ w ^ (2 * m) * g * τ⁻¹ ^ (2 * m * (M * (d - 1))) ∈ V) := by
  intro V hV hB
  let K := (B ⊔ Subfield.closure {τ}) ⊔ Subfield.closure {w}
  let q := derivP c τ w
  have hτ := h.tau_ne_zero
  have hqK : q ∈ K := derivP_mem c τ w
  have hτK : τ ∈ K := hδ.mem 0
  by_cases hne : ∃ x ∈ K, x ∉ V
  swap
  · push Not at hne
    exact ⟨fun _ ↦ hne _ (K.mul_mem (K.pow_mem hqK _) hg.1), fun _ ↦ hne _ (K.mul_mem
      (K.mul_mem (K.pow_mem hqK _) hg.1) (K.pow_mem (K.inv_mem hτK) _))⟩
  obtain ⟨a, ha, u, hu, hgu⟩ := hg.2 V (isPrimeDiv_one hV hB hne)
  have hjac : jac δ u = δ 0 (u 0) := by
    rw [jac, Matrix.det_fin_one]
    rfl
  rw [hjac] at hgu
  have hδτ : δ 0 τ = 1 := by simpa using hδ.dual 0 0
  have huK := hV.le _ (hu 0)
  refine ⟨fun hτV ↦ ?_, fun hτV ↦ ?_⟩
  · have h1 := h.stable hV hB hτV (hδ.der 0) hδτ _ (hu 0)
    have h2 : q ^ (2 * m) * g = a * (q ^ 2 * δ 0 (u 0)) ^ m := by
      rw [hgu, pow_mul, mul_pow]
      ring
    rw [h2]
    exact V.mul_mem ha (V.pow_mem h1 m)
  · have hK' : (B ⊔ Subfield.closure {τ⁻¹}) ⊔ Subfield.closure {w * τ⁻¹ ^ M} = K :=
      closure_inv₂ B hτ w M
    have h1 := (h.inv hM).stable (V := V) (by rw [hK']; exact hV) hB hτV
      (δ := fun x ↦ -τ ^ 2 * δ 0 x) (by rw [hK']; exact (hδ.der 0).smul _) (by
        rw [(hδ.der 0).inv hτK hτ, hδτ]
        field_simp) _ (hu 0)
    rw [h.derivP_inv hM] at h1
    have h2 : q ^ (2 * m) * g * τ⁻¹ ^ (2 * m * (M * (d - 1))) =
        a * ((τ⁻¹ ^ (M * (d - 1)) * q) ^ 2 * (-τ ^ 2 * δ 0 (u 0))) ^ m *
          ((-1) ^ m * τ⁻¹ ^ (2 * m)) := by
      have h3 : (-1 : Ω) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
      have h4 : τ ^ (2 * m) * τ⁻¹ ^ (2 * m) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hτ, one_pow]
      have h5 : ((τ⁻¹ ^ (M * (d - 1)) * q) ^ 2 * (-τ ^ 2 * δ 0 (u 0))) ^ m =
          (-1) ^ m * τ ^ (2 * m) * (τ⁻¹ ^ (2 * m * (M * (d - 1))) * q ^ (2 * m) *
            δ 0 (u 0) ^ m) := by
        have h6 : (τ⁻¹ ^ (M * (d - 1)) * q) ^ 2 * (-τ ^ 2 * δ 0 (u 0)) =
            (-1) * τ ^ 2 * ((τ⁻¹ ^ (M * (d - 1))) ^ 2 * q ^ 2 * δ 0 (u 0)) := by ring
        have h7 : τ⁻¹ ^ (2 * m * (M * (d - 1))) = (τ⁻¹ ^ (M * (d - 1))) ^ (2 * m) := by
          rw [← pow_mul]
          congr 1
          ring
        rw [h6, h7]
        generalize τ⁻¹ ^ (M * (d - 1)) = z
        ring
      rw [h5, hgu]
      linear_combination (-(q ^ (2 * m) * a * δ 0 (u 0) ^ m * τ⁻¹ ^ (2 * m * (M * (d - 1))))) *
        (h3 * (τ ^ (2 * m) * τ⁻¹ ^ (2 * m)) + h4)
    rw [h2]
    exact V.mul_mem (V.mul_mem ha (V.pow_mem h1 m)) (V.mul_mem (V.pow_mem
      (V.neg_mem V.one_mem) m) (V.pow_mem hτV _))

end CurveEq

end Curve

end P0096
