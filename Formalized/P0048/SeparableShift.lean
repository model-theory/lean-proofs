module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Separable
public import Formalized.P0048.Shift
import Formalized.P0048.FixedField
import Formalized.P0048.SeparableBounded
import Formalized.P0048.ShiftSetting
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0048: the setting for the shift in characteristic `p`

We collect the facts on automorphisms that we need in order to apply the theorem on fixed fields
(`P0048.exists_fixedField`) to bounded fields of characteristic `p` that need not be perfect. The
theorem on fixed fields speaks about perfect fields. So we have to pass to the perfect closures of
the fields in question, inside an algebraically closed field (`P0048.exists_perfect_subfield`). An
element that is algebraic over the perfect closure of `S` has a power `z ^ p ^ n` that is separable
over `S` (`P0048.exists_isSeparable_pow`).

* `P0048.exists_ringAut_extension_of_isDomain`: an automorphism of a regular extension of `K`
  extends to an automorphism of the algebraic closure that fixes the algebraic closure of `K`.
* `P0048.IsBounded.apply_apply_comm_of_charP` and `P0048.IsBounded.exists_forall_fixer_of_charP`:
  the consequences of boundedness for the automorphisms, as in `Formalized.P0048.ShiftSetting`.
-/

@[expose] public section

open Polynomial IntermediateField TensorProduct

universe u

namespace P0048

/-! ### Extension of automorphisms -/

/-- **Extension of automorphisms.** Let `Ω` be algebraic over `E`, and let `F ⊗ Ω` be a domain. Then
every automorphism of `Ω` over `E` extends to an automorphism of the algebraic closure of `F` over
`F`. -/
theorem exists_algEquiv_extension_of_isDomain {E F Ω C : Type u} [Field E] [Field F] [Field Ω]
    [Field C] [Algebra E F] [Algebra E Ω] [Algebra E C] [Algebra F C] [Algebra Ω C]
    [IsScalarTower E F C] [IsScalarTower E Ω C] (hdom : IsDomain (F ⊗[E] Ω))
    [Algebra.IsAlgebraic E Ω] [IsAlgClosed C] [Algebra.IsAlgebraic F C] (τ : Ω ≃ₐ[E] Ω) :
    ∃ τ' : C ≃ₐ[F] C, ∀ x : Ω, τ' (algebraMap Ω C x) = algebraMap Ω C (τ x) := by
  have hfield : IsField (F ⊗[E] Ω) :=
    isField_of_isIntegral_of_isField' (R := F) (S := F ⊗[E] Ω) (Field.toIsField F)
  let := hfield.toField
  let φ (g : Ω →ₐ[E] C) : F ⊗[E] Ω →ₐ[F] C :=
    Algebra.TensorProduct.lift (Algebra.ofId F C) g fun _ _ => Commute.all _ _
  have hφ : ∀ g x, φ g (1 ⊗ₜ x) = g x := fun g x => by simp [φ]
  let i : Ω →ₐ[E] C := IsScalarTower.toAlgHom E Ω C
  let : Algebra (F ⊗[E] Ω) C := (φ i).toRingHom.toAlgebra
  have : IsScalarTower F (F ⊗[E] Ω) C := .of_algebraMap_eq fun a => ((φ i).commutes a).symm
  have : Algebra.IsAlgebraic (F ⊗[E] Ω) C := Algebra.IsAlgebraic.tower_top (K := F) _
  obtain ⟨Φ, hΦ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := F)
    (L := F ⊗[E] Ω) (M := C) (E := C) (φ (i.comp τ.toAlgHom))
  refine ⟨AlgEquiv.ofBijective Φ (Algebra.IsAlgebraic.algHom_bijective Φ), fun x => ?_⟩
  have h₁ := congrFun (congrArg DFunLike.coe hΦ) (1 ⊗ₜ x)
  rw [hφ] at h₁
  refine Eq.trans ?_ h₁
  change Φ (i x) = Φ (φ i (1 ⊗ₜ x))
  rw [hφ]

/-- **Extension of an automorphism.** Let `Ω` be an algebraic closure of `B`, and let `B` be a
regular extension of `K`. Then every automorphism of `B` over `K` extends to an automorphism of `Ω`
that fixes the algebraic closure of `K`. -/
theorem exists_ringAut_extension_of_isDomain {K B Ω : Type u} [Field K] [Field B] [Field Ω]
    [IsAlgClosed Ω] [Algebra K B] [Algebra K Ω] [Algebra B Ω] [IsScalarTower K B Ω]
    [Algebra.IsAlgebraic B Ω] (hKB : IsDomain (B ⊗[K] AlgebraicClosure K)) (σ : B ≃ₐ[K] B) :
    ∃ s : RingAut Ω, (∀ y, s (algebraMap B Ω y) = algebraMap B Ω (σ y)) ∧
      ∀ x, IsAlgebraic K x → s x = x := by
  have : IsAlgClosure B Ω := ⟨inferInstance, inferInstance⟩
  let σ₁ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (σ : B ≃+* B)
  have hσB : ∀ y, σ₁ (algebraMap B Ω y) = algebraMap B Ω (σ y) := fun y =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (σ : B ≃+* B) y
  -- We correct it on the algebraic closure of `K`.
  let A := AlgebraicClosure K
  let i : A →ₐ[K] Ω := IsAlgClosed.lift
  let : Algebra A Ω := i.toRingHom.toAlgebra
  have : IsScalarTower K A Ω := .of_algebraMap_eq fun x => (i.commutes x).symm
  let σ₂ : Ω ≃ₐ[K] Ω := AlgEquiv.ofCommutes σ₁ fun x => by
    rw [IsScalarTower.algebraMap_apply K B Ω, hσB, AlgEquiv.commutes]
  let τ : A ≃ₐ[K] A := σ₂.restrictNormal A
  have hτ : ∀ x : A, algebraMap A Ω (τ x) = σ₁ (algebraMap A Ω x) :=
    fun x => σ₂.restrictNormal_commutes A x
  obtain ⟨γ, hγ⟩ := exists_algEquiv_extension_of_isDomain (F := B) (C := Ω) hKB τ
  refine ⟨γ.symm.toRingEquiv.trans σ₁, fun y => ?_, fun x hx => ?_⟩
  · exact (congrArg σ₁ (γ.symm.commutes y)).trans (hσB y)
  · obtain ⟨y, rfl⟩ : ∃ y : A, algebraMap A Ω y = x := exists_algebraMap_eq (hx.tower_top A)
    obtain ⟨z, rfl⟩ := τ.surjective y
    change σ₁ (γ.symm (algebraMap A Ω (τ z))) = _
    rw [← hγ, AlgEquiv.symm_apply_apply, hγ, hτ]

/-! ### Perfect closures inside an algebraically closed field -/

section PerfectClosure

variable {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]

/-- **The perfect closure** of a subfield. -/
theorem exists_perfect_subfield [PerfectField Ω] (S : Subfield Ω) :
    ∃ S₁ : Subfield Ω, PerfectField S₁ ∧ ∀ x, x ∈ S₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ S := by
  have : CharP S p := (RingHom.charP_iff S.subtype S.subtype.injective p).2 inferInstance
  refine ⟨(perfectClosure S Ω).toSubfield,
    inferInstanceAs (PerfectField (perfectClosure S Ω)), fun x => ?_⟩
  refine (mem_perfectClosure_iff_pow_mem p).trans (exists_congr fun n => ?_)
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

variable {p}

/-- Let `S₁` be the perfect closure of `S`, and let `z` be algebraic over `S₁`. Then some power
`z ^ p ^ n` is separable over `S`, and its degree over `S` is at most the degree of `z` over
`S₁`. -/
theorem exists_isSeparable_pow {S S₁ : Subfield Ω} [PerfectField S₁]
    (hS : ∀ x, x ∈ S₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ S) {z : Ω} (hz : IsAlgebraic S₁ z) :
    ∃ n : ℕ, IsSeparable S (z ^ p ^ n) ∧
      (minpoly S (z ^ p ^ n)).natDegree ≤ (minpoly S₁ z).natDegree := by
  have hint := hz.isIntegral
  let P := minpoly S₁ z
  have hPsep : P.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hPm : P.Monic := minpoly.monic hint
  -- A common exponent for the coefficients.
  choose e he using fun i : ℕ => (hS (P.coeff i)).1 (P.coeff i).2
  let n := (Finset.range (P.natDegree + 1)).sup e
  have hcoeff : ∀ i, (P.coeff i : Ω) ^ p ^ n ∈ S := by
    intro i
    by_cases hi : i ∈ Finset.range (P.natDegree + 1)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) hi)
      have hd' : n = e i + d := hd
      rw [hd', pow_add, pow_mul]
      exact pow_mem (he i) _
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi)]
      simp [(Fact.out : p.Prime).ne_zero, zero_mem]
  let P₁ : Ω[X] := (P.map S₁.subtype).map (iterateFrobenius Ω p n)
  have hP₁ : P₁.Monic := (hPm.map _).map _
  have hlift : P₁ ∈ lifts S.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro i
    refine ⟨⟨_, hcoeff i⟩, ?_⟩
    rw [coeff_map, coeff_map, iterateFrobenius_def]
    rfl
  obtain ⟨Q, hQ, hQd, hQm⟩ := lifts_and_natDegree_eq_and_monic hlift hP₁
  have hQz : aeval (z ^ p ^ n) Q = 0 := by
    have h₁ : aeval z P = 0 := minpoly.aeval S₁ z
    rw [aeval_def] at h₁ ⊢
    change eval₂ S.subtype _ Q = 0
    rw [← eval_map, hQ, ← iterateFrobenius_def, eval_map, eval₂_hom, eval_map]
    change iterateFrobenius Ω p n (eval₂ (algebraMap S₁ Ω) z P) = 0
    rw [h₁, map_zero]
  have hQs : Q.Separable := by
    rw [← separable_map S.subtype, hQ]
    exact hPsep.map.map
  have hdvd := minpoly.dvd S _ hQz
  refine ⟨n, hQs.of_dvd hdvd, (natDegree_le_of_dvd hdvd hQm.ne_zero).trans ?_⟩
  rw [hQd]
  exact natDegree_map_le.trans natDegree_map_le

/-- An element that is algebraic over the perfect closure of `S` is algebraic over `S`. -/
theorem isAlgebraic_of_isAlgebraic_perfect {S S₁ : Subfield Ω} [PerfectField S₁]
    (hS : ∀ x, x ∈ S₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ S) {z : Ω} (hz : IsAlgebraic S₁ z) :
    IsAlgebraic S z := by
  obtain ⟨n, hn, -⟩ := exists_isSeparable_pow hS hz
  exact hn.isIntegral.isAlgebraic.of_pow (pow_pos (Fact.out : p.Prime).pos n)

omit [Fact p.Prime] [CharP Ω p] in
/-- An automorphism that maps a subfield to itself maps its perfect closure to itself. -/
theorem apply_mem_perfect_iff {S S₁ : Subfield Ω} (hS : ∀ x, x ∈ S₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ S)
    {s : RingAut Ω} (hs : ∀ x, s x ∈ S ↔ x ∈ S) (x : Ω) : s x ∈ S₁ ↔ x ∈ S₁ := by
  rw [hS, hS]
  exact exists_congr fun n => by rw [← map_pow, hs]

end PerfectClosure

/-- Every element that is algebraic over `F` has a power `x ^ p ^ n` that is separable over `F`. -/
theorem exists_isSeparable_pow_of_isAlgebraic (p : ℕ) [Fact p.Prime] {F Ω : Type*} [Field F]
    [Field Ω] [Algebra F Ω] [CharP F p] {x : Ω} (hx : IsAlgebraic F x) :
    ∃ n : ℕ, IsSeparable F (x ^ p ^ n) := by
  have : Algebra.IsAlgebraic F F⟮x⟯ := isAlgebraic_adjoin_simple hx.isIntegral
  obtain ⟨n, ⟨y, hy⟩, hy'⟩ := IsPurelyInseparable.pow_mem (separableClosure F F⟮x⟯) p
    (AdjoinSimple.gen F x)
  refine ⟨n, ?_⟩
  have h₁ : IsSeparable F (AdjoinSimple.gen F x ^ p ^ n) := hy' ▸ mem_separableClosure_iff.1 hy
  have h₂ := minpoly.algebraMap_eq (A := F) (algebraMap F⟮x⟯ Ω).injective
    (AdjoinSimple.gen F x ^ p ^ n)
  rw [map_pow, AdjoinSimple.algebraMap_gen] at h₂
  rw [IsSeparable, h₂]
  exact h₁

/-! ### Automorphisms and bounded fields -/

section Bounded

variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]

include p

/-- **Commuting automorphisms.** Let `N` be an elementary extension of the bounded field `K` of
characteristic `p`. Let `s` be an automorphism of `Ω` that maps `N` to itself and fixes the
algebraic closure of `K`, and let `g` be an automorphism that fixes `N`. Then `s` and `g` commute on
the algebraic closure of `N`. -/
theorem IsBounded.apply_apply_comm_of_charP (hb : IsBounded K) {N Ω : Type u} [Field N] [Field Ω]
    [IsAlgClosed Ω] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
    (hN : IsElementaryExtension K N) {ρ : N →+* N} {s g : RingAut Ω}
    (hs : ∀ y, s (algebraMap N Ω y) = algebraMap N Ω (ρ y))
    (hsK : ∀ x, IsAlgebraic K x → s x = x)
    (hg : ∀ y, g (algebraMap N Ω y) = algebraMap N Ω y) {x : Ω} (hx : IsAlgebraic N x) :
    s (g x) = g (s x) := by
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨n, hn⟩ := exists_isSeparable_pow_of_isAlgebraic p hx
  -- It suffices to consider `x ^ p ^ n`.
  refine iterateFrobenius_inj Ω p n ?_
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← map_pow, ← map_pow]
  obtain ⟨q, hq, hirr, -, key⟩ :=
    hb.exists_eq_aeval_of_isSeparable (minpoly N (x ^ p ^ n)).natDegree
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible hirr).ne'
  obtain ⟨f, -, hf⟩ := key N hN Ω κ (by rwa [← IsScalarTower.algebraMap_eq]) _ hn le_rfl
  rw [← hf]
  have hg' : ∀ y, g (algebraMap N Ω y) = algebraMap N Ω (RingHom.id N y) := hg
  have hgK : ∀ y : K, g (algebraMap K Ω y) = algebraMap K Ω (RingHom.id K y) := fun y => by
    rw [IsScalarTower.algebraMap_apply K N Ω, hg]
    exact (IsScalarTower.algebraMap_apply K N Ω y).symm
  have hκ' : IsAlgebraic K κ := ⟨q, hirr.ne_zero, hκ⟩
  have hgκ : IsAlgebraic K (g κ) := by
    refine ⟨q, hirr.ne_zero, ?_⟩
    have := ringAut_aeval g (RingHom.id K) hgK κ q
    rw [hκ, map_zero, Polynomial.map_id] at this
    exact this.symm
  rw [ringAut_aeval g _ hg', Polynomial.map_id, ringAut_aeval s ρ hs, hsK _ hgκ,
    ringAut_aeval s ρ hs, hsK _ hκ', ringAut_aeval g _ hg', Polynomial.map_id]

omit [CharP K p] in
/-- **Bounded degrees.** Let `U` be an elementary extension of the bounded field `K` of
characteristic `p`, and let `Ω` be an algebraically closed subfield of the algebraic closure `C` of
`U` that is algebraic over `U ∩ Ω`. Suppose that `U` is separable over `U ∩ Ω`. For every `m` there
is an element `κ` of `Ω` such that an automorphism of `Ω` over `U ∩ Ω` that fixes `κ` fixes all
elements of degree at most `m` over the perfect closure of `U ∩ Ω`. -/
theorem IsBounded.exists_forall_fixer_of_charP (hb : IsBounded K) {U Ω C : Type u} [Field U]
    [Field Ω] [Field C] [IsAlgClosed Ω] [IsAlgClosed C] [Algebra K U] [Algebra K Ω] [Algebra U C]
    [Algebra Ω C] (hKC : ∀ x : K, algebraMap Ω C (algebraMap K Ω x) =
      algebraMap U C (algebraMap K U x)) (hU : IsElementaryExtension K U)
    [Algebra.IsAlgebraic U C] {U₀ U₁ : Subfield Ω} [Algebra.IsAlgebraic U₀ Ω]
    (hU₀ : ∀ x, x ∈ U₀ ↔ algebraMap Ω C x ∈ Set.range (algebraMap U C)) [PerfectField U₁]
    [CharP Ω p] (hU₁ : ∀ x, x ∈ U₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ U₀)
    (hsep : ∀ i : U₀ →+* U, (∀ x, algebraMap U C (i x) = algebraMap Ω C x) → IsSeparableHom p i)
    (m : ℕ) : ∃ κ : Ω, ∀ g ∈ fixer (U₀ : Set Ω), g κ = κ →
      ∀ z : Ω, (minpoly U₁ z).natDegree ≤ m → g z = z := by
  obtain ⟨q, hq, hirr, -, key⟩ := hb.exists_eq_aeval_of_isSeparable m
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible hirr).ne'
  refine ⟨κ, fun g hg hgκ z hz => ?_⟩
  -- The field `U ∩ Ω` is algebraically closed in `U`, so `g` extends to `C`.
  obtain ⟨i, hi⟩ := exists_ringHom_lift (algebraMap U C) ((algebraMap Ω C).comp U₀.subtype)
    fun x => (hU₀ x).1 x.2
  have hi' := hsep i hi
  let : Algebra U₀ U := i.toAlgebra
  have : IsScalarTower U₀ U C := .of_algebraMap_eq fun x => (hi x).symm
  have hcl : IsIntegrallyClosedIn U₀ U := by
    refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap U₀ U).injective, fun {x} hx => ?_⟩
    have h₁ : IsAlgebraic U₀ (algebraMap U C x) := hx.isAlgebraic.algebraMap
    obtain ⟨y, hy⟩ := exists_algebraMap_eq (h₁.tower_top Ω)
    refine ⟨⟨y, (hU₀ y).2 ⟨x, hy.symm⟩⟩, (algebraMap U C).injective ?_⟩
    exact (hi _).trans hy
  have : CharP U₀ p := (RingHom.charP_iff U₀.subtype U₀.subtype.injective p).2 inferInstance
  have : Algebra.IsGeometricallyReduced U₀ U := isSeparableHom_algebraMap_iff.1 hi'
  let g' : Ω ≃ₐ[U₀] Ω := AlgEquiv.ofCommutes g fun x => hg x x.2
  obtain ⟨γ, hγ⟩ := exists_algEquiv_extension_of_isDomain (F := U) (C := C)
    (TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hcl Ω) g'
  -- A power of `z` is separable over `U ∩ Ω`.
  have hz₁ : IsAlgebraic U₁ z := by
    have h₁ : IsAlgebraic U₀ z := Algebra.IsAlgebraic.isAlgebraic z
    exact h₁.ringHom_of_comp_eq (Subfield.inclusion fun x hx =>
      (hU₁ x).2 ⟨0, by simpa using hx⟩) (RingHom.id Ω) (RingHom.injective _) rfl
  obtain ⟨n, hn, hnd⟩ := exists_isSeparable_pow hU₁ hz₁
  refine iterateFrobenius_inj Ω p n ?_
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow]
  set w := z ^ p ^ n
  have hmin : aeval (algebraMap Ω C w) ((minpoly U₀ w).map (algebraMap U₀ U)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hwC : IsSeparable U (algebraMap Ω C w) := by
    have h₁ : ((minpoly U₀ w).map (algebraMap U₀ U)).Separable := Polynomial.Separable.map hn
    exact h₁.of_dvd (minpoly.dvd U _ hmin)
  have hdeg : (minpoly U (algebraMap Ω C w)).natDegree ≤ m := by
    refine le_trans ?_ (hnd.trans hz)
    refine (natDegree_le_of_dvd (minpoly.dvd U _ hmin) ?_).trans natDegree_map_le
    exact ((minpoly.monic hn.isIntegral).map _).ne_zero
  obtain ⟨f, -, hf⟩ := key U hU C (algebraMap Ω C κ) (by
    have h₁ : (algebraMap U C).comp (algebraMap K U) = (algebraMap Ω C).comp (algebraMap K Ω) :=
      RingHom.ext fun x => (hKC x).symm
    rw [h₁, ← hom_eval₂]
    exact (congrArg _ hκ).trans (map_zero _)) _ hwC hdeg
  refine (algebraMap Ω C).injective ?_
  refine (hγ w).symm.trans ?_
  have h₁ : γ (algebraMap Ω C κ) = algebraMap Ω C κ := (hγ κ).trans (congrArg _ hgκ)
  have h₂ := ringAut_aeval (N := U) γ.toRingEquiv (RingHom.id U) (fun y => γ.commutes y)
    (algebraMap Ω C κ) f
  rw [Polynomial.map_id] at h₂
  rw [← hf]
  exact h₂.trans (congrArg (fun w => aeval w f) h₁)

end Bounded

end P0048
