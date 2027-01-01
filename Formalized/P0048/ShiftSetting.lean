module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Shift
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Formalized.P0048.ExtendAut
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.Algebra.Ring.Semireal

/-!
# P0048: the setting for the shift

We collect the facts on algebraic closures, automorphisms and real closures that we need in order to
apply the theorem on fixed fields (`P0048.exists_fixedField`) to an elementary extension `U` of the
bounded field `K` and an element `a` of `U`.
-/

@[expose] public section

open Polynomial IntermediateField

universe u

namespace P0048

/-- A homomorphism to `C` whose values lie in the subfield `B` is a homomorphism to `B`. -/
theorem exists_ringHom_lift {A B C : Type*} [CommRing A] [Field B] [Field C] (i : B →+* C)
    (f : A →+* C) (h : ∀ x, ∃ y, i y = f x) : ∃ g : A →+* B, ∀ x, i (g x) = f x := by
  choose g hg using h
  exact ⟨
    { toFun := g
      map_one' := i.injective (by rw [hg, map_one, map_one])
      map_mul' := fun x y => i.injective (by rw [hg, map_mul, map_mul, hg, hg])
      map_zero' := i.injective (by rw [hg, map_zero, map_zero])
      map_add' := fun x y => i.injective (by rw [hg, map_add, map_add, hg, hg]) }, hg⟩

/-- An algebraically closed field contains all elements of an extension field that are algebraic
over it. -/
theorem exists_algebraMap_eq {Ω C : Type*} [Field Ω] [Field C] [Algebra Ω C] [IsAlgClosed Ω] {x : C}
    (hx : IsAlgebraic Ω x) : ∃ y : Ω, algebraMap Ω C y = x := by
  have : Algebra.IsAlgebraic Ω Ω⟮x⟯ := isAlgebraic_adjoin_simple hx.isIntegral
  have h₁ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮x⟯
  exact IntermediateField.mem_bot.1 (h₁ ▸ mem_adjoin_simple_self Ω x)

/-- **The algebraic closure of `N(a)`** in an algebraically closed field. -/
theorem exists_algClosure_adjoin {N C : Type u} [Field N] [Field C] [IsAlgClosed C] [Algebra N C]
    (a : C) : ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra N Ω) (_ : Algebra Ω C)
      (_ : IsScalarTower N Ω C) (_ : IsAlgClosed Ω) (a' : Ω), algebraMap Ω C a' = a ∧
        Algebra.IsAlgebraic N⟮a'⟯ Ω := by
  let Ω : IntermediateField N C := (algebraicClosure N⟮a⟯ C).restrictScalars N
  have hmem : ∀ x : C, x ∈ Ω ↔ IsAlgebraic N⟮a⟯ x := fun x => mem_algebraicClosure_iff
  have ha : a ∈ Ω := (hmem a).2 (isAlgebraic_algebraMap (⟨a, mem_adjoin_simple_self N a⟩ : N⟮a⟯))
  have hclosed : IsAlgClosed (algebraicClosure N⟮a⟯ C) := IsAlgClosure.isAlgClosed N⟮a⟯
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, hclosed, ⟨a, ha⟩, rfl,
    ⟨fun x => ?_⟩⟩
  let a' : Ω := ⟨a, ha⟩
  have h₁ : N⟮a'⟯ ≤ N⟮a⟯.comap Ω.val := adjoin_simple_le_iff.2 (mem_adjoin_simple_self N a)
  have h₂ : N⟮a⟯ ≤ N⟮a'⟯.map Ω.val :=
    adjoin_simple_le_iff.2 ⟨a', mem_adjoin_simple_self N a', rfl⟩
  refine IsAlgebraic.of_ringHom_of_comp_eq (S := N⟮a⟯) (g := Ω.val.toRingHom)
    (f := (Ω.val.toRingHom.comp N⟮a'⟯.val.toRingHom).codRestrict N⟮a⟯ fun y => h₁ y.2)
    ((hmem x).1 x.2) ?_ Subtype.val_injective rfl
  rintro ⟨y, hy⟩
  obtain ⟨z, hz, hzy⟩ := h₂ hy
  exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩

/-- **Real closed subfields.** Let `W` be a real closed subfield of `C`, and let `Ω` be an
algebraically closed subfield of `C`. Then `W ∩ Ω` is real closed. -/
theorem isRealClosed_comap {W C Ω : Type*} [Field W] [Field C] [Field Ω] [IsRealClosed W]
    [IsAlgClosed Ω] [Algebra Ω C] (e : W →+* C) :
    IsRealClosed (e.fieldRange.comap (algebraMap Ω C)) := by
  let R : Subfield Ω := e.fieldRange.comap (algebraMap Ω C)
  -- The embedding into `W`.
  obtain ⟨v, hv⟩ := exists_ringHom_lift e ((algebraMap Ω C).comp R.subtype) fun x => x.2
  -- An element of `W` that is algebraic over `Ω` lies in the intersection.
  have key : ∀ w : W, IsAlgebraic Ω (e w) → ∃ y : R, v y = w := fun w hw => by
    obtain ⟨y, hy⟩ := exists_algebraMap_eq hw
    have hyR : y ∈ R := ⟨w, hy.symm⟩
    exact ⟨⟨y, hyR⟩, e.injective ((hv _).trans hy)⟩
  have hsq : ∀ x : R, IsSquare (v x) → IsSquare x := by
    rintro x ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := key w (by
      refine IsAlgebraic.of_pow (n := 2) two_pos ?_
      rw [pow_two, ← map_mul, ← hw, hv]
      exact isAlgebraic_algebraMap (x : Ω))
    exact ⟨y, v.injective (by rw [hw, map_mul])⟩
  have hsemi : IsSemireal R := .of_ringHom v
  refine { hsemi with
    isSquare_or_isSquare_neg := fun x => ?_
    exists_isRoot_of_odd_natDegree := fun {f} hf => ?_ }
  · refine (IsRealClosed.isSquare_or_isSquare_neg (v x)).imp (hsq x) fun h => hsq (-x) ?_
    rwa [map_neg]
  · obtain ⟨w, hw⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f.map v)
      (by rwa [natDegree_map])
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    obtain ⟨y, rfl⟩ := key w (by
      refine ⟨f.map R.subtype, (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hf0, ?_⟩
      have hcomp : (algebraMap Ω C).comp R.subtype = e.comp v := RingHom.ext fun x => (hv x).symm
      rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← eval_map, hw, map_zero])
    refine ⟨y, v.injective ?_⟩
    rw [map_zero, ← hw, eval_map, eval₂_at_apply]

/-- **Squares.** In the situation of the last theorem let `x` be an element of `Ω` whose image in
`C` is the image of an element `z` of `W`. Then `x` has a square root in `W ∩ Ω` if and only if `z`
is a square in `W`. -/
theorem exists_mul_self_eq_iff {W C Ω : Type*} [Field W] [Field C] [Field Ω] [IsAlgClosed Ω]
    [Algebra Ω C] (e : W →+* C) {x : Ω} {z : W} (hxz : algebraMap Ω C x = e z) :
    (∃ y ∈ e.fieldRange.comap (algebraMap Ω C), y * y = x) ↔ IsSquare z := by
  constructor
  · rintro ⟨y, ⟨w, hw⟩, rfl⟩
    refine ⟨w, e.injective ?_⟩
    rw [← hxz, map_mul, map_mul]
    exact congrArg₂ _ hw.symm hw.symm
  · rintro ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.isSquare x
    refine ⟨y, ?_, hy.symm⟩
    have h₁ : algebraMap Ω C y * algebraMap Ω C y = e w * e w := by
      rw [← map_mul, ← hy, hxz, map_mul]
    rcases mul_self_eq_mul_self_iff.1 h₁ with h | h
    · exact ⟨w, h.symm⟩
    · exact ⟨-w, by rw [map_neg, h]⟩

/-- An automorphism that acts on the coefficients. -/
theorem ringAut_aeval {N Ω : Type*} [Field N] [Field Ω] [Algebra N Ω] (h : RingAut Ω) (ρ : N →+* N)
    (hh : ∀ y, h (algebraMap N Ω y) = algebraMap N Ω (ρ y)) (κ : Ω) (f : N[X]) :
    h (aeval κ f) = aeval (h κ) (f.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, ← RingEquiv.coe_toRingHom, hom_eval₂]
  exact congrArg (fun i => eval₂ i _ f) (RingHom.ext hh)

/-- **Commuting automorphisms.** Let `N` be an elementary extension of the perfect bounded field
`K`. Let `s` be an automorphism of `Ω` that maps `N` to itself and fixes the algebraic closure of
`K`, and let `g` be an automorphism that fixes `N`. Then `s` and `g` commute on the algebraic
closure of `N`. -/
theorem IsBounded.apply_apply_comm {K N Ω : Type u} [Field K] [PerfectField K] (hb : IsBounded K)
    [Field N] [Field Ω] [IsAlgClosed Ω] [Algebra K N] [Algebra K Ω] [Algebra N Ω]
    [IsScalarTower K N Ω] (hN : IsElementaryExtension K N) {ρ : N →+* N} {s g : RingAut Ω}
    (hs : ∀ y, s (algebraMap N Ω y) = algebraMap N Ω (ρ y))
    (hsK : ∀ x, IsAlgebraic K x → s x = x)
    (hg : ∀ y, g (algebraMap N Ω y) = algebraMap N Ω y) {x : Ω} (hx : IsAlgebraic N x) :
    s (g x) = g (s x) := by
  obtain ⟨q, hq, hirr, key⟩ := hb.exists_eq_aeval (minpoly N x).natDegree
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible hirr).ne'
  obtain ⟨f, -, rfl⟩ := key N hN Ω κ (by rwa [← IsScalarTower.algebraMap_eq]) x hx.isIntegral
    le_rfl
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

/-- **Bounded degrees.** Let `U` be an elementary extension of the perfect bounded field `K`, and
let `Ω` be an algebraically closed subfield of the algebraic closure `C` of `U` that is algebraic
over `U ∩ Ω`. For every `m` there is an element `κ` of `Ω` such that an automorphism of `Ω` over
`U ∩ Ω` that fixes `κ` fixes all elements of degree at most `m` over `U ∩ Ω`. -/
theorem IsBounded.exists_forall_fixer {K U Ω C : Type u} [Field K] [PerfectField K]
    (hb : IsBounded K) [Field U] [Field Ω] [Field C] [IsAlgClosed Ω] [IsAlgClosed C] [Algebra K U]
    [Algebra K Ω] [Algebra U C] [Algebra Ω C] (hKC : ∀ x : K, algebraMap Ω C (algebraMap K Ω x) =
      algebraMap U C (algebraMap K U x)) (hU : IsElementaryExtension K U)
    [Algebra.IsAlgebraic U C] {U₀ : Subfield Ω} [PerfectField U₀] [Algebra.IsAlgebraic U₀ Ω]
    (hU₀ : ∀ x, x ∈ U₀ ↔ algebraMap Ω C x ∈ Set.range (algebraMap U C)) (m : ℕ) :
    ∃ κ : Ω, ∀ g ∈ fixer (U₀ : Set Ω), g κ = κ →
      ∀ z : Ω, (minpoly U₀ z).natDegree ≤ m → g z = z := by
  obtain ⟨q, hq, hirr, key⟩ := hb.exists_eq_aeval m
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible hirr).ne'
  refine ⟨κ, fun g hg hgκ z hz => ?_⟩
  -- The field `U ∩ Ω` is algebraically closed in `U`, so `g` extends to `C`.
  obtain ⟨i, hi⟩ := exists_ringHom_lift (algebraMap U C) ((algebraMap Ω C).comp U₀.subtype)
    fun x => (hU₀ x).1 x.2
  let : Algebra U₀ U := i.toAlgebra
  have : IsScalarTower U₀ U C := .of_algebraMap_eq fun x => (hi x).symm
  have hcl : IsIntegrallyClosedIn U₀ U := by
    refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap U₀ U).injective, fun {x} hx => ?_⟩
    have h₁ : IsAlgebraic U₀ (algebraMap U C x) := hx.isAlgebraic.algebraMap
    obtain ⟨y, hy⟩ := exists_algebraMap_eq (h₁.tower_top Ω)
    refine ⟨⟨y, (hU₀ y).2 ⟨x, hy.symm⟩⟩, (algebraMap U C).injective ?_⟩
    exact (hi _).trans hy
  let g' : Ω ≃ₐ[U₀] Ω := AlgEquiv.ofCommutes g fun x => hg x x.2
  obtain ⟨γ, hγ⟩ := exists_algEquiv_extension (F := U) (C := C) hcl g'
  have hint : IsIntegral U₀ z := Algebra.IsIntegral.isIntegral z
  have hzC : IsIntegral U (algebraMap Ω C z) := (hint.algebraMap (B := C)).tower_top
  have hdeg : (minpoly U (algebraMap Ω C z)).natDegree ≤ m := by
    refine le_trans ?_ hz
    have h₁ : aeval (algebraMap Ω C z) ((minpoly U₀ z).map (algebraMap U₀ U)) = 0 := by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]
    refine (natDegree_le_of_dvd (minpoly.dvd U _ h₁) ?_).trans natDegree_map_le
    exact ((minpoly.monic hint).map _).ne_zero
  obtain ⟨f, -, hf⟩ := key U hU C (algebraMap Ω C κ) (by
    have h₁ : (algebraMap U C).comp (algebraMap K U) = (algebraMap Ω C).comp (algebraMap K Ω) :=
      RingHom.ext fun x => (hKC x).symm
    rw [h₁, ← hom_eval₂]
    exact (congrArg _ hκ).trans (map_zero _)) _ hzC hdeg
  refine (algebraMap Ω C).injective ?_
  refine (hγ z).symm.trans ?_
  have h₁ : γ (algebraMap Ω C κ) = algebraMap Ω C κ := (hγ κ).trans (congrArg _ hgκ)
  have h₂ := ringAut_aeval (N := U) γ.toRingEquiv (RingHom.id U) (fun y => γ.commutes y)
    (algebraMap Ω C κ) f
  rw [Polynomial.map_id] at h₂
  rw [← hf]
  exact h₂.trans (congrArg (fun w => aeval w f) h₁)

/-- A subfield that contains the image of `N` and the element `a` contains `N(a)`. -/
theorem mem_of_mem_adjoin_simple {N Ω : Type*} [Field N] [Field Ω] [Algebra N Ω] {a : Ω}
    {P : Subfield Ω} (hN : ∀ y, algebraMap N Ω y ∈ P) (ha : a ∈ P) {x : Ω} (hx : x ∈ N⟮a⟯) :
    x ∈ P :=
  adjoin_simple_le_iff.2 (show a ∈ P.toIntermediateField hN from ha) hx

/-- **The embedding of a finite extension of `N(a)`.** Let `Ω` and `U` be subfields of `C` that
contain `N`, where `Ω` is algebraically closed, and let the element `a` of `U` be equal to the
element `a'` of `Ω`. Then every finite extension `E` of `N(a)` in `U` lies in `Ω`, and it is
generated by one element over `N(a')`. -/
theorem exists_embedding_adjoin {N U Ω C : Type*} [Field N] [Field U] [Field Ω] [Field C]
    [CharZero U] [IsAlgClosed Ω] [Algebra N U] [Algebra N Ω] [Algebra U C] [Algebra Ω C]
    (hNC : ∀ y : N, algebraMap Ω C (algebraMap N Ω y) = algebraMap U C (algebraMap N U y)) {a : U}
    {a' : Ω} (ha' : algebraMap Ω C a' = algebraMap U C a) (E : IntermediateField N⟮a⟯ U)
    [FiniteDimensional N⟮a⟯ E] :
    ∃ (e : E →+* Ω) (α : Ω), (∀ y, algebraMap Ω C (e y) = algebraMap U C y) ∧
      α ∈ Set.range e ∧ ∀ P : Subfield Ω, (∀ x ∈ N⟮a'⟯, x ∈ P) → α ∈ P → ∀ y, e y ∈ P := by
  -- First the field `N(a)` itself.
  have hval : ∀ f : N[X], algebraMap Ω C (aeval a' f) = algebraMap U C (aeval a f) := fun f => by
    have h₁ : (algebraMap Ω C).comp (algebraMap N Ω) = (algebraMap U C).comp (algebraMap N U) :=
      RingHom.ext hNC
    rw [aeval_def, aeval_def, hom_eval₂, hom_eval₂, h₁, ha']
  have hmem : ∀ x : N⟮a⟯, ∃ y ∈ N⟮a'⟯, algebraMap Ω C y = algebraMap U C x := by
    rintro ⟨x, hx⟩
    obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff N x).1 hx
    refine ⟨aeval a' p / aeval a' q, (mem_adjoin_simple_iff N _).2 ⟨p, q, rfl⟩, ?_⟩
    rw [map_div₀, hval, hval, ← map_div₀, ← hpq]
  obtain ⟨i, hi⟩ := exists_ringHom_lift (algebraMap Ω C)
    ((algebraMap U C).comp (algebraMap N⟮a⟯ U)) fun x => (hmem x).imp fun _ h => h.2
  have hiB : ∀ x, i x ∈ N⟮a'⟯ := fun x => by
    obtain ⟨y, hy, hy'⟩ := hmem x
    have : i x = y := (algebraMap Ω C).injective ((hi x).trans hy'.symm)
    exact this ▸ hy
  -- The elements of `E` are algebraic over `N(a)`.
  have halg : ∀ y : E, IsAlgebraic Ω (algebraMap U C y) := fun y => by
    have h₁ : IsAlgebraic N⟮a⟯ (y : U) := (Algebra.IsAlgebraic.isAlgebraic y).algebraMap
    exact h₁.ringHom_of_comp_eq i (algebraMap U C) i.injective (RingHom.ext hi)
  obtain ⟨e, he⟩ := exists_ringHom_lift (algebraMap Ω C) ((algebraMap U C).comp E.val.toRingHom)
    fun y => exists_algebraMap_eq (halg y)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element N⟮a⟯ E
  refine ⟨e, e θ, he, ⟨θ, rfl⟩, fun P hP hθP y => ?_⟩
  have hy : y ∈ N⟮a⟯⟮θ⟯ := hθ ▸ IntermediateField.mem_top
  refine mem_of_mem_adjoin_simple (P := P.comap e) (fun x => ?_) hθP hy
  have h₁ : e (algebraMap N⟮a⟯ E x) = i x := (algebraMap Ω C).injective ((he _).trans (hi x).symm)
  exact Subfield.mem_comap.2 (h₁ ▸ hP _ (hiB x))

/-- An automorphism that maps `N` to itself and fixes `a` maps `N(a)` to itself. -/
theorem apply_mem_adjoin_simple {N Ω : Type*} [Field N] [Field Ω] [Algebra N Ω] {ρ : N →+* N}
    {s : RingAut Ω} (hs : ∀ y, s (algebraMap N Ω y) = algebraMap N Ω (ρ y)) {a : Ω} (ha : s a = a)
    {x : Ω} (hx : x ∈ N⟮a⟯) : s x ∈ N⟮a⟯ := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff N x).1 hx
  refine (mem_adjoin_simple_iff N _).2 ⟨p.map ρ, q.map ρ, ?_⟩
  rw [map_div₀, ringAut_aeval s ρ hs, ringAut_aeval s ρ hs, ha]

/-- **Squares and the shift.** Let `s` be an automorphism of `Ω` that acts on `N` as `ρ` and fixes
`a`. Suppose that `f(a)` is a square in the subfield `R` of `Ω` only if `f ^ ρ (a)` is a square in
`R`, for all polynomials `f` over `N`. Then an element of `N(a)` is a square in `R` only if its
image under `s` is. -/
theorem exists_mul_self_apply {N Ω : Type*} [Field N] [Field Ω] [Algebra N Ω] {ρ : N →+* N}
    {s : RingAut Ω} (hs : ∀ y, s (algebraMap N Ω y) = algebraMap N Ω (ρ y)) {a : Ω} (ha : s a = a)
    {R : Subfield Ω} (hR : ∀ x ∈ N⟮a⟯, x ∈ R)
    (hsq : ∀ f : N[X], (∃ y ∈ R, y * y = aeval a f) → ∃ y ∈ R, y * y = aeval a (f.map ρ)) {b : Ω}
    (hb : b ∈ N⟮a⟯) (h : ∃ y ∈ R, y * y = b) : ∃ y ∈ R, y * y = s b := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff N b).1 hb
  have hmem : ∀ f : N[X], aeval a f ∈ N⟮a⟯ := fun f =>
    (mem_adjoin_simple_iff N _).2 ⟨f, 1, by simp⟩
  have hsf : ∀ f : N[X], s (aeval a f) = aeval a (f.map ρ) := fun f => by
    rw [ringAut_aeval s ρ hs, ha]
  rcases eq_or_ne (aeval a q) 0 with h0 | h0
  · exact ⟨0, zero_mem _, by rw [h0, div_zero, map_zero, mul_zero]⟩
  obtain ⟨y, hy, hyb⟩ := h
  obtain ⟨z, hz, hzb⟩ := hsq (p * q) ⟨y * aeval a q, mul_mem hy (hR _ (hmem q)), by
    rw [mul_mul_mul_comm, hyb, map_mul]
    field_simp⟩
  have h1 : s (aeval a q) ≠ 0 := (map_ne_zero_iff s s.injective).2 h0
  refine ⟨z / s (aeval a q), div_mem hz (hR _ (by rw [hsf]; exact hmem _)), ?_⟩
  rw [div_mul_div_comm, hzb, ← hsf, map_mul, map_mul, map_div₀]
  field_simp

end P0048
