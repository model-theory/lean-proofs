module

public import Formalized.Common.HahnField.FrobeniusLift
public import Formalized.P0087.Elimination.PrimeToPart
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Formalized.Common.HahnField.NewValue
import Formalized.P0087.Elimination.AdditiveEquation
import Formalized.P0087.Elimination.TameRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Isaacs
import Mathlib.FieldTheory.Normal.Basic

/-!
# Additive equations determine the fixed field

Let `Ω` be an algebraically closed field of characteristic `p` that is algebraic over a subfield
`F`, and let `q` be a power of `p`. Let `σ₁` and `σ₂` be automorphisms of `Ω` over `F` that preserve
valuation rings `V₁` and `V₂` and induce the map `x ↦ x ^ q` on the residue fields. We consider
equations `∑ i, c i * w ^ (p ^ i) = b` with coefficients in `F`. Suppose that every such equation
that has a solution in the fixed field of `σ₁` also has one in the fixed field of `σ₂`. Suppose in
addition that every value of an element of `F` is the `(q - 1)`-th power of such a value. For
`q = 2` this condition is always satisfied. Then there is an automorphism of `Ω` over `F` that maps
the fixed field of `σ₁` into the fixed field of `σ₂` and is compatible with the valuation rings on
these fields (`P0087.exists_algEquiv_apply_eq_of_additive`).

## The proof

Let `B₁` and `B₂` be the fields of all elements that have a period prime to `p` under `σ₁` and `σ₂`.
By `P0087.exists_additive_equation`, every element of `B₁` has a conjugate over `F` in `B₂`. By a
theorem of Isaacs, there is an automorphism of `Ω` over `F` that maps `B₁` into `B₂`. So we may
assume that `B₁` is contained in `B₂`. Then the two fields are equal, and `V₁` and `V₂` agree on
this field `B`. Now `P0087.exists_root_of_isFrobeniusLift` and `P0087.exists_algEquiv_apply_eq` can
be applied to the restrictions of `σ₁` and `σ₂` to `B`. They show that every element that is fixed
by `σ₁` has a conjugate over `F` that is fixed by `σ₂`. By the theorem of Isaacs again, we may
assume that the fixed field of `σ₁` is contained in the one of `σ₂`. Then `σ₁ = σ₂`.
-/

@[expose] public section

open HahnField

namespace P0087

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-! ### Preparations -/

/-- **A consequence of the theorem of Isaacs.** Let `Ω` be normal over `F`, and let `E` and `K` be
fields between `F` and `Ω`. If every element of `E` has a conjugate over `F` in `K`, then some
automorphism of `Ω` over `F` maps `E` into `K`. -/
theorem exists_algEquiv_forall_mem [Normal F Ω] {E K : IntermediateField F Ω}
    (h : ∀ y ∈ E, ∃ z ∈ K, IsConjRoot F y z) : ∃ g : Ω ≃ₐ[F] Ω, ∀ y ∈ E, g y ∈ K := by
  have h1 (x : E) : ∃ y : K, Polynomial.aeval y (minpoly F x) = 0 := by
    obtain ⟨z, hz, hxz⟩ := h x x.2
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    have h2 := hxz.aeval_eq_zero
    rw [← minpoly.algebraMap_eq (algebraMap E Ω).injective x]
    have h3 := Polynomial.aeval_algHom_apply K.val (⟨z, hz⟩ : K) (minpoly F (x : Ω))
    exact h3.symm.trans h2
  obtain ⟨j⟩ := Field.nonempty_algHom_of_exists_root h1
  refine ⟨AlgEquiv.ofBijective (j.liftNormal Ω) (AlgHom.normal_bijective F Ω Ω _), fun y hy => ?_⟩
  have h2 : j.liftNormal Ω (algebraMap E Ω ⟨y, hy⟩) = algebraMap K Ω (j ⟨y, hy⟩) :=
    AlgHom.liftNormal_commutes _ _ _
  change j.liftNormal Ω (algebraMap E Ω ⟨y, hy⟩) ∈ K
  rw [h2]
  exact (j ⟨y, hy⟩).2

/-- The field of all elements that are fixed by `σ`. -/
def fixedPart (σ : Ω ≃ₐ[F] Ω) : IntermediateField F Ω where
  carrier := {x | σ x = x}
  mul_mem' {x y} hx hy := (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
  one_mem' := map_one σ
  add_mem' {x y} hx hy := (map_add σ x y).trans (congrArg₂ (· + ·) hx hy)
  zero_mem' := map_zero σ
  algebraMap_mem' r := σ.commutes r
  inv_mem' x hx := (map_inv₀ σ x).trans (congrArg (·⁻¹) hx)

theorem mem_fixedPart {σ : Ω ≃ₐ[F] Ω} {x : Ω} : x ∈ fixedPart σ ↔ σ x = x := Iff.rfl

/-- The restriction of an automorphism of `Ω` over `F` to a field `B` that it maps into itself. -/
theorem exists_algEquiv_restrict [Algebra.IsAlgebraic F Ω] {B : IntermediateField F Ω}
    {σ : Ω ≃ₐ[F] Ω} (h : ∀ x ∈ B, σ x ∈ B) :
    ∃ s : B ≃ₐ[F] B, ∀ x : B, (s x : Ω) = σ x :=
  ⟨AlgEquiv.ofBijective (((σ : Ω →ₐ[F] Ω).comp B.val).codRestrict B.toSubalgebra fun x => h x x.2)
    (Algebra.IsAlgebraic.algHom_bijective _), fun _ => rfl⟩

/-- The conjugate of an automorphism that preserves `V` and induces `x ↦ x ^ q` on the residue field
has the same property for the image of `V`. -/
theorem isFrobeniusLift_conj {q : ℕ} {V : ValuationSubring Ω} {σ : Ω ≃ₐ[F] Ω}
    (h : IsFrobeniusLift q V (σ : Ω ≃+* Ω)) (g : Ω ≃ₐ[F] Ω) :
    IsFrobeniusLift q (V.comap ((g⁻¹ : Ω ≃ₐ[F] Ω) : Ω →+* Ω))
      ((g * σ * g⁻¹ : Ω ≃ₐ[F] Ω) : Ω ≃+* Ω) :=
  h.comap _ _ fun x => g.symm_apply_apply (σ (g⁻¹ x))

/-! ### The theorem -/

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {p f : ℕ} [Fact p.Prime] [CharP Ω p]
  {V₁ V₂ : ValuationSubring Ω} {σ₁ σ₂ : Ω ≃ₐ[F] Ω}

/-- The first step. If the solvability of additive equations over `F` passes from the fixed field of
`σ₁` to that of `σ₂`, then every element with a period prime to `p` under `σ₁` has a conjugate over
`F` with a period prime to `p` under `σ₂`. -/
theorem exists_isConjRoot_mem_primeToPart (h₁ : IsFrobeniusLift (p ^ f) V₁ (σ₁ : Ω ≃+* Ω))
    (h₂ : IsFrobeniusLift (p ^ f) V₂ (σ₂ : Ω ≃+* Ω))
    (hadd : ∀ (n : ℕ) (c : Fin n → F) (b : F),
      (∃ w, σ₁ w = w ∧ ∑ i, algebraMap F Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap F Ω b) →
        ∃ w, σ₂ w = w ∧ ∑ i, algebraMap F Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap F Ω b)
    {y : Ω} (hy : y ∈ primeToPart p σ₁) : ∃ z ∈ primeToPart p σ₂, IsConjRoot F y z := by
  rcases finite_or_infinite F with hF | hF
  · -- elements of finite fields
    have hyint : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    let E := IntermediateField.adjoin F {y}
    have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hyint
    have : Finite E := Module.finite_of_finite F
    have : Fintype E := Fintype.ofFinite E
    have : CharP E p :=
      (RingHom.charP_iff (algebraMap E Ω) (algebraMap E Ω).injective p).2 inferInstance
    obtain ⟨n, -, hn⟩ := FiniteField.card E p
    have hyn : y ^ p ^ (n : ℕ) = y := by
      have h3 := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ : E)
      rw [hn] at h3
      exact congrArg Subtype.val h3
    obtain ⟨m, hm, hym⟩ := hy
    refine ⟨y, ⟨m, hm, ?_⟩, IsConjRoot.refl⟩
    rw [iterate_apply_eq_pow h₁ n.pos hyn] at hym
    rw [iterate_apply_eq_pow h₂ n.pos hyn, hym]
  · obtain ⟨m, hm, hym⟩ := hy
    obtain ⟨n, c, b, h⟩ := exists_additive_equation (F := F) (p := p) y
    obtain ⟨z, m', hz, hm', hzm⟩ :=
      (h σ₂).1 (hadd n c b ((h σ₁).2 ⟨y, m, IsConjRoot.refl, hm, hym⟩))
    exact ⟨z, ⟨m', hm', hzm⟩, hz⟩

/-- The second step. Let the fields of all elements with a period prime to `p` under `σ₁` and under
`σ₂` be equal. Then every fixed point of `σ₁` is conjugate over `F` to a fixed point of `σ₂`. -/
theorem exists_isConjRoot_apply_eq (hf : 0 < f) (h₁ : IsFrobeniusLift (p ^ f) V₁ (σ₁ : Ω ≃+* Ω))
    (h₂ : IsFrobeniusLift (p ^ f) V₂ (σ₂ : Ω ≃+* Ω)) (hB : primeToPart p σ₁ = primeToPart p σ₂)
    (hroot : ∀ a : F, ∃ b : F, V₂.valuation (algebraMap F Ω a) =
      V₂.valuation (algebraMap F Ω b) ^ (p ^ f - 1)) {y : Ω} (hy : σ₁ y = y) :
    ∃ z, σ₂ z = z ∧ IsConjRoot F y z := by
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  -- the valued field `B` and the restrictions of the two automorphisms
  let B := primeToPart p σ₂
  let V := V₂.comap (algebraMap B Ω)
  have : CharP B p :=
    (RingHom.charP_iff (algebraMap B Ω) (algebraMap B Ω).injective p).2 inferInstance
  have hV : V₁.comap (algebraMap B Ω) = V := ValuationSubring.ext _ _ fun x =>
    ⟨fun hx => mem_valuationSubring_of_primeToPart_le hf h₂ h₁ hB.le (hB.ge x.2) hx,
      fun hx => mem_valuationSubring_of_primeToPart_le hf h₁ h₂ hB.ge x.2 hx⟩
  obtain ⟨s, hs⟩ := exists_algEquiv_restrict (B := B) (σ := σ₁) fun x hx =>
    hB.le (apply_mem_primeToPart (hB.ge hx))
  obtain ⟨t, ht⟩ := exists_algEquiv_restrict (B := B) (σ := σ₂) fun x hx =>
    apply_mem_primeToPart hx
  have hs' : IsFrobeniusLift (p ^ f) V (s : B ≃+* B) := hV ▸ h₁.comap _ _ hs
  have ht' : IsFrobeniusLift (p ^ f) V (t : B ≃+* B) := h₂.comap _ _ ht
  have hper (x : B) : ∃ n, ¬ p ∣ n ∧ t^[n] x = x := by
    obtain ⟨n, hn, hx⟩ := x.2
    have h3 (n : ℕ) : ((t^[n] x : B) : Ω) = σ₂^[n] x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ht, ih]
    exact ⟨n, hn, Subtype.ext ((h3 n).trans hx)⟩
  obtain ⟨e, he, he'⟩ := exists_root_of_isFrobeniusLift hq hs' ht' fun a => by
    obtain ⟨b, hb⟩ := hroot a
    refine ⟨b, ?_⟩
    rw [← map_pow, ← map_pow] at hb ⊢
    exact (V₂.valuation_comap_eq_iff _).2 hb
  have hyB : y ∈ B := hB.le (mem_primeToPart_of_apply_eq hy)
  obtain ⟨g, hg⟩ := exists_algEquiv_apply_eq (p := p) (zero_lt_one.trans hq).ne' hs' ht' he he' hper
    (y := ⟨y, hyB⟩) (Subtype.ext ((hs _).trans hy))
  refine ⟨g ⟨y, hyB⟩, by rw [← ht, hg], ?_⟩
  have h3 := minpoly.algEquiv_eq g (⟨y, hyB⟩ : B)
  rw [← minpoly.algebraMap_eq (algebraMap B Ω).injective,
    ← minpoly.algebraMap_eq (algebraMap B Ω).injective] at h3
  exact h3.symm

/-- **Additive equations determine the fixed field.** Let `Ω` be an algebraically closed field of
characteristic `p` that is algebraic over `F`. Let `σ₁` and `σ₂` be automorphisms of `Ω` over `F`
that preserve the valuation rings `V₁` and `V₂` and induce the map `x ↦ x ^ q` on the residue
fields, where `q = p ^ f`. Suppose that every equation `∑ i, c i * w ^ (p ^ i) = b` with
coefficients in `F` that has a solution in the fixed field of `σ₁` also has one in the fixed field
of `σ₂`. Suppose that every value of an element of `F` is the `(q - 1)`-th power of such a value.
Then there is an automorphism `g` of `Ω` over `F` that maps the fixed field of `σ₁` into that of
`σ₂` such that `g x ∈ V₂` if and only if `x ∈ V₁`, for all `x` in the fixed field of `σ₁`. -/
theorem exists_algEquiv_apply_eq_of_additive (hf : 0 < f)
    (h₁ : IsFrobeniusLift (p ^ f) V₁ (σ₁ : Ω ≃+* Ω))
    (h₂ : IsFrobeniusLift (p ^ f) V₂ (σ₂ : Ω ≃+* Ω))
    (hadd : ∀ (n : ℕ) (c : Fin n → F) (b : F),
      (∃ w, σ₁ w = w ∧ ∑ i, algebraMap F Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap F Ω b) →
        ∃ w, σ₂ w = w ∧ ∑ i, algebraMap F Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap F Ω b)
    (hroot : ∀ a : F, ∃ b : F, V₂.valuation (algebraMap F Ω a) =
      V₂.valuation (algebraMap F Ω b) ^ (p ^ f - 1)) :
    ∃ g : Ω ≃ₐ[F] Ω, (∀ x, σ₁ x = x → σ₂ (g x) = g x) ∧
      ∀ x, σ₁ x = x → (g x ∈ V₂ ↔ x ∈ V₁) := by
  have : Normal F Ω := normal_iff.2 fun y =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic y).isIntegral, IsAlgClosed.splits _⟩
  -- after a conjugation, the fields of all elements with a period prime to `p` are equal
  obtain ⟨g₁, hg₁⟩ := exists_algEquiv_forall_mem (E := primeToPart p σ₁) (K := primeToPart p σ₂)
    fun y hy => exists_isConjRoot_mem_primeToPart h₁ h₂ hadd hy
  have h₁' := isFrobeniusLift_conj h₁ g₁
  set τ : Ω ≃ₐ[F] Ω := g₁ * σ₁ * g₁⁻¹ with hτ
  have hle : primeToPart p τ ≤ primeToPart p σ₂ := fun x hx => by
    have h3 : g₁ (g₁⁻¹ x) = x := g₁.apply_symm_apply x
    rw [← h3] at hx ⊢
    exact hg₁ _ (apply_mem_primeToPart_conj_iff.1 hx)
  have hB := le_antisymm hle (primeToPart_le_of_le hf h₁' h₂ hle)
  -- after a second conjugation, the automorphisms are equal
  obtain ⟨g₂, hg₂⟩ := exists_algEquiv_forall_mem (E := fixedPart τ) (K := fixedPart σ₂)
    fun y hy => exists_isConjRoot_apply_eq hf h₁' h₂ hB hroot hy
  have h₁'' := isFrobeniusLift_conj h₁' g₂
  have hconst {V : ValuationSubring Ω} {σ : Ω ≃ₐ[F] Ω}
      (h : IsFrobeniusLift (p ^ f) V (σ : Ω ≃+* Ω)) (n : ℕ) (ζ : Ω) (hn : 0 < n)
      (hζ : ζ ^ p ^ n = ζ) : (σ : Ω ≃+* Ω) ζ = ζ ^ p ^ f := h.apply_eq_pow hn hζ
  have heq : ((g₂ * τ * g₂⁻¹ : Ω ≃ₐ[F] Ω) : Ω ≃+* Ω) = (σ₂ : Ω ≃+* Ω) := by
    refine ringEquiv_eq_of_fixed (p := p) hf (fun x => ?_) (fun x hx => ?_) (hconst h₁'')
      (hconst h₂)
    · exact exists_iterate_eq_of_isAlgebraic (K := F) _ (fun a => AlgEquiv.commutes _ a)
        (Algebra.IsAlgebraic.isAlgebraic x)
    · have h3 : g₂ (g₂⁻¹ x) = x := g₂.apply_symm_apply x
      have h4 : τ (g₂⁻¹ x) = g₂⁻¹ x := by
        refine g₂.injective ?_
        rw [h3]
        exact hx
      have h5 := hg₂ _ h4
      rw [h3] at h5
      exact h5
  rw [heq] at h₁''
  refine ⟨g₂ * g₁, fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have h3 : g₁⁻¹ (g₁ x) = x := g₁.symm_apply_apply x
    have h4 : τ (g₁ x) = g₁ x := by
      rw [hτ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h3, hx]
    have h5 : σ₂ (g₂ (g₁ x)) = g₂ (g₁ x) := hg₂ _ h4
  · exact h5
  · have h6 := mem_primeToPart_of_apply_eq (p := p) h5
    have h7 : g₂ (g₁ x) ∈ V₂ ↔ g₂ (g₁ x) ∈
        (V₁.comap ((g₁⁻¹ : Ω ≃ₐ[F] Ω) : Ω →+* Ω)).comap ((g₂⁻¹ : Ω ≃ₐ[F] Ω) : Ω →+* Ω) :=
      ⟨mem_valuationSubring_of_primeToPart_le hf h₁'' h₂ le_rfl h6,
        mem_valuationSubring_of_primeToPart_le hf h₂ h₁'' le_rfl h6⟩
    rw [AlgEquiv.mul_apply, h7, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    have h8 : g₂⁻¹ (g₂ (g₁ x)) = g₁ x := g₂.symm_apply_apply _
    change g₁⁻¹ (g₂⁻¹ (g₂ (g₁ x))) ∈ V₁ ↔ _
    rw [h8, h3]

end P0087
