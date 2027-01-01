module

public import Formalized.Common.HahnField.Defs
public import Formalized.Common.HahnField.FrobeniusLift
public import Formalized.Common.ValuedFieldEmbedding
import Formalized.Common.ExistentialFormula
import Formalized.Common.HahnField.ModelComplete
import Formalized.Common.HahnField.Models
import Formalized.Common.HahnField.RelClosed
import Formalized.P0087.Elimination.Conjugate
import Formalized.P0087.Elimination.Pullback
import Formalized.P0087.Elimination.Separation
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Elimination down to additive conditions over a ring of functions

Let `q` be a power of a prime `p`, and let `K = 𝔽_q((t^ℚ))`. Let `X` be a set, and let `𝓡` be a
ring of functions from `X` to `K` with the following two properties.

* The ring contains the constant functions with values in `𝔽_q`.
* For every `h` in `𝓡` there is a function `r` in `𝓡` such that `h(x)` is the product of
  `r(x) ^ (q - 1)` and an element of `𝔽_q` that is not zero, for all `x` in `X`. For `q = 2` we can
  take `r = h`.

An *additive condition over* `𝓡` is a condition `∃ w, ∑ i, c_i(x) w ^ (p ^ i) = g(x)` on the
elements `x` of `X`, where the functions `c_i` and `g` lie in `𝓡`. We prove that every formula of
the language of valued fields, with functions from `𝓡` in the place of its free variables, is
equivalent to a finite disjunction of finite conjunctions of additive conditions over `𝓡`
(`P0087.exists_finset_condSet`).

## The proof

By the criterion with ultrafilters (`exists_finset_finset_forall_mem_iff`) we have to show the
following. Let `D₁` and `D₂` be ultrafilters on `X` such that every additive condition that holds
for almost all `x` with respect to `D₁` also holds for almost all `x` with respect to `D₂`. Then the
same is true for every formula (`P0087.eventually_realize_of_forall`).

Let `k` be an algebraic closure of `𝔽_q`. The field `A = k((t^ℚ))` is algebraically closed, and `K`
is the fixed field of the automorphism that raises all coefficients to the power `q`. We take the
ultrapowers of `A` with respect to `D₁` and `D₂`. A function in `𝓡` is zero almost everywhere with
respect to `D₁` if and only if this holds with respect to `D₂`. So both ultrapowers contain the
field `L` of quotients of functions in `𝓡`, and its algebraic closure `Ω`. The two automorphisms
restrict to automorphisms of `Ω` over `L`. By `P0087.exists_algEquiv_apply_eq_of_additive`, there is
an automorphism of `Ω` over `L` that maps the fixed field of the first one into the fixed field of
the second one, and it is compatible with the valuation rings.

Since the theory of `K` is model complete, every formula is equivalent in `K` to a formula `∃ z, θ`
with a quantifier-free formula `θ`. The elements `z` can be chosen in the fixed field in `Ω`, if the
valuation is not trivial there. If it is trivial, then the values of the given functions lie in
`𝔽_q` almost everywhere.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti HahnField Filter
open scoped HahnSeries

universe u v

namespace P0087

/-! ### The field of Hahn series as a fixed field -/

/-- The valued field `K = F((t^ℚ))`, where `F` has `q` elements, is the fixed field of an
automorphism `σ` of an algebraically closed valued field that induces the map `x ↦ x ^ q` on the
residue field. -/
theorem exists_isFrobeniusLift_hahnSeries (F : Type u) [Field F] [Finite F] {p f : ℕ}
    [Fact p.Prime] [CharP F p] (hq : Nat.card F = p ^ f) :
    ∃ (A : Type u) (_ : Field A) (_ : IsAlgClosed A) (_ : CharP A p) (V : ValuationSubring A)
      (σ : A ≃+* A) (ι : F⟦ℚ⟧ →+* A), IsFrobeniusLift (p ^ f) V σ ∧ V.comap ι = hahnRing F ∧
        (∀ x, σ (ι x) = ι x) ∧ ∀ y, σ y = y → ∃ x, ι x = y := by
  have : Fintype F := Fintype.ofFinite F
  let k := AlgebraicClosure F
  have : CharP k p := charP_of_injective_algebraMap (algebraMap F k).injective p
  let φ : k ≃+* k := (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv
  have hφ (c : k) : φ c = c ^ p ^ f := by
    rw [← hq, Nat.card_eq_fintype_card]
    rfl
  have hφF (c : k) : φ c = c ↔ ∃ a, algebraMap F k a = c := by
    rw [hφ, ← hq]
    exact FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap c
  refine ⟨k⟦ℚ⟧, inferInstance, inferInstance, charP_of_injective_ringHom HahnSeries.C_injective p,
    hahnRing k, HahnSeries.mapRingEquiv φ, HahnSeries.mapRingHom (algebraMap F k),
    isFrobeniusLift_mapRingEquiv hφ, ValuationSubring.ext _ _ fun x =>
      mapRingHom_mem_hahnRing_iff (algebraMap F k) x, fun x => ?_, fun y hy =>
      exists_mapRingHom_eq_of_apply_eq (fun c => (hφF c).1) hy⟩
  refine HahnSeries.ext (funext fun n => ?_)
  rw [HahnSeries.mapRingEquiv_apply, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom]
  exact (hφF _).2 ⟨_, rfl⟩

/-! ### Ultrapowers -/

/-- **Łoś's theorem for valued fields.** A formula is true in an ultrapower of a valued field if and
only if it is true almost everywhere. -/
theorem realize_germ_iff {A : Type*} [Field A] (V : ValuationSubring A) {X : Type*}
    (D : Ultrafilter X) {β : Type*} (θ : valLang.Formula β) (u : β → X → A) :
    (V.germ D).Realize θ (fun i => (u i : (D : Filter X).Germ A)) ↔
      ∀ᶠ x in D, V.Realize θ fun i => u i x := by
  unfold ValuationSubring.Realize
  rw [valStructure_germ]
  let := V.valStructure
  exact Ultraproduct.realize_formula_cast (M := fun _ => A) (u := D) θ u

section Germ

variable {K A X : Type*} [Field K] [Field A] (ι : K →+* A)

/-- The homomorphism that maps a function `h` from `X` to `K` to the element of the ultrapower of
`A` that is given by the function `ι ∘ h`. -/
def germHom (l : Filter X) : (X → K) →+* l.Germ A :=
  (Filter.Germ.coeRingHom l).comp (ι.compLeft X)

theorem germHom_apply (l : Filter X) (h : X → K) :
    germHom ι l h = ((fun x => ι (h x) : X → A) : l.Germ A) := rfl

variable {ι}

theorem germHom_eq_iff {l : Filter X} {h h' : X → K} :
    germHom ι l h = germHom ι l h' ↔ ∀ᶠ x in l, h x = h' x := by
  rw [germHom_apply, germHom_apply, Filter.Germ.coe_eq]
  exact eventually_congr (.of_forall fun x => ι.injective.eq_iff)

theorem mapGerm_germHom {σ : A ≃+* A} (hι : ∀ x, σ (ι x) = ι x) (l : Filter X) (h : X → K) :
    σ.mapGerm l (germHom ι l h) = germHom ι l h := by
  rw [germHom_apply, RingEquiv.mapGerm_coe]
  simp only [hι]

/-- The fixed points of an ultrapower of an automorphism are given by functions with values in the
fixed field. -/
theorem exists_germHom_eq {σ : A ≃+* A} (hι : ∀ y, σ y = y → ∃ x, ι x = y) {D : Ultrafilter X}
    {y : (D : Filter X).Germ A} (hy : σ.mapGerm (D : Filter X) y = y) :
    ∃ w : X → K, germHom ι (D : Filter X) w = y := by
  revert hy
  refine y.inductionOn fun u hu => ?_
  rw [RingEquiv.mapGerm_coe] at hu
  have h : ∀ᶠ x in (D : Filter X), ∃ k, ι k = u x :=
    (Filter.Germ.coe_eq.1 hu).mono fun x hx => hι _ hx
  obtain ⟨w, hw⟩ := h.choice
  exact ⟨w, Filter.Germ.coe_eq.2 hw⟩

end Germ

/-! ### Additive conditions -/

/-- The set of all `x` for which the additive condition `∃ w, ∑ i, c i x * w ^ (p ^ i) = g x`
holds. -/
def condSet {K X : Type*} [Field K] (p : ℕ) {n : ℕ} (c : Fin n → X → K) (g : X → K) : Set X :=
  {x | ∃ w : K, ∑ i, c i x * w ^ p ^ (i : ℕ) = g x}

/-- An additive condition holds almost everywhere if and only if the corresponding equation has a
solution in the ultrapower that is fixed by the automorphism. -/
theorem condSet_mem_iff {K A X : Type*} [Field K] [Field A] {ι : K →+* A} {σ : A ≃+* A}
    (hι : ∀ x, σ (ι x) = ι x) (hι' : ∀ y, σ y = y → ∃ x, ι x = y) {D : Ultrafilter X} {p n : ℕ}
    (c : Fin n → X → K) (g : X → K) :
    condSet p c g ∈ D ↔ ∃ a : (D : Filter X).Germ A, σ.mapGerm (D : Filter X) a = a ∧
      ∑ i, germHom ι D (c i) * a ^ p ^ (i : ℕ) = germHom ι D g := by
  have key (w : X → K) : ∑ i, germHom ι D (c i) * germHom ι D w ^ p ^ (i : ℕ) = germHom ι D g ↔
      ∀ᶠ x in D, ∑ i, c i x * w x ^ p ^ (i : ℕ) = g x := by
    simp only [← map_pow, ← map_mul, ← map_sum]
    rw [germHom_eq_iff]
    exact eventually_congr (.of_forall fun x => by simp)
  constructor
  · intro h
    have h1 : ∀ᶠ x in (D : Filter X), ∃ w : K, ∑ i, c i x * w ^ p ^ (i : ℕ) = g x := h
    obtain ⟨w, hw⟩ := h1.choice
    exact ⟨_, mapGerm_germHom hι _ w, (key w).2 hw⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨w, rfl⟩ := exists_germHom_eq hι' ha
    exact ((key w).1 h).mono fun x hx => ⟨w x, hx⟩

/-- Let `ψ` be an embedding of an algebraically closed extension `Ω` of `L` into a field `A`, and
let the automorphism `τ` of `A` restrict to the automorphism `σ` of `Ω`. An additive equation over
`L` has a solution in `A` that is fixed by `τ` if and only if it has a solution in `Ω` that is fixed
by `σ`. -/
theorem exists_fixed_solution_iff {L Ω A : Type*} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Field A] {σ : Ω ≃ₐ[L] Ω} {τ : A ≃+* A} {ψ : Ω →+* A} (hψ : ∀ x, ψ (σ x) = τ (ψ x)) {p : ℕ}
    (hp : 1 < p) {n : ℕ} (c : Fin n → L) (b : L) :
    (∃ w, σ w = w ∧ ∑ i, algebraMap L Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap L Ω b) ↔
      ∃ a, τ a = a ∧
        ∑ i, ψ (algebraMap L Ω (c i)) * a ^ p ^ (i : ℕ) = ψ (algebraMap L Ω b) := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨ψ w, by rw [← hψ, hw], ?_⟩
    rw [← h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
  · rintro ⟨a, ha, h⟩
    by_cases hc : ∀ i, c i = 0
    · refine ⟨0, map_zero σ, ψ.injective ?_⟩
      rw [← h]
      simp [hc]
    · push Not at hc
      obtain ⟨j, hj⟩ := hc
      -- a nonzero polynomial over `Ω` with the zero `a`
      let P : Polynomial Ω := ∑ i : Fin n, Polynomial.C (algebraMap L Ω (c i)) *
        Polynomial.X ^ p ^ (i : ℕ) - Polynomial.C (algebraMap L Ω b)
      have hP : P ≠ 0 := fun h0 => by
        have h1 := congrArg (fun Q : Polynomial Ω => Q.coeff (p ^ (j : ℕ))) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h1
        rw [Finset.sum_eq_single j (fun i _ hij => by
          rw [ite_eq_right fun h2 => hij (Fin.ext (Nat.pow_right_injective hp h2)).symm, mul_zero])
          fun h2 => absurd (Finset.mem_univ j) h2, ite_eq_left rfl, mul_one,
          Polynomial.coeff_C, ite_eq_right (pow_ne_zero _ (zero_lt_one.trans hp).ne'),
          sub_zero] at h1
        exact hj ((algebraMap L Ω).injective (h1.trans (map_zero _).symm))
      obtain ⟨w, rfl⟩ := exists_apply_eq_of_eval_map_eq_zero ψ hP (a := a) (by
        simp only [P, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [h, sub_self])
      refine ⟨w, ψ.injective (by rw [hψ, ha]), ψ.injective ?_⟩
      rw [← h, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]

/-- Finitely many quotients have a common denominator. -/
theorem exists_forall_mul_eq {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
    (hL : ∀ a, ∃ r s, π s ≠ 0 ∧ a = π r / π s) {S : Set L} (hS : S.Finite) :
    ∃ u, π u ≠ 0 ∧ ∀ a ∈ S, ∃ r, π u * a = π r := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨r, s, hs, rfl⟩ := hL a
    refine ⟨u * s, by rw [map_mul]; exact mul_ne_zero hu hs, ?_⟩
    rintro x (rfl | hx)
    · exact ⟨u * r, by rw [map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ hs]⟩
    · obtain ⟨r', hr'⟩ := h x hx
      exact ⟨r' * s, by rw [map_mul, map_mul, ← hr']; ring⟩

/-! ### The transfer of formulas -/

/-- **Transfer of existential formulas.** Let `K` be a valued field that is the fixed field of an
automorphism `σ` of an algebraically closed valued field `A` that induces the map `x ↦ x ^ q` on the
residue field, where `q = p ^ f`. Let `𝓡` be a ring of functions from `X` to `K` that contains the
constants `a` with `a ^ q = a`, and let every function in `𝓡` be the product of the `(q - 1)`-th
power of a function in `𝓡` and a function with values in the set of `(q - 1)`-th roots of unity.
Let `D₁` and `D₂` be ultrafilters on `X` such that every additive condition over `𝓡` that holds
almost everywhere with respect to `D₁` also holds almost everywhere with respect to `D₂`. Then the
same is true for all formulas `∃ z, θ(y(x), z)` with a quantifier-free formula `θ` of the language
of valued fields and a tuple `y` of functions in `𝓡`. -/
theorem eventually_exists_realize_of_forall {K : Type u} [Field K] {W : ValuationSubring K}
    {A : Type u} [Field A] [IsAlgClosed A] {p f : ℕ} [Fact p.Prime] [CharP A p]
    {V : ValuationSubring A} {σ : A ≃+* A} {ι : K →+* A} (hf : 0 < f)
    (hσ : IsFrobeniusLift (p ^ f) V σ) (hV : V.comap ι = W) (hι : ∀ x, σ (ι x) = ι x)
    (hι' : ∀ y, σ y = y → ∃ x, ι x = y) {X : Type v} {𝓡 : Subring (X → K)}
    (hconst : ∀ a : K, a ^ p ^ f = a → (fun _ => a) ∈ 𝓡)
    (hroot : ∀ h ∈ 𝓡, ∃ r ∈ 𝓡, ∀ x, ∃ c : K, c ^ (p ^ f - 1) = 1 ∧ h x = c * r x ^ (p ^ f - 1))
    {D₁ D₂ : Ultrafilter X} (hD : ∀ (n : ℕ) (c : Fin n → 𝓡) (g : 𝓡),
      condSet p (fun i => (c i : X → K)) g ∈ D₁ → condSet p (fun i => (c i : X → K)) g ∈ D₂)
    {α : Type*} [Finite α] {m : ℕ} {θ : valLang.Formula (α ⊕ Fin m)} (hθ : θ.IsQF) (y : α → 𝓡)
    (h : ∀ᶠ x in (D₁ : Filter X), ∃ z : Fin m → K,
      W.Realize θ (Sum.elim (fun i => (y i : X → K) x) z)) :
    ∀ᶠ x in (D₂ : Filter X), ∃ z : Fin m → K,
      W.Realize θ (Sum.elim (fun i => (y i : X → K) x) z) := by
  classical
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp.one_lt
  -- a function in `𝓡` is zero almost everywhere for `D₁` if and only if this holds for `D₂`
  let ε (D : Ultrafilter X) : 𝓡 →+* (D : Filter X).Germ A := (germHom ι D).comp 𝓡.subtype
  have hε0 (D : Ultrafilter X) (r : 𝓡) : ε D r = 0 ↔ ∀ᶠ x in (D : Filter X), (r : X → K) x = 0 := by
    change germHom ι D (r : X → K) = 0 ↔ _
    rw [← map_zero (germHom ι (D : Filter X)), germHom_eq_iff]
    rfl
  have hker (r : 𝓡) : ε D₁ r = 0 ↔ ε D₂ r = 0 := by
    constructor
    · intro hr
      have h1 := hD 0 Fin.elim0 r
        (((hε0 D₁ r).1 hr).mono fun x hx => ⟨0, by simp [hx]⟩)
      refine (hε0 D₂ r).2 (Filter.Eventually.mono h1 fun x hx => ?_)
      obtain ⟨w, hw⟩ := hx
      simpa using hw.symm
    · contrapose
      intro hr h3
      have h1 : ∀ᶠ x in (D₁ : Filter X), (r : X → K) x ≠ 0 :=
        Ultrafilter.eventually_not.2 ((hε0 D₁ r).not.1 hr)
      have h2 := hD 1 (fun _ => r) 1 (h1.mono fun x hx => ⟨((r : X → K) x)⁻¹, by simp [hx]⟩)
      obtain ⟨x, hx, w, hw⟩ := (((hε0 D₂ r).1 h3).and h2).exists
      simp [hx] at hw
  -- so both ultrapowers contain the field `L` of quotients, and its algebraic closure `Ω`
  obtain ⟨L, _, π, l₁, l₂, hl₁, hl₂, hL⟩ :=
    exists_field_of_forall_eq_zero_iff (ε D₁) (ε D₂) hker
  let Ω := AlgebraicClosure L
  have hext {B : Type (max u v)} [Field B] [IsAlgClosed B] (l : L →+* B) :
      ∃ ψ : Ω →+* B, ∀ a, ψ (algebraMap L Ω a) = l a := by
    let := l.toAlgebra
    exact ⟨(IsAlgClosed.lift : Ω →ₐ[L] B).toRingHom, fun a => AlgHom.commutes _ a⟩
  obtain ⟨ψ₁, hψ₁⟩ := hext l₁
  obtain ⟨ψ₂, hψ₂⟩ := hext l₂
  have hπ₁ (r : 𝓡) : ψ₁ (algebraMap L Ω (π r)) = germHom ι (D₁ : Filter X) (r : X → K) := by
    rw [hψ₁, hl₁]; rfl
  have hπ₂ (r : 𝓡) : ψ₂ (algebraMap L Ω (π r)) = germHom ι (D₂ : Filter X) (r : X → K) := by
    rw [hψ₂, hl₂]; rfl
  have : CharP Ω p := (RingHom.charP_iff ψ₁ ψ₁.injective p).2 inferInstance
  -- the two automorphisms of `Ω`
  have hfix {D : Ultrafilter X} {ψ : Ω →+* (D : Filter X).Germ A}
      (hπ : ∀ r : 𝓡, ψ (algebraMap L Ω (π r)) = germHom ι (D : Filter X) (r : X → K)) (a : L) :
      σ.mapGerm (D : Filter X) (ψ (algebraMap L Ω a)) = ψ (algebraMap L Ω a) := by
    obtain ⟨r, s, -, rfl⟩ := hL a
    rw [map_div₀ (algebraMap L Ω), map_div₀ ψ, map_div₀, hπ, hπ, mapGerm_germHom hι,
      mapGerm_germHom hι]
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_algEquiv_apply_eq_apply (hσ.germ D₁) ψ₁ (hfix hπ₁)
  obtain ⟨σ₂, hσ₂, hσ₂'⟩ := exists_algEquiv_apply_eq_apply (hσ.germ D₂) ψ₂ (hfix hπ₂)
  -- additive equations over `L` are additive conditions over `𝓡`
  have hcond {D : Ultrafilter X} {ψ : Ω →+* (D : Filter X).Germ A}
      (hπ : ∀ r : 𝓡, ψ (algebraMap L Ω (π r)) = germHom ι (D : Filter X) (r : X → K))
      {τ : Ω ≃ₐ[L] Ω} (hτ : ∀ x, ψ (τ x) = σ.mapGerm (D : Filter X) (ψ x)) {n : ℕ} {c : Fin n → L}
      {b : L} {u : 𝓡} (hu : π u ≠ 0) {C : Fin n → 𝓡} (hC : ∀ i, π u * c i = π (C i)) {G : 𝓡}
      (hG : π u * b = π G) :
      (∃ w, τ w = w ∧ ∑ i, algebraMap L Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap L Ω b) ↔
        condSet p (fun i => (C i : X → K)) G ∈ D := by
    rw [exists_fixed_solution_iff hτ hp.one_lt c b, condSet_mem_iff hι hι']
    refine exists_congr fun a => and_congr_right fun _ => ?_
    have hu' : ψ (algebraMap L Ω (π u)) ≠ 0 := by
      rwa [Ne, map_eq_zero, map_eq_zero]
    have hsum : ∑ i, ψ (algebraMap L Ω (π u)) *
        (ψ (algebraMap L Ω (c i)) * a ^ p ^ (i : ℕ)) =
          ∑ i, germHom ι (D : Filter X) (C i : X → K) * a ^ p ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul, ← map_mul, hC, hπ]
    rw [← mul_right_inj' hu', Finset.mul_sum, hsum, ← map_mul, ← map_mul, hG, hπ]
  have hadd (n : ℕ) (c : Fin n → L) (b : L)
      (hw : ∃ w, σ₁ w = w ∧ ∑ i, algebraMap L Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap L Ω b) :
      ∃ w, σ₂ w = w ∧ ∑ i, algebraMap L Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap L Ω b := by
    obtain ⟨u, hu, hu'⟩ := exists_forall_mul_eq hL (S := insert b (Set.range c)) (Set.toFinite _)
    choose C hC using fun i => hu' (c i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    obtain ⟨G, hG⟩ := hu' b (Set.mem_insert _ _)
    exact (hcond hπ₂ hσ₂ hu hC hG).2 (hD n C G ((hcond hπ₁ hσ₁ hu hC hG).1 hw))
  -- the values of the elements of `L`
  have hroot' (a : L) : ∃ b : L, ((V.germ D₂).comap ψ₂).valuation (algebraMap L Ω a) =
      ((V.germ D₂).comap ψ₂).valuation (algebraMap L Ω b) ^ (p ^ f - 1) := by
    have h1 (r : 𝓡) : ∃ r' : 𝓡, (V.germ D₂).valuation (germHom ι (D₂ : Filter X) r) =
        (V.germ D₂).valuation (germHom ι (D₂ : Filter X) r') ^ (p ^ f - 1) := by
      obtain ⟨r', hr', h2⟩ := hroot r r.2
      choose c hc hrc using h2
      refine ⟨⟨r', hr'⟩, ?_⟩
      have h3 : germHom ι (D₂ : Filter X) (r : X → K) =
          germHom ι (D₂ : Filter X) c * germHom ι (D₂ : Filter X) r' ^ (p ^ f - 1) := by
        rw [← map_pow, ← map_mul]
        exact congrArg _ (funext hrc)
      have h4 : germHom ι (D₂ : Filter X) c ^ (p ^ f - 1) = 1 := by
        rw [← map_pow, show c ^ (p ^ f - 1) = 1 from funext hc, map_one]
      have h5 : (V.germ D₂).valuation (germHom ι (D₂ : Filter X) c) = 1 := by
        refine valuation_eq_one_of_pow_eq _ hq ?_ fun h0 => ?_
        · rw [← Nat.sub_add_cancel hq.le, pow_succ, h4, one_mul]
        · rw [h0, zero_pow (by omega)] at h4
          exact zero_ne_one h4
      rw [h3, map_mul, h5, one_mul, map_pow]
    obtain ⟨r, s, -, rfl⟩ := hL a
    obtain ⟨r', hr'⟩ := h1 r
    obtain ⟨s', hs'⟩ := h1 s
    refine ⟨π r' / π s', ?_⟩
    rw [← map_pow, ValuationSubring.valuation_comap_eq_iff]
    simp only [map_div₀, map_pow, hπ₂, hr', hs', div_pow]
  -- the fixed fields in `Ω` are isomorphic as valued fields over `L`
  obtain ⟨g, hg, hgV⟩ := exists_algEquiv_apply_eq_of_additive hf hσ₁' hσ₂' hadd hroot'
  have hmem (a : L) : algebraMap L Ω a ∈ fixedPart σ₁ := σ₁.commutes a
  by_cases htriv : ∃ x ∈ fixedPart σ₁, ψ₁ x ∉ V.germ D₁
  · -- if the valuation is not trivial, we find `z` in the fixed field of `σ₁`
    let K₁ := fixedPart σ₁
    let : Algebra K₁ ((D₁ : Filter X).Germ A) := (ψ₁.comp (algebraMap K₁ Ω)).toAlgebra
    have hK₁ : IsRelClosed K₁ (V.germ D₁) (σ.mapGerm (D₁ : Filter X)) := by
      refine ⟨fun x => ?_, fun a ha hσa => ?_, ?_⟩
      · change σ.mapGerm _ (ψ₁ x) = ψ₁ x
        rw [← hσ₁, x.2]
      · obtain ⟨P, hP, hPa⟩ := ha
        obtain ⟨x, rfl⟩ := exists_apply_eq_of_eval_map_eq_zero ψ₁ (P := P.map (algebraMap K₁ Ω))
          (Polynomial.map_ne_zero hP) (a := a) (by
            rw [Polynomial.map_map, Polynomial.eval_map]
            exact hPa)
        exact ⟨⟨x, ψ₁.injective ((hσ₁ x).trans hσa)⟩, rfl⟩
      · obtain ⟨x, hx, hx'⟩ := htriv
        exact ⟨⟨x, hx⟩, hx'⟩
    obtain ⟨z, hz⟩ := h.choice
    have h1 : (V.germ D₁).Realize θ (Sum.elim (fun i => germHom ι (D₁ : Filter X) (y i : X → K))
        fun j => germHom ι (D₁ : Filter X) fun x => z x j) := by
      have h2 := (realize_germ_iff V D₁ θ
        (Sum.elim (fun i x => ι ((y i : X → K) x)) fun j x => ι (z x j))).2 (by
          filter_upwards [hz] with x hx
          rw [← hV, V.realize_comap_iff ι hθ] at hx
          convert hx using 1
          ext (i | j) <;> rfl)
      convert h2 using 1
      ext (i | j) <;> rfl
    obtain ⟨e', he'⟩ := hK₁.exists_realize hf (hσ.germ D₁)
      (e := fun j : Fin m => germHom ι (D₁ : Filter X) fun x => z x j)
      (fun j => mapGerm_germHom hι _ _) (J := Unit) (θ := fun _ => θ) (fun _ => hθ)
      (fun _ => Sum.map (fun i => (⟨algebraMap L Ω (π (y i)), hmem _⟩ : K₁)) id) (fun _ => by
        convert h1 using 1
        ext (i | j)
        · exact hπ₁ (y i)
        · rfl)
    have h2 := he' ()
    -- we move `z` into the other ultrapower
    let j₂ : K₁ →+* (D₂ : Filter X).Germ A := (ψ₂.comp (g : Ω →+* Ω)).comp (algebraMap K₁ Ω)
    have hj₂ : (V.germ D₂).comap j₂ = (V.germ D₁).comap (algebraMap K₁ _) :=
      ValuationSubring.ext _ _ fun x => hgV x x.2
    rw [← hj₂, (V.germ D₂).realize_comap_iff j₂ hθ] at h2
    have h3 (j : Fin m) : ∃ w : X → K, germHom ι (D₂ : Filter X) w = j₂ (e' j) :=
      exists_germHom_eq hι' (by
        change σ.mapGerm _ (ψ₂ (g (e' j))) = ψ₂ (g (e' j))
        rw [← hσ₂, hg _ (e' j).2])
    choose w hw using h3
    have h4 := (realize_germ_iff V D₂ θ
      (Sum.elim (fun i x => ι ((y i : X → K) x)) fun j x => ι (w j x))).1 (by
        convert h2 using 1
        ext (i | j)
        · change germHom ι (D₂ : Filter X) (y i : X → K) = ψ₂ (g (algebraMap L Ω (π (y i))))
          rw [AlgEquiv.commutes, hπ₂]
        · exact hw j)
    filter_upwards [h4] with x hx
    refine ⟨fun j => w j x, ?_⟩
    rw [← hV, V.realize_comap_iff ι hθ]
    convert hx using 1
    ext (i | j) <;> rfl
  · -- if the valuation is trivial, then the functions in `𝓡` have values in the finite field
    push Not at htriv
    have h1 (r : 𝓡) : ∀ᶠ x in (D₁ : Filter X), (r : X → K) x ^ p ^ f = (r : X → K) x := by
      have h2 : algebraMap L Ω (π r) ^ p ^ f = algebraMap L Ω (π r) := by
        by_contra hne
        have h3 := hσ₁'.lt_one (algebraMap L Ω (π r)) (htriv _ (hmem _))
        rw [show (σ₁ : Ω ≃+* Ω) (algebraMap L Ω (π r)) = algebraMap L Ω (π r) from
          σ₁.commutes _] at h3
        have h4 : ((V.germ D₁).comap ψ₁).valuation
            (algebraMap L Ω (π r) - algebraMap L Ω (π r) ^ p ^ f)⁻¹ ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2
            (htriv _ (inv_mem (sub_mem (hmem _) (pow_mem (hmem _) _))))
        rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2
          (sub_ne_zero.2 (Ne.symm hne))))] at h4
        exact h4.not_gt h3
      have h3 := congrArg ψ₁ h2
      rw [map_pow, hπ₁, ← map_pow, germHom_eq_iff] at h3
      exact h3
    have hfin : {a : K | a ^ p ^ f = a}.Finite := by
      refine ((Polynomial.X ^ p ^ f - Polynomial.X : Polynomial K).rootSet_finite K).subset
        fun a ha => ?_
      rw [Polynomial.mem_rootSet]
      refine ⟨Polynomial.X_pow_sub_X_ne_zero hq, ?_⟩
      have ha' : a ^ p ^ f = a := ha
      simp [ha']
    have h2 (i : α) : ∃ a : K, a ^ p ^ f = a ∧ ∀ᶠ x in (D₁ : Filter X), (y i : X → K) x = a := by
      have h3 : ∀ᶠ x in (D₁ : Filter X), ∃ a ∈ {a : K | a ^ p ^ f = a}, (y i : X → K) x = a :=
        (h1 (y i)).mono fun x hx => ⟨_, hx, rfl⟩
      obtain ⟨a, ha, h4⟩ := (Ultrafilter.eventually_exists_mem_iff hfin).1 h3
      exact ⟨a, ha, h4⟩
    choose a ha hya using h2
    have h3 : ∀ᶠ x in (D₂ : Filter X), ∀ i, (y i : X → K) x = a i := eventually_all.2 fun i => by
      have h4 := hD 0 Fin.elim0 (y i - ⟨fun _ => a i, hconst _ (ha i)⟩)
        ((hya i).mono fun x hx => ⟨0, by simp [hx]⟩)
      refine Filter.Eventually.mono h4 fun x hx => ?_
      obtain ⟨w, hw⟩ := hx
      have h5 : (0 : K) = (y i : X → K) x - a i := by simpa using hw
      exact (sub_eq_zero.1 h5.symm)
    obtain ⟨x₁, hx₁, z, hz⟩ := ((eventually_all.2 hya).and h).exists
    filter_upwards [h3] with x hx
    refine ⟨z, ?_⟩
    rwa [show (fun i => (y i : X → K) x) = fun i => (y i : X → K) x₁ from
      funext fun i => (hx i).trans (hx₁ i).symm]

/-! ### The general theorem -/

/-- **Elimination down to additive conditions over a ring of functions.** Let `F` be a finite field
with `q` elements and characteristic `p`, and let `K = F((t^ℚ))`. Let `𝓡` be a ring of functions
from `X` to `K` that contains the constant functions with values in `F`. Suppose that for every `h`
in `𝓡` there is a function `r` in `𝓡` such that `h(x)` is the product of `r(x) ^ (q - 1)` and a
`(q - 1)`-th root of unity, for all `x`. Then for every formula `φ` of the language of valued fields
and every tuple `y` of functions in `𝓡` there are finitely many finite sets `t` of additive
conditions over `𝓡` such that for all `x` the formula `φ(y(x))` is true in `K` if and only if all
conditions in one of the sets `t` hold for `x`. -/
theorem exists_finset_condSet (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] {X : Type v}
    (𝓡 : Subring (X → F⟦ℚ⟧)) (hconst : ∀ c : F, (fun _ => HahnSeries.C c) ∈ 𝓡)
    (hroot : ∀ h ∈ 𝓡, ∃ r ∈ 𝓡, ∀ x, ∃ c : F⟦ℚ⟧, c ^ (Nat.card F - 1) = 1 ∧
      h x = c * r x ^ (Nat.card F - 1)) {α : Type} [Finite α] (φ : valLang.Formula α) (y : α → 𝓡) :
    ∃ T : Finset (Finset (Σ n, (Fin n → 𝓡) × 𝓡)), ∀ x,
      (hahnRing F).Realize φ (fun i => (y i : X → F⟦ℚ⟧) x) ↔
        ∃ t ∈ T, ∀ i ∈ t, x ∈ condSet p (fun j => (i.2.1 j : X → F⟦ℚ⟧)) i.2.2 := by
  obtain ⟨p', f, hp, hp', hf, hq⟩ := exists_charP_natCard_eq_pow F
  obtain rfl := CharP.eq F hp' ‹CharP F p›
  obtain ⟨A, _, _, _, V, σ, ι, hσ, hV, hι, hι'⟩ := exists_isFrobeniusLift_hahnSeries F hq
  -- `φ` is equivalent to an existential formula
  obtain ⟨m, θ, hθ, hφθ⟩ := (isModelComplete_hahnTheory F).exists_isQF_realize_iff.{_, u} φ
  have hφ (v : α → F⟦ℚ⟧) : (hahnRing F).Realize φ v ↔
      ∃ z : Fin m → F⟦ℚ⟧, (hahnRing F).Realize θ (Sum.elim v z) := by
    let := (hahnRing F).valStructure
    have : F⟦ℚ⟧ ⊨ hahnTheory F := inferInstanceAs (F⟦ℚ⟧ ⊨ valLang.completeTheory F⟦ℚ⟧)
    exact hφθ F⟦ℚ⟧ v
  refine exists_finset_finset_forall_mem_iff
    (fun i : Σ n, (Fin n → 𝓡) × 𝓡 => condSet p' (fun j => (i.2.1 j : X → F⟦ℚ⟧)) i.2.2)
    {x | (hahnRing F).Realize φ fun i => (y i : X → F⟦ℚ⟧) x} fun D₁ D₂ hD hφD => ?_
  have h1 := eventually_exists_realize_of_forall hf hσ hV hι hι' (𝓡 := 𝓡) (fun a ha => ?_)
    (by rwa [hq] at hroot) (D₁ := D₁) (D₂ := D₂) (fun n c g => hD ⟨n, c, g⟩) hθ y
    (Filter.Eventually.mono hφD fun x hx => (hφ _).1 hx)
  · exact Filter.Eventually.mono h1 fun x hx => (hφ _).2 hx
  · rw [← hq] at ha
    let : Algebra F F⟦ℚ⟧ := (HahnSeries.C : F →+* F⟦ℚ⟧).toAlgebra
    obtain ⟨c, rfl⟩ := (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap a).1 ha
    exact hconst c

end P0087
