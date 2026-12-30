module

public import Formalized.P0095.Cubes
public import Formalized.P0095.Dual
public import Formalized.P0095.Systems

import Mathlib.MeasureTheory.Integral.Prod

/-!
# P0095: cubes of translates of a function

Let the additive group of `K` act on a probability space `X`, and let `g` be a bounded function on
`X`. For two tuples `h` and `h'` the function `P0095.cubeOf r g h h'` is the product of the `2 ^ r`
translates of `g` by the sums of the vertices of the cube given by `h` and `h'`; the factors are
conjugated according to parity. The number `P0095.boxAvg μ r g H` is the average of the squares of
the absolute values of the integrals of these functions over a box `H`. These averages play the
role of the uniformity seminorms of Gowers, Host and Kra.

The main result is `P0095.expect_norm_integral_sq_pow_le`: the averages for `g` also bound the
correlations of the functions `P0095.cubeOf r g h h'`, for fixed `h'`, with functions of `h` of
lower complexity.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexConjugate BigOperators

universe u

namespace P0095

/-- The sum of the entries of a tuple. -/
def tupSum {K : Type u} [AddCommGroup K] : (r : ℕ) → Tup K r → K
  | 0, _ => 0
  | r + 1, h => tupSum r h.2 + h.1

/-! ### Cubes of families of functions -/

section Family

variable {K : Type u} {X : Type*} {P : (X → ℂ) → Prop}

/-- A property of functions that is preserved by products and by complex conjugation passes to the
cubes of a family of functions. -/
theorem cube_of_forall (hmul : ∀ f g : X → ℂ, P f → P g → P fun x => f x * g x)
    (hstar : ∀ f : X → ℂ, P f → P fun x => conj (f x)) :
    ∀ (r : ℕ) {A : Tup K r → X → ℂ} (_ : ∀ y, P (A y)) (h h' : Tup K r),
      P fun x => cube r (fun y => A y x) h h'
  | 0, _, hA, _, _ => hA _
  | r + 1, _, hA, h, h' =>
    hmul _ _ (cube_of_forall hmul hstar r (fun y => hA (h.1, y)) h.2 h'.2)
      (hstar _ (cube_of_forall hmul hstar r (fun y => hA (h'.1, y)) h.2 h'.2))

/-- A property of functions that holds for the constant function `1` and is preserved by products
and by complex conjugation passes to the products `P0095.rest` of a family of functions. -/
theorem rest_of_forall (hone : P fun _ => 1)
    (hmul : ∀ f g : X → ℂ, P f → P g → P fun x => f x * g x)
    (hstar : ∀ f : X → ℂ, P f → P fun x => conj (f x)) :
    ∀ (r : ℕ) {A : Tup K r → X → ℂ} (_ : ∀ y, P (A y)) (h h' : Tup K r),
      P fun x => rest r (fun y => A y x) h h'
  | 0, _, _, _, _ => hone
  | r + 1, _, hA, h, h' =>
    hmul _ _ (rest_of_forall hone hmul hstar r (fun y => hA (h.1, y)) h.2 h'.2)
      (hstar _ (cube_of_forall hmul hstar r (fun y => hA (h'.1, y)) h.2 h'.2))

variable [MeasurableSpace X] {μ : Measure X} {r : ℕ} {A : Tup K r → X → ℂ}

theorem Bdd.cube (hA : ∀ y, Bdd (A y)) (h h' : Tup K r) :
    Bdd fun x => P0095.cube r (fun y => A y x) h h' :=
  cube_of_forall (fun _ _ hf hg => hf.mul hg) (fun _ hf => hf.star) r hA h h'

theorem Bdd.rest (hA : ∀ y, Bdd (A y)) (h h' : Tup K r) :
    Bdd fun x => P0095.rest r (fun y => A y x) h h' :=
  rest_of_forall .one (fun _ _ hf hg => hf.mul hg) (fun _ hf => hf.star) r hA h h'

theorem Bdd.comp {Y : Type*} [MeasurableSpace Y] {f : X → ℂ} (hf : Bdd f) {q : Y → X}
    (hq : Measurable q) : Bdd fun y => f (q y) :=
  ⟨hf.measurable.comp hq, fun _ => hf.norm_le _⟩

variable [AddCommGroup K] [AddAction K X]

theorem exists_isEigen_cube (hA : ∀ y, ∃ ω : K → ℂ, IsEigen μ (A y) ω) (h h' : Tup K r) :
    ∃ ω : K → ℂ, IsEigen μ (fun x => cube r (fun y => A y x) h h') ω :=
  cube_of_forall (P := fun f => ∃ ω : K → ℂ, IsEigen μ f ω)
    (fun _ _ ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.mul hg⟩) (fun _ ⟨_, hf⟩ => ⟨_, hf.star⟩) r hA h h'

theorem exists_isEigen_rest (hA : ∀ y, ∃ ω : K → ℂ, IsEigen μ (A y) ω) (h h' : Tup K r) :
    ∃ ω : K → ℂ, IsEigen μ (fun x => rest r (fun y => A y x) h h') ω :=
  rest_of_forall (P := fun f => ∃ ω : K → ℂ, IsEigen μ f ω) ⟨_, .one⟩
    (fun _ _ ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.mul hg⟩) (fun _ ⟨_, hf⟩ => ⟨_, hf.star⟩) r hA h h'

end Family

/-! ### Cubes of translates of one function -/

section Translates

variable {K : Type u} [AddCommGroup K] {X : Type*} [AddAction K X]

/-- The product of the translates of `g` by the sums of the vertices of the cube given by `h` and
`h'`, conjugated according to parity. -/
noncomputable def cubeOf (r : ℕ) (g : X → ℂ) (h h' : Tup K r) (x : X) : ℂ :=
  cube r (fun y => g (tupSum r y +ᵥ x)) h h'

theorem cubeOf_zero (g : X → ℂ) (h h' : Tup K 0) (x : X) : cubeOf 0 g h h' x = g x := by
  change g ((0 : K) +ᵥ x) = g x
  rw [zero_vadd]

theorem cubeOf_vadd (r : ℕ) (g : X → ℂ) (h h' : Tup K r) (t : K) (x : X) :
    cubeOf r g h h' (t +ᵥ x) = cube r (fun y => g ((tupSum r y + t) +ᵥ x)) h h' := by
  simp only [cubeOf, add_vadd]

theorem cubeOf_succ (r : ℕ) (g : X → ℂ) (k k' : K) (h h' : Tup K r) (x : X) :
    cubeOf (r + 1) g (k, h) (k', h') x =
      cubeOf r g h h' (k +ᵥ x) * conj (cubeOf r g h h' (k' +ᵥ x)) := by
  rw [cubeOf_vadd, cubeOf_vadd]
  rfl

theorem cubeOf_eq_mul_rest (r : ℕ) (g : X → ℂ) (h h' : Tup K r) (x : X) :
    cubeOf r g h h' x =
      g (tupSum r h +ᵥ x) * rest r (fun y => g (tupSum r y +ᵥ x)) h h' :=
  cube_eq_mul_rest r _ h h'

theorem cubeOf_conj (r : ℕ) (g : X → ℂ) (h h' : Tup K r) (x : X) :
    cubeOf r (fun x => conj (g x)) h h' x = conj (cubeOf r g h h' x) :=
  cube_conj r _ h h'

variable [MeasurableSpace X] {μ : Measure X}

/-- The average over a box `H` of the squares of the absolute values of the integrals of the cubes
of translates of `g`. -/
noncomputable def boxAvg (μ : Measure X) (r : ℕ) (g : X → ℂ) (H : Finset (Tup K r)) : ℝ :=
  𝔼 h ∈ H, 𝔼 h' ∈ H, ‖∫ x, cubeOf r g h h' x ∂μ‖ ^ 2

theorem boxAvg_nonneg (r : ℕ) (g : X → ℂ) (H : Finset (Tup K r)) : 0 ≤ boxAvg μ r g H :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem boxAvg_conj (r : ℕ) (g : X → ℂ) (H : Finset (Tup K r)) :
    boxAvg μ r (fun x => conj (g x)) H = boxAvg μ r g H := by
  simp only [boxAvg, cubeOf_conj, integral_conj, RCLike.norm_conj]

variable [MeasurableConstVAdd K X]

theorem Bdd.cubeOf {g : X → ℂ} (hg : Bdd g) {r : ℕ} (h h' : Tup K r) :
    Bdd (P0095.cubeOf r g h h') :=
  Bdd.cube (fun y => hg.vadd (tupSum r y)) h h'

theorem exists_isEigen_cubeOf [VAddInvariantMeasure K X μ] {g : X → ℂ}
    (hg : ∃ ω : K → ℂ, IsEigen μ g ω) {r : ℕ} (h h' : Tup K r) :
    ∃ ω : K → ℂ, IsEigen μ (cubeOf r g h h') ω := by
  obtain ⟨ω, hω⟩ := hg
  exact exists_isEigen_cube (fun y => ⟨ω, hω.translate (tupSum r y)⟩) h h'

/-- The square of the absolute value of an integral is an integral over the product space. -/
theorem norm_integral_sq [SFinite μ] (q : X → ℂ) :
    ((‖∫ x, q x ∂μ‖ ^ 2 : ℝ) : ℂ) = ∫ z, q z.1 * conj (q z.2) ∂μ.prod μ := by
  rw [integral_prod_mul q fun x => conj (q x), integral_conj, Complex.mul_conj']
  push_cast
  rfl

/-- The averages over boxes for `F` bound the correlations of the cubes of translates of `F`, for a
fixed second tuple `h'`, with functions of lower complexity in the first tuple `h`. -/
theorem expect_norm_integral_sq_pow_le [IsProbabilityMeasure μ] {r : ℕ} (hr : r ≠ 0)
    {H : Finset (Tup K r)} (hH : IsBox r H) {F : X → ℂ} (hF : Bdd F) (h' : Tup K r)
    {ψ : Tup K r → X → ℂ} (hψ : ∀ h, Bdd (ψ h)) (hlow : ∀ x, IsLow r fun h => ψ h x) :
    (𝔼 h ∈ H, ‖∫ x, conj (cubeOf r F h h' x) * ψ h x ∂μ‖ ^ 2) ^ 2 ^ r ≤ boxAvg μ r F H := by
  -- the factors that do not have lower complexity, and the other factors
  let A : X × X → Tup K r → ℂ := fun z h =>
    conj (F (tupSum r h +ᵥ z.1)) * F (tupSum r h +ᵥ z.2)
  let ρ : Tup K r → X → ℂ := fun h x =>
    conj (rest r (fun y => F (tupSum r y +ᵥ x)) h h') * ψ h x
  have hρ : ∀ h, Bdd (ρ h) := fun h =>
    (Bdd.rest (fun y => hF.vadd (tupSum r y)) h h').star.mul (hψ h)
  have hρlow : ∀ x, IsLow r fun h => ρ h x := fun x =>
    (isLow_rest r (fun y => hF.norm_le _) h').star.mul (hlow x)
  have hA : ∀ h, Bdd fun z => A z h := fun h =>
    ((hF.vadd (tupSum r h)).star.comp measurable_fst).mul
      ((hF.vadd (tupSum r h)).comp measurable_snd)
  have hΨ : ∀ h, Bdd fun z : X × X => ρ h z.1 * conj (ρ h z.2) := fun h =>
    ((hρ h).comp measurable_fst).mul ((hρ h).star.comp measurable_snd)
  have hC : ∀ h h'', Bdd fun z => cube r (A z) h h'' := fun h h'' => Bdd.cube hA h h''
  have h₁ : ((𝔼 h ∈ H, ‖∫ x, conj (cubeOf r F h h' x) * ψ h x ∂μ‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, 𝔼 h ∈ H, A z h * (ρ h z.1 * conj (ρ h z.2)) ∂μ.prod μ := by
    rw [Complex.ofReal_expect, integral_expect H fun h _ => ((hA h).mul (hΨ h)).integrable]
    refine expect_congr rfl fun h _ => ?_
    rw [norm_integral_sq]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [A, ρ, cubeOf_eq_mul_rest, map_mul, Complex.conj_conj]
    ring
  have h₂ : ∀ h h'', ∫ z, cube r (A z) h h'' ∂μ.prod μ =
      ((‖∫ x, cubeOf r F h h'' x ∂μ‖ ^ 2 : ℝ) : ℂ) := fun h h'' => by
    rw [norm_integral_sq, ← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [A, cube_mul, Prod.fst_swap, Prod.snd_swap]
    rw [cube_conj r (fun y => F (tupSum r y +ᵥ z.2)), mul_comm]
    rfl
  have h₃ : ∫ z, 𝔼 h ∈ H, 𝔼 h'' ∈ H, cube r (A z) h h'' ∂μ.prod μ =
      ((boxAvg μ r F H : ℝ) : ℂ) := by
    rw [integral_expect H fun h _ => (Bdd.expect H fun h'' _ => hC h h'').integrable, boxAvg,
      Complex.ofReal_expect]
    refine expect_congr rfl fun h _ => ?_
    rw [integral_expect H fun h'' _ => (hC h h'').integrable, Complex.ofReal_expect]
    exact expect_congr rfl fun h'' _ => h₂ h h''
  have h₄ := (Bdd.expect H fun h _ => (hA h).mul (hΨ h)).norm_integral_pow_le (μ := μ.prod μ)
    (Bdd.expect H fun h _ => Bdd.expect H fun h'' _ => hC h h'') (2 ^ r) fun z =>
      norm_expect_mul_pow_le hr hH (A z) ((hρlow z.1).mul (hρlow z.2).star)
  rw [← h₁, h₃, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)] at h₄
  exact h₄

end Translates

end P0095
