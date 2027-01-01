module

public import Formalized.Common.Generic.CoordSpace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict derivatives over an ordered field

Let `K` be an ordered field with the order topology, for example a real closed field or a field with
infinitesimal elements. Mathlib has derivatives only over fields with a norm that has real values.
So we define the strict derivative of a map `f : X → Y` between spaces with coordinates
(`CoordSpace`) directly. The matrix `A` is the strict derivative of `f` at `a`
(`CoordSpace.HasSD f A a`) if for every `ε > 0` there is `δ > 0` such that

    |f x - f y - A (x - y)| ≤ ε * r

for all points `x`, `y` with `|x - a| < δ`, `|y - a| < δ` and all `r ≥ 0` with `|x - y| ≤ r`. Here
`|v| ≤ r` means that all coordinates of `v` have an absolute value `≤ r`. In this form no maximum of
finitely many numbers occurs, so that a space without coordinates needs no special treatment, and
the condition is a definable condition on `a` and `A` if `f` is definable.

This file has the formal rules: uniqueness, the chain rule, pairs, sums, linear maps, and partial
derivatives (`Matrix.fstPart`, `Matrix.sndPart`). It does not use a first-order language.
-/

@[expose] public section

open Set Filter Topology

universe w

namespace CoordSpace

variable {K : Type w} [Field K] [TopologicalSpace K]
  {X Y Z : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [AddCommGroup Z] [Module K Z] [TopologicalSpace Z] [CoordSpace K Z]

/-- The part of a matrix on a product `X × Y` that belongs to the first factor. -/
def _root_.Matrix.fstPart (A : Matrix (Idx K Z) (Idx K (X × Y)) K) :
    Matrix (Idx K Z) (Idx K X) K := A.submatrix id Sum.inl

/-- The part of a matrix on a product `X × Y` that belongs to the second factor. -/
def _root_.Matrix.sndPart (A : Matrix (Idx K Z) (Idx K (X × Y)) K) :
    Matrix (Idx K Z) (Idx K Y) K := A.submatrix id Sum.inr

/-- A matrix on a product is applied to a pair by adding the values of its two parts. -/
theorem mulVec_coord_prodMk (A : Matrix (Idx K Z) (Idx K (X × Y)) K) (x : X) (y : Y) :
    A.mulVec (coord K (x, y)) = A.fstPart.mulVec (coord K x) + A.sndPart.mulVec (coord K y) := by
  ext j
  exact Fintype.sum_sum_type _

variable [LinearOrder K]

/-- The map `f` is strictly differentiable at `a`, with the matrix `A` as derivative: for every
`ε > 0` and all points `x`, `y` that are sufficiently near `a`, the error `f x - f y - A (x - y)` is
at most `ε * r` whenever `r ≥ 0` and the coordinates of `x - y` are at most `r`. -/
def HasSD (f : X → Y) (A : Matrix (Idx K Y) (Idx K X) K) (a : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, (∀ i, |coord K (x - a) i| < δ) → (∀ i, |coord K (y - a) i| < δ) →
    ∀ r, 0 ≤ r → (∀ i, |coord K (x - y) i| ≤ r) →
      ∀ j, |(coord K (f x - f y) - A.mulVec (coord K (x - y))) j| ≤ ε * r

variable [IsStrictOrderedRing K]

omit [TopologicalSpace K] in
/-- Every matrix is bounded: there is `C > 0` such that `|v| ≤ r` implies `|A v| ≤ C * r`. -/
theorem exists_abs_mulVec_le {I J : Type} [Fintype I] [Fintype J] (A : Matrix J I K) :
    ∃ C > 0, ∀ (v : I → K) (r : K), 0 ≤ r → (∀ i, |v i| ≤ r) → ∀ j, |A.mulVec v j| ≤ C * r := by
  have h₀ : ∀ j, 0 ≤ ∑ i, |A j i| := fun j => Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + ∑ j, ∑ i, |A j i|, by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h₀ j
    linarith, fun v r hr hv j => ?_⟩
  calc |A.mulVec v j| ≤ ∑ i, |A j i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |A j i| * r := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = (∑ i, |A j i|) * r := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ j, ∑ i, |A j i|) * r := by
        refine mul_le_mul_of_nonneg_right ?_ hr
        have := Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ j)
        linarith

variable {a : X} {b : Y}

namespace HasSD

/-- A map that is strictly differentiable at `a` satisfies a Lipschitz condition near `a`. -/
theorem exists_abs_sub_le {f : X → Y} {A : Matrix (Idx K Y) (Idx K X) K} (hA : HasSD f A a) :
    ∃ C > 0, ∃ δ > 0, ∀ x y : X, (∀ i, |coord K (x - a) i| < δ) →
      (∀ i, |coord K (y - a) i| < δ) → ∀ r, 0 ≤ r → (∀ i, |coord K (x - y) i| ≤ r) →
        ∀ j, |coord K (f x - f y) j| ≤ C * r := by
  obtain ⟨C, hC, hCA⟩ := exists_abs_mulVec_le A
  obtain ⟨δ, hδ, h⟩ := hA 1 one_pos
  refine ⟨1 + C, by linarith, δ, hδ, fun x y hx hy r hr hxy j => ?_⟩
  have h₁ := h x y hx hy r hr hxy j
  have h₂ := hCA _ r hr hxy j
  rw [Pi.sub_apply] at h₁
  calc |coord K (f x - f y) j|
      = |(coord K (f x - f y) j - A.mulVec (coord K (x - y)) j) +
          A.mulVec (coord K (x - y)) j| := by rw [sub_add_cancel]
    _ ≤ 1 * r + C * r := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = (1 + C) * r := by ring

/-- The chain rule. -/
theorem comp {f : X → Y} {g : Y → Z} {A : Matrix (Idx K Y) (Idx K X) K}
    {B : Matrix (Idx K Z) (Idx K Y) K} (hg : HasSD g B (f a)) (hf : HasSD f A a) :
    HasSD (g ∘ f) (B * A) a := by
  intro ε hε
  obtain ⟨C, hC, δ₀, hδ₀, hfC⟩ := hf.exists_abs_sub_le
  obtain ⟨C', hC', hB⟩ := exists_abs_mulVec_le B
  obtain ⟨δ₁, hδ₁, hf₁⟩ := hf (ε / (2 * C')) (by positivity)
  obtain ⟨δ₂, hδ₂, hg₂⟩ := hg (ε / (2 * C)) (by positivity)
  -- points that are near `a` have images that are near `f a`
  let δ := min (min δ₀ δ₁) (δ₂ / (2 * C))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by positivity)
  have hδ₀' : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have h₀ : ∀ i, |coord K (a - a) i| < δ₀ := fun i => by simpa using hδ₀
  have hnear : ∀ x : X, (∀ i, |coord K (x - a) i| < δ) → ∀ j, |coord K (f x - f a) j| < δ₂ := by
    intro x hx j
    have h₁ := hfC x a (fun i => (hx i).trans_le hδ₀') h₀ δ hδ.le (fun i => (hx i).le) j
    have h₂ : C * δ ≤ C * (δ₂ / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    have h₃ : C * (δ₂ / (2 * C)) = δ₂ / 2 := by field_simp
    linarith
  refine ⟨δ, hδ, fun x y hx hy r hr hxy j => ?_⟩
  have h₁ := hg₂ (f x) (f y) (hnear x hx) (hnear y hy) (C * r) (by positivity)
    (hfC x y (fun i => (hx i).trans_le hδ₀') (fun i => (hy i).trans_le hδ₀') r hr hxy) j
  have h₂ := hB _ (ε / (2 * C') * r) (by positivity)
    (hf₁ x y (fun i => (hx i).trans_le hδ₁') (fun i => (hy i).trans_le hδ₁') r hr hxy) j
  have h₃ : coord K ((g ∘ f) x - (g ∘ f) y) - (B * A).mulVec (coord K (x - y)) =
      (coord K (g (f x) - g (f y)) - B.mulVec (coord K (f x - f y))) +
        B.mulVec (coord K (f x - f y) - A.mulVec (coord K (x - y))) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_add_sub_cancel]
    rfl
  rw [h₃, Pi.add_apply]
  calc _ ≤ ε / (2 * C) * (C * r) + C' * (ε / (2 * C') * r) :=
        (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = ε * r := by field_simp; ring

/-- There is at most one strict derivative. -/
theorem unique {f : X → Y} {A B : Matrix (Idx K Y) (Idx K X) K} (hA : HasSD f A a)
    (hB : HasSD f B a) : A = B := by
  ext j i
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨δ₁, hδ₁, h₁⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hB (ε / 2) (half_pos hε)
  -- compare the two derivatives at a small multiple of the unit vector `i`
  let t := min δ₁ δ₂ / 2
  have ht : 0 < t := half_pos (lt_min hδ₁ hδ₂)
  have ht' : t < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
  let v : X := (coordEquiv K X).symm (Pi.single i t)
  have hv : coord K (a + v - a) = Pi.single i t := by
    rw [add_sub_cancel_left, coord_coordEquiv_symm]
  have hle : ∀ k, |coord K (a + v - a) k| ≤ t := fun k => by
    rw [hv, Pi.single_apply]
    split_ifs
    · exact (abs_of_pos ht).le
    · simpa using ht.le
  have h₀ : ∀ {δ : K}, 0 < δ → ∀ k, |coord K (a - a) k| < δ := fun hδ k => by simpa using hδ
  have h₃ := h₁ (a + v) a (fun k => (hle k).trans_lt (ht'.trans_le (min_le_left _ _))) (h₀ hδ₁)
    t ht.le hle j
  have h₄ := h₂ (a + v) a (fun k => (hle k).trans_lt (ht'.trans_le (min_le_right _ _))) (h₀ hδ₂)
    t ht.le hle j
  rw [hv, Matrix.mulVec_single] at h₃ h₄
  have h₅ : |A j i - B j i| * t ≤ ε * t := by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
    calc |(A j i - B j i) * t|
        = |(coord K (f (a + v) - f a) j - B j i * t) -
            (coord K (f (a + v) - f a) j - A j i * t)| := by congr 1; ring
      _ ≤ ε / 2 * t + ε / 2 * t := (abs_sub _ _).trans (add_le_add h₄ h₃)
      _ = ε * t := by ring
  simpa using le_of_mul_le_mul_right h₅ ht

/-- A map that is strictly differentiable at `a` is continuous near `a`. -/
theorem eventually_continuousAt [OrderTopology K] {f : X → Y}
    {A : Matrix (Idx K Y) (Idx K X) K} (hA : HasSD f A a) : ∀ᶠ x in 𝓝 a, ContinuousAt f x := by
  obtain ⟨C, hC, δ, hδ, h⟩ := hA.exists_abs_sub_le
  refine (eventually_nhds_iff_exists_box (K := K)).2 ⟨δ, hδ, fun x hx => ?_⟩
  refine (continuousAt_iff_box (K := K)).2 fun ε hε => ?_
  -- the box around `a` is a neighbourhood of `x`
  obtain ⟨η, hη, hη'⟩ := (mem_nhds_iff_exists_box (K := K)).1 ((isOpen_box a δ).mem_nhds hx)
  refine ⟨min η (ε / (2 * C)), lt_min hη (by positivity), fun y hy j => ?_⟩
  have h₁ := h y x (hη' y fun i => (hy i).trans_le (min_le_left _ _)) hx (ε / (2 * C))
    (by positivity) (fun i => ((hy i).trans_le (min_le_right _ _)).le) j
  have h₂ : C * (ε / (2 * C)) = ε / 2 := by field_simp
  linarith

/-- A map that is strictly differentiable at `a` is continuous at `a`. -/
theorem continuousAt [OrderTopology K] {f : X → Y} {A : Matrix (Idx K Y) (Idx K X) K}
    (hA : HasSD f A a) : ContinuousAt f a :=
  hA.eventually_continuousAt.self_of_nhds

/-- The strict derivative at `a` depends only on the values near `a`. -/
theorem congr [OrderTopology K] {f g : X → Y} (h : f =ᶠ[𝓝 a] g)
    {A : Matrix (Idx K Y) (Idx K X) K} (hA : HasSD f A a) : HasSD g A a := by
  intro ε hε
  obtain ⟨δ, hδ, h₁⟩ := hA ε hε
  obtain ⟨η, hη, h₂⟩ := (eventually_nhds_iff_exists_box (K := K)).1 h
  refine ⟨min δ η, lt_min hδ hη, fun x y hx hy r hr hxy => ?_⟩
  rw [← h₂ x fun i => (hx i).trans_le (min_le_right _ _),
    ← h₂ y fun i => (hy i).trans_le (min_le_right _ _)]
  exact h₁ x y (fun i => (hx i).trans_le (min_le_left _ _))
    (fun i => (hy i).trans_le (min_le_left _ _)) r hr hxy

omit [IsStrictOrderedRing K] in
/-- The strict derivative of a pair of maps. -/
theorem prodMk {f : X → Y} {g : X → Z} {A : Matrix (Idx K Y) (Idx K X) K}
    {B : Matrix (Idx K Z) (Idx K X) K} (hf : HasSD f A a) (hg : HasSD g B a) :
    HasSD (K := K) (fun x => (f x, g x)) (Matrix.fromRows A B) a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hx hy r hr hxy => ?_⟩
  rintro (j | j)
  · exact h₁ x y (fun i => (hx i).trans_le (min_le_left _ _))
      (fun i => (hy i).trans_le (min_le_left _ _)) r hr hxy j
  · exact h₂ x y (fun i => (hx i).trans_le (min_le_right _ _))
      (fun i => (hy i).trans_le (min_le_right _ _)) r hr hxy j

/-- The partial derivative with respect to the first variable. -/
theorem partial_fst {Φ : X × Y → Z} {A : Matrix (Idx K Z) (Idx K (X × Y)) K}
    (hA : HasSD Φ A (a, b)) : HasSD (fun x => Φ (x, b)) A.fstPart a := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hA ε hε
  have h₀ : coord K (b - b) = 0 := by simp
  have h₁ : ∀ i, |coord K (b - b) i| < δ := fun i => by simpa using hδ
  refine ⟨δ, hδ, fun x y hx hy r hr hxy j => ?_⟩
  have h₂ : ∀ i, |coord K (b - b) i| ≤ r := fun i => by simpa using hr
  have h₃ := h (x, b) (y, b) (Sum.rec hx h₁) (Sum.rec hy h₁) r hr (Sum.rec hxy h₂) j
  rwa [Prod.mk_sub_mk, mulVec_coord_prodMk, h₀, Matrix.mulVec_zero, add_zero] at h₃

/-- The partial derivative with respect to the second variable. -/
theorem partial_snd {Φ : X × Y → Z} {A : Matrix (Idx K Z) (Idx K (X × Y)) K}
    (hA : HasSD Φ A (a, b)) : HasSD (fun y => Φ (a, y)) A.sndPart b := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hA ε hε
  have h₀ : coord K (a - a) = 0 := by simp
  have h₁ : ∀ i, |coord K (a - a) i| < δ := fun i => by simpa using hδ
  refine ⟨δ, hδ, fun x y hx hy r hr hxy j => ?_⟩
  have h₂ : ∀ i, |coord K (a - a) i| ≤ r := fun i => by simpa using hr
  have h₃ := h (a, x) (a, y) (Sum.rec h₁ hx) (Sum.rec h₁ hy) r hr (Sum.rec h₂ hxy) j
  rwa [Prod.mk_sub_mk, mulVec_coord_prodMk, h₀, Matrix.mulVec_zero, zero_add] at h₃

variable (a) in
/-- The strict derivative of the identity. -/
theorem id : HasSD (K := K) (fun x : X => x) 1 a := fun ε hε =>
  ⟨1, one_pos, fun x y _ _ r hr _ j => by
    simpa using mul_nonneg (le_of_lt hε) hr⟩

variable (a) in
/-- The strict derivative of a constant map. -/
theorem const (y : Y) : HasSD (K := K) (fun _ : X => y) 0 a := fun ε hε =>
  ⟨1, one_pos, fun x y _ _ r hr _ j => by
    simpa using mul_nonneg (le_of_lt hε) hr⟩

/-- The strict derivative of a sum. -/
theorem add {f g : X → Y} {A B : Matrix (Idx K Y) (Idx K X) K} (hf : HasSD f A a)
    (hg : HasSD g B a) : HasSD (fun x => f x + g x) (A + B) a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hx hy r hr hxy j => ?_⟩
  have h₃ := h₁ x y (fun i => (hx i).trans_le (min_le_left _ _))
      (fun i => (hy i).trans_le (min_le_left _ _)) r hr hxy j
  have h₄ := h₂ x y (fun i => (hx i).trans_le (min_le_right _ _))
      (fun i => (hy i).trans_le (min_le_right _ _)) r hr hxy j
  rw [show coord K (f x + g x - (f y + g y)) - (A + B).mulVec (coord K (x - y)) =
      (coord K (f x - f y) - A.mulVec (coord K (x - y))) +
        (coord K (g x - g y) - B.mulVec (coord K (x - y))) by
    rw [Matrix.add_mulVec, add_sub_add_comm, coord_add, add_sub_add_comm], Pi.add_apply]
  calc _ ≤ ε / 2 * r + ε / 2 * r := (abs_add_le _ _).trans (add_le_add h₃ h₄)
    _ = ε * r := by ring

omit [IsStrictOrderedRing K] in
/-- The strict derivative of the negative of a map. -/
theorem neg {f : X → Y} {A : Matrix (Idx K Y) (Idx K X) K} (hf : HasSD f A a) :
    HasSD (fun x => -f x) (-A) a := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y hx hy r hr hxy j => ?_⟩
  rw [show coord K (-f x - -f y) - (-A).mulVec (coord K (x - y)) =
      -(coord K (f x - f y) - A.mulVec (coord K (x - y))) by
    rw [Matrix.neg_mulVec, ← neg_sub', coord_neg, ← neg_sub'], Pi.neg_apply, abs_neg]
  exact h x y hx hy r hr hxy j

/-- The strict derivative of a difference. -/
theorem sub {f g : X → Y} {A B : Matrix (Idx K Y) (Idx K X) K} (hf : HasSD f A a)
    (hg : HasSD g B a) : HasSD (fun x => f x - g x) (A - B) a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The strict derivative of a linear map that is given by a matrix. -/
theorem mulVec {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix J I K) (v : I → K) : HasSD (K := K) (fun v : I → K => A.mulVec v) A v :=
  fun ε hε => ⟨1, one_pos, fun x y _ _ r hr _ j => by
    rw [coord_pi, coord_pi, Matrix.mulVec_sub, sub_self, Pi.zero_apply, abs_zero]
    exact mul_nonneg (le_of_lt hε) hr⟩

end HasSD

end CoordSpace
