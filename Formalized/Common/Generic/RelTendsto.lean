module

public import Formalized.Common.Generic.Points
public import Formalized.Common.Generic.StrictDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Formalized.Common.Generic.Zeros
import Mathlib.Topology.Algebra.Order.Field

/-!
# Relations with a limit

Let `R ε x y` be a relation between a positive number `ε`, a point `x` and a point `y`. We say that
`y` can be chosen near `b` for `x` near `a` (`FirstOrder.Language.RelTendsto`) if for every
neighbourhood `N` of `b`, all points `x` near `a` and all small `ε > 0` there is a point `y ∈ N`
with `R ε x y`. If `R ε` is the graph of a function that does not depend on `ε`, then this says that
the function has the limit `b` at `a`. We need this notion for relations that determine `y` only up
to finitely many possibilities.

Several relations can be applied one after the other (`RelTendsto.extend`). Limits of relations are
used for calculations of first order: if `f` is strictly differentiable at `a` with the derivative
`A`, then the relation `f (a + ε x) = f a + ε y` has the limit `A x₀` for `x` near `x₀`
(`CoordSpace.HasSD.relTendsto`). If `f` is definable in an o-minimal structure and `A` is
invertible, then the inverse relation has a limit as well (`CoordSpace.HasSD.relTendsto_inverse`).
There is also a version for equations `Φ (x, y) = z` with the unknown `y`
(`CoordSpace.HasSD.relTendsto_implicit`).
-/

@[expose] public section

open Set Filter Topology CoordSpace

universe u v w

namespace FirstOrder.Language

/-! ### Rules for limits of relations -/

section RelTendsto

variable {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Let `R` be a relation between a number `ε`, a point `x` of `X` and a point `y` of `Y`. For all
`x` near `a` and all small `ε > 0` there is a point `y` near `b` with `R ε x y`. -/
def RelTendsto (R : K → X → Y → Prop) (a : X) (b : Y) : Prop :=
  ∀ N ∈ 𝓝 b, ∀ᶠ r : K × X in 𝓝[>] 0 ×ˢ 𝓝 a, ∃ y ∈ N, R r.1 r.2 y

namespace RelTendsto

variable {R : K → X → Y → Prop} {S : K → Y → Z → Prop} {a : X} {b : Y} {c : Z}

/-- The definition of `RelTendsto` with neighbourhoods. -/
theorem exists_nhds [OrderTopology K] [NoMaxOrder K] (h : RelTendsto R a b) {N : Set Y}
    (hN : N ∈ 𝓝 b) :
    ∃ W ∈ 𝓝 a, ∃ ε₁ > (0 : K), ∀ x ∈ W, ∀ ε, 0 < ε → ε < ε₁ → ∃ y ∈ N, R ε x y := by
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_prod_iff.1 (h N hN)
  obtain ⟨ε₁, hε₁, h₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : K))).1 hU
  exact ⟨W, hW, ε₁, hε₁, fun x hx ε hε hε' => hUW (a := (ε, x)) ⟨h₁ ⟨hε, hε'⟩, hx⟩⟩

/-- Two relations can be applied one after the other. The second relation may use the point `x` and
the point `y` that has been found with the first one. The result contains both `y` and the new
point `z`. -/
theorem extend {X' : Type w} [TopologicalSpace X'] (h : RelTendsto R a b) {S : K → X' → Z → Prop}
    {a' : X'} (h' : RelTendsto S a' c) {g : X × Y → X'} (hg : ContinuousAt g (a, b))
    (hab : g (a, b) = a') :
    RelTendsto (fun ε x (z : Y × Z) => R ε x z.1 ∧ S ε (g (x, z.1)) z.2) a (b, c) := by
  intro N hN
  obtain ⟨V, hV, V', hV', hVN⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_prod_iff.1 (h' V' hV')
  obtain ⟨W₁, hW₁, W₂, hW₂, hWg⟩ := mem_nhds_prod_iff.1 (hg (hab ▸ hW))
  filter_upwards [h _ (Filter.inter_mem hV hW₂), prod_mem_prod hU hW₁] with r ⟨y, hy, hR⟩ hr
  obtain ⟨z, hz, hS⟩ := hUW (a := (r.1, g (r.2, y))) ⟨hr.1, hWg (a := (r.2, y)) ⟨hr.2, hy.2⟩⟩
  exact ⟨(y, z), hVN ⟨hy.1, hz⟩, hR, hS⟩

/-- The point `x` can be replaced by a function that is continuous at the limit point. -/
theorem comap (h : RelTendsto S b c) {g : X → Y} (hg : ContinuousAt g a) (hab : g a = b) :
    RelTendsto (fun ε x z => S ε (g x) z) a c := fun N hN =>
  ((tendsto_id.prodMap (hab ▸ hg.tendsto)).eventually (h N hN) :)

/-- A condition that holds for all `(x, y)` near `(a, b)` and all small `ε > 0` can be added. -/
theorem and (h : RelTendsto R a b) {Q : K → X × Y → Prop}
    (hQ : ∀ᶠ r : K × (X × Y) in 𝓝[>] 0 ×ˢ 𝓝 (a, b), Q r.1 r.2) :
    RelTendsto (fun ε x y => Q ε (x, y) ∧ R ε x y) a b := by
  intro N hN
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_prod_iff.1 hQ
  obtain ⟨W₁, hW₁, W₂, hW₂, hWW⟩ := mem_nhds_prod_iff.1 hW
  filter_upwards [h _ (Filter.inter_mem hN hW₂), prod_mem_prod hU hW₁] with r ⟨y, hy, hR⟩ hr
  exact ⟨y, hy.1, hUW (a := (r.1, (r.2, y))) ⟨hr.1, hWW (a := (r.2, y)) ⟨hr.2, hy.2⟩⟩, hR⟩

/-- A relation can be replaced by a weaker one. -/
theorem mono {R' : K → X → Y → Prop} (h : RelTendsto R a b)
    (hR : ∀ ε x y, R ε x y → R' ε x y) : RelTendsto R' a b := fun N hN =>
  (h N hN).mono fun _ ⟨y, hy, hy'⟩ => ⟨y, hy, hR _ _ _ hy'⟩

end RelTendsto

end RelTendsto

/-! ### Differentiable functions near a point -/

section HasSD

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K]
  {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [DefinableCoord L K X] {a x₀ : X} {y₀ : Y}

/-- Suppose that for all small `ε x` there is `y` with `R ε x y` such that `ε y` is equal to
`ε B x` up to an error that is small in comparison with the size of `ε x`. Then `y` can be chosen
near `B x₀` for all `x` near `x₀` and all small `ε > 0`. -/
theorem relTendsto_of_error {R : K → X → Y → Prop} {B : Matrix (Idx K Y) (Idx K X) K}
    (h : ∀ ε' > (0 : K), ∃ η > (0 : K), ∀ r, 0 ≤ r → r ≤ η → ∀ ε x, 0 < ε →
      (∀ i, |coord K (ε • x) i| ≤ r) →
        ∃ y, R ε x y ∧ ∀ i, |(coord K (ε • y) - B.mulVec (coord K (ε • x))) i| ≤ ε' * r)
    (h₀ : B.mulVec (coord K x₀) = coord K y₀) : RelTendsto R x₀ y₀ := by
  intro N hN
  obtain ⟨δ, hδ, hδN⟩ := (mem_nhds_iff_exists_box (K := K)).1 hN
  obtain ⟨C, hC, hCB⟩ := exists_abs_mulVec_le B
  -- a bound for the coordinates of the points `x` near `x₀`
  set H := maxAbs (coord K x₀) + 1 with hH
  have hH₀ : 0 < H := by have := maxAbs_nonneg (coord K x₀); positivity
  obtain ⟨η, hη, h₁⟩ := h (δ / (4 * H)) (by positivity)
  have h₂ : ∀ᶠ x in 𝓝 x₀, ∀ i, |coord K (x - x₀) i| < min 1 (δ / (4 * C)) :=
    (eventually_nhds_iff_exists_box (K := K)).2 ⟨_, by positivity, fun x hx => hx⟩
  have h₃ : ∀ᶠ ε in 𝓝[>] (0 : K), 0 < ε ∧ ε < η / H :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [h₃.prod_mk h₂] with ⟨ε, x⟩ ⟨⟨hε, hεη⟩, hx⟩
  have hx₁ : ∀ i, |coord K x i| ≤ H := fun i => by
    have h₄ := (hx i).trans_le (min_le_left _ _)
    have h₅ := abs_le_maxAbs (coord K x₀) i
    rw [coord_sub, Pi.sub_apply] at h₄
    have h₆ := abs_sub_abs_le_abs_sub (coord K x i) (coord K x₀ i)
    linarith
  obtain ⟨y, hy, hy'⟩ := h₁ (ε * H) (by positivity) ((lt_div_iff₀ hH₀).1 hεη).le ε x hε fun i => by
    rw [coord_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hx₁ i) hε.le
  refine ⟨y, hδN y fun i => ?_, hy⟩
  -- the error of `y`
  have h₄ : |coord K y i - B.mulVec (coord K x) i| ≤ δ / 4 := by
    have h₅ := hy' i
    rw [coord_smul, coord_smul, Matrix.mulVec_smul, ← smul_sub, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos hε, show δ / (4 * H) * (ε * H) = ε * (δ / 4) by field_simp] at h₅
    exact le_of_mul_le_mul_left h₅ hε
  have h₅ : |B.mulVec (coord K (x - x₀)) i| ≤ δ / 4 := by
    refine (hCB _ (δ / (4 * C)) (by positivity)
      (fun i => ((hx i).trans_le (min_le_right _ _)).le) i).trans_eq ?_
    field_simp
  rw [coord_sub, Matrix.mulVec_sub, h₀, Pi.sub_apply] at h₅
  rw [coord_sub, Pi.sub_apply]
  have h₆ := abs_le.1 h₄
  have h₇ := abs_le.1 h₅
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Let `g` be a function that is continuous at `z₀`. The points `a + ε g(z)` for `z` near `z₀` and
small `ε > 0` belong to a given neighbourhood of `a`. -/
theorem eventually_add_smul_mem {Z : Type w} [TopologicalSpace Z] {U : Set X} (hU : U ∈ 𝓝 a)
    {g : Z → X} {z₀ : Z} (hg : ContinuousAt g z₀) :
    ∀ᶠ r : K × Z in 𝓝[>] 0 ×ˢ 𝓝 z₀, a + r.1 • g r.2 ∈ U := by
  have h : Continuous fun r : K × X => a + r.1 • r.2 := by
    have h₁ : Continuous fun r : K × X =>
        (coordEquiv K X).symm (coord K a + r.1 • coord K r.2) := by
      refine continuous_coordEquiv_symm.comp (continuous_pi fun i => ?_)
      exact continuous_const.add
        (continuous_fst.mul ((continuous_apply i).comp (continuous_coord.comp continuous_snd)))
    refine h₁.congr fun r => ?_
    rw [← coord_smul, ← coord_add, coordEquiv_symm_coord]
  have h₂ : Tendsto (fun r : K × Z => a + r.1 • g r.2) (𝓝 0 ×ˢ 𝓝 z₀) (𝓝 a) := by
    have h₃ : Tendsto (fun r : K × Z => (r.1, g r.2)) (𝓝 0 ×ˢ 𝓝 z₀) (𝓝 (0, g z₀)) := by
      rw [nhds_prod_eq]
      exact tendsto_id.prodMap hg
    simpa [Function.comp_def] using (h.tendsto (0, g z₀)).comp h₃
  exact (h₂.eventually hU).filter_mono (prod_mono_left _ nhdsWithin_le_nhds)

/-- Let `f` be strictly differentiable at `a` with the derivative `A`, and let `O` be a
neighbourhood of `a`. For all `x` near `x₀` and all small `ε > 0`, the point `a + ε x` belongs to
`O`, and the value of `f` at this point is `f a + ε y` for an element `y` near `A x₀`. -/
theorem _root_.CoordSpace.HasSD.relTendsto {f : X → Y} {A : Matrix (Idx K Y) (Idx K X) K}
    (hA : HasSD f A a) {O : Set X} (hO : O ∈ 𝓝 a) (h₀ : A.mulVec (coord K x₀) = coord K y₀) :
    RelTendsto (fun (ε : K) x y => a + ε • x ∈ O ∧ f (a + ε • x) = f a + ε • y) x₀ y₀ := by
  refine RelTendsto.and (Q := fun ε q => a + ε • q.1 ∈ O)
    (relTendsto_of_error (fun ε' hε' => ?_) h₀) (eventually_add_smul_mem hO continuousAt_fst)
  obtain ⟨δ, hδ, h⟩ := hA ε' hε'
  refine ⟨δ / 2, by positivity, fun r hr hrδ ε x hε hx => ?_⟩
  refine ⟨ε⁻¹ • (f (a + ε • x) - f a), ?_, fun i => ?_⟩
  · simp only [smul_inv_smul₀ hε.ne', add_sub_cancel]
  · have h₁ := h (a + ε • x) a (fun i => ?_) (fun i => ?_) r hr (fun i => ?_) i
    · rwa [add_sub_cancel_left, ← smul_inv_smul₀ hε.ne' (f (a + ε • x) - f a)] at h₁
    · rw [add_sub_cancel_left]
      exact (hx i).trans_lt (by linarith)
    · simpa using hδ
    · rw [add_sub_cancel_left]
      exact hx i

/-- Let `f : X → X` be a definable map that is strictly differentiable at `a` with the invertible
derivative `A`, let `y₀ = A x₀`, and let `O` be a neighbourhood of `a`. Then for all `y` near `y₀`
and all small `ε > 0` there is an element `x` near `x₀` such that `a + ε x` belongs to `O` and the
value of `f` at this point is `f a + ε y`. -/
theorem _root_.CoordSpace.HasSD.relTendsto_inverse {f : X → X}
    (hf : L.DefinableOver (univ : Set K) f) {A : Matrix (Idx K X) (Idx K X) K}
    (hA : HasSD f A a) (h : IsUnit A.det) {O : Set X} (hO : O ∈ 𝓝 a) {y₀ : X}
    (h₀ : A.mulVec (coord K x₀) = coord K y₀) :
    RelTendsto (fun (ε : K) y x => a + ε • x ∈ O ∧ f (a + ε • x) = f a + ε • y) y₀ x₀ := by
  refine RelTendsto.and (Q := fun ε q => a + ε • q.2 ∈ O)
    (relTendsto_of_error (B := A⁻¹) (fun ε' hε' => ?_) (by
      rw [← h₀, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]))
    (eventually_add_smul_mem hO continuousAt_snd)
  obtain ⟨η, hη, h₁⟩ := hA.exists_inverse hf h hε'
  refine ⟨η, hη, fun r hr hrη ε y hε hy => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h₁ r hrη (f a + ε • y) (by simpa using hy)
  refine ⟨ε⁻¹ • (x - a), ?_, fun i => ?_⟩
  · simp only [smul_inv_smul₀ hε.ne', add_sub_cancel, hx]
  · have h₂ := hx' i
    rwa [add_sub_cancel_left, ← smul_inv_smul₀ hε.ne' (x - a)] at h₂

/-- An equation `Φ (x, y) = z` can be solved for `y` to first order: let `Φ` be a definable map with
values in the space `Y` that is strictly differentiable at `(a, b)`, let the partial derivative with
respect to `y` be invertible, let `z₀` be the image of `(x₀, y₀)` under the derivative, and let `O`
be a neighbourhood of `(a, b)`. Then for all `(x, z)` near `(x₀, z₀)` and all small `ε > 0` there is
an element `y` near `y₀` such that `(a + ε x, b + ε y)` belongs to `O` and the value of `Φ` at this
point is `Φ (a, b) + ε z`. -/
theorem _root_.CoordSpace.HasSD.relTendsto_implicit [PlotSpace L K Y] [DefinableCoord L K Y]
    {Φ : X × Y → Y} (hΦ : L.DefinableOver (univ : Set K) Φ)
    {A : Matrix (Idx K Y) (Idx K (X × Y)) K} {b z₀ : Y} (hA : HasSD Φ A (a, b))
    (h : IsUnit A.sndPart.det) {O : Set (X × Y)} (hO : O ∈ 𝓝 (a, b))
    (h₀ : A.mulVec (coord K (x₀, y₀)) = coord K z₀) :
    RelTendsto (fun (ε : K) (r : X × Y) y => (a + ε • r.1, b + ε • y) ∈ O ∧
      Φ (a + ε • r.1, b + ε • y) = Φ (a, b) + ε • r.2) (x₀, z₀) y₀ := by
  -- apply the previous theorem to the map `(x, y) ↦ (x, Φ (x, y))`
  have hB : (Matrix.fromRows (Matrix.fromCols 1 0) A :
      Matrix (Idx K X ⊕ Idx K Y) (Idx K X ⊕ Idx K Y) K) =
      Matrix.fromBlocks 1 0 A.fstPart A.sndPart := by
    ext (i | i) (j | j) <;> rfl
  have h₁ := (HasSD.prodMk (HasSD.fst (K := K) (a, b)) hA).relTendsto_inverse (L := L)
    (.prodMk .fst hΦ) (x₀ := (x₀, y₀)) (y₀ := (x₀, z₀)) (by
      change IsUnit (Matrix.det (Matrix.fromRows (Matrix.fromCols 1 0) A :
        Matrix (Idx K X ⊕ Idx K Y) (Idx K X ⊕ Idx K Y) K))
      rwa [hB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]) hO (by
      have h₂ : (Matrix.fromCols (1 : Matrix (Idx K X) (Idx K X) K) 0).mulVec
          (coord K (x₀, y₀)) = coord K x₀ := by
        rw [Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
        rfl
      rw [Matrix.fromRows_mulVec, h₀, h₂]
      ext (i | i) <;> rfl)
  intro N hN
  filter_upwards [h₁ _ (prod_mem_nhds univ_mem hN)] with r ⟨y, hy, hyO, hy'⟩
  change (a + r.1 • y.1, b + r.1 • y.2) ∈ O at hyO
  obtain ⟨h₂, h₃⟩ : a + r.1 • y.1 = a + r.1 • r.2.1 ∧
      Φ (a + r.1 • y.1, b + r.1 • y.2) = Φ (a, b) + r.1 • r.2.2 := Prod.ext_iff.1 hy'
  rw [h₂] at hyO h₃
  exact ⟨y.2, hy.2, hyO, h₃⟩

end HasSD

end FirstOrder.Language
