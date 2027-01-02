module

public import Formalized.P0010.LabelGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.P0010.VectorLemma
import Mathlib.Topology.Algebra.Order.Field

/-!
# Labels and multiplication by matrices

This file adds a multiplication to the labels of `Formalized.P0010.LabelGroup`. For every element
`ζ` of an infinitesimal neighbourhood of `0` in `K^d` there is an invertible matrix `mat ζ` with
bounded entries, such that for generic and independent `ζ` and `ξ` the label of the product
`mat ζ * ξ` is algebraic in the strongly minimal structure `M` over the labels of `ζ` and `ξ` and
finitely many fixed elements (`P0010.BigPair.LabelField`). So multiplication by the matrices `mat ζ`
can be seen in `M` up to finitely many possibilities. If `ζ` varies, then `mat ζ * ξ` takes
infinitely many values.

In the notation of `P0010.BigPair.Theta` let `der t` be the slope of the curve through the point
`(p, q)` with the parameter `(t, kap t)`. Then `mat ζ` is the product of `der (lab ζ)` and the
inverse of `der b₁` (`Theta.mat`). It maps `w` to `w + ζ`. Since `lab ζ` is infinitesimally near
`b₁`, this matrix is near the identity matrix, and its entries are bounded by `2`. The statement on
the labels follows from the theorem on calculations with slopes (`Theta.mem_acl_of_firstOrder`): if
the curve with the parameter `b` has the value `y` at `z`, and the curve with the parameter
`(lab ζ, kap (lab ζ))` has the value `m` at `z`, then the relation between `y` and `m` computes the
product with `mat ζ` to first order. This relation maps `w + ξ` to
`mat ζ * (w + ξ) = w + ζ + mat ζ * ξ`. So the label of `ζ + mat ζ * ξ` is algebraic over the labels
of `ζ` and `ξ`, and by the rules for the addition (`LabelGroup.lab_mem_acl`) the same holds for the
label of `mat ζ * ξ`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy
open ClosureOperator (mem_closure_trans)

universe u v u' v' w

namespace P0010

namespace BigPair

/-- Labels in `M` for the elements of an infinitesimal neighbourhood of `0` in the additive group
`K^d`, together with invertible matrices `mat ζ` with bounded entries such that multiplication by
`mat ζ` is algebraic in `M` over the label of `ζ`. -/
structure LabelField {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K]
    [TopologicalSpace K] [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w}
    [L'.Structure M] {d : ℕ} (BP : BigPair L K κ L' M d) extends LabelGroup BP where
  /-- The entries of the matrix that belongs to an element of `K^d`. -/
  mat : (Fin d → K) → Fin d → Fin d → K
  definable_mat : L.DefinableOver D₀ mat
  isUnit_mat : ∀ ζ ∈ mon L D₀ (0 : Fin d → K), IsUnit (Matrix.of (mat ζ)).det
  /-- The entries of the matrices are bounded. -/
  abs_mat_le : ∀ ζ ∈ mon L D₀ (0 : Fin d → K), ∀ i j, |mat ζ i j| ≤ 2
  /-- For generic `ζ` and `ξ` the label of the product of the matrix `mat ζ` and `ξ` is algebraic
  over the labels of `ζ` and `ξ`. -/
  lab_mat : ∀ ζ ∈ mon L D₀ (0 : Fin d → K), ∀ ξ ∈ mon L D₀ (0 : Fin d → K), IsGen L D₀ (ζ, ξ) →
    lab ((Matrix.of (mat ζ)).mulVec ξ) ∈ L'.acl M (B ∪ {lab ζ, lab ξ})
  /-- For fixed `ξ` the product of `mat ζ` and `ξ` depends on `ζ`. -/
  mat_notMem : ∀ D ⊇ D₀, #D < κ → ∀ ξ ∈ mon L D₀ (0 : Fin d → K), ∀ ζ ∈ mon L D₀ (0 : Fin d → K),
    IsGen L D (ξ, ζ) → ¬ crd ((Matrix.of (mat ζ)).mulVec ξ) ⊆ L.dcl K (D ∪ crd ξ)

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] in
/-- If the entries of an invertible matrix are definable over `A`, then so are the entries of its
inverse. -/
theorem inv_apply_mem_dcl {A : Set K} {S : Matrix (Fin d) (Fin d) K}
    (hS : ∀ i l, S i l ∈ L.dcl K A) (h : IsUnit S.det) (k j : Fin d) : S⁻¹ k j ∈ L.dcl K A := by
  have h₁ : ∀ i, (1 : Matrix (Fin d) (Fin d) K) i j ∈ L.dcl K A := fun i => by
    rw [Matrix.one_apply]
    split_ifs
    · exact DefinableOver.mem_dcl .one
    · exact DefinableOver.mem_dcl .zero
  -- the column with the index `j` is the solution of a linear equation
  have h₂ : L.DefinableOver A fun p : K × K => ∃ x : Fin d → K,
      (Matrix.of fun i l => S i l).mulVec x = (fun i => (1 : Matrix (Fin d) (Fin d) K) i j) ∧
        x k = p.2 :=
    .exists_tuple (.and (.eq_tuple (.mulVec (.pi fun i => .pi fun l => .const (hS i l)) .snd)
      (.const_tuple h₁)) (by fun_prop))
  refine DefinableOver.mem_dcl (.of_graph
    ((congrArg (L.DefinableOver A) (funext fun p => propext ⟨?_, fun h₃ => ?_⟩)).mp h₂))
  · rintro ⟨x, hx, hxk⟩
    have h₃ : S.mulVec x = fun i => (1 : Matrix (Fin d) (Fin d) K) i j := hx
    rw [← hxk, ← Matrix.one_mulVec x, ← Matrix.nonsing_inv_mul _ h, ← Matrix.mulVec_mulVec, h₃]
    exact (congrFun (congrFun (Matrix.mul_one S⁻¹) k) j).symm
  · refine ⟨fun l => S⁻¹ l j, ?_, h₃⟩
    ext i
    exact congrFun (congrFun (Matrix.mul_nonsing_inv _ h) i) j

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] in
/-- If the entries of a matrix are definable over `D`, then the coordinates of the image of `x` are
definable over `D` and `x`. -/
theorem crd_mulVec_subset {D : Set K} {S : Matrix (Fin d) (Fin d) K}
    (hS : ∀ i l, S i l ∈ L.dcl K D) (x : Fin d → K) : crd (S.mulVec x) ⊆ L.dcl K (D ∪ crd x) :=
  DefinableOver.crd_subset (f := fun y : Fin d → K => (Matrix.of fun i l => S i l).mulVec y)
    (.mulVec (.pi fun i => .pi fun l => .const (hS i l)) .id) x

omit [OrderTopology K] in
/-- If the entries of an invertible matrix are definable over `D`, then the matrix maps generic
elements over `D` to generic elements over `D`. -/
theorem isGen_mulVec {D : Set K} {S : Matrix (Fin d) (Fin d) K} (hS : ∀ i l, S i l ∈ L.dcl K D)
    (h : IsUnit S.det) {x : Fin d → K} (hx : IsGen L D x) : IsGen L D (S.mulVec x) := by
  refine hx.of_crd_subset rfl ?_
  have h₁ := crd_mulVec_subset (inv_apply_mem_dcl hS h) (S.mulVec x)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec] at h₁

/-! ### The relation for the multiplication -/

section Multiplication

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] (E : ExcellentFamily L M)

/-- The relation between `x`, `y` and `m` that is used for the multiplication by a matrix: there is
an element `z` such that `y` and `m` are the values at `z` of the curves with the parameters
`(b₁, b₂)` and `(e₁, e₂)`. It does not depend on `x`. -/
def _root_.Trichotomy.ExcellentFamily.multiplication (b₁ b₂ e₁ e₂ : M) : Set (M × (M × M)) :=
  {u | ∃ z : M, ((z, u.2.1), (b₁, b₂)) ∈ E.I ∧ ((z, u.2.2), (e₁, e₂)) ∈ E.I}

variable {E} {A : Set M} {b₁ b₂ e₁ e₂ : M}

/-- The relation for the multiplication is definable over its parameters. -/
theorem _root_.Trichotomy.ExcellentFamily.isDefinableSetOver_multiplication (hb₁ : b₁ ∈ A)
    (hb₂ : b₂ ∈ A) (he₁ : e₁ ∈ A) (he₂ : e₂ ∈ A) :
    L.IsDefinableSetOver A (E.multiplication b₁ b₂ e₁ e₂) := by
  have hle := (L.dcl M).le_closure A
  have hb₁ := hle hb₁
  have hb₂ := hle hb₂
  have he₁ := hle he₁
  have he₂ := hle he₂
  exact .exists_elem (.and (E.definableOver_mem (by fun_prop (disch := assumption)))
    (E.definableOver_mem (by fun_prop (disch := assumption))))

/-- If `(x, y, m)` satisfies the relation for the multiplication, then each of `y` and `m` is
algebraic over the parameters and the other one. -/
theorem _root_.Trichotomy.ExcellentFamily.mem_acl_of_mem_multiplication (hb₁ : b₁ ∈ A)
    (hb₂ : b₂ ∈ A) (he₁ : e₁ ∈ A) (he₂ : e₂ ∈ A) {x y m : M}
    (h : (x, (y, m)) ∈ E.multiplication b₁ b₂ e₁ e₂) :
    m ∈ L.acl M (A ∪ {x, y}) ∧ y ∈ L.acl M (A ∪ {x, m}) := by
  obtain ⟨z, h₁, h₂⟩ := h
  have key : ∀ {S : Set M} {a b c t : M}, t ∈ L.acl M {a, b, c} → a ∈ L.acl M S → b ∈ L.acl M S →
      c ∈ L.acl M S → t ∈ L.acl M S := fun h ha hb hc =>
    mem_closure_trans (by rintro _ (rfl | rfl | rfl) <;> assumption) h
  constructor
  · have hle := (L.acl M).le_closure (A ∪ {x, y})
    exact key (E.y_mem_acl h₂) (key (E.x_mem_acl h₁) (hle (by simp)) (hle (.inl hb₁))
      (hle (.inl hb₂))) (hle (.inl he₁)) (hle (.inl he₂))
  · have hle := (L.acl M).le_closure (A ∪ {x, m})
    exact key (E.y_mem_acl h₁) (key (E.x_mem_acl h₂) (hle (by simp)) (hle (.inl he₁))
      (hle (.inl he₂))) (hle (.inl hb₁)) (hle (.inl hb₂))

end Multiplication

/-! ### The matrices -/

namespace Theta

variable {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} {C : BP.Curves E} (Θ : Theta C)

/-- The matrix that belongs to `ζ`: the slope of the curve through `(p, q)` whose parameter is the
label of `ζ`, multiplied by the inverse of the slope of the curve with the parameter `b`. -/
noncomputable def mat (ζ : Fin d → K) : Fin d → Fin d → K := fun i j =>
  (Θ.der (BP.emb (Θ.lab ζ)) * (Θ.der (BP.emb C.b.1))⁻¹) i j

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The slope of the curve with the parameter `b` is the value of `der` at `b₁`. -/
private theorem der_b :
    Θ.der (BP.emb C.b.1) = C.slope (BP.emb C.p, (BP.emb C.b.1, BP.emb C.b.2)) := by
  rw [der, Θ.kap_b]

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of `b₁` are definable over `D₀`. -/
private theorem crd_b_subset : crd (BP.emb C.b.1) ⊆ L.dcl K Θ.D₀ :=
  Subset.trans (by rw [D₀, crd_prodMk]; exact fun x hx => .inl (.inr (.inl hx)))
    ((L.dcl K).le_closure _)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The slope of the curve with the parameter `b` is invertible. -/
private theorem isUnit_der_b : IsUnit (Θ.der (BP.emb C.b.1)).det := by
  rw [der_b]
  exact C.isUnit_x _ C.mem_O

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The matrix that belongs to `ζ` maps the image of a vector under the slope of the curve with the
parameter `b` to its image under the slope of the curve whose parameter is the label of `ζ`. -/
theorem mat_mulVec_der (ζ x : Fin d → K) :
    (Matrix.of (Θ.mat ζ)).mulVec ((Θ.der (BP.emb C.b.1)).mulVec x) =
      (Θ.der (BP.emb (Θ.lab ζ))).mulVec x := by
  change (Θ.der (BP.emb (Θ.lab ζ)) * (Θ.der (BP.emb C.b.1))⁻¹).mulVec _ = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ Θ.isUnit_der_b,
    Matrix.mul_one]

/-- The matrix that belongs to `ζ` maps the vector `w` to `w + ζ`. -/
theorem mat_mulVec_w {ζ : Fin d → K} (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K)) :
    (Matrix.of (Θ.mat ζ)).mulVec Θ.w = Θ.w + ζ := by
  have h := Θ.unlab_lab hζ
  rw [Θ.w_eq, ← Θ.der_b, mat_mulVec_der, Θ.der_b, ← Θ.w_eq]
  rw [unlab, sub_eq_iff_eq_add] at h
  rw [h, add_comm]

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The entries of the slope of the curve with the parameter `b` are definable over `D₀`. -/
private theorem der_b_apply_mem (i l : Fin d) : Θ.der (BP.emb C.b.1) i l ∈ L.dcl K Θ.D₀ :=
  DefinableOver.mem_dcl (((DefinableOver.apply l).comp ((DefinableOver.apply i).comp
    (Θ.definableOver_der.mono Θ.crdP_subset))).comp (.const_point Θ.crd_b_subset))

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The product of the slope of the curve with the parameter `(t, kap t)` and the inverse of the
slope of the curve with the parameter `b` is a definable function of `t`. -/
private theorem definableOver_der_mul_inv : L.DefinableOver Θ.D₀ fun t i j =>
    (Θ.der t * (Θ.der (BP.emb C.b.1))⁻¹) i j := by
  have h := Θ.definableOver_der.mono Θ.crdP_subset
  refine .pi fun i => .pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine .sum fun k => ?_
  have h₁ := inv_apply_mem_dcl Θ.der_b_apply_mem Θ.isUnit_der_b k j
  fun_prop (disch := assumption)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The matrix that belongs to `ζ` is a definable function of `ζ`. -/
theorem definableOver_mat : L.DefinableOver Θ.D₀ Θ.mat :=
  Θ.definableOver_der_mul_inv.comp Θ.definableOver_lab

/-- For infinitesimal `ζ` the matrix that belongs to `ζ` is invertible. -/
theorem isUnit_mat {ζ : Fin d → K} (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K)) :
    IsUnit (Matrix.of (Θ.mat ζ)).det := by
  obtain ⟨e, he, -, hO, -⟩ := Θ.exists_lab hζ
  change IsUnit (Θ.der (BP.emb (Θ.lab ζ)) * (Θ.der (BP.emb C.b.1))⁻¹).det
  rw [Matrix.det_mul]
  refine IsUnit.mul ?_ (Matrix.isUnit_nonsing_inv_det _ Θ.isUnit_der_b)
  rw [der, ← he]
  exact C.isUnit_x _ hO

/-- For infinitesimal `ζ` the entries of the matrix that belongs to `ζ` are bounded by two. -/
theorem abs_mat_le {ζ : Fin d → K} (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K)) (i j : Fin d) :
    |Θ.mat ζ i j| ≤ 2 := by
  have hz : (Θ.v, Θ.w + ζ) ∈ mon L Θ.D₀ (Θ.v, Θ.w) :=
    prodMk_mem_mon_iff.2 ⟨mem_mon_self _, add_mem_mon_iff.2 hζ⟩
  have ht := (Θ.of_mem_mon hz).2.1
  rw [← Θ.emb_lab hζ] at ht
  -- the entry of the matrix is a continuous function of the label, and it is `0` or `1` at `b₁`
  have hf : L.DefinableOver Θ.D₀ fun t => (Θ.der t * (Θ.der (BP.emb C.b.1))⁻¹) i j :=
    (DefinableOver.apply j).comp ((DefinableOver.apply i).comp Θ.definableOver_der_mul_inv)
  have hc : ContinuousAt (fun t => (Θ.der t * (Θ.der (BP.emb C.b.1))⁻¹) i j)
      (BP.emb C.b.1) := by
    have h₁ := (Θ.of_mem_mon' (mem_mon_self _) (mem_mon_self _)).2.1
    simp only [Matrix.mul_apply]
    refine tendsto_finsetSum _ fun k _ => Tendsto.mul_const _ ?_
    exact continuousAt_pi.1 (continuousAt_pi.1 h₁ i) k
  have h₁ : |Θ.mat ζ i j - (Θ.der (BP.emb C.b.1) * (Θ.der (BP.emb C.b.1))⁻¹) i j| < 1 :=
    map_mem_mon hf Θ.crd_b_subset hc ht 1 (DefinableOver.mem_dcl .one) one_pos ()
  rw [Matrix.mul_nonsing_inv _ Θ.isUnit_der_b] at h₁
  have h₂ : |(1 : Matrix (Fin d) (Fin d) K) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  calc |Θ.mat ζ i j| = |(Θ.mat ζ i j - (1 : Matrix (Fin d) (Fin d) K) i j) +
        (1 : Matrix (Fin d) (Fin d) K) i j| := by rw [sub_add_cancel]
    _ ≤ 1 + 1 := (abs_add_le _ _).trans (add_le_add h₁.le h₂)
    _ = 2 := one_add_one_eq_two

/-- For infinitesimal `ζ` that are definable over `D`, the matrix that belongs to `ζ` maps generic
elements over `D` to generic elements over `D`. -/
theorem isGen_mat_mulVec {D : Set K} (hD : Θ.D₀ ⊆ L.dcl K D) {ζ : Fin d → K}
    (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K)) (hζD : crd ζ ⊆ L.dcl K D) {x : Fin d → K}
    (hx : IsGen L D x) : IsGen L D ((Matrix.of (Θ.mat ζ)).mulVec x) :=
  isGen_mulVec (S := Matrix.of (Θ.mat ζ)) (fun i j => DefinableOver.mem_dcl
    (((DefinableOver.apply j).comp ((DefinableOver.apply i).comp
      (Θ.definableOver_mat.mono_dcl hD))).comp (.const_point hζD))) (Θ.isUnit_mat hζ) hx

/-- For infinitesimal `ζ` the matrix that belongs to `ζ` maps infinitesimal elements to
infinitesimal elements. -/
theorem mat_mulVec_mem_mon {ζ ξ : Fin d → K} (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K))
    (hξ : ξ ∈ mon L Θ.D₀ (0 : Fin d → K)) :
    (Matrix.of (Θ.mat ζ)).mulVec ξ ∈ mon L Θ.D₀ (0 : Fin d → K) :=
  mulVec_mem_mon hξ (C := 2) fun i j => by simpa using Θ.abs_mat_le hζ i j

/-- For generic `ζ` and `ξ`, the label of `ζ + a ξ`, where `a` is the matrix that belongs to `ζ`, is
algebraic over the labels of `ζ` and `ξ` and the elements `p`, `q`, `b₁`, `b₂`. -/
private theorem lab_add_mat_mem_acl {ζ ξ : Fin d → K} (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K))
    (hξ : ξ ∈ mon L Θ.D₀ (0 : Fin d → K)) (h : IsGen L Θ.D₀ (ζ, ξ))
    (h' : IsGen L Θ.D₀ (ζ + (Matrix.of (Θ.mat ζ)).mulVec ξ)) :
    Θ.lab (ζ + (Matrix.of (Θ.mat ζ)).mulVec ξ) ∈
      L'.acl M ({C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab ξ, Θ.lab ζ}) := by
  obtain ⟨e, he, -, hO, hF, -⟩ := Θ.exists_lab hζ
  refine Θ.lab_mem_acl_of_firstOrder hξ hζ
    (by simpa using add_mem_mon hζ (Θ.mat_mulVec_mem_mon hζ hξ)) (isGen_prod_comm.1 h) h' he
    (J := E.multiplication C.b.1 C.b.2 (Θ.lab ζ) e)
    (ExcellentFamily.isDefinableSetOver_multiplication (by simp) (by simp) (by simp) (by simp))
    (fun x y m h => ExcellentFamily.mem_acl_of_mem_multiplication (by simp) (by simp) (by simp)
      (by simp) h) ?_
  -- `x₀` is the inverse image of `w + ξ` under the slope of the curve with the parameter `b`
  set x₀ := (Θ.der (BP.emb C.b.1))⁻¹.mulVec (Θ.w + ξ) with hx₀
  have h₁ : (Θ.der (BP.emb C.b.1)).mulVec x₀ = Θ.w + ξ := by
    rw [hx₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ Θ.isUnit_der_b, Matrix.one_mulVec]
  have h₂ : (Θ.der (BP.emb (Θ.lab ζ))).mulVec x₀ =
      Θ.w + (ζ + (Matrix.of (Θ.mat ζ)).mulVec ξ) := by
    rw [← mat_mulVec_der, h₁, Matrix.mulVec_add, Θ.mat_mulVec_w hζ, add_assoc]
  rw [der_b] at h₁
  rw [der, ← he] at h₂
  have h₃ := (C.relTendsto_value C.mem_O rfl).comap (a := (Θ.v, Θ.w + ξ)) (g := Prod.fst)
    continuousAt_fst rfl
  have h₄ := h₃.extend (C.relTendsto_point C.mem_O h₁) (g := fun q => q.1.2) (by fun_prop) rfl
  have h₅ := h₄.extend (C.relTendsto_value hO h₂) (g := fun q => q.2.2) (by fun_prop) rfl
  intro N hN
  filter_upwards [h₅ _ (prod_mem_nhds univ_mem hN)] with r hr
  obtain ⟨⟨⟨y', x'⟩, m'⟩, hm', ⟨h₆, h₇⟩, h₈⟩ := hr
  rw [hF] at h₈
  rw [C.F_apply] at h₇
  obtain ⟨⟨x₁, hx⟩, -⟩ := C.exists_emb h₆
  obtain ⟨⟨z₁, hz⟩, ⟨y₁, hy⟩, -⟩ := C.exists_emb h₇
  obtain ⟨-, ⟨m₁, hm⟩, -⟩ := C.exists_emb h₈
  rw [hz, hy] at h₇
  rw [hz, hm] at h₈
  exact ⟨m', hm'.2, x₁, y₁, m₁, ⟨z₁, C.mem_of_eq h₇.1 h₇.2, C.mem_of_eq h₈.1 h₈.2⟩, hx.symm,
    hy.symm, hm.symm⟩

/-- For generic `ζ` and `ξ`, the label of the product of `ξ` with the matrix that belongs to `ζ` is
algebraic over the labels of `ζ` and `ξ` and the elements `p`, `q`, `b₁`, `b₂`. -/
theorem lab_mat_mem_acl {ζ ξ : Fin d → K} (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K))
    (hξ : ξ ∈ mon L Θ.D₀ (0 : Fin d → K)) (h : IsGen L Θ.D₀ (ζ, ξ)) :
    Θ.lab ((Matrix.of (Θ.mat ζ)).mulVec ξ) ∈
      L'.acl M ({C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab ζ, Θ.lab ξ}) := by
  set x := (Matrix.of (Θ.mat ζ)).mulVec ξ with hx
  have hle := (L'.acl M).le_closure ({C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab ζ, Θ.lab ξ})
  have hxm : x ∈ mon L Θ.D₀ (0 : Fin d → K) := Θ.mat_mulVec_mem_mon hζ hξ
  -- the product `x` is generic over `D₀` and `ζ`
  have hxg : IsGen L (Θ.D₀ ∪ crd ζ) x :=
    Θ.isGen_mat_mulVec (subset_union_left.trans ((L.dcl K).le_closure _)) hζ
      (subset_union_right.trans ((L.dcl K).le_closure _)) (isGen_prod_iff.1 h).2
  have hζx : IsGen L Θ.D₀ (ζ, x) := isGen_prod_iff.2 ⟨(isGen_prod_iff.1 h).1, hxg⟩
  have h' : IsGen L Θ.D₀ (ζ + x) := by
    rw [add_comm]
    exact (isGen_add (isGen_prod_comm.1 hζx)).mono
      (subset_union_left.trans ((L.dcl K).le_closure _))
  -- the label of `x` is algebraic over the labels of `ζ` and `ζ + x`
  refine mem_closure_trans ?_ (Θ.labelGroup.lab_mem_acl hζ hxm hζx).2.2
  rintro u (hu | rfl | rfl)
  · exact hle (.inl hu)
  · exact hle (.inr (.inl rfl))
  · exact (L'.acl M).monotone (by grind) (Θ.lab_add_mat_mem_acl hζ hξ h h')

/-- If `ζ` is generic over `ξ` and the small set `D`, then the product of `ξ` with the matrix that
belongs to `ζ` is not definable over `ξ` and `D`. -/
theorem mat_notMem {D : Set K} (hD : Θ.D₀ ⊆ D) {ξ ζ : Fin d → K}
    (hζ : ζ ∈ mon L Θ.D₀ (0 : Fin d → K)) (h : IsGen L D (ξ, ζ)) :
    ¬ crd ((Matrix.of (Θ.mat ζ)).mulVec ξ) ⊆ L.dcl K (D ∪ crd ξ) := by
  intro hcrd
  have hD' : Θ.D₀ ⊆ L.dcl K D := hD.trans ((L.dcl K).le_closure _)
  have hS : ∀ i l, Θ.der (BP.emb C.b.1) i l ∈ L.dcl K D := fun i l =>
    (L.dcl K).monotone hD (Θ.der_b_apply_mem i l)
  have hS' := inv_apply_mem_dcl hS Θ.isUnit_der_b
  -- the vector `x` whose image under the slope of the curve with the parameter `b` is `ξ`
  set x := (Θ.der (BP.emb C.b.1))⁻¹.mulVec ξ with hx
  have hξx : (Θ.der (BP.emb C.b.1)).mulVec x = ξ := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ Θ.isUnit_der_b, Matrix.one_mulVec]
  -- the label of `ζ` and `x` are generic and independent
  have h₁ : IsGen L (D ∪ crd ξ) (BP.emb (Θ.lab ζ)) :=
    (Θ.labelGroup.isGen_lab_iff (hD'.trans ((L.dcl K).monotone subset_union_left)) hζ).2
      (isGen_prod_iff.1 h).2
  have h₂ : IsGen L D (BP.emb (Θ.lab ζ), x) := by
    refine isGen_prod_comm.1 (isGen_prod_iff.2 ⟨isGen_mulVec hS'
      (Matrix.isUnit_nonsing_inv_det _ Θ.isUnit_der_b) (isGen_prod_iff.1 h).1, h₁.mono ?_⟩)
    exact union_subset (subset_union_left.trans ((L.dcl K).le_closure _))
      (crd_mulVec_subset hS' ξ)
  -- so the image of `x` under the slope that belongs to `ζ` is generic over `x`
  obtain ⟨e, he, -, hO, hF, -⟩ := Θ.exists_lab hζ
  have h₃ := (isGen_prod_iff.1 (C.recover (Θ.crdP_subset.trans hD') hO hF h₂).2).2
  have h₄ : (C.slope (BP.emb C.p, (BP.emb (Θ.lab ζ), BP.emb e))).mulVec x =
      (Matrix.of (Θ.mat ζ)).mulVec ξ := by
    rw [he]
    change (Θ.der (BP.emb (Θ.lab ζ))).mulVec x = _
    rw [← mat_mulVec_der, hξx]
  rw [h₄] at h₃
  refine disjoint_left.1 h₃.2.disjoint_closure_base (mem_range_self (⟨0, BP.d_pos⟩ : Fin d))
    (mem_closure_trans ?_ (hcrd (mem_range_self _)))
  refine union_subset (subset_union_left.trans ((L.dcl K).le_closure _)) ?_
  have h₅ := crd_mulVec_subset hS x
  rwa [hξx] at h₅

/-- The labels and the matrices that are given by the functions `θ` and `der`. -/
noncomputable def labelField : BP.LabelField where
  toLabelGroup := Θ.labelGroup
  mat := Θ.mat
  definable_mat := Θ.definableOver_mat
  isUnit_mat _ := Θ.isUnit_mat
  abs_mat_le _ := Θ.abs_mat_le
  lab_mat _ hζ _ hξ := Θ.lab_mat_mem_acl hζ hξ
  mat_notMem _ hD _ _ _ _ hζ := Θ.mat_notMem hD hζ

end Theta

/-- If there is an excellent family in `M`, then there are labels in `M` for the elements of an
infinitesimal neighbourhood of `0` in `K^d`, and invertible matrices with bounded entries, such that
the addition of `K^d` and the multiplication by these matrices are algebraic in `M`. -/
theorem exists_labelField (BP : BigPair L K κ L' M d) (E : ExcellentFamily L' M) :
    Nonempty BP.LabelField := by
  obtain ⟨C⟩ := exists_curves BP E
  obtain ⟨Θ⟩ := C.exists_theta
  exact ⟨Θ.labelField⟩

end BigPair

end P0010
