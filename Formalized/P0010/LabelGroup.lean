module

public import Formalized.Common.Generic.RelTendsto
public import Formalized.P0010.Theta
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.P0010.Calculation
import Formalized.P0010.CountLemmaAux
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Labels for the elements of an infinitesimal group

Let `M` be a strongly minimal structure whose elements are points of `K^d`, where `K` is a saturated
o-minimal field (`P0010.BigPair`). In this file the elements `ξ` of an infinitesimal neighbourhood
of `0` in the additive group `K^d` get labels `lab ξ` in `M`, such that `ξ` and `lab ξ` are
definable from each other in `K`, and the label of a generic sum `ξ + η` is algebraic in `M` over
the labels of `ξ` and `η` and finitely many fixed elements (`P0010.BigPair.LabelGroup`). So the
addition of `K^d` near `0` can be seen in the structure `M` up to finitely many possibilities. The
existence of such labels (`P0010.BigPair.exists_labelGroup`) is the only information on the pair
`(M, K)` that is used in the construction of the group.

The label of `ξ` is the parameter of a curve: let `(p, q)`, `b`, `v`, `w` and `θ` be as in
`P0010.BigPair.Curves` and `P0010.BigPair.Theta`. Then `lab ξ = θ(v, w + ξ)` is the parameter near
`b₁` of the curve through `(p, q)` whose slope at `p` maps `v` to `w + ξ` (`Theta.lab`).

For the label of a sum we use that calculations with slopes are algebraic in `M`
(`Theta.mem_acl_of_firstOrder`). Let `t = lab η`, and let `e = (t, kap t)`. For a point `x` near `p`
let `z` and `z'` be the values at `x` of the curves with the parameters `b` and `e`. If
`x = p + ε v`, then `z` is approximately `q + ε w`, and `z'` is approximately `q + ε (w + η)`. The
values at the fixed point `p` of the curves with parameters near `b` are used to add and subtract:
if `F(p, (r, b₂)) = y`, `F(p, (r', b₂)) = z` and `F(p, (r', l)) = z'`, then `m = F(p, (r, l))` is
approximately `y - z + z'`. So the relation between `x`, `y` and `m` (`ExcellentFamily.addition`)
computes `w + ξ + η` from `w + ξ` to first order (`Curves.relTendsto_sum`).
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy
open ClosureOperator (mem_closure_trans)

universe u v u' v' w

namespace P0010

namespace BigPair

section Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

/-- Labels in `M` for the elements of an infinitesimal neighbourhood of `0` in the additive group
`K^d`: an element and its label are definable from each other in `K`, and the label of a generic sum
is algebraic in `M` over the labels of the summands and finitely many fixed elements. -/
structure LabelGroup (BP : BigPair L K κ L' M d) where
  /-- The set of parameters over which the labels are defined. -/
  D₀ : Set K
  small : #D₀ < κ
  /-- The finite set of the fixed elements of `M`. -/
  B : Set M
  finite_B : B.Finite
  crds_B : BP.crds B ⊆ L.dcl K D₀
  /-- The label of an element of `K^d`. It has a meaning only for infinitesimal elements. -/
  lab : (Fin d → K) → M
  definable_lab : L.DefinableOver D₀ fun ξ => BP.emb (lab ξ)
  /-- The element with a given label. -/
  unlab : (Fin d → K) → Fin d → K
  definable_unlab : L.DefinableOver D₀ unlab
  unlab_lab : ∀ ξ ∈ mon L D₀ (0 : Fin d → K), unlab (BP.emb (lab ξ)) = ξ
  /-- The label of a generic sum is algebraic over the labels of the summands. -/
  lab_add : ∀ ξ ∈ mon L D₀ (0 : Fin d → K), ∀ η ∈ mon L D₀ (0 : Fin d → K), IsGen L D₀ (ξ, η) →
    lab (ξ + η) ∈ L'.acl M (B ∪ {lab ξ, lab η})

namespace LabelGroup

variable {BP : BigPair L K κ L' M d} (G : BP.LabelGroup) {ξ : Fin d → K}

/-- An infinitesimal element is determined by its label. -/
theorem injOn_lab : InjOn G.lab (mon L G.D₀ (0 : Fin d → K)) := fun ξ hξ η hη h => by
  rw [← G.unlab_lab ξ hξ, h, G.unlab_lab η hη]

/-- The coordinates of the label of `ξ` are definable over `D₀` and `ξ`. -/
theorem crd_lab_subset (ξ : Fin d → K) : crd (BP.emb (G.lab ξ)) ⊆ L.dcl K (G.D₀ ∪ crd ξ) :=
  G.definable_lab.crd_subset ξ

/-- The coordinates of an infinitesimal element are definable over `D₀` and its label. -/
theorem crd_subset (hξ : ξ ∈ mon L G.D₀ (0 : Fin d → K)) :
    crd ξ ⊆ L.dcl K (G.D₀ ∪ crd (BP.emb (G.lab ξ))) := by
  simpa only [G.unlab_lab ξ hξ] using G.definable_unlab.crd_subset (BP.emb (G.lab ξ))

end LabelGroup

end Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

/-! ### Rules for labels -/

omit [OrderTopology K] in
/-- If `ξ` and `η` are generic and independent over `D`, then `ξ + η` is generic over `D` and
`η`. -/
theorem isGen_add {D : Set K} {ξ η : Fin d → K} (h : IsGen L D (ξ, η)) :
    IsGen L (D ∪ crd η) (ξ + η) :=
  (isGen_prod_iff.1 (isGen_prod_comm.1 h)).2.add_right
    (subset_union_right.trans ((L.dcl K).le_closure _))

namespace LabelGroup

variable {BP : BigPair L K κ L' M d} (G : BP.LabelGroup) {A : Set M} {D : Set K} {ξ η : Fin d → K}

omit [OrderTopology K] [DefinableField L K] in
/-- The label of an infinitesimal element `ξ` is generic over `D` if and only if `ξ` is. -/
theorem isGen_lab_iff (hD : G.D₀ ⊆ L.dcl K D) (hξ : ξ ∈ mon L G.D₀ (0 : Fin d → K)) :
    IsGen L D (BP.emb (G.lab ξ)) ↔ IsGen L D ξ :=
  ⟨fun h => h.of_crd_subset rfl ((G.crd_lab_subset ξ).trans (dcl_union_subset_left hD _)),
    fun h => h.of_crd_subset rfl ((G.crd_subset hξ).trans (dcl_union_subset_left hD _))⟩

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of the fixed elements and of the label of `η` are definable over `D₀` and
`η`. -/
theorem crds_union_lab_subset (η : Fin d → K) :
    BP.crds (G.B ∪ {G.lab η}) ⊆ L.dcl K (G.D₀ ∪ crd η) := by
  rw [crds_union, crds_singleton]
  exact union_subset (G.crds_B.trans ((L.dcl K).monotone subset_union_left)) (G.crd_lab_subset η)

omit [OrderTopology K] [DefinableField L K] in
/-- The label of an infinitesimal element that is generic over `D` is not algebraic in `M` over a
set whose coordinates are definable over `D`. -/
theorem lab_notMem_acl (hD : G.D₀ ⊆ L.dcl K D) (hA : BP.crds A ⊆ L.dcl K D)
    (hξ : ξ ∈ mon L G.D₀ (0 : Fin d → K)) (h : IsGen L D ξ) : G.lab ξ ∉ L'.acl M A :=
  notMem_acl hA ((G.isGen_lab_iff hD hξ).2 h)

omit [OrderTopology K] in
/-- For infinitesimal elements `ξ`, `η` that are generic and independent, each of the labels of `ξ`,
`η` and `ξ + η` is algebraic in `M` over the other two and the finitely many fixed elements. -/
theorem lab_mem_acl (hξ : ξ ∈ mon L G.D₀ (0 : Fin d → K)) (hη : η ∈ mon L G.D₀ (0 : Fin d → K))
    (h : IsGen L G.D₀ (ξ, η)) :
    G.lab (ξ + η) ∈ L'.acl M (G.B ∪ {G.lab ξ, G.lab η}) ∧
    G.lab ξ ∈ L'.acl M (G.B ∪ {G.lab η, G.lab (ξ + η)}) ∧
    G.lab η ∈ L'.acl M (G.B ∪ {G.lab ξ, G.lab (ξ + η)}) := by
  have hc := BP.sm.isPregeometry_acl
  -- the second claim, for arbitrary `ξ` and `η`, follows from the first one by exchange
  have key : ∀ {ξ η : Fin d → K}, ξ ∈ mon L G.D₀ (0 : Fin d → K) →
      η ∈ mon L G.D₀ (0 : Fin d → K) → IsGen L G.D₀ (ξ, η) →
      G.lab ξ ∈ L'.acl M (G.B ∪ {G.lab η, G.lab (ξ + η)}) := by
    intro ξ η hξ hη h
    have h₂ : G.lab (ξ + η) ∉ L'.acl M (G.B ∪ {G.lab η}) :=
      G.lab_notMem_acl (subset_union_left.trans ((L.dcl K).le_closure _))
        (G.crds_union_lab_subset η) (by simpa using add_mem_mon hξ hη) (isGen_add h)
    have h₃ : G.lab (ξ + η) ∈ L'.acl M (G.B ∪ {G.lab η} ∪ {G.lab ξ}) :=
      (L'.acl M).monotone (by grind) (G.lab_add ξ hξ η hη h)
    exact (L'.acl M).monotone (by grind) (hc.hasSteinitzExchange _ ⟨h₃, h₂⟩)
  refine ⟨G.lab_add ξ hξ η hη h, key hξ hη h, ?_⟩
  rw [add_comm]
  exact key hη hξ (isGen_prod_comm.1 h)

end LabelGroup

/-! ### Calculations of first order with the function `F` -/

namespace Curves

variable {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} (C : BP.Curves E)
  {x s₁ s₂ : Fin d → K}

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- If `(x, s) ∈ O`, then `x`, the components of `s`, and the value of `F` are elements of `M`. -/
theorem exists_emb {y : Fin d → K} (h : (x, (s₁, s₂)) ∈ C.O ∧ C.F (x, (s₁, s₂)) = y) :
    (∃ x', x = BP.emb x') ∧ (∃ y', y = BP.emb y') ∧ (∃ t, s₁ = BP.emb t) ∧
      ∃ t, s₂ = BP.emb t := by
  obtain ⟨x', y', s, hx, hy, -⟩ := C.curve _ h.1
  obtain ⟨h₁, h₂, h₃⟩ : x = BP.emb x' ∧ s₁ = BP.emb s.1 ∧ s₂ = BP.emb s.2 := by
    simpa [Prod.ext_iff] using hx
  exact ⟨⟨x', h₁⟩, ⟨y', h.2.symm.trans hy⟩, ⟨s.1, h₂⟩, s.2, h₃⟩

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The function `F(x, ·)` for a fixed `x` is definable over the set of all elements. -/
private theorem definableOver_F (x : Fin d → K) :
    L.DefinableOver (Set.univ : Set K) fun s => C.F (x, s) :=
  (C.definable_F.mono (empty_subset _)).comp
    ((DefinableOver.const_point ((subset_univ _).trans ((L.dcl K).le_closure _))).prodMk .id)

omit [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- Let `(x, s) ∈ O`. If the point `x` is moved by `ε x'`, then the value of `F` is moved by `ε y'`,
where `y'` is near the image of `x'` under the slope. -/
theorem relTendsto_value (hz : (x, (s₁, s₂)) ∈ C.O) {x₀ y₀ : Fin d → K}
    (h : (C.slope (x, (s₁, s₂))).mulVec x₀ = y₀) :
    RelTendsto (fun (ε : K) x' y' => (x + ε • x', (s₁, s₂)) ∈ C.O ∧
      C.F (x + ε • x', (s₁, s₂)) = C.F (x, (s₁, s₂)) + ε • y') x₀ y₀ :=
  (C.hasSD _ hz).partial_fst.relTendsto (O := {x' | (x', (s₁, s₂)) ∈ C.O})
    ((by fun_prop : Continuous fun x' => (x', (s₁, s₂))).continuousAt.preimage_mem_nhds
      (C.isOpen_O.mem_nhds hz)) h

/-- Let `(x, s) ∈ O`. If the value of `F` is moved by `ε y'`, then one can move the point `x` by
`ε x'` for some `x'` near the inverse image of `y'` under the slope. -/
theorem relTendsto_point (hz : (x, (s₁, s₂)) ∈ C.O) {x₀ y₀ : Fin d → K}
    (h : (C.slope (x, (s₁, s₂))).mulVec x₀ = y₀) :
    RelTendsto (fun (ε : K) y' x' => (x + ε • x', (s₁, s₂)) ∈ C.O ∧
      C.F (x + ε • x', (s₁, s₂)) = C.F (x, (s₁, s₂)) + ε • y') y₀ x₀ :=
  (C.hasSD _ hz).partial_fst.relTendsto_inverse (O := {x' | (x', (s₁, s₂)) ∈ C.O})
    ((C.definable_F.mono (empty_subset _)).comp (.prodMk .id
      (.const_point ((subset_univ _).trans ((L.dcl K).le_closure _))))) (C.isUnit_x _ hz)
    ((by fun_prop : Continuous fun x' => (x', (s₁, s₂))).continuousAt.preimage_mem_nhds
      (C.isOpen_O.mem_nhds hz)) h

omit [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- Let `(x, s) ∈ O`. If the first component of `s` is moved by `ε r` and the second one by `ε l`,
then the value of `F` is moved by `ε y'`, where `y'` is near the image of `(r, l)` under the
derivative. -/
theorem relTendsto_param (hz : (x, (s₁, s₂)) ∈ C.O) {r₀ l₀ y₀ : Fin d → K}
    (h : (Matrix.of fun i j => C.DF (x, (s₁, s₂)) i (.inr j)).mulVec (Sum.elim r₀ l₀) = y₀) :
    RelTendsto (fun (ε : K) (q : (Fin d → K) × (Fin d → K)) y' =>
      (x, (s₁ + ε • q.1, s₂ + ε • q.2)) ∈ C.O ∧
      C.F (x, (s₁ + ε • q.1, s₂ + ε • q.2)) = C.F (x, (s₁, s₂)) + ε • y') (r₀, l₀) y₀ :=
  (C.hasSD _ hz).partial_snd.relTendsto (O := {s | (x, s) ∈ C.O})
    ((by fun_prop : Continuous fun s => (x, s)).continuousAt.preimage_mem_nhds
      (C.isOpen_O.mem_nhds hz)) (x₀ := (r₀, l₀)) h

/-- Let `(x, s) ∈ O`. If the value of `F` is moved by `ε y'`, then one can move the first component
of `s` by `ε r` for some `r` near the inverse image of `y'` under the derivative. -/
theorem relTendsto_fst (hz : (x, (s₁, s₂)) ∈ C.O) {r₀ y₀ : Fin d → K}
    (h : (Matrix.of fun i j => C.DF (x, (s₁, s₂)) i (.inr (.inl j))).mulVec r₀ = y₀) :
    RelTendsto (fun (ε : K) y' r => (x, (s₁ + ε • r, s₂)) ∈ C.O ∧
      C.F (x, (s₁ + ε • r, s₂)) = C.F (x, (s₁, s₂)) + ε • y') y₀ r₀ :=
  (C.hasSD _ hz).partial_snd.partial_fst.relTendsto_inverse (O := {r | (x, (r, s₂)) ∈ C.O})
    ((C.definableOver_F x).comp (.prodMk .id
      (.const_point ((subset_univ _).trans ((L.dcl K).le_closure _))))) (C.isUnit_fst _ hz)
    ((by fun_prop : Continuous fun r => (x, (r, s₂))).continuousAt.preimage_mem_nhds
      (C.isOpen_O.mem_nhds hz)) h

/-- Let `(x, s) ∈ O`. If the first component of `s` is moved by `ε r` and the value of `F` by
`ε y'`, then one can move the second component of `s` by `ε l`, where `l` is near the solution of
the corresponding linear equation. -/
theorem relTendsto_snd (hz : (x, (s₁, s₂)) ∈ C.O) {r₀ l₀ y₀ : Fin d → K}
    (h : (Matrix.of fun i j => C.DF (x, (s₁, s₂)) i (.inr j)).mulVec (Sum.elim r₀ l₀) = y₀) :
    RelTendsto (fun (ε : K) (q : (Fin d → K) × (Fin d → K)) l =>
      (x, (s₁ + ε • q.1, s₂ + ε • l)) ∈ C.O ∧
      C.F (x, (s₁ + ε • q.1, s₂ + ε • l)) = C.F (x, (s₁, s₂)) + ε • q.2) (r₀, y₀) l₀ :=
  (C.hasSD _ hz).partial_snd.relTendsto_implicit (O := {s | (x, s) ∈ C.O})
    (C.definableOver_F x) (C.isUnit_snd _ hz)
    ((by fun_prop : Continuous fun s => (x, s)).continuousAt.preimage_mem_nhds
      (C.isOpen_O.mem_nhds hz)) (x₀ := r₀) (y₀ := l₀) h

/-- **Addition of slopes.** Let `(x, s)` and `(x, e)` be points of `O` at which `F` has the same
value `q`, and let `w` and `w'` be the images of the vector `v` under the slopes there. For all
`(x', y')` near `(v, v₁)` and all small `ε > 0` there are `z`, `z'`, `r`, `r'`, `l` and an element
`m` near `v₁ - w + w'` such that the following holds: the values of `F` at `(x + ε x', s)` and at
`(x + ε x', e)` are `q + ε z` and `q + ε z'`, and the values of `F` at `(x, (s₁ + ε r, s₂))`,
`(x, (s₁ + ε r', s₂))`, `(x, (s₁ + ε r', s₂ + ε l))` and `(x, (s₁ + ε r, s₂ + ε l))` are
`q + ε y'`, `q + ε z`, `q + ε z'` and `q + ε m`. -/
theorem relTendsto_sum (hz : (x, (s₁, s₂)) ∈ C.O) {e₁ e₂ : Fin d → K} (he : (x, (e₁, e₂)) ∈ C.O)
    (hF : C.F (x, (e₁, e₂)) = C.F (x, (s₁, s₂))) {v v₁ w w' : Fin d → K}
    (hw : (C.slope (x, (s₁, s₂))).mulVec v = w) (hw' : (C.slope (x, (e₁, e₂))).mulVec v = w') :
    RelTendsto (fun (ε : K) (u : (Fin d → K) × (Fin d → K)) m => ∃ z z' r r' l : Fin d → K,
      ((x + ε • u.1, (s₁, s₂)) ∈ C.O ∧
        C.F (x + ε • u.1, (s₁, s₂)) = C.F (x, (s₁, s₂)) + ε • z) ∧
      ((x + ε • u.1, (e₁, e₂)) ∈ C.O ∧
        C.F (x + ε • u.1, (e₁, e₂)) = C.F (x, (s₁, s₂)) + ε • z') ∧
      ((x, (s₁ + ε • r, s₂)) ∈ C.O ∧
        C.F (x, (s₁ + ε • r, s₂)) = C.F (x, (s₁, s₂)) + ε • u.2) ∧
      ((x, (s₁ + ε • r', s₂)) ∈ C.O ∧
        C.F (x, (s₁ + ε • r', s₂)) = C.F (x, (s₁, s₂)) + ε • z) ∧
      ((x, (s₁ + ε • r', s₂ + ε • l)) ∈ C.O ∧
        C.F (x, (s₁ + ε • r', s₂ + ε • l)) = C.F (x, (s₁, s₂)) + ε • z') ∧
      ((x, (s₁ + ε • r, s₂ + ε • l)) ∈ C.O ∧
        C.F (x, (s₁ + ε • r, s₂ + ε • l)) = C.F (x, (s₁, s₂)) + ε • m))
      (v, v₁) (v₁ - w + w') := by
  set S₁ : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => C.DF (x, (s₁, s₂)) i (.inr (.inl j))
  set S₂ : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => C.DF (x, (s₁, s₂)) i (.inr (.inr j))
  have hS₁ : IsUnit S₁.det := C.isUnit_fst _ hz
  have hS₂ : IsUnit S₂.det := C.isUnit_snd _ hz
  have hS : ∀ r l : Fin d → K, (Matrix.of fun i j => C.DF (x, (s₁, s₂)) i (.inr j)).mulVec
      (Sum.elim r l) = S₁.mulVec r + S₂.mulVec l := fun r l => by
    ext i
    exact Fintype.sum_sum_type fun j => C.DF (x, (s₁, s₂)) i (.inr j) * Sum.elim r l j
  -- the solutions of the linear equations
  have hρ : ∀ y, S₁.mulVec (S₁⁻¹.mulVec y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS₁, Matrix.one_mulVec]
  have hl : S₂.mulVec (S₂⁻¹.mulVec (w' - w)) = w' - w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS₂, Matrix.one_mulVec]
  have h₁ := (C.relTendsto_value hz hw).comap (a := (v, v₁)) (g := Prod.fst) continuousAt_fst rfl
  have h₂ := h₁.extend (C.relTendsto_value he hw') (g := fun q => q.1.1) (by fun_prop) rfl
  have h₃ := h₂.extend (C.relTendsto_fst hz (hρ v₁)) (g := fun q => q.1.2) (by fun_prop) rfl
  have h₄ := h₃.extend (C.relTendsto_fst hz (hρ w)) (g := fun q => q.2.1.1) (by fun_prop) rfl
  have h₅ := h₄.extend (C.relTendsto_snd hz (r₀ := S₁⁻¹.mulVec w) (l₀ := S₂⁻¹.mulVec (w' - w))
    (y₀ := w') (by rw [hS, hρ, hl, add_sub_cancel])) (g := fun q => (q.2.2, q.2.1.1.2))
    (by fun_prop) rfl
  have h₆ := h₅.extend (C.relTendsto_param hz (r₀ := S₁⁻¹.mulVec v₁)
    (l₀ := S₂⁻¹.mulVec (w' - w)) (y₀ := v₁ - w + w') (by rw [hS, hρ, hl]; abel))
    (g := fun q => (q.2.1.1.2, q.2.2)) (by fun_prop) rfl
  intro N hN
  filter_upwards [h₆ _ (prod_mem_nhds univ_mem hN)] with q hq
  obtain ⟨⟨⟨⟨⟨⟨z, z'⟩, r⟩, r'⟩, l⟩, m⟩, hm, ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := hq
  exact ⟨m, hm.2, z, z', r, r', l, h₁, hF ▸ h₂, h₃, h₄, h₅, h₆⟩

end Curves

/-! ### Construction of the labels -/

namespace Theta

variable {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} {C : BP.Curves E} (Θ : Theta C)

open Classical in
/-- The label of an infinitesimal element `ξ` of `K^d` is the element `θ(v, w + ξ)` of `M`, that is,
the parameter of the curve through `(p, q)` whose slope maps `v` to `w + ξ`. If `θ(v, w + ξ)` is not
an element of `M`, the label is `p`. -/
noncomputable def lab (ξ : Fin d → K) : M :=
  if h : ∃ m, BP.emb m = Θ.θ (Θ.v, Θ.w + ξ) then h.choose else C.p

/-- For an infinitesimal pair `(v, w + ξ)` near `(v, w)` the label of `ξ` is `θ(v, w + ξ)`. -/
theorem emb_lab {ξ : Fin d → K} (hξ : ξ ∈ mon L Θ.D₀ (0 : Fin d → K)) :
    BP.emb (Θ.lab ξ) = Θ.θ (Θ.v, Θ.w + ξ) := by
  have h : ∃ m, BP.emb m = Θ.θ (Θ.v, Θ.w + ξ) := by
    have hz : (Θ.v, Θ.w + ξ) ∈ mon L Θ.D₀ (Θ.v, Θ.w) :=
      prodMk_mem_mon_iff.2 ⟨mem_mon_self _, add_mem_mon_iff.2 hξ⟩
    obtain ⟨s₁, -, h, -⟩ := Θ.exists_of_mem_T₀ (Θ.of_mem_mon hz).1
    exact ⟨s₁, h.symm⟩
  rw [lab, dite_eq_left h]
  exact h.choose_spec

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The label is a definable function in `K`. -/
theorem definableOver_lab : L.DefinableOver Θ.D₀ fun ξ => BP.emb (Θ.lab ξ) := by
  classical
  have hθ := Θ.definable_θ.mono Θ.crdP_subset
  have hv : ∀ i, Θ.v i ∈ L.dcl K Θ.D₀ := fun i => (L.dcl K).le_closure _ (.inr ⟨i, rfl⟩)
  have hw : ∀ i, Θ.w i ∈ L.dcl K Θ.D₀ := fun i => Θ.crd_w_subset ⟨i, rfl⟩
  have hp : ∀ i, BP.emb C.p i ∈ L.dcl K Θ.D₀ := fun i =>
    (L.dcl K).le_closure _ (Θ.crdP_subset (by rw [Curves.crdP, crd_prodMk]; exact .inl ⟨i, rfl⟩))
  have hM := BP.isDefinableSetOver_range_emb.mono (empty_subset Θ.D₀)
  have h₁ : L.DefinableOver Θ.D₀ fun ξ : Fin d → K => Θ.θ (Θ.v, Θ.w + ξ) :=
    hθ.comp (by fun_prop (disch := assumption))
  have h₂ : L.DefinableOver Θ.D₀ fun ξ : Fin d → K => Θ.θ (Θ.v, Θ.w + ξ) ∈ range BP.emb :=
    DefinableOver.comp hM h₁
  refine .pi fun i => ?_
  have h₃ : L.DefinableOver Θ.D₀ fun ξ : Fin d → K => Θ.θ (Θ.v, Θ.w + ξ) i := by fun_prop
  convert h₂.ite h₃ (.const (hp i)) using 2 with ξ
  by_cases h : ∃ m, BP.emb m = Θ.θ (Θ.v, Θ.w + ξ)
  · rw [lab, dite_eq_left h]
    exact (congrFun h.choose_spec i).trans (ite_eq_left (c := _ ∈ range BP.emb) h).symm
  · rw [lab, dite_eq_right h]
    exact (ite_eq_right (c := _ ∈ range BP.emb) h).symm

/-- The element with the label `t` is the difference of `w` and the image of `v` under the slope of
the curve with the parameter `t`. -/
def unlab (t : Fin d → K) : Fin d → K := (Θ.der t).mulVec Θ.v - Θ.w

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The element with a given label is a definable function of the label in `K`. -/
theorem definableOver_unlab : L.DefinableOver Θ.D₀ Θ.unlab := by
  have hv : ∀ i, Θ.v i ∈ L.dcl K Θ.D₀ := fun i => (L.dcl K).le_closure _ (.inr ⟨i, rfl⟩)
  have hw : ∀ i, Θ.w i ∈ L.dcl K Θ.D₀ := fun i => Θ.crd_w_subset ⟨i, rfl⟩
  have h := Θ.definableOver_der.mono Θ.crdP_subset
  change L.DefinableOver Θ.D₀ fun t : Fin d → K =>
    (Matrix.of fun i j => Θ.der t i j).mulVec Θ.v - Θ.w
  fun_prop (disch := assumption)

/-- An infinitesimal element is recovered from its label. -/
theorem unlab_lab {ξ : Fin d → K} (hξ : ξ ∈ mon L Θ.D₀ (0 : Fin d → K)) :
    Θ.unlab (BP.emb (Θ.lab ξ)) = ξ := by
  have hz : (Θ.v, Θ.w + ξ) ∈ mon L Θ.D₀ (Θ.v, Θ.w) :=
    prodMk_mem_mon_iff.2 ⟨mem_mon_self _, add_mem_mon_iff.2 hξ⟩
  rw [unlab, Θ.emb_lab hξ, (Θ.of_mem_mon hz).2.2.1]
  exact add_sub_cancel_left _ _

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of the elements `p`, `q`, `b₁`, `b₂` belong to `D₀`. -/
theorem crds_subset : BP.crds {C.p, C.q, C.b.1, C.b.2} ⊆ Θ.D₀ := by
  simp only [crds_insert, crds_singleton, D₀, Curves.crdP, crd_prodMk]
  exact fun x hx => by simp only [mem_union] at hx ⊢; tauto

/-- For an infinitesimal element `η` the curve through `(p, q)` with the parameter `(t, kap t)`,
where `t` is the label of `η`, has a slope that maps `v` to `w + η`. -/
theorem exists_lab {η : Fin d → K} (hη : η ∈ mon L Θ.D₀ (0 : Fin d → K)) :
    ∃ e : M, BP.emb e = Θ.kap (BP.emb (Θ.lab η)) ∧ ((C.p, C.q), (Θ.lab η, e)) ∈ E.I ∧
      (BP.emb C.p, (BP.emb (Θ.lab η), BP.emb e)) ∈ C.O ∧
      C.F (BP.emb C.p, (BP.emb (Θ.lab η), BP.emb e)) = BP.emb C.q ∧
      (C.slope (BP.emb C.p, (BP.emb (Θ.lab η), BP.emb e))).mulVec Θ.v = Θ.w + η := by
  have hz : (Θ.v, Θ.w + η) ∈ mon L Θ.D₀ (Θ.v, Θ.w) :=
    prodMk_mem_mon_iff.2 ⟨mem_mon_self _, add_mem_mon_iff.2 hη⟩
  obtain ⟨hT, -, hder, -⟩ := Θ.of_mem_mon hz
  rw [← Θ.emb_lab hη] at hT hder
  obtain ⟨s₁, s₂, h₁, h₂, hI⟩ := Θ.exists_of_mem_T₀ hT
  rw [T₀, mem_ofPred_eq, h₂] at hT
  rw [der, h₂] at hder
  exact ⟨s₂, h₂.symm, BP.injective h₁ ▸ hI, hT.1, hT.2, hder⟩

/-- **Calculations with labels.** Let `(ξ, η)` be a pair of infinitesimal elements that is generic
over `D₀`, and let `ξ'` be an infinitesimal element that is generic over `D₀`. Let `J` be a relation
that is definable in `M` over `p`, `q`, `b` and the parameter `(t, e) = (t, kap t)`, where `t` is
the label of `η`, such that for `(x, y, m) ∈ J` each of `y` and `m` is algebraic over these
elements, `x` and the other one. If `J` computes `w + ξ'` from `w + ξ` to first order, then the
label of `ξ'` is algebraic over the labels of `ξ` and `η` and the elements `p`, `q`, `b₁`, `b₂`. -/
theorem lab_mem_acl_of_firstOrder {ξ η ξ' : Fin d → K} (hξ : ξ ∈ mon L Θ.D₀ (0 : Fin d → K))
    (hη : η ∈ mon L Θ.D₀ (0 : Fin d → K)) (hξ' : ξ' ∈ mon L Θ.D₀ (0 : Fin d → K))
    (h : IsGen L Θ.D₀ (ξ, η)) (h' : IsGen L Θ.D₀ ξ') {e : M}
    (he : BP.emb e = Θ.kap (BP.emb (Θ.lab η))) {J : Set (M × (M × M))}
    (hJ : L'.IsDefinableSetOver {C.p, C.q, C.b.1, C.b.2, Θ.lab η, e} J)
    (h₁ : ∀ x y m, (x, (y, m)) ∈ J →
      m ∈ L'.acl M ({C.p, C.q, C.b.1, C.b.2, Θ.lab η, e} ∪ {x, y}) ∧
        y ∈ L'.acl M ({C.p, C.q, C.b.1, C.b.2, Θ.lab η, e} ∪ {x, m}))
    (h₂ : RelTendsto (fun (ε : K) (u : (Fin d → K) × (Fin d → K)) m' => ∃ x y m : M,
      (x, (y, m)) ∈ J ∧ BP.emb x = BP.emb C.p + ε • u.1 ∧ BP.emb y = BP.emb C.q + ε • u.2 ∧
        BP.emb m = BP.emb C.q + ε • m') (Θ.v, Θ.w + ξ) (Θ.w + ξ')) :
    Θ.lab ξ' ∈ L'.acl M ({C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab ξ, Θ.lab η}) := by
  -- pairs `(v, w + ζ)` are infinitesimally near `(v, w)`, and generic if `ζ` is generic
  have hmon : ∀ {ζ}, ζ ∈ mon L Θ.D₀ (0 : Fin d → K) →
      (Θ.v, Θ.w + ζ) ∈ mon L Θ.D₀ (Θ.v, Θ.w) := fun hζ =>
    prodMk_mem_mon_iff.2 ⟨mem_mon_self _, add_mem_mon_iff.2 hζ⟩
  have hgen : ∀ {ζ}, IsGen L Θ.D₀ ζ → IsGen L C.crdP (Θ.v, Θ.w + ζ) := fun {ζ} hζ => by
    refine isGen_prod_iff.2 ⟨Θ.gen_v.mono (subset_union_left.trans ((L.dcl K).le_closure _)), ?_⟩
    have h₁ : IsGen L Θ.D₀ (Θ.w + ζ) := add_comm ζ Θ.w ▸ hζ.add_right Θ.crd_w_subset
    exact h₁.mono ((union_subset_union_left _ subset_union_left).trans ((L.dcl K).le_closure _))
  -- the element `e` is algebraic over `p`, `q` and the label of `η`
  obtain ⟨e', he', hI, -⟩ := Θ.exists_lab hη
  obtain rfl := BP.injective (he.trans he'.symm)
  -- the label of `ξ` is generic over `D₀` and `η`
  have hξη : IsGen L (Θ.D₀ ∪ crd η) (BP.emb (Θ.lab ξ)) := by
    refine (isGen_prod_iff.1 (isGen_prod_comm.1 h)).2.of_crd_subset rfl ?_
    have h₁ := Θ.definableOver_unlab.crd_subset (BP.emb (Θ.lab ξ))
    rw [Θ.unlab_lab hξ] at h₁
    exact h₁.trans ((L.dcl K).monotone (union_subset_union_left _ subset_union_left))
  have hnot : Θ.lab ξ ∉ L'.acl M {C.p, C.q, C.b.1, C.b.2, Θ.lab η, e} := by
    refine notMem_acl ?_ hξη
    have h₂ := Θ.definableOver_lab.crd_subset η
    have h₃ := ((Θ.definable_kap.mono Θ.crdP_subset).comp Θ.definableOver_lab).crd_subset η
    rw [← he] at h₃
    have h₄ : BP.crds {Θ.lab η, e} ⊆ L.dcl K (Θ.D₀ ∪ crd η) := by
      rw [crds_insert, crds_singleton]
      exact union_subset h₂ h₃
    rw [show ({C.p, C.q, C.b.1, C.b.2, Θ.lab η, e} : Set M) =
      {C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab η, e} by grind, crds_union]
    exact union_subset ((Θ.crds_subset.trans subset_union_left).trans ((L.dcl K).le_closure _)) h₄
  have hfin : ({C.p, C.q, C.b.1, C.b.2, Θ.lab η, e} : Set M).Finite := by simp
  refine mem_closure_trans ?_ (Θ.mem_acl_of_firstOrder
    (hfin.mk_lt_aleph0.trans BP.big.aleph0_lt) (by simp) (by simp) hJ h₁ (hmon hξ) (hmon hξ')
    (hgen (isGen_prod_iff.1 h).1) (hgen h') (Θ.emb_lab hξ) (Θ.emb_lab hξ') (fun W hW => ?_) hnot)
  · have he₁ : e ∈ L'.acl M ({C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab ξ, Θ.lab η}) :=
      (L'.acl M).monotone (by grind) (E.snd_mem_acl hI)
    have hle := (L'.acl M).le_closure ({C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab ξ, Θ.lab η})
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hle (by simp), hle (by simp), hle (by simp), hle (by simp), hle (by simp),
      hle (by simp), he₁]
  · obtain ⟨V₁, hV₁, V₂, hV₂, hVW⟩ := mem_nhds_prod_iff.1 hW
    obtain ⟨W₁, hW₁, ε₁, hε₁, H⟩ := h₂.exists_nhds hV₂
    refine ⟨W₁ ∩ Prod.fst ⁻¹' V₁, Filter.inter_mem hW₁ (continuousAt_fst.preimage_mem_nhds hV₁),
      ε₁, hε₁, fun u hu ε hε hε' => ?_⟩
    obtain ⟨m', hm', hJ'⟩ := H u hu.1 ε hε hε'
    exact ⟨m', hVW (a := (u.1, m')) ⟨hu.2, hm'⟩, hJ'⟩

/-- The label of a generic sum is algebraic over the labels of the summands and the elements `p`,
`q`, `b₁`, `b₂`. -/
theorem lab_add_mem_acl {ξ η : Fin d → K} (hξ : ξ ∈ mon L Θ.D₀ (0 : Fin d → K))
    (hη : η ∈ mon L Θ.D₀ (0 : Fin d → K)) (h : IsGen L Θ.D₀ (ξ, η)) :
    Θ.lab (ξ + η) ∈ L'.acl M ({C.p, C.q, C.b.1, C.b.2} ∪ {Θ.lab ξ, Θ.lab η}) := by
  obtain ⟨e, he, -, hO, hF, hder⟩ := Θ.exists_lab hη
  refine Θ.lab_mem_acl_of_firstOrder hξ hη (by simpa using add_mem_mon hξ hη) h
    ((isGen_add h).mono (subset_union_left.trans ((L.dcl K).le_closure _))) he
    (J := E.addition C.p C.b.1 C.b.2 (Θ.lab η) e)
    (ExcellentFamily.isDefinableSetOver_addition (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun x y m h => ExcellentFamily.mem_acl_of_mem_addition (by simp) (by simp) (by simp) (by simp)
      (by simp) h) ?_
  have h₁ := C.relTendsto_sum C.mem_O hO (hF.trans C.F_apply.symm) (v₁ := Θ.w + ξ) Θ.w_eq.symm hder
  rw [show Θ.w + ξ - Θ.w + (Θ.w + η) = Θ.w + (ξ + η) by abel] at h₁
  refine h₁.mono fun ε u m' h₂ => ?_
  obtain ⟨z, z', r, r', l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h₂
  rw [C.F_apply] at h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨⟨x₁, hx⟩, ⟨z₁, hz⟩, -⟩ := C.exists_emb h₁
  obtain ⟨-, ⟨z₂, hz'⟩, -⟩ := C.exists_emb h₂
  obtain ⟨-, ⟨y₁, hy⟩, ⟨r₁, hr⟩, -⟩ := C.exists_emb h₃
  obtain ⟨-, -, ⟨r₂, hr'⟩, -⟩ := C.exists_emb h₄
  obtain ⟨-, -, -, ⟨l₁, hl⟩⟩ := C.exists_emb h₅
  obtain ⟨-, ⟨m₁, hm⟩, -⟩ := C.exists_emb h₆
  rw [hx, hz] at h₁
  rw [hx, hz'] at h₂
  rw [hy, hr] at h₃
  rw [hz, hr'] at h₄
  rw [hz', hr', hl] at h₅
  rw [hm, hr, hl] at h₆
  exact ⟨x₁, y₁, m₁, ⟨z₁, z₂, r₁, r₂, l₁, C.mem_of_eq h₁.1 h₁.2, C.mem_of_eq h₂.1 h₂.2,
    C.mem_of_eq h₃.1 h₃.2, C.mem_of_eq h₄.1 h₄.2, C.mem_of_eq h₅.1 h₅.2, C.mem_of_eq h₆.1 h₆.2⟩,
    hx.symm, hy.symm, hm.symm⟩

/-- The labels that are given by the function `θ`. -/
noncomputable def labelGroup : BP.LabelGroup where
  D₀ := Θ.D₀
  small := Θ.mk_D₀_lt
  B := {C.p, C.q, C.b.1, C.b.2}
  finite_B := by simp
  crds_B := Θ.crds_subset.trans ((L.dcl K).le_closure _)
  lab := Θ.lab
  definable_lab := Θ.definableOver_lab
  unlab := Θ.unlab
  definable_unlab := Θ.definableOver_unlab
  unlab_lab _ := Θ.unlab_lab
  lab_add _ hξ _ hη := Θ.lab_add_mem_acl hξ hη

end Theta

/-- If there is an excellent family in `M`, then there are labels in `M` for the elements of an
infinitesimal neighbourhood of `0` in `K^d`. -/
theorem exists_labelGroup (BP : BigPair L K κ L' M d) (E : ExcellentFamily L' M) :
    Nonempty BP.LabelGroup := by
  obtain ⟨C⟩ := exists_curves BP E
  obtain ⟨Θ⟩ := C.exists_theta
  exact ⟨Θ.labelGroup⟩

end BigPair

end P0010
