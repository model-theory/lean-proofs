module

public import Formalized.P0010.Curves
import Formalized.Common.Generic.GenericDeriv
import Formalized.Common.Generic.Nhds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# A generic vector and its image determine a curve through a point

Let `(p, q)` be the generic point and `F` the function that belong to an excellent family
(`P0010.BigPair.Curves`). Consider the curves through `(p, q)`, that is, the parameters `s` with
`F(p, s) = q`. For such a curve the slope `C.slope (p, s)` is the derivative of `F(·, s)` at `p`, a
matrix of size `d`.

* `Curves.finite_slope_eq`: for a generic parameter `s` and a vector `v` that is generic over `p`
  and `s`, there are only finitely many `s'` with `F(p, s') = F(p, s)` such that the slopes at `s`
  and `s'` have the same value at `v`.
* `Curves.recover`: so `s` is definable over `(p, q)`, the vector `v`, and the value of the slope at
  `v`; and this value is generic over `v`.

The proof counts dimensions. Suppose that `(p, s, s')` is a point where the curves with the
parameters `s` and `s'` meet, and that this intersection is finite. Let `e` be the dimension of the
point `(s, s')`. The tangent vectors of the set of all such points at `(p, s, s')` form a space of
dimension `e`, on which `(ẋ, ṡ, ṡ') ↦ (ṡ, ṡ')` is injective, and which is contained in the space of
dimension `4d` that is given by the derivative of the equation `F(x, s) = F(x, s')`. The latter
space contains the vectors `(ẋ, 0, 0)` with `ẋ` in the kernel of the difference `N` of the two
slopes. So `e + dim ker N ≤ 4d`. The vector `v` belongs to the kernel of `N`, and hence the
dimension of `(p, s, s', v)` is at most `4d`. This is the dimension of `(p, s, v)`, so that `s'` is
definable over `p`, `s` and `v`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w

namespace P0010

section LinearAlgebra

variable {K : Type*} [Field K]

/-- For a subspace `V` of `K^I` there is a set of at most `dim V` coordinates that determines the
elements of `V`. -/
private theorem exists_finset_coordinates {I : Type} [Finite I] (V : Submodule K (I → K)) :
    ∃ J : Finset I, J.card ≤ Module.finrank K V ∧ ∀ v ∈ V, (∀ i ∈ J, v i = 0) → v = 0 := by
  classical
  -- choose a maximal independent set of coordinates in the dual space of `V`
  let f : I → Module.Dual K V := fun i => (LinearMap.proj i).comp V.subtype
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' K f
  have _ : Finite κ := Finite.of_injective a ha
  have _ := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a, ?_, fun v hv h => ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, ← Subspace.dual_finrank_eq]
    exact hind.fintype_card_le_finrank
  · have h₁ : Submodule.span K (range f) ≤ LinearMap.ker (Module.Dual.eval K V ⟨v, hv⟩) := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact h (a k) (Finset.mem_image_of_mem a (Finset.mem_univ k))
    exact funext fun i => h₁ (Submodule.subset_span ⟨i, rfl⟩)

/-- The count of dimensions in the proof below, as a statement on linear maps: if the map
`ξ ↦ (S ξ, S' ξ)` is injective and `A (X ξ) + B (S ξ) = A' (X ξ) + B' (S' ξ)` for all `ξ`, with `B'`
surjective, then the kernel of `A - A'` is small. -/
private theorem finrank_add_finrank_ker_le {E V U W : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [FiniteDimensional K E] [FiniteDimensional K V] [FiniteDimensional K U] (X : E →ₗ[K] V)
    (S S' : E →ₗ[K] U) (A A' : V →ₗ[K] W) (B B' : U →ₗ[K] W)
    (h₁ : ∀ ξ, S ξ = 0 → S' ξ = 0 → ξ = 0)
    (h₂ : ∀ ξ, A (X ξ) + B (S ξ) = A' (X ξ) + B' (S' ξ)) (hB : Function.Surjective B') :
    Module.finrank K E + Module.finrank K (LinearMap.ker (A - A')) + Module.finrank K W ≤
      Module.finrank K V + (Module.finrank K U + Module.finrank K U) := by
  -- the map `(ξ, y) ↦ (X ξ + y, S ξ, S' ξ)` is injective, and its image is contained in the kernel
  -- of the surjective map `(x, u, u') ↦ A x - A' x + B u - B' u'`
  let Ψ : E × LinearMap.ker (A - A') →ₗ[K] V × (U × U) :=
    (X.coprod (LinearMap.ker (A - A')).subtype).prod ((S.prod S') ∘ₗ LinearMap.fst K _ _)
  let N : V × (U × U) →ₗ[K] W := (A - A').coprod (B.coprod (-B'))
  have hΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨ξ, y⟩ h
    change (X ξ + y.1, (S ξ, S' ξ)) = 0 at h
    rw [Prod.mk_eq_zero, Prod.mk_eq_zero] at h
    obtain rfl := h₁ ξ h.2.1 h.2.2
    simpa using h.1
  have hN : Function.Surjective N := fun w => by
    obtain ⟨u, rfl⟩ := hB w
    exact ⟨(0, (0, -u)), by simp [N]⟩
  have hle : LinearMap.range Ψ ≤ LinearMap.ker N := by
    rintro _ ⟨⟨ξ, y, hy⟩, rfl⟩
    have h₄ : A y - A' y = 0 := hy
    change (A - A') (X ξ + y) + (B (S ξ) + -(B' (S' ξ))) = 0
    rw [LinearMap.sub_apply, map_add, map_add, sub_eq_zero.1 h₄, ← sub_eq_zero.2 (h₂ ξ)]
    abel
  have h₃ := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hΨ, Module.finrank_prod] at h₃
  have h₄ := LinearMap.finrank_range_add_finrank_ker N
  rw [LinearMap.range_eq_top.2 hN, finrank_top, Module.finrank_prod, Module.finrank_prod] at h₄
  omega

end LinearAlgebra

section Generic

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]

omit [L.IsOrdered] [L.OrderedStructure K] in
/-- A linear map between spaces with coordinates is given by a matrix, and this matrix is its strict
derivative at every point. -/
private theorem exists_hasSD_linearMap (g : X →ₗ[K] Y) :
    ∃ A : Matrix (Idx K Y) (Idx K X) K, (∀ x, A.mulVec (coord K x) = coord K (g x)) ∧
      ∀ a, HasSD (K := K) g A a := by
  let A := LinearMap.toMatrix' ((coordEquiv K Y).toLinearMap ∘ₗ g ∘ₗ
    (coordEquiv K X).symm.toLinearMap)
  have hA : ∀ x, A.mulVec (coord K x) = coord K (g x) := fun x => by
    rw [LinearMap.toMatrix'_mulVec]
    simp [coord]
  refine ⟨A, hA, fun a ε hε => ⟨1, one_pos, fun x y _ _ r hr _ j => ?_⟩⟩
  rw [hA, map_sub, sub_self]
  simpa using mul_nonneg hε.le hr

omit [L.IsOrdered] [L.OrderedStructure K] in
/-- Suppose that `e` of the coordinates of `f ρ` are the components of `ρ`, for all `ρ` near `σ`.
Then the derivative of `f` at `σ` is injective. -/
private theorem eq_zero_of_mulVec_eq_zero [OrderTopology K] {e : ℕ} (τ : Fin e → Idx K X)
    {f : (Fin e → K) → X} {σ : Fin e → K} {A : Matrix (Idx K X) (Idx K (Fin e → K)) K}
    (hf : HasSD (K := K) f A σ) (h : ∀ᶠ ρ in 𝓝 σ, (fun i => coord K (f ρ) (τ i)) = ρ)
    {ξ : Fin e → K} (hξ : A.mulVec ξ = 0) : ξ = 0 := by
  let g : X →ₗ[K] (Fin e → K) :=
    LinearMap.pi fun i => LinearMap.proj (τ i) ∘ₗ (coordEquiv K X).toLinearMap
  obtain ⟨G, -, hG⟩ := exists_hasSD_linearMap (K := K) g
  have h₁ : HasSD (K := K) (fun ρ => g (f ρ)) (G * A) σ := (hG (f σ)).comp hf
  have h₂ : HasSD (K := K) (fun ρ => g (f ρ)) 1 σ :=
    HasSD.congr (h.mono fun ρ hρ => hρ.symm) (HasSD.id σ)
  have h₃ := congrArg (fun B => B.mulVec ξ) (h₁.unique h₂)
  have h₄ : (1 : Matrix (Idx K (Fin e → K)) (Idx K (Fin e → K)) K).mulVec ξ = ξ :=
    Matrix.one_mulVec _
  rw [← h₄, ← h₃]
  change (G * A).mulVec ξ = 0
  rw [← Matrix.mulVec_mulVec, hξ, Matrix.mulVec_zero]

/-- Among the coordinates of a point `x` there are `dim x` many that form a generic tuple over which
all coordinates of `x` are definable. -/
private theorem exists_isGen_coord [L.IsOMinimal K] (D : Set K) (x : X) :
    ∃ τ : Fin (dim L D x) → Idx K X, IsGen L D (fun i => coord K x (τ i)) ∧
      crd x ⊆ L.dcl K (D ∪ crd fun i => coord K x (τ i)) := by
  have hc : (L.dcl K).IsPregeometry := isPregeometry_dcl
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver D (crd x)
  have hIf : I.Finite := (finite_crd x).subset hI.subset
  have hn : I.ncard = dim L D x := by
    rw [← (hc.isIndependentOver_iff_rk hIf).1 hI.isIndependentOver]
    exact le_antisymm
      (hc.rk_mono (finite_crd x) ((hI.subset.trans subset_union_right).trans
        ((L.dcl K).le_closure _)))
      (hc.rk_mono hIf hI.subset_closure)
  have _ := hIf.fintype
  have hn' : Fintype.card I = dim L D x := by rw [← hn, ncard_eq_toFinset_card', toFinset_card]
  let f := (Fintype.equivFinOfCardEq hn').symm
  choose τ hτ using fun i => hI.subset (f i).2
  have h₁ : (fun i => coord K x (τ i)) = fun i => (f i : K) := funext hτ
  have h₂ : (crd fun i => (f i : K) : Set K) = I := by
    rw [crd_pi]
    ext c
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).2
    · intro hc
      exact ⟨f.symm ⟨c, hc⟩, by simp⟩
  refine ⟨τ, ?_, ?_⟩
  · rw [h₁]
    exact ⟨fun i j hij => f.injective (Subtype.ext hij), by rw [h₂]; exact hI.isIndependentOver⟩
  · rw [h₁, h₂]
    exact hI.subset_closure

end Generic

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

namespace BigPair.Curves

variable {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} (C : BP.Curves E)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The derivative of `F` at a point of `O`, applied to a vector. -/
private theorem mulVec_DF (z : (Fin d → K) × ((Fin d → K) × (Fin d → K))) (x : Fin d → K)
    (u : Fin d ⊕ Fin d → K) :
    (Matrix.of (C.DF z)).mulVec (Sum.elim x u) =
      (C.slope z).mulVec x + (Matrix.of fun i j => C.DF z i (.inr j)).mulVec u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, slope]

omit [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- The chain rule for the function `F (X ρ, g ρ)`. -/
private theorem exists_hasSD_comp {e : ℕ} {σ : Fin e → K} {X : (Fin e → K) → Fin d → K}
    {g : (Fin e → K) → (Fin d → K) × (Fin d → K)}
    {DX : Matrix (Idx K (Fin d → K)) (Idx K (Fin e → K)) K}
    {S : Matrix (Idx K ((Fin d → K) × (Fin d → K))) (Idx K (Fin e → K)) K}
    (hX : HasSD (K := K) X DX σ) (hg : HasSD (K := K) g S σ) (h : (X σ, g σ) ∈ C.O) :
    ∃ A : Matrix (Idx K (Fin d → K)) (Idx K (Fin e → K)) K,
      HasSD (K := K) (fun ρ => C.F (X ρ, g ρ)) A σ ∧ ∀ ξ, A.mulVec ξ =
        (C.slope (X σ, g σ)).mulVec (DX.mulVec ξ) +
          (Matrix.of fun i j => C.DF (X σ, g σ) i (.inr j)).mulVec (S.mulVec ξ) := by
  refine ⟨_, HasSD.comp (C.hasSD _ h) (hX.prodMk hg), fun ξ => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec]
  exact C.mulVec_DF _ _ _

/-- The dimension count. Let `(x, s)` and `(x, s')` be points of `O` at which `F` has the same
value, and suppose that `x` is definable over `s` and `s'`. If the slopes at these points have the
same value at a vector `v` that is generic over the generic point `(x, s)`, then `s'` is definable
over `x`, `s` and `v`. -/
private theorem crd_subset_of_slope_eq {x : Fin d → K} {s s' : (Fin d → K) × (Fin d → K)}
    (hs : (x, s) ∈ C.O) (hs' : (x, s') ∈ C.O) (hx : crd x ⊆ L.dcl K (crd (s, s')))
    (hF : C.F (x, s) = C.F (x, s')) (hgen : IsGen L (∅ : Set K) (x, s)) {v : Fin d → K}
    (hv : IsGen L (crd (x, s) : Set K) v)
    (h : (C.slope (x, s)).mulVec v = (C.slope (x, s')).mulVec v) :
    crd s' ⊆ L.dcl K (crd ((x, s), v)) := by
  have h₀ : #(∅ : Set K) < κ := BP.big.mk_lt_of_finite finite_empty
  -- a generic tuple `σ` of coordinates of `(s, s')`, and functions that describe `x`, `s`, `s'`
  obtain ⟨τ, hσ, hcrd⟩ := exists_isGen_coord (L := L) (∅ : Set K) (s, s')
  generalize he : dim L (∅ : Set K) (s, s') = e at τ
  obtain ⟨σ, hσ'⟩ : ∃ σ : Fin e → K, σ = fun i => coord K (s, s') (τ i) := ⟨_, rfl⟩
  rw [← hσ'] at hσ hcrd
  have hcrd' := hcrd
  rw [crd_prodMk, union_subset_iff] at hcrd'
  have hx' : crd x ⊆ L.dcl K (∅ ∪ crd σ) :=
    hx.trans (((L.dcl K).monotone hcrd).trans ((L.dcl K).idempotent _).subset)
  obtain ⟨X, hX, hXσ⟩ := exists_definableOver_eq hx'
  obtain ⟨g, hg, hgσ⟩ := exists_definableOver_eq hcrd'.1
  obtain ⟨g', hg', hgσ'⟩ := exists_definableOver_eq hcrd'.2
  -- the derivatives of these functions
  obtain ⟨DX, -, hDX⟩ := hσ.exists_hasSD BP.big h₀ hX
  obtain ⟨S, -, hS⟩ := hσ.exists_hasSD BP.big h₀ hg
  obtain ⟨S', -, hS'⟩ := hσ.exists_hasSD BP.big h₀ hg'
  have hDX := hDX.self_of_nhds.1
  have hS := hS.self_of_nhds.1
  have hS' := hS'.self_of_nhds.1
  -- the equation `F (x, s) = F (x, s')` continues to hold near `σ`; take the derivative
  have h₁ : ∀ ξ, (C.slope (x, s)).mulVec ((Matrix.of (DX σ)).mulVec ξ) +
      (Matrix.of fun i j => C.DF (x, s) i (.inr j)).mulVec ((Matrix.of (S σ)).mulVec ξ) =
      (C.slope (x, s')).mulVec ((Matrix.of (DX σ)).mulVec ξ) +
      (Matrix.of fun i j => C.DF (x, s') i (.inr j)).mulVec ((Matrix.of (S' σ)).mulVec ξ) := by
    have ev : ∀ᶠ ρ in 𝓝 σ, C.F (X ρ, g ρ) = C.F (X ρ, g' ρ) := by
      refine hσ.eventually BP.big h₀ (P := fun ρ => C.F (X ρ, g ρ) = C.F (X ρ, g' ρ)) ?_
        (by rw [hXσ, hgσ, hgσ', hF])
      have hF := C.definable_F
      fun_prop
    obtain ⟨A, hA, hA'⟩ := C.exists_hasSD_comp hDX hS (by rwa [hXσ, hgσ])
    obtain ⟨B, hB, hB'⟩ := C.exists_hasSD_comp hDX hS' (by rwa [hXσ, hgσ'])
    intro ξ
    have h₂ := (hA' ξ).symm.trans ((congrArg (fun A => A.mulVec ξ)
      ((hA.congr ev).unique hB)).trans (hB' ξ))
    rwa [hXσ, hgσ, hgσ'] at h₂
  -- the coordinates in the tuple `σ` are functions of `(s, s')`; take the derivative
  have h₂ : ∀ ξ, (Matrix.of (S σ)).mulVec ξ = 0 → (Matrix.of (S' σ)).mulVec ξ = 0 → ξ = 0 := by
    intro ξ h₂ h₃
    refine eq_zero_of_mulVec_eq_zero τ (hS.prodMk hS') ?_ (ξ := ξ) ?_
    · refine hσ.eventually BP.big h₀
        (P := fun ρ => (fun i => coord K (g ρ, g' ρ) (τ i)) = ρ) ?_ (by rw [hgσ, hgσ', hσ'])
      refine DefinableOver.eq_tuple (DefinableOver.pi fun i => ?_) DefinableOver.id
      exact (DefinableOver.apply (τ i)).comp (hg.prodMk hg').coord
    · rw [Matrix.fromRows_mulVec]
      exact (congrArg₂ Sum.elim h₂ h₃).trans Sum.elim_zero_zero
  -- the inequality for the dimensions
  have h₃ : e + Module.finrank K (LinearMap.ker ((C.slope (x, s)).mulVecLin -
      (C.slope (x, s')).mulVecLin)) ≤ 4 * d := by
    have h₄ := finrank_add_finrank_ker_le (E := Fin e → K) (V := Fin d → K)
      (U := Fin d ⊕ Fin d → K) (W := Fin d → K) (Matrix.of (DX σ)).mulVecLin
      (Matrix.of (S σ)).mulVecLin (Matrix.of (S' σ)).mulVecLin (C.slope (x, s)).mulVecLin
      (C.slope (x, s')).mulVecLin (Matrix.of fun i j => C.DF (x, s) i (.inr j)).mulVecLin
      (Matrix.of fun i j => C.DF (x, s') i (.inr j)).mulVecLin h₂ h₁ ?_
    · simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
        Fintype.card_fin] at h₄
      omega
    · -- the partial derivative with respect to the first half of `s` is invertible
      intro w
      obtain ⟨u, hu⟩ : ∃ u : Fin d → K,
          (Matrix.of fun i j => C.DF (x, s') i (.inr (.inl j))).mulVec u = w :=
        ⟨(Matrix.of fun i j => C.DF (x, s') i (.inr (.inl j)))⁻¹.mulVec w, by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (C.isUnit_fst _ hs'),
            Matrix.one_mulVec]⟩
      refine ⟨Sum.elim u 0, ?_⟩
      rw [← hu]
      ext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  -- the vector `v` belongs to the kernel of the difference of the slopes, and it is determined by
  -- the set `J` of its coordinates
  obtain ⟨J, hJ, hJ'⟩ := exists_finset_coordinates
    (LinearMap.ker ((C.slope (x, s)).mulVecLin - (C.slope (x, s')).mulVecLin))
  have hmem : ∀ w, w ∈ LinearMap.ker ((C.slope (x, s)).mulVecLin - (C.slope (x, s')).mulVecLin) ↔
      (C.slope (x, s)).mulVec w = (C.slope (x, s')).mulVec w := fun w => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  let T : Set K := crd σ ∪ v '' J
  have hTf : T.Finite := (finite_crd σ).union (J.finite_toSet.image v)
  have hT₁ : crd σ ⊆ L.dcl K T := subset_union_left.trans ((L.dcl K).le_closure _)
  have hT : L.dcl K (∅ ∪ crd σ) ⊆ L.dcl K T := by
    rw [empty_union]
    exact ((L.dcl K).monotone hT₁).trans ((L.dcl K).idempotent _).subset
  have hxs : crd (x, s) ⊆ L.dcl K T := by
    rw [crd_prodMk]
    exact union_subset (hx'.trans hT) (hcrd'.1.trans hT)
  have hxs' : crd (x, s') ⊆ L.dcl K T := by
    rw [crd_prodMk]
    exact union_subset (hx'.trans hT) (hcrd'.2.trans hT)
  have hvT : crd v ⊆ L.dcl K T := by
    have hv₁ : v ∈ {w | (C.slope (x, s)).mulVec w = (C.slope (x, s')).mulVec w ∧
        ∀ i : J, w i = v i} := ⟨h, fun _ => rfl⟩
    refine crd_subset_of_finite ?_ ((finite_singleton v).subset ?_) hv₁
    · have h₄ := C.definableOver_slope.mono (empty_subset T)
      refine .and (.eq_tuple (.mulVec (h₄.comp (.const_point hxs)) .id)
        (.mulVec (h₄.comp (.const_point hxs')) .id)) (.forall_finite fun i => ?_)
      exact (DefinableOver.apply i.1).eq
        (.const ((L.dcl K).le_closure _ (.inr (mem_image_of_mem v i.2))))
    · rintro w ⟨hw, hw'⟩
      refine sub_eq_zero.1 (hJ' _ (Submodule.sub_mem _ ((hmem w).2 hw) ((hmem v).2 h)) ?_)
      intro i hi
      simp [hw' ⟨i, hi⟩]
  -- so the dimension of `(x, s, v, s')` is not greater than the dimension of `(x, s, v)`
  have hc : (L.dcl K).IsPregeometry := isPregeometry_dcl
  have h₄ : dim L (∅ : Set K) (((x, s), v), s') ≤ 4 * d := by
    have h₅ : crd (((x, s), v), s') ⊆ L.dcl K (∅ ∪ T) := by
      rw [empty_union, crd_prodMk, crd_prodMk]
      exact union_subset (union_subset hxs hvT) (hcrd'.2.trans hT)
    calc dim L (∅ : Set K) (((x, s), v), s') ≤ (L.dcl K).rk ∅ T := hc.rk_mono hTf h₅
      _ ≤ T.ncard := ClosureOperator.rk_le_ncard hTf
      _ ≤ (crd σ).ncard + (v '' J).ncard := ncard_union_le _ _
      _ ≤ e + J.card := by
          refine Nat.add_le_add ?_ ((ncard_image_le J.finite_toSet).trans (ncard_coe_finset J).le)
          rw [crd_pi, ← image_univ]
          exact (ncard_image_le (toFinite _)).trans (by simp [ncard_univ])
      _ ≤ 4 * d := by omega
  have h₅ : dim L (∅ : Set K) ((x, s), v) = 4 * d := by
    rw [isGen_iff_dim.1 (isGen_prod_iff.2 ⟨hgen, by rwa [empty_union]⟩)]
    change Fintype.card ((Fin d ⊕ (Fin d ⊕ Fin d)) ⊕ Fin d) = 4 * d
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [dim_prodMk, h₅] at h₄
  have h₆ : dim L (∅ ∪ crd ((x, s), v) : Set K) s' = 0 := by omega
  have h₇ := (hc.rk_eq_zero_iff (finite_crd s')).1 h₆
  rwa [empty_union] at h₇

/-- Let `(p, s) ∈ O` be generic, and let the vector `v` be generic over `p` and `s`. Then there are
only finitely many `s'` with `(p, s') ∈ O` and `F(p, s') = F(p, s)` such that the slopes of the
curves with the parameters `s` and `s'` at `p` have the same value at `v`. -/
theorem finite_slope_eq {s : (Fin d → K) × (Fin d → K)} (hs : (BP.emb C.p, s) ∈ C.O)
    (hgen : IsGen L (∅ : Set K) (BP.emb C.p, s)) {v : Fin d → K}
    (hv : IsGen L (crd (BP.emb C.p, s) : Set K) v) :
    {s' | (BP.emb C.p, s') ∈ C.O ∧ C.F (BP.emb C.p, s') = C.F (BP.emb C.p, s) ∧
      (C.slope (BP.emb C.p, s')).mulVec v = (C.slope (BP.emb C.p, s)).mulVec v}.Finite := by
  -- the parameter `s` belongs to an element `t` of `M × M`
  obtain ⟨x, y, t, h₁, hF, hI⟩ := C.curve _ hs
  obtain ⟨hx, rfl⟩ : BP.emb C.p = BP.emb x ∧ s = (BP.emb t.1, BP.emb t.2) := Prod.ext_iff.1 h₁
  obtain rfl := BP.injective hx
  -- the curves that have an infinite intersection with the curve of `t` form a finite set `S₀`
  let S₀ : Set ((Fin d → K) × (Fin d → K)) := (fun t' : M × M => (BP.emb t'.1, BP.emb t'.2)) ''
    {t' | {P | (P, t) ∈ E.I ∧ (P, t') ∈ E.I}.Infinite}
  have hS₀ : S₀.Finite := (E.finite_curves t).image _
  have hD : #(crd ((BP.emb C.p, (BP.emb t.1, BP.emb t.2)), v) : Set K) < κ := BP.big.mk_crd_lt _
  -- the other ones have parameters that are definable over `p`, `s` and `v`
  let S₁ : Set ((Fin d → K) × (Fin d → K)) := {s' | ((BP.emb C.p, s') ∈ C.O ∧
    C.F (BP.emb C.p, s') = C.F (BP.emb C.p, (BP.emb t.1, BP.emb t.2)) ∧
    (C.slope (BP.emb C.p, s')).mulVec v =
      (C.slope (BP.emb C.p, (BP.emb t.1, BP.emb t.2))).mulVec v) ∧ ¬ s' ∈ S₀}
  suffices hS₁ : S₁.Finite from (hS₀.union hS₁).subset
    fun s' hs' => (em (s' ∈ S₀)).imp_right fun h => ⟨hs', h⟩
  refine BP.big.finite_of_crd_subset hD ?_ ?_
  · have hu : ∀ a : K, a ∈ L.dcl K Set.univ := fun a => (L.dcl K).le_closure _ (mem_univ a)
    have h₂ : L.IsDefinableSetOver (Set.univ : Set K) S₀ := .of_finite hS₀ fun s _ => by
      simp only [← (coordEquiv K ((Fin d → K) × (Fin d → K))).injective.eq_iff]
      exact .eq_tuple DefinableOver.id.coord (.const_tuple fun _ => hu _)
    have h₃ := C.definable_O.mono (empty_subset Set.univ)
    have h₄ := C.definable_F.mono (empty_subset Set.univ)
    have h₅ : L.DefinableOver (Set.univ : Set K) fun s' : (Fin d → K) × (Fin d → K) =>
        (C.slope (BP.emb C.p, s')).mulVec v :=
      .mulVec ((C.definableOver_slope.mono (empty_subset Set.univ)).comp
        ((DefinableOver.const_tuple fun _ => hu _).prodMk .id)) (.const_tuple fun _ => hu _)
    refine .and (.and ?_ (.and ?_ ?_)) (.not h₂)
    · exact h₃.comp ((DefinableOver.const_tuple fun _ => hu _).prodMk .id)
    · exact .eq_tuple (h₄.comp ((DefinableOver.const_tuple fun _ => hu _).prodMk .id))
        (.const_tuple fun _ => hu _)
    · exact .eq_tuple h₅ (.const_tuple fun _ => hu _)
  · rintro s' ⟨⟨hs', hFs', hv'⟩, hs₀⟩
    obtain ⟨x', y', t', h₁', hF', hI'⟩ := C.curve _ hs'
    obtain ⟨hx', rfl⟩ : BP.emb C.p = BP.emb x' ∧ s' = (BP.emb t'.1, BP.emb t'.2) :=
      Prod.ext_iff.1 h₁'
    obtain rfl := BP.injective hx'
    obtain rfl : y = y' := BP.injective (hF.symm.trans (hFs'.symm.trans hF'))
    refine C.crd_subset_of_slope_eq hs hs' ?_ hFs'.symm hgen hv hv'.symm
    -- since the intersection is finite, `p` is algebraic over `s` and `s'`
    have hfin : {P | (P, t) ∈ E.I ∧ (P, t') ∈ E.I}.Finite := by
      by_contra h
      exact hs₀ ⟨t', h, rfl⟩
    have hp : C.p ∈ L'.acl M {t.1, t.2, t'.1, t'.2} := by
      refine mem_acl_iff.2 ⟨{x | ∃ y, ((x, y), t) ∈ E.I ∧ ((x, y), t') ∈ E.I},
        isDefinableSetOver_iff_definable₁.1 ?_, (hfin.image Prod.fst).subset ?_, y, hI, hI'⟩
      · have hE := E.definable.mono (empty_subset {t.1, t.2, t'.1, t'.2})
        have h₁ : t.1 ∈ L'.dcl M {t.1, t.2, t'.1, t'.2} := (L'.dcl M).le_closure _ (by simp)
        have h₂ : t.2 ∈ L'.dcl M {t.1, t.2, t'.1, t'.2} := (L'.dcl M).le_closure _ (by simp)
        have h₃ : t'.1 ∈ L'.dcl M {t.1, t.2, t'.1, t'.2} := (L'.dcl M).le_closure _ (by simp)
        have h₄ : t'.2 ∈ L'.dcl M {t.1, t.2, t'.1, t'.2} := (L'.dcl M).le_closure _ (by simp)
        change L'.DefinableOver _ fun x => ∃ y, ((x, y), (t.1, t.2)) ∈ E.I ∧
          ((x, y), (t'.1, t'.2)) ∈ E.I
        fun_prop (disch := assumption)
      · rintro x ⟨y, h⟩
        exact ⟨(x, y), h, rfl⟩
    refine crd_subset_of_mem_acl ?_ hp
    refine Subset.trans (subset_of_eq ?_) ((L.dcl K).le_closure _)
    simp only [crds_insert, crds_singleton, crd_prodMk, union_assoc]

/-- Let `s = (s₁, s₂)` be the parameter of a curve through the point `(p, q)`, with `(p, s) ∈ O`,
and let `(s₁, v)` be generic over a set `D` over which `p` and `q` are definable. Let `v'` be the
value of the slope of this curve at the vector `v`. Then `s₁` is definable over `D`, `v` and `v'`,
and the pair `(v, v')` is generic over `D`. -/
theorem recover {D : Set K} (hD : C.crdP ⊆ L.dcl K D) {s : (Fin d → K) × (Fin d → K)}
    (hs : (BP.emb C.p, s) ∈ C.O) (hq : C.F (BP.emb C.p, s) = BP.emb C.q) {v : Fin d → K}
    (hgen : IsGen L D (s.1, v)) :
    crd s.1 ⊆ L.dcl K (D ∪ crd (v, (C.slope (BP.emb C.p, s)).mulVec v)) ∧
      IsGen L D (v, (C.slope (BP.emb C.p, s)).mulVec v) := by
  have hD' : crd (BP.emb C.p) ∪ crd (BP.emb C.q) ⊆ L.dcl K D := by
    rwa [crdP, crd_prodMk] at hD
  have hgen' := isGen_prod_iff.1 hgen
  -- the point `(p, s)` is generic, since it determines the generic point `(p, q, s₁)`
  have h₁ : IsGen L (∅ : Set K) (BP.emb C.p, s) := by
    have h₂ := isGen_prod_iff.1 C.gen
    have h₃ : IsGen L (∅ : Set K) ((BP.emb C.p, BP.emb C.q), s.1) :=
      isGen_prod_iff.2 ⟨isGen_prod_iff.2 ⟨h₂.1, (isGen_prod_iff.1 h₂.2).1⟩,
        hgen'.1.mono (by rwa [empty_union])⟩
    refine h₃.of_crd_subset ?_ ?_
    · change Fintype.card ((Fin d ⊕ Fin d) ⊕ Fin d) = Fintype.card (Fin d ⊕ (Fin d ⊕ Fin d))
      simp only [Fintype.card_sum, add_assoc]
    · have h₄ := C.definable_F.crd_subset (BP.emb C.p, s)
      rw [hq] at h₄
      have h₅ : crd (BP.emb C.p) ∪ crd s.1 ⊆ L.dcl K (∅ ∪ crd (BP.emb C.p, s)) := by
        refine Subset.trans ?_ ((L.dcl K).le_closure _)
        rw [empty_union, crd_prodMk, crd_prodMk]
        exact union_subset_union_right _ subset_union_left
      rw [crd_prodMk, crd_prodMk]
      exact union_subset (union_subset (subset_union_left.trans h₅) h₄)
        (subset_union_right.trans h₅)
  -- the second component of `s` is definable over `D` and the first one
  have h₂ : crd s.2 ⊆ L.dcl K (D ∪ crd s.1) := by
    obtain ⟨x, y, t, h₃, h₄, hI⟩ := C.curve _ hs
    obtain ⟨hx, rfl⟩ : BP.emb C.p = BP.emb x ∧ s = (BP.emb t.1, BP.emb t.2) := Prod.ext_iff.1 h₃
    refine crd_subset_of_mem_acl ?_ (E.snd_mem_acl hI)
    rw [crds_insert, crds_insert, crds_singleton, ← hx, ← h₄, hq, ← union_assoc]
    exact union_subset (hD'.trans ((L.dcl K).monotone subset_union_left))
      (subset_union_right.trans ((L.dcl K).le_closure _))
  -- so `v` is generic over `p` and `s`
  have h₃ : IsGen L (crd (BP.emb C.p, s) : Set K) v := by
    refine hgen'.2.mono ?_
    rw [crd_prodMk, crd_prodMk]
    exact union_subset ((subset_union_left.trans hD').trans ((L.dcl K).monotone subset_union_left))
      (union_subset (subset_union_right.trans ((L.dcl K).le_closure _)) h₂)
  -- the parameter `s₁` belongs to a finite set that is definable over `D`, `v` and `v'`
  generalize hv' : (C.slope (BP.emb C.p, s)).mulVec v = v'
  have h₄ : crd s.1 ⊆ L.dcl K (D ∪ crd (v, v')) := by
    refine crd_subset_of_finite (S := {t₁ | ∃ t₂, (BP.emb C.p, (t₁, t₂)) ∈ C.O ∧
      C.F (BP.emb C.p, (t₁, t₂)) = BP.emb C.q ∧
      (C.slope (BP.emb C.p, (t₁, t₂))).mulVec v = v'}) ?_
      (((C.finite_slope_eq hs h₁ h₃).image Prod.fst).subset ?_) ⟨s.2, hs, hq, hv'⟩
    · have hp : ∀ i, BP.emb C.p i ∈ L.dcl K (D ∪ crd (v, v')) := fun i =>
        (L.dcl K).monotone subset_union_left (hD' (.inl (mem_range_self i)))
      have hq' : ∀ i, BP.emb C.q i ∈ L.dcl K (D ∪ crd (v, v')) := fun i =>
        (L.dcl K).monotone subset_union_left (hD' (.inr (mem_range_self i)))
      have hvv : crd (v, v') ⊆ L.dcl K (D ∪ crd (v, v')) :=
        subset_union_right.trans ((L.dcl K).le_closure _)
      have hv : ∀ i, v i ∈ L.dcl K (D ∪ crd (v, v')) := fun i =>
        hvv (by rw [crd_prodMk]; exact .inl (mem_range_self i))
      have hv'' : ∀ i, v' i ∈ L.dcl K (D ∪ crd (v, v')) := fun i =>
        hvv (by rw [crd_prodMk]; exact .inr (mem_range_self i))
      have h₅ := C.definable_O.mono (empty_subset (D ∪ crd (v, v')))
      have h₆ := C.definable_F.mono (empty_subset (D ∪ crd (v, v')))
      have h₇ := C.definableOver_slope.mono (empty_subset (D ∪ crd (v, v')))
      refine .exists_tuple (.and ?_ (.and ?_ ?_))
      · fun_prop (disch := assumption)
      · fun_prop (disch := assumption)
      · exact .eq_tuple (.mulVec (h₇.comp ((DefinableOver.const_tuple hp).prodMk .id))
          (.const_tuple hv)) (.const_tuple hv'')
    · rintro t₁ ⟨t₂, h₅, h₆, h₇⟩
      exact ⟨(t₁, t₂), ⟨h₅, h₆.trans hq.symm, h₇.trans hv'.symm⟩, rfl⟩
  refine ⟨h₄, hgen.of_crd_subset rfl ?_⟩
  rw [crd_prodMk]
  refine union_subset h₄ (Subset.trans ?_ ((L.dcl K).le_closure _))
  rw [crd_prodMk]
  exact subset_union_left.trans subset_union_right

end BigPair.Curves

end P0010
