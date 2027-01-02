module

public import Formalized.Common.Generic.StrictDeriv
public import Formalized.Common.Trichotomy.Excellent
public import Formalized.P0010.BigPair
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Formalized.Common.Generic.GenericDeriv
import Formalized.Common.Generic.Nhds
import Formalized.Common.Generic.Zeros
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.Common.Trichotomy.Pairs

/-!
# Auxiliary lemmas for the counting lemma

This file collects lemmas that are used in the proof of the counting lemma
(`P0010.BigPair.mem_acl_of_count`) and in its applications.

* *Functions near a generic point.* If `y` is definable over `a` and a definable condition `P a y`
  holds at a generic point `a`, then there is a definable function `g` with `g a = y` that is
  strictly differentiable at `a`, such that `P z (g z)` holds for all `z` near `a`
  (`P0010.exists_branch`). If two such functions have the same value at a generic point, then under
  suitable conditions the derivative of their difference at this point is invertible
  (`P0010.isUnit_det_of_eq`). In this case the equation between the two functions still has a
  solution if parameters in the functions are varied (`P0010.eventually_exists_eq`).
* *From `M` to `K`.* Generic pairs of elements of `M`, for a strongly minimal structure `M` whose
  elements are points of `K^d`.
* *Curves with generic parameters.* For a generic point of the plane and a generic element `r` of
  `M` there is a curve through this point such that the first component of its parameter is `r`
  (`P0010.BigPair.exists_param`). For the points near this point the parameters of such curves are
  given by a continuous function (`P0010.BigPair.exists_param_function`).
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w

namespace P0010

/-! ### Functions near a generic point -/

section BigPair

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

section Generic

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {D D' : Set K}

/-- Let `a` be generic over `D`, let `y` be definable over `D` and `a`, and let `P a y` be a
condition that is definable over `D`. Then there is a function `g` that is definable over `D` with
`g a = y` such that `P z (g z)` holds for all `z` near `a`; and `g` is strictly differentiable
at `a`. -/
theorem exists_branch (hK : IsBig L K κ) (hD : #D < κ) {a : X} (ha : IsGen L D a) {y : Y}
    (hy : crd y ⊆ L.dcl K (D ∪ crd a)) {P : X → Y → Prop}
    (hP : L.DefinableOver D fun z : X × Y => P z.1 z.2) (h : P a y) :
    ∃ (g : X → Y) (G : Matrix (Idx K Y) (Idx K X) K), L.DefinableOver D g ∧ g a = y ∧
      HasSD g G a ∧ ∀ᶠ z in 𝓝 a, P z (g z) := by
  obtain ⟨g, hg, hga⟩ := exists_definableOver_eq hy
  obtain ⟨Dg, -, hDg⟩ := ha.exists_hasSD hK hD hg
  refine ⟨g, _, hg, hga, hDg.self_of_nhds.1, ha.eventually hK hD (P := fun z => P z (g z)) ?_ ?_⟩
  · exact hP.comp (DefinableOver.id.prodMk hg)
  · rwa [hga]

/-- Let `γ : X × X → X` be definable over `D`, and let `(a, r)` be generic over `D` such that `r` is
definable over `a` and `γ (a, r)`. Let `φ` be definable over a larger set `D'` over which `a` is
still generic, with `φ a = γ (a, r)`, and such that `a` and `r` are definable over each other
together with `D'`. Then the derivative of the function `z ↦ γ (z, r) - φ z` at `a` is
invertible. -/
theorem isUnit_det_of_eq (hK : IsBig L K κ) (hD : #D < κ) (hD' : #D' < κ)
    (hDD' : D ⊆ L.dcl K D') {a r : X} {γ : X × X → X} (hγ : L.DefinableOver D γ)
    (h₁ : IsGen L D (a, r)) (h₂ : crd r ⊆ L.dcl K (D ∪ crd a ∪ crd (γ (a, r)))) {φ : X → X}
    (hφ : L.DefinableOver D' φ) (hφa : φ a = γ (a, r)) (h₃ : IsGen L D' a)
    (h₄ : crd r ⊆ L.dcl K (D' ∪ crd a)) (h₅ : crd a ⊆ L.dcl K (D' ∪ crd r))
    {B : Matrix (Idx K X) (Idx K X) K} (hB : HasSD (fun z => γ (z, r) - φ z) B a) :
    IsUnit B.det := by
  -- a function `t` with `t a = r` such that `φ z = γ (z, t z)` near `a`
  obtain ⟨t, T, ht, hta, hT, hφt⟩ := exists_branch hK hD' h₃ h₄
    (P := fun z s => coord K (φ z) = coord K (γ (z, s))) (by
      refine .eq_tuple (hφ.comp DefinableOver.fst).coord ?_
      exact ((hγ.mono_dcl hDD').comp (DefinableOver.fst.prodMk DefinableOver.snd)).coord)
    (by rw [hφa])
  have hTu : IsUnit T.det := h₃.isUnit_det hK hD' ht (by rw [hta]; exact h₅) hT
  obtain ⟨Dγ, -, hDγ⟩ := h₁.exists_hasSD hK hD hγ
  have hΓ := hDγ.self_of_nhds.1
  set Γ := Matrix.of (Dγ (a, r))
  have hΓu : IsUnit Γ.sndPart.det := by
    refine (isGen_prod_iff.1 h₁).2.isUnit_det hK (hK.mk_union_lt hD (hK.mk_crd_lt a))
      (f := fun s => γ (a, s)) ?_ h₂ hΓ.partial_snd
    exact (hγ.mono subset_union_left).comp
      ((DefinableOver.const_point (subset_union_right.trans ((L.dcl K).le_closure _))).prodMk
        DefinableOver.id)
  -- the derivative of `γ (z, t z)`
  have h₆ : HasSD (fun z => γ (z, t z)) (Γ * Matrix.fromRows 1 T) a :=
    HasSD.comp (f := fun z => (z, t z)) (by rw [hta]; exact hΓ) ((HasSD.id a).prodMk hT)
  have h₇ : B = -(Γ.sndPart * T) := by
    rw [hB.unique (hΓ.partial_fst.sub (h₆.congr (hφt.mono fun z hz => (coord_injective hz).symm)))]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply]
    rw [Fintype.sum_sum_type]
    simp [Matrix.fstPart, Matrix.sndPart, Matrix.one_apply]
  rw [h₇, Matrix.det_neg, Matrix.det_mul]
  exact (isUnit_one.neg.pow _).mul (hΓu.mul hTu)

/-- If `Ψ (a, y) = 0` and the partial derivative with respect to the first variable is invertible,
then for all `u` near `y` there is a zero `z` of `Ψ (·, u)` such that `(z, u)` satisfies a given
condition that holds near `(a, y)`. -/
theorem eventually_exists_zero {a : X} {y : Y} {Ψ : X × Y → X}
    (hΨ : L.DefinableOver (Set.univ : Set K) Ψ) {A : Matrix (Idx K X) (Idx K (X × Y)) K}
    (hA : HasSD Ψ A (a, y)) (h : IsUnit A.fstPart.det) (h₀ : Ψ (a, y) = 0) {P : X × Y → Prop}
    (hP : ∀ᶠ z in 𝓝 (a, y), P z) : ∀ᶠ u in 𝓝 y, ∃ z, P (z, u) ∧ Ψ (z, u) = 0 := by
  obtain ⟨N, hN, U, hU, hNU⟩ := mem_nhds_prod_iff.1 hP
  filter_upwards [hA.exists_zero hΨ h h₀ hN, hU] with u ⟨z, hz, hz'⟩ hu
  exact ⟨z, hNU (mk_mem_prod hz hu), hz'⟩

/-- Let `g₁ (z, u₁)`, `g₂ (z, u₂)` and `H (z, y)` be definable functions that are strictly
differentiable at points with `g₂ (a, b₂) = H (a, g₁ (a, b₁))`. If the derivative of the function
`z ↦ g₂ (z, b₂) - H (z, g₁ (z, b₁))` at `a` is invertible, then for all `u` near `(b₁, b₂)` the
equation `g₂ (z, u.2) = H (z, g₁ (z, u.1))` has a solution `z` near `a`. -/
theorem eventually_exists_eq {Y₁ Y₂ : Type w} [AddCommGroup Y₁] [Module K Y₁]
    [TopologicalSpace Y₁] [CoordSpace K Y₁] [AddCommGroup Y₂] [Module K Y₂] [TopologicalSpace Y₂]
    [CoordSpace K Y₂] [PlotSpace L K Y₁] [PlotSpace L K Y₂] [DefinableCoord L K Y₁]
    [DefinableCoord L K Y₂] {g₁ : X × Y₁ → X} {g₂ : X × Y₂ → X} {H : X × X → X}
    (hg₁ : L.DefinableOver (Set.univ : Set K) g₁) (hg₂ : L.DefinableOver (Set.univ : Set K) g₂)
    (hH : L.DefinableOver (Set.univ : Set K) H) {a c : X} {b₁ : Y₁} {b₂ : Y₂}
    {G₁ : Matrix (Idx K X) (Idx K (X × Y₁)) K} {G₂ : Matrix (Idx K X) (Idx K (X × Y₂)) K}
    {G : Matrix (Idx K X) (Idx K (X × X)) K} (hG₁ : HasSD g₁ G₁ (a, b₁))
    (hG₂ : HasSD g₂ G₂ (a, b₂)) (hc : g₁ (a, b₁) = c) (hG : HasSD H G (a, c))
    (h : g₂ (a, b₂) = H (a, c))
    (hu : ∀ B : Matrix (Idx K X) (Idx K X) K,
      HasSD (fun z => g₂ (z, b₂) - H (z, g₁ (z, b₁))) B a → IsUnit B.det)
    {P₁ : X × Y₁ → Prop} {P₂ : X × Y₂ → Prop} {P : X × X → Prop} {W : Set (X × (X × X))}
    (hP₁ : ∀ᶠ z in 𝓝 (a, b₁), P₁ z) (hP₂ : ∀ᶠ z in 𝓝 (a, b₂), P₂ z)
    (hP : ∀ᶠ z in 𝓝 (a, c), P z) (hW : W ∈ 𝓝 (a, (c, g₂ (a, b₂)))) :
    ∀ᶠ u in 𝓝 (b₁, b₂), ∃ z, P₁ (z, u.1) ∧ P₂ (z, u.2) ∧ P (z, g₁ (z, u.1)) ∧
      (z, (g₁ (z, u.1), g₂ (z, u.2))) ∈ W ∧ g₂ (z, u.2) = H (z, g₁ (z, u.1)) := by
  subst hc
  -- the strict derivatives of the composed functions
  have hq := HasSD.id (K := K) (a, (b₁, b₂))
  have h₁ : HasSD (K := K) (fun q : X × (Y₁ × Y₂) => q.1) _ (a, (b₁, b₂)) := HasSD.fst _
  have h₂ : HasSD (K := K) (fun q : X × (Y₁ × Y₂) => q.2) _ (a, (b₁, b₂)) := HasSD.snd _
  have h₃ : HasSD (K := K) (fun q : X × (Y₁ × Y₂) => q.2.1) _ (a, (b₁, b₂)) :=
    HasSD.comp (g := fun y : Y₁ × Y₂ => y.1) (HasSD.fst (b₁, b₂)) h₂
  have h₄ : HasSD (K := K) (fun q : X × (Y₁ × Y₂) => q.2.2) _ (a, (b₁, b₂)) :=
    HasSD.comp (g := fun y : Y₁ × Y₂ => y.2) (HasSD.snd (b₁, b₂)) h₂
  have h₅ : HasSD (K := K) (fun q : X × (Y₁ × Y₂) => g₁ (q.1, q.2.1)) _ (a, (b₁, b₂)) :=
    HasSD.comp (g := g₁) (f := fun q : X × (Y₁ × Y₂) => (q.1, q.2.1)) hG₁ (h₁.prodMk h₃)
  have h₆ : HasSD (K := K) (fun q : X × (Y₁ × Y₂) => g₂ (q.1, q.2.2)) _ (a, (b₁, b₂)) :=
    HasSD.comp (g := g₂) (f := fun q : X × (Y₁ × Y₂) => (q.1, q.2.2)) hG₂ (h₁.prodMk h₄)
  have h₇ : HasSD (K := K) (fun q : X × (Y₁ × Y₂) => H (q.1, g₁ (q.1, q.2.1))) _
      (a, (b₁, b₂)) :=
    HasSD.comp (g := H) (f := fun q : X × (Y₁ × Y₂) => (q.1, g₁ (q.1, q.2.1))) hG (h₁.prodMk h₅)
  have hΨ := h₆.sub h₇
  have hdef : L.DefinableOver (Set.univ : Set K) fun q : X × (Y₁ × Y₂) =>
      g₂ (q.1, q.2.2) - H (q.1, g₁ (q.1, q.2.1)) := by
    refine .of_coord ?_
    simp only [coord_sub]
    refine .sub_tuple (DefinableOver.coord ?_) (DefinableOver.coord ?_) <;> fun_prop
  filter_upwards [eventually_exists_zero hdef hΨ (hu _ hΨ.partial_fst) (by simp [h])
    (P := fun q => P₁ (q.1, q.2.1) ∧ P₂ (q.1, q.2.2) ∧ P (q.1, g₁ (q.1, q.2.1)) ∧
      (q.1, (g₁ (q.1, q.2.1), g₂ (q.1, q.2.2))) ∈ W) (by
      refine .and ?_ (.and ?_ (.and ?_ ?_))
      · exact (h₁.continuousAt.prodMk h₃.continuousAt).eventually hP₁
      · exact (h₁.continuousAt.prodMk h₄.continuousAt).eventually hP₂
      · exact (h₁.continuousAt.prodMk h₅.continuousAt).eventually hP
      · exact (h₁.continuousAt.prodMk (h₅.continuousAt.prodMk h₆.continuousAt)).eventually hW)]
    with u ⟨z, hz, hz'⟩
  exact ⟨z, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, sub_eq_zero.1 hz'⟩

end Generic

namespace BigPair

/-! ### Generic pairs of elements of `M` -/

variable {BP : BigPair L K κ L' M d} {A B : Set M} {a b a' b' c : M}

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of the elements of `B` together with those of `a` and `b`. -/
theorem crds_union_pair : BP.crds (B ∪ {a, b}) = BP.crds B ∪ crd (BP.emb a, BP.emb b) := by
  rw [crds_union, crds_insert, crds_singleton, crd_prodMk]

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of an element of `M` that is algebraic over `B` and `a` are definable over the
coordinates of the elements of `B` and those of `a`. -/
theorem crd_subset_of_mem_acl_union (h : c ∈ L'.acl M (B ∪ {a})) :
    crd (BP.emb c) ⊆ L.dcl K (BP.crds B ∪ crd (BP.emb a)) := by
  refine crd_subset_of_mem_acl ?_ h
  rw [crds_union, crds_singleton]
  exact (L.dcl K).le_closure _

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of an element of `M` that is algebraic over `B`, `a` and `b` are definable over
the coordinates of the elements of `B` and those of `a` and `b`. -/
theorem crd_subset_of_mem_acl_pair (h : c ∈ L'.acl M (B ∪ {a, b})) :
    crd (BP.emb c) ⊆ L.dcl K (BP.crds B ∪ crd (BP.emb a, BP.emb b)) := by
  refine crd_subset_of_mem_acl ?_ h
  rw [crds_union_pair]
  exact (L.dcl K).le_closure _

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of an element of `M` that is algebraic over `B` are definable over the
coordinates of the elements of `B`. -/
theorem emb_apply_mem_dcl (h : c ∈ L'.acl M B) (i : Fin d) :
    BP.emb c i ∈ L.dcl K (BP.crds B) :=
  crd_subset_of_mem_acl ((L.dcl K).le_closure _) h ⟨i, rfl⟩

omit [OrderTopology K] [DefinableField L K] in
/-- A pair of elements of `M` is generic if a generic pair is algebraic over it. -/
theorem isGen_pair_of_mem_acl (h : IsGen L (BP.crds B) (BP.emb a, BP.emb b))
    (ha : a ∈ L'.acl M (B ∪ {a', b'})) (hb : b ∈ L'.acl M (B ∪ {a', b'})) :
    IsGen L (BP.crds B) (BP.emb a', BP.emb b') := by
  refine h.of_crd_subset rfl ?_
  rw [crd_prodMk]
  exact union_subset (crd_subset_of_mem_acl_pair ha) (crd_subset_of_mem_acl_pair hb)

omit [OrderTopology K] [DefinableField L K] in
/-- The elements of a pair that is generic over the coordinates of the elements of `B` are
independent over `B` in `M`. -/
theorem notMem_acl_of_isGen_pair (h : IsGen L (BP.crds B) (BP.emb a, BP.emb b)) :
    a ∉ L'.acl M B ∧ b ∉ L'.acl M (B ∪ {a}) := by
  obtain ⟨h₁, h₂⟩ := isGen_prod_iff.1 h
  refine ⟨notMem_acl ((L.dcl K).le_closure _) h₁, notMem_acl ?_ h₂⟩
  rw [crds_union, crds_singleton]
  exact (L.dcl K).le_closure _

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- A relation between four elements of `M` that is definable without parameters, as a condition on
points of `K^d`. -/
theorem definableOver_mem_I (E : ExcellentFamily L' M) {Z : Type*} [PlotSpace L K Z] {D : Set K}
    {f₀ f₁ f₂ f₃ : Z → Fin d → K} (h₀ : L.DefinableOver D f₀) (h₁ : L.DefinableOver D f₁)
    (h₂ : L.DefinableOver D f₂) (h₃ : L.DefinableOver D f₃) :
    L.DefinableOver D fun z => ∃ x y s₁ s₂ : M, f₀ z = BP.emb x ∧ f₁ z = BP.emb y ∧
      f₂ z = BP.emb s₁ ∧ f₃ z = BP.emb s₂ ∧ ((x, y), (s₁, s₂)) ∈ E.I := by
  have h : L.DefinableOver D fun z : Fin 4 → Fin d → K =>
      ∃ x : Fin 4 → M, (∀ i, BP.emb (x i) = z i) ∧ ((x 0, x 1), (x 2, x 3)) ∈ E.I :=
    BP.definableOver_image (A := ∅) (P := fun x => ((x 0, x 1), (x 2, x 3)) ∈ E.I)
      (by simp [crds]) (E.definableOver_mem (by fun_prop))
  have h' := h.comp (g := fun z => ![f₀ z, f₁ z, f₂ z, f₃ z]) (by fun_prop)
  refine (congrArg (L.DefinableOver D) (funext fun z => propext ?_)).mp h'
  constructor
  · rintro ⟨x, hx, hI⟩
    exact ⟨x 0, x 1, x 2, x 3, (hx 0).symm, (hx 1).symm, (hx 2).symm, (hx 3).symm, hI⟩
  · rintro ⟨x, y, s₁, s₂, h₀, h₁, h₂, h₃, hI⟩
    refine ⟨![x, y, s₁, s₂], fun i => ?_, hI⟩
    fin_cases i
    exacts [h₀.symm, h₁.symm, h₂.symm, h₃.symm]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- A relation between three elements of `M` that is definable over `A`, as a condition on points of
`K^d`. -/
theorem definableOver_mem_triple {X : Set (M × (M × M))} (hX : L'.IsDefinableSetOver A X)
    {Z : Type*} [PlotSpace L K Z] {D : Set K} (hD : BP.crds A ⊆ L.dcl K D)
    {f₀ f₁ f₂ : Z → Fin d → K} (h₀ : L.DefinableOver D f₀) (h₁ : L.DefinableOver D f₁)
    (h₂ : L.DefinableOver D f₂) :
    L.DefinableOver D fun z => ∃ y₀ y₁ y₂ : M, f₀ z = BP.emb y₀ ∧ f₁ z = BP.emb y₁ ∧
      f₂ z = BP.emb y₂ ∧ (y₀, (y₁, y₂)) ∈ X := by
  have h : L.DefinableOver D fun z : Fin 3 → Fin d → K =>
      ∃ x : Fin 3 → M, (∀ i, BP.emb (x i) = z i) ∧ (x 0, (x 1, x 2)) ∈ X := by
    refine BP.definableOver_image (A := A) (P := fun x => (x 0, (x 1, x 2)) ∈ X) hD ?_
    fun_prop (disch := assumption)
  have h' := h.comp (g := fun z => ![f₀ z, f₁ z, f₂ z]) (by fun_prop)
  refine (congrArg (L.DefinableOver D) (funext fun z => propext ?_)).mp h'
  constructor
  · rintro ⟨x, hx, hI⟩
    exact ⟨x 0, x 1, x 2, (hx 0).symm, (hx 1).symm, (hx 2).symm, hI⟩
  · rintro ⟨y₀, y₁, y₂, h₀, h₁, h₂, hI⟩
    refine ⟨![y₀, y₁, y₂], fun i => ?_, hI⟩
    fin_cases i
    exacts [h₀.symm, h₁.symm, h₂.symm]

/-! ### Curves with generic parameters through a given point -/

omit [OrderTopology K] [DefinableField L K] in
/-- If `(p, x)` is a generic pair and the element `r` of `M` is generic over a set that contains `p`
and `x`, then `r` is the first component of the parameter of a curve through `(p, x)`. -/
theorem exists_param (E : ExcellentFamily L' M) {p x r : M}
    (h : IsGen L (∅ : Set K) (BP.emb p, BP.emb x)) (hr : IsGen L (BP.crds B) (BP.emb r))
    (hp : p ∈ B) (hx : x ∈ B) : ∃ s, ((p, x), (r, s)) ∈ E.I := by
  have hc := BP.sm.isPregeometry_acl
  have h₀ : BP.crds (∅ : Set M) = ∅ := by simp [crds]
  obtain ⟨h₁, h₂⟩ := notMem_acl_of_isGen_pair (B := ∅) (by rwa [h₀])
  have h₃ := E.finite_compl_fst BP.sm (E.infinite_params BP.sm (P := (p, x))
    (hc.rk_pair_eq_two h₁ h₂))
  by_contra h₄
  refine notMem_acl ((L.dcl K).le_closure _) hr ((L'.acl M).monotone (a := {p, x}) ?_
    (mem_acl_of_finite ?_ h₃ h₄))
  · rintro y (rfl | rfl) <;> assumption
  · have hp : p ∈ L'.dcl M {p, x} := (L'.dcl M).le_closure _ (.inl rfl)
    have hx : x ∈ L'.dcl M {p, x} := (L'.dcl M).le_closure _ (.inr rfl)
    change L'.DefinableOver _ fun s₁ : M => ¬ ∃ s₂, ((p, x), (s₁, s₂)) ∈ E.I
    exact .not (.exists_elem (E.definableOver_mem (by fun_prop (disch := assumption))))

omit [OrderTopology K] [DefinableField L K] in
/-- Suppose that `(p, x)` is a generic pair that lies on the curve with the parameter `(r, s)`, and
that `r` is generic over a set that contains `p` and `x`. Then `(p, x, r)` and `(r, s)` are
generic. -/
theorem isGen_param (E : ExcellentFamily L' M) {p x r s : M} (h : ((p, x), (r, s)) ∈ E.I)
    (hpx : IsGen L (∅ : Set K) (BP.emb p, BP.emb x)) (hr : IsGen L (BP.crds B) (BP.emb r))
    (hp : p ∈ B) (hx : x ∈ B) : IsGen L (∅ : Set K) ((BP.emb p, BP.emb x), BP.emb r) ∧
      IsGen L (∅ : Set K) (BP.emb r, BP.emb s) := by
  have h₁ : IsGen L (∅ : Set K) ((BP.emb p, BP.emb x), BP.emb r) := by
    refine isGen_prod_iff.2 ⟨hpx, hr.mono ?_⟩
    rw [empty_union, crd_prodMk]
    exact (union_subset (crd_subset_crds hp) (crd_subset_crds hx)).trans
      ((L.dcl K).le_closure _)
  refine ⟨h₁, ?_⟩
  have h₂ : IsGen L (∅ : Set K) (BP.emb p, (BP.emb r, BP.emb s)) := by
    refine h₁.of_crd_subset ?_ ?_
    · have h₃ : Fintype.card (Idx K (((Fin d → K) × (Fin d → K)) × (Fin d → K))) = _ :=
        Fintype.card_sum
      have h₄ : Fintype.card (Idx K ((Fin d → K) × (Fin d → K))) = _ := Fintype.card_sum
      have h₅ : Fintype.card (Idx K ((Fin d → K) × ((Fin d → K) × (Fin d → K)))) = _ :=
        Fintype.card_sum
      rw [h₃, h₄, h₅, h₄, add_assoc]
    · have h₃ : BP.crds {p, r, s} ⊆
          L.dcl K (∅ ∪ crd (BP.emb p, (BP.emb r, BP.emb s))) := by
        rw [crds_insert, crds_insert, crds_singleton, crd_prodMk, crd_prodMk, empty_union]
        exact (L.dcl K).le_closure _
      rw [crd_prodMk, crd_prodMk]
      exact union_subset (union_subset ((crd_subset_crds (by simp)).trans h₃)
        (crd_subset_of_mem_acl h₃ (E.y_mem_acl h))) ((crd_subset_crds (by simp)).trans h₃)
  exact (isGen_prod_iff.1 h₂).2.mono ((empty_subset _).trans ((L.dcl K).le_closure _))

/-- Let `(p, x)` be a point on the curve with the parameter `(r, s)` such that `(p, x, r)` is
generic. Then there is a function `Q` that is continuous at `(p, x, r)` with value `s` there, such
that every point `(p', x')` near `(p, x)` lies on the curve with the parameter `(r, s')`, where
`s'` is the value of `Q` at `(p', x', r)`. -/
theorem exists_param_function (E : ExcellentFamily L' M) {p x r s : M}
    (h : ((p, x), (r, s)) ∈ E.I)
    (hgen : IsGen L (∅ : Set K) ((BP.emb p, BP.emb x), BP.emb r)) :
    ∃ Q : ((Fin d → K) × (Fin d → K)) × (Fin d → K) → Fin d → K,
      Q ((BP.emb p, BP.emb x), BP.emb r) = BP.emb s ∧
      ContinuousAt Q ((BP.emb p, BP.emb x), BP.emb r) ∧
      ∀ᶠ z in 𝓝 ((BP.emb p, BP.emb x), BP.emb r), ∃ x y s₁ s₂ : M, z.1.1 = BP.emb x ∧
        z.1.2 = BP.emb y ∧ z.2 = BP.emb s₁ ∧ Q z = BP.emb s₂ ∧ ((x, y), (s₁, s₂)) ∈ E.I := by
  have h₁ : crd (BP.emb s) ⊆ L.dcl K (∅ ∪ crd ((BP.emb p, BP.emb x), BP.emb r)) := by
    refine crd_subset_of_mem_acl ?_ (E.snd_mem_acl h)
    rw [crds_insert, crds_insert, crds_singleton, crd_prodMk, crd_prodMk, empty_union, union_assoc]
    exact (L.dcl K).le_closure _
  obtain ⟨Q, G, -, hQ, hG, hP⟩ := exists_branch BP.big (BP.big.mk_lt_of_finite finite_empty) hgen h₁
    (P := fun z y => ∃ x y' s₁ s₂ : M, z.1.1 = BP.emb x ∧ z.1.2 = BP.emb y' ∧ z.2 = BP.emb s₁ ∧
      y = BP.emb s₂ ∧ ((x, y'), (s₁, s₂)) ∈ E.I)
    (definableOver_mem_I E (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    ⟨p, x, r, s, rfl, rfl, rfl, rfl, h⟩
  exact ⟨Q, hQ, hG.continuousAt, hP⟩

end BigPair

end BigPair

end P0010
