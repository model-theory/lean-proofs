module

public import Formalized.P0010.Germ
public import Formalized.P0010.LabelField
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Formalized.Common.Generic.Monad
import Formalized.Common.Generic.Nhds
import Formalized.Common.OMinimalRealClosed
import Formalized.Common.ZilberField
import Formalized.P0010.Endomorphism
import Formalized.P0010.Slopes
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# The field in the big strongly minimal structure is `K[i]`

Let `V` be the strongly minimal group that is interpretable in `M` and contains an infinitesimal
neighbourhood of `0` in `K^d` (`P0010.BigPair.GermGroup`). There is a definable family of
endomorphisms of `V` with infinitely many values at an element of infinite order
(`GermGroup.exists_family`). So there is a definable multiplication on `V` that makes `V` a field in
which every element is a square (`InterpGroup.exists_field_of_endomorphisms`). In this file we show
that this field is isomorphic to `K[i]`, by an isomorphism that is definable in `K`
(`P0010.BigPair.exists_fieldData`).

The multiplication by an element of the field `V` is a definable endomorphism of the group `V`, and
it has a slope, which is a matrix with entries in `K` (`GermGroup.exists_slope`). So the field `V`
is isomorphic to a field `F` of matrices (`GermGroup.exists_matrix`). The set of all `r` such that
the scalar matrix with the entry `r` belongs to `F` is a definable infinite subgroup of the additive
group of `K` (`GermGroup.definableOver_scalar`); so it is `K`. Hence `F` is a field extension of `K`
of finite degree. Since `K` is a real closed field, `F` is isomorphic to `K` or to `K[i]`, and since
every element of `F` is a square, it is not `K` (`exists_ringEquiv_quadraticAlgebra`). Every element
of `V` is of the form `x + y * z`, where `x` and `z` belong to scalar matrices and `y² = -1`. So the
isomorphism from `V` to `K[i]` is definable in `K`.

The field `K[i]` is `QuadraticAlgebra K (-1) 0`, the set of all `a + b i` with `a, b ∈ K` and
`i² = -1`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v u' v' w

namespace P0010

/-! ### Fields of matrices -/

/-- Let `K` be an ordered real closed field, and let `E` be a field in which every element is a
square. If there is a ring homomorphism `Λ` from `E` to the ring of `d × d` matrices over `K`,
`d ≥ 1`, whose range contains all scalar matrices, then `E` is isomorphic to `K[i]`, by an
isomorphism that maps the element with the scalar matrix `r` to `r`. -/
theorem exists_ringEquiv_quadraticAlgebra {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {E : Type*} [Field E] (hsq : ∀ x : E, ∃ y, y * y = x)
    {d : ℕ} (hd : 0 < d) (Λ : E →+* Matrix (Fin d) (Fin d) K)
    (hΛ : ∀ r : K, ∃ v, Λ v = algebraMap K (Matrix (Fin d) (Fin d) K) r) :
    ∃ θ : E ≃+* QuadraticAlgebra K (-1) 0, ∀ v r,
      Λ v = algebraMap K (Matrix (Fin d) (Fin d) K) r → θ v = algebraMap K _ r := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hinj : Function.Injective Λ := Λ.injective
  -- `E` is an algebra over `K`, and `Λ` is an injective homomorphism of algebras
  choose f hf using hΛ
  let ι : K →+* E :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun r s => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun r s => hinj (by rw [hf, map_add, map_add, hf, hf]) }
  let _ : Algebra K E := ι.toAlgebra
  let Λ' : E →ₐ[K] Matrix (Fin d) (Fin d) K := { Λ with commutes' := hf }
  have _ : FiniteDimensional K E := Module.Finite.of_injective Λ'.toLinearMap hinj
  rcases TauCeti.RealClosure.nonempty_algEquiv_or (R := K) E with ⟨⟨θ⟩⟩ | ⟨⟨θ⟩⟩
  · -- `-1` is not a square in `K`
    obtain ⟨y, hy⟩ := hsq (-1)
    have h₁ : θ y * θ y = -1 := by rw [← map_mul, hy, map_neg, map_one]
    linarith [mul_self_nonneg (θ y)]
  · refine ⟨θ.toRingEquiv, fun v r h => ?_⟩
    have h₁ : v = algebraMap K E r := hinj (h.trans (hf r).symm)
    rw [h₁]
    exact θ.commutes r

namespace BigPair

/-- A field that is interpretable in `M`, together with an isomorphism to `K[i]` that is definable
in `K`: a definable set `Car` of tuples, three definable relations on this set for the equality, the
addition and the multiplication, and a function `Ψ` from the coordinates of the tuples to `K[i]`
that is definable in `K`, maps `Car` onto `K[i]`, and respects the three relations. -/
structure FieldData {L : Language.{u, v}} {K : Type w} [Field K] [TopologicalSpace K]
    [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M]
    {d : ℕ} (BP : BigPair L K κ L' M d) where
  /-- The length of the tuples. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the field. -/
  Car : Set (Fin n → M)
  /-- Two tuples represent the same element. -/
  Eq : (Fin n → M) → (Fin n → M) → Prop
  /-- The third tuple represents the sum of the elements that are given by the first two. -/
  Add : (Fin n → M) → (Fin n → M) → (Fin n → M) → Prop
  /-- The third tuple represents the product of the elements that are given by the first two. -/
  Mul : (Fin n → M) → (Fin n → M) → (Fin n → M) → Prop
  /-- The isomorphism to `K[i]`. -/
  Ψ : (Fin n → Fin d → K) → QuadraticAlgebra K (-1) 0
  definable_Car : L'.IsDefinableSetOver (Set.univ : Set M) Car
  definable_Eq : L'.DefinableOver (Set.univ : Set M)
    fun z : (Fin n → M) × (Fin n → M) => Eq z.1 z.2
  definable_Add : L'.DefinableOver (Set.univ : Set M)
    fun z : ((Fin n → M) × (Fin n → M)) × (Fin n → M) => Add z.1.1 z.1.2 z.2
  definable_Mul : L'.DefinableOver (Set.univ : Set M)
    fun z : ((Fin n → M) × (Fin n → M)) × (Fin n → M) => Mul z.1.1 z.1.2 z.2
  definable_re : L.DefinableOver (Set.univ : Set K) fun z : Fin n → Fin d → K => (Ψ z).re
  definable_im : L.DefinableOver (Set.univ : Set K) fun z : Fin n → Fin d → K => (Ψ z).im
  onto : ∀ x, ∃ z ∈ Car, Ψ (fun i => BP.emb (z i)) = x
  eq_iff : ∀ z ∈ Car, ∀ z' ∈ Car,
    Eq z z' ↔ Ψ (fun i => BP.emb (z i)) = Ψ fun i => BP.emb (z' i)
  add_iff : ∀ z ∈ Car, ∀ z' ∈ Car, ∀ z'' ∈ Car, Add z z' z'' ↔
    Ψ (fun i => BP.emb (z i)) + Ψ (fun i => BP.emb (z' i)) = Ψ fun i => BP.emb (z'' i)
  mul_iff : ∀ z ∈ Car, ∀ z' ∈ Car, ∀ z'' ∈ Car, Mul z z' z'' ↔
    Ψ (fun i => BP.emb (z i)) * Ψ (fun i => BP.emb (z' i)) = Ψ fun i => BP.emb (z'' i)

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- A relation between three tuples of elements of `M` that is definable in `M` is definable
in `K`. -/
theorem definableOver_triple {n : ℕ} {R : (Fin n → M) → (Fin n → M) → (Fin n → M) → Prop}
    (hR : L'.DefinableOver (Set.univ : Set M) fun z : ((Fin n → M) × (Fin n → M)) × (Fin n → M) =>
      R z.1.1 z.1.2 z.2) :
    letI := BP.plotSpace
    L.DefinableOver (Set.univ : Set K) fun z : (Fin n → M) × (Fin n → M) × (Fin n → M) =>
      R z.1 z.2.1 z.2.2 := by
  let _ := BP.plotSpace
  have h : L.DefinableOver (Set.univ : Set K) fun w : (Fin n ⊕ Fin n) ⊕ Fin n → M =>
      R (fun i => w (.inl (.inl i))) (fun i => w (.inl (.inr i))) fun i => w (.inr i) :=
    BP.definableOver_of_definableOver ((subset_univ _).trans ((L.dcl K).le_closure _))
      (hR.comp (g := fun w : (Fin n ⊕ Fin n) ⊕ Fin n → M =>
        ((fun i => w (.inl (.inl i)), fun i => w (.inl (.inr i))), fun i => w (.inr i)))
          (by fun_prop))
  exact h.comp (g := fun z : (Fin n → M) × (Fin n → M) × (Fin n → M) =>
    Sum.elim (Sum.elim z.1 z.2.1) z.2.2) (by fun_prop)

/-! ### The field and its matrices -/

namespace GermGroup

variable {G : BP.LabelField} {F : Frame G.toLabelGroup} (Γ : GermGroup F)

/-- Let `e` be a bijection from `V` to a field. The relation `MulRel e c₁ c₂ c₃` says that `c₃`
represents the product of the elements of the field that are represented by `c₁` and `c₂`. -/
def MulRel {E : Type w} [Field E] (e : Γ.V ≃ E) (c₁ c₂ c₃ : Fin Γ.interp.n → M) : Prop :=
  (c₁ ∈ Γ.interp.carrier ∧ c₂ ∈ Γ.interp.carrier ∧ c₃ ∈ Γ.interp.carrier) ∧
    e (Γ.interp.proj c₁) * e (Γ.interp.proj c₂) = e (Γ.interp.proj c₃)

/-- There is a field with the additive group `V` in which every element is a square and whose
multiplication is definable in `M`. -/
theorem exists_field : ∃ (E : Type w) (_ : Field E) (e : Γ.V ≃ E),
    (∀ x y, e (x * y) = e x + e y) ∧ (∀ x : E, ∃ y, y * y = x) ∧
    L'.DefinableOver (Set.univ : Set M) fun z : ((Fin Γ.interp.n → M) × (Fin Γ.interp.n → M)) ×
      (Fin Γ.interp.n → M) => Γ.MulRel e z.1.1 z.1.2 z.2 := by
  obtain ⟨m, C, φ, v₀, -, hφ, hv₀, hS⟩ := Γ.exists_family
  obtain ⟨E, hE, -, hsq, hmul⟩ :=
    Γ.interp.exists_field_of_endomorphisms Γ.stronglyMinimal C φ hφ v₀ hv₀ hS
  refine ⟨Additive Γ.V, E, Additive.ofMul, fun x y => ?_, hsq,
    (definableOver_iff_definable.2 hmul).comp (g := fun z : ((Fin Γ.interp.n → M) ×
      (Fin Γ.interp.n → M)) × (Fin Γ.interp.n → M) => Sum.elim (Sum.elim z.1.1 z.1.2) z.2)
        (by fun_prop)⟩
  exact (congrArg (fun A : AddCommGroup (Additive Γ.V) => A.add (.ofMul x) (.ofMul y)) hE).symm

variable {E : Type w} [Field E] (e : Γ.V ≃ E) (he : ∀ x y, e (x * y) = e x + e y)
  (hmul : L'.DefinableOver (Set.univ : Set M) fun z : ((Fin Γ.interp.n → M) ×
    (Fin Γ.interp.n → M)) × (Fin Γ.interp.n → M) => Γ.MulRel e z.1.1 z.1.2 z.2)

include he hmul in
/-- The field with the additive group `V` is isomorphic to a field of matrices: the matrix that
belongs to `v` is the slope of the multiplication by `v`. -/
theorem exists_matrix : ∃ Λ : E →+* Matrix (Fin d) (Fin d) K, ∀ v (ξ : Fin d → K),
    ∀ᶠ s in 𝓝[>] (0 : K), v * e (Γ.γ (s • ξ)) = e (Γ.γ (s • (Λ v).mulVec ξ)) := by
  -- the multiplication by `v` is a definable endomorphism of `V`
  let ψ : E → Γ.V →* Γ.V := fun v => MonoidHom.mk' (fun x => e.symm (v * e x)) fun x y => by
    rw [Equiv.symm_apply_eq, he, he, mul_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hψ : ∀ v, Γ.interp.DefinableHom (ψ v) := fun v => by
    obtain ⟨c, hc, hcv⟩ := Γ.interp.surjOn (mem_univ (e.symm v))
    have hv : e (Γ.interp.proj c) = v := by rw [hcv, Equiv.apply_symm_apply]
    have h : L'.DefinableOver (Set.univ : Set M) fun z : Fin Γ.interp.n ⊕ Fin Γ.interp.n → M =>
        Γ.MulRel e c (z ∘ Sum.inl) (z ∘ Sum.inr) :=
      hmul.comp (g := fun z => ((c, z ∘ Sum.inl), z ∘ Sum.inr))
        (((DefinableOver.const_univ c).prodMk (by fun_prop)).prodMk (by fun_prop))
    refine (congrArg ((Set.univ : Set M).Definable L') (Set.ext fun z => ?_)).mp
      (definableOver_iff_definable.1 h)
    change Γ.MulRel e c (z ∘ Sum.inl) (z ∘ Sum.inr) ↔ (z ∘ Sum.inl ∈ Γ.interp.carrier ∧
      z ∘ Sum.inr ∈ Γ.interp.carrier) ∧ e.symm (v * e (Γ.interp.proj (z ∘ Sum.inl))) =
        Γ.interp.proj (z ∘ Sum.inr)
    rw [MulRel, hv, Equiv.symm_apply_eq]
    exact and_congr_left' (and_iff_right hc)
  choose Λ hΛ huniq using fun v => Γ.exists_slope (hψ v)
  have hΛ' : ∀ v (ξ : Fin d → K), ∀ᶠ s in 𝓝[>] (0 : K),
      v * e (Γ.γ (s • ξ)) = e (Γ.γ (s • (Λ v).mulVec ξ)) := fun v ξ =>
    (hΛ v ξ).mono fun s hs => e.symm_apply_eq.1 hs
  have huniq' : ∀ v A, (∀ ξ : Fin d → K, ∀ᶠ s in 𝓝[>] (0 : K),
      v * e (Γ.γ (s • ξ)) = e (Γ.γ (s • A.mulVec ξ))) → A = Λ v := fun v A h =>
    huniq v A fun ξ => (h ξ).mono fun s hs => e.symm_apply_eq.2 hs
  refine ⟨RingHom.mk' ⟨⟨Λ, ?_⟩, fun v w => ?_⟩ fun v w => ?_, hΛ'⟩
  · exact (huniq' _ _ fun ξ => .of_forall fun s => by rw [one_mul, Matrix.one_mulVec]).symm
  · refine (huniq' _ _ fun ξ => ?_).symm
    filter_upwards [hΛ' w ξ, hΛ' v ((Λ w).mulVec ξ)] with s h₁ h₂
    rw [mul_assoc, h₁, h₂, Matrix.mulVec_mulVec]
  · refine (huniq' _ _ fun ξ => ?_).symm
    filter_upwards [hΛ' v ξ, hΛ' w ξ, Γ.eventually_smul_mem_mon ((Λ v).mulVec ξ),
      Γ.eventually_smul_mem_mon ((Λ w).mulVec ξ)] with s h₁ h₂ h₃ h₄
    change _ = e (Γ.γ (s • (Λ v + Λ w).mulVec ξ))
    rw [add_mul, h₁, h₂, Matrix.add_mulVec, smul_add, Γ.γ_add _ h₃ _ h₄, he]

omit [L.IsOMinimal K] in
include hmul in
attribute [local fun_prop] definableOver_emb in
/-- It is a definable condition in `K` that the matrix that belongs to an element of the field is
the scalar matrix `r`. -/
theorem definableOver_scalar {Λ : E →+* Matrix (Fin d) (Fin d) K}
    (hΛ : ∀ v (ξ : Fin d → K), ∀ᶠ s in 𝓝[>] (0 : K),
      v * e (Γ.γ (s • ξ)) = e (Γ.γ (s • (Λ v).mulVec ξ))) :
    letI := BP.plotSpace
    L.DefinableOver (Set.univ : Set K) fun z : K × (Fin Γ.interp.n → M) =>
      z.2 ∈ Γ.interp.carrier ∧
        Λ (e (Γ.interp.proj z.2)) = algebraMap K (Matrix (Fin d) (Fin d) K) z.1 := by
  let _ := BP.plotSpace
  have hmul' := BP.definableOver_triple hmul
  -- it is enough to look at the products with the unit vectors
  have key : ∀ r c, (c ∈ Γ.interp.carrier ∧
      Λ (e (Γ.interp.proj c)) = algebraMap K (Matrix (Fin d) (Fin d) K) r) ↔
      ∀ i : Fin d, ∀ᶠ s in 𝓝[>] (0 : K), ∃ c₁ c₂ : Fin Γ.interp.n → M,
        (Γ.graph (s • Pi.single i 1) (fun k => BP.emb (c₁ k)) ∧
          Γ.graph ((s * r) • Pi.single i 1) fun k => BP.emb (c₂ k)) ∧ Γ.MulRel e c c₁ c₂ := by
    intro r c
    have hr : ∀ i : Fin d, (algebraMap K (Matrix (Fin d) (Fin d) K) r).mulVec (Pi.single i 1) =
        r • Pi.single i 1 := fun i => by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    constructor
    · rintro ⟨hc, h⟩ i
      filter_upwards [hΛ (e (Γ.interp.proj c)) (Pi.single i 1),
        Γ.eventually_smul_mem_mon (Pi.single i 1),
        Γ.eventually_smul_mem_mon (r • Pi.single i 1)] with s h₁ h₂ h₃
      rw [h, hr] at h₁
      rw [smul_smul] at h₁ h₃
      obtain ⟨c₁, hc₁, h₁'⟩ := Γ.interp.surjOn (mem_univ (Γ.γ (s • Pi.single i 1)))
      obtain ⟨c₂, hc₂, h₂'⟩ := Γ.interp.surjOn (mem_univ (Γ.γ ((s * r) • Pi.single i 1)))
      exact ⟨c₁, c₂, ⟨(Γ.graph_iff _ h₂ c₁ hc₁).2 h₁'.symm, (Γ.graph_iff _ h₃ c₂ hc₂).2 h₂'.symm⟩,
        ⟨hc, hc₁, hc₂⟩, by rw [h₁', h₂', h₁]⟩
    · intro h
      obtain ⟨-, -, -, -, ⟨hc, -, -⟩, -⟩ := (h ⟨0, BP.d_pos⟩).exists
      refine ⟨hc, Matrix.ext_of_mulVec_single fun i => ?_⟩
      obtain ⟨s, ⟨h₁, h₂, h₃, h₄, c₁, c₂, ⟨hg₁, hg₂⟩, ⟨-, hc₁, hc₂⟩, hm⟩, hs⟩ :=
        (((hΛ (e (Γ.interp.proj c)) (Pi.single i 1)).and
          ((Γ.eventually_smul_mem_mon (Pi.single i 1)).and
            ((Γ.eventually_smul_mem_mon (r • Pi.single i 1)).and
              ((Γ.eventually_smul_mem_mon _).and (h i))))).and
                (self_mem_nhdsWithin : Ioi (0 : K) ∈ 𝓝[>] 0)).exists
      rw [smul_smul] at h₃
      rw [← (Γ.graph_iff _ h₂ c₁ hc₁).1 hg₁, ← (Γ.graph_iff _ h₃ c₂ hc₂).1 hg₂, h₁] at hm
      have h₅ := Γ.γ_inj h₄ h₃ (e.injective hm)
      rw [mul_smul] at h₅
      rw [hr]
      exact smul_right_injective _ (mem_Ioi.1 hs).ne' h₅
  refine (congrArg (L.DefinableOver (Set.univ : Set K))
    (funext fun z : K × (Fin Γ.interp.n → M) => propext (key z.1 z.2).symm)).mp ?_
  refine .forall_finite fun i => .eventually_nhdsGT (P := fun (z : K × (Fin Γ.interp.n → M)) s =>
    ∃ c₁ c₂ : Fin Γ.interp.n → M, (Γ.graph (s • Pi.single i 1) (fun k => BP.emb (c₁ k)) ∧
      Γ.graph ((s * z.1) • Pi.single i 1) fun k => BP.emb (c₂ k)) ∧ Γ.MulRel e z.2 c₁ c₂) ?_
  have hgr := Γ.definable_graph.mono (subset_univ _)
  have hunit : ∀ k, (Pi.single i 1 : Fin d → K) k ∈ L.dcl K Set.univ := fun k =>
    (L.dcl K).le_closure _ (mem_univ _)
  refine BP.definableOver_exists_tuple (BP.definableOver_exists_tuple ?_)
  generalize Γ.graph = R at hgr ⊢
  generalize Γ.MulRel e = R' at hmul' ⊢
  fun_prop (disch := apply hunit)

end GermGroup

attribute [local fun_prop] definableOver_emb in
/-- If the elements of an infinitesimal neighbourhood of `0` in `K^d` have labels in `M` such that
the addition and the multiplication by certain matrices are algebraic in `M`, then the field `K[i]`
is interpretable in `M`, by an interpretation that is definable in `K`. -/
theorem exists_fieldData (G : BP.LabelField) : Nonempty BP.FieldData := by
  obtain ⟨F⟩ := G.toLabelGroup.exists_frame
  obtain ⟨Γ⟩ := F.exists_germGroup
  obtain ⟨E, _, e, he, hsq, hmul⟩ := Γ.exists_field
  obtain ⟨Λ, hΛ⟩ := Γ.exists_matrix e he hmul
  have _ : IsRealClosed K := IsOMinimal.isRealClosed (L := L)
  let _ := BP.plotSpace
  have hdef := Γ.definableOver_scalar e hmul hΛ
  -- every scalar matrix belongs to an element of the field
  have hscalar : ∀ r : K, ∃ v, Λ v = algebraMap K (Matrix (Fin d) (Fin d) K) r := by
    let H : AddSubgroup K := Λ.range.toAddSubgroup.comap
      (algebraMap K (Matrix (Fin d) (Fin d) K)).toAddMonoidHom
    have hH : L.IsDefinableSetOver (Set.univ : Set K) (H : Set K) := by
      refine (congrArg (L.DefinableOver (Set.univ : Set K)) (funext fun r => propext ?_)).mp
        (BP.definableOver_exists_tuple (P := fun r c => c ∈ Γ.interp.carrier ∧
          Λ (e (Γ.interp.proj c)) = algebraMap K (Matrix (Fin d) (Fin d) K) r) hdef)
      constructor
      · rintro ⟨c, -, h⟩
        exact ⟨_, h⟩
      · rintro ⟨v, h⟩
        obtain ⟨c, hc, hcv⟩ := Γ.interp.surjOn (mem_univ (e.symm v))
        exact ⟨c, hc, by rw [hcv, Equiv.apply_symm_apply]; exact h⟩
    have h : H = ⊤ := addSubgroup_eq_top H hH (infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : K)) Nat.cast_injective fun n => ⟨n, by simp⟩)
    exact fun r => (h ▸ AddSubgroup.mem_top r : r ∈ H)
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_quadraticAlgebra hsq BP.d_pos Λ hscalar
  let n := Γ.interp.n
  let Add : (Fin n → M) → (Fin n → M) → (Fin n → M) → Prop := fun c c' c'' =>
    (c ∈ Γ.interp.carrier ∧ c' ∈ Γ.interp.carrier ∧ c'' ∈ Γ.interp.carrier) ∧
      Γ.interp.proj c * Γ.interp.proj c' = Γ.interp.proj c''
  have hAdd : L'.DefinableOver (Set.univ : Set M)
      fun z : ((Fin n → M) × (Fin n → M)) × (Fin n → M) => Add z.1.1 z.1.2 z.2 :=
    Γ.interp.isOver_univ.definableOver_proj_mul
  -- the function `Ψ` maps the coordinates of a tuple `c` to the image of the element that is
  -- represented by `c`
  classical
  let Ψ : (Fin n → Fin d → K) → QuadraticAlgebra K (-1) 0 := fun z =>
    if h : ∃ c ∈ Γ.interp.carrier, (fun k => BP.emb (c k)) = z then
      θ (e (Γ.interp.proj h.choose)) else 0
  have hΨ : ∀ c ∈ Γ.interp.carrier, Ψ (fun k => BP.emb (c k)) = θ (e (Γ.interp.proj c)) := by
    intro c hc
    have h : ∃ c' ∈ Γ.interp.carrier, (fun k => BP.emb (c' k)) = fun k => BP.emb (c k) :=
      ⟨c, hc, rfl⟩
    have h₁ : h.choose = c := funext fun k => BP.injective (congrFun h.choose_spec.2 k)
    have h₂ : Ψ (fun k => BP.emb (c k)) = θ (e (Γ.interp.proj h.choose)) := dite_eq_left h
    rw [h₂, h₁]
  -- this function is definable, because `a + b i` is the image of the sum of the element with the
  -- scalar matrix `a` and the product of the preimage of `i` and the element with the scalar
  -- matrix `b`
  obtain ⟨cᵢ, hcᵢ, hi⟩ := Γ.interp.surjOn (mem_univ (e.symm (θ.symm QuadraticAlgebra.omega)))
  let S : K → (Fin n → M) → Prop := fun r c => c ∈ Γ.interp.carrier ∧
    Λ (e (Γ.interp.proj c)) = algebraMap K (Matrix (Fin d) (Fin d) K) r
  let P : (Fin n → Fin d → K) → K → K → Prop := fun z a b => ∃ c₁ c₂ c₃ c : Fin n → M,
    ((S a c₁ ∧ S b c₂) ∧ Γ.MulRel e cᵢ c₂ c₃ ∧ Add c₁ c₃ c) ∧ ∀ k j, BP.emb (c k) j = z k j
  have hP : ∀ z a b, P z a b ↔
      (∃ c ∈ Γ.interp.carrier, (fun k => BP.emb (c k)) = z) ∧ Ψ z = ⟨a, b⟩ := by
    have hab : ∀ a b, (⟨a, b⟩ : QuadraticAlgebra K (-1) 0) =
        algebraMap K _ a + QuadraticAlgebra.omega * algebraMap K _ b := fun a b => by
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, mul_comm QuadraticAlgebra.omega]
    intro z a b
    constructor
    · rintro ⟨c₁, c₂, c₃, c, ⟨⟨⟨hc₁, h₁⟩, hc₂, h₂⟩, ⟨-, hm⟩, ⟨-, -, hc⟩, ha⟩, hz⟩
      obtain rfl : (fun k => BP.emb (c k)) = z := funext fun k => funext (hz k)
      refine ⟨⟨c, hc, rfl⟩, ?_⟩
      rw [hΨ c hc, ← ha, he, ← hm, hi, Equiv.apply_symm_apply, map_add, map_mul, hθ _ _ h₁,
        hθ _ _ h₂, RingEquiv.apply_symm_apply, hab]
    · rintro ⟨⟨c, hc, rfl⟩, h⟩
      obtain ⟨v₁, h₁⟩ := hscalar a
      obtain ⟨v₂, h₂⟩ := hscalar b
      obtain ⟨c₁, hc₁, hv₁⟩ := Γ.interp.surjOn (mem_univ (e.symm v₁))
      obtain ⟨c₂, hc₂, hv₂⟩ := Γ.interp.surjOn (mem_univ (e.symm v₂))
      obtain ⟨c₃, hc₃, hv₃⟩ := Γ.interp.surjOn
        (mem_univ (e.symm (θ.symm QuadraticAlgebra.omega * v₂)))
      refine ⟨c₁, c₂, c₃, c, ⟨⟨⟨hc₁, ?_⟩, hc₂, ?_⟩, ⟨⟨hcᵢ, hc₂, hc₃⟩, ?_⟩, ⟨hc₁, hc₃, hc⟩, ?_⟩,
        fun _ _ => rfl⟩
      · rw [hv₁, Equiv.apply_symm_apply, h₁]
      · rw [hv₂, Equiv.apply_symm_apply, h₂]
      · rw [hi, hv₂, hv₃, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · refine e.injective (θ.injective ?_)
        rw [← hΨ c hc, h, he, hv₁, hv₃, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_add,
          map_mul, hθ _ _ h₁, hθ _ _ h₂, RingEquiv.apply_symm_apply, hab]
  have hPdef : L.DefinableOver (Set.univ : Set K)
      fun z : ((Fin n → Fin d → K) × K) × K => P z.1.1 z.1.2 z.2 := by
    have hAdd' := BP.definableOver_triple hAdd
    have hMul' : L.DefinableOver (Set.univ : Set K)
        fun z : (Fin n → M) × (Fin n → M) => Γ.MulRel e cᵢ z.1 z.2 :=
      (BP.definableOver_triple hmul).comp (g := fun z : (Fin n → M) × (Fin n → M) => (cᵢ, z))
        (.prodMk (.pi fun k =>
          definableOver_const ((subset_univ _).trans ((L.dcl K).le_closure _))) .id)
    have hS : L.DefinableOver (Set.univ : Set K) fun z : K × (Fin n → M) => S z.1 z.2 := hdef
    refine BP.definableOver_exists_tuple (BP.definableOver_exists_tuple
      (BP.definableOver_exists_tuple (BP.definableOver_exists_tuple ?_)))
    clear_value S Add
    generalize Γ.MulRel e cᵢ = R at hMul' ⊢
    fun_prop
  have h₀ : ∀ z, (¬ ∃ a b, P z a b) → Ψ z = 0 := fun z h => dite_eq_right fun h' =>
    h ⟨(Ψ z).re, (Ψ z).im, (hP _ _ _).2 ⟨h', rfl⟩⟩
  have hre : L.DefinableOver (Set.univ : Set K) fun z => (Ψ z).re := by
    refine .of_unique (P := fun z a => ∃ b, P z a b) hPdef.exists_elem ?_ ?_ ?_
    · rintro z a a' ⟨b, h⟩ ⟨b', h'⟩
      exact congrArg QuadraticAlgebra.re (((hP _ _ _).1 h).2.symm.trans ((hP _ _ _).1 h').2)
    · rintro z ⟨a, b, h⟩
      have h₁ := ((hP _ _ _).1 h).2
      exact ⟨b, by rwa [h₁]⟩
    · intro z h
      rw [h₀ z h]
      rfl
  have him : L.DefinableOver (Set.univ : Set K) fun z => (Ψ z).im := by
    refine .of_unique (P := fun z b => ∃ a, P z a b) ?_ ?_ ?_ ?_
    · exact DefinableOver.exists_elem (hPdef.comp
        (g := fun p : ((Fin n → Fin d → K) × K) × K => ((p.1.1, p.2), p.1.2)) (by fun_prop))
    · rintro z b b' ⟨a, h⟩ ⟨a', h'⟩
      exact congrArg QuadraticAlgebra.im (((hP _ _ _).1 h).2.symm.trans ((hP _ _ _).1 h').2)
    · rintro z ⟨b, a, h⟩
      have h₁ := ((hP _ _ _).1 h).2
      exact ⟨a, by rwa [h₁]⟩
    · intro z h
      rw [h₀ z fun ⟨a, b, h'⟩ => h ⟨b, a, h'⟩]
      rfl
  exact ⟨{
    n := n
    Car := Γ.interp.carrier
    Eq := fun c c' => (c ∈ Γ.interp.carrier ∧ c' ∈ Γ.interp.carrier) ∧
      Γ.interp.proj c = Γ.interp.proj c'
    Add := Add
    Mul := Γ.MulRel e
    Ψ := Ψ
    definable_Car := isDefinableSetOver_iff_definable.2 Γ.interp.definable_carrier
    definable_Eq := Γ.interp.isOver_univ.definableOver_proj_eq
    definable_Add := hAdd
    definable_Mul := hmul
    definable_re := hre
    definable_im := him
    onto := fun x => by
      obtain ⟨c, hc, hcx⟩ := Γ.interp.surjOn (mem_univ (e.symm (θ.symm x)))
      exact ⟨c, hc, by rw [hΨ c hc, hcx, Equiv.apply_symm_apply, RingEquiv.apply_symm_apply]⟩
    eq_iff := fun c hc c' hc' => by
      rw [hΨ c hc, hΨ c' hc', θ.injective.eq_iff, e.injective.eq_iff]
      exact and_iff_right ⟨hc, hc'⟩
    add_iff := fun c hc c' hc' c'' hc'' => by
      rw [hΨ c hc, hΨ c' hc', hΨ c'' hc'', ← map_add, θ.injective.eq_iff, ← he,
        e.injective.eq_iff]
      exact and_iff_right ⟨hc, hc', hc''⟩
    mul_iff := fun c hc c' hc' c'' hc'' => by
      rw [hΨ c hc, hΨ c' hc', hΨ c'' hc'', ← map_mul, θ.injective.eq_iff]
      exact and_iff_right ⟨hc, hc', hc''⟩ }⟩

end BigPair

end P0010
