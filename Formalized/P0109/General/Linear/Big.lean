module

public import Formalized.P0109.General.Linear.AutIndex
public import Formalized.P0109.General.Linear.Semisimple
import Formalized.P0109.General.Linear.Radical
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Groups without normal abelian subgroups are linear and semisimple

Let `S` be a group of points of dimension `n` in a saturated o-minimal expansion of an ordered field
`K`. Suppose that elements of `S` with finitely many conjugates and definable abelian normal
subgroups of `S` are trivial. Then `S` is isomorphic to a group of finite index in the automorphism
group of an `n`-dimensional Lie algebra over `K` with non-degenerate Killing form
(`exists_lieData`). The Lie algebra is given by structure constants.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {S : Type w} [Group S] {n : ℕ} [PointGroup L K S n]
  {κ : Cardinal.{w}}

/-! ### The adjoint action on the tangent space -/

section Action

variable {N : ℕ} {ρ : S →* Matrix (Fin N) (Fin N) K}
  {𝔤 : LieSubalgebra K (Matrix (Fin N) (Fin N) K)} (h : ∀ s, ∀ X ∈ 𝔤, ρ s * X * ρ s⁻¹ ∈ 𝔤)

/-- Conjugation with the matrix `ρ s` as an automorphism of an invariant Lie algebra of
matrices. -/
noncomputable def conjEquiv (s : S) : 𝔤 ≃ₗ⁅K⁆ 𝔤 where
  toFun X := ⟨ρ s * X * ρ s⁻¹, h s X X.2⟩
  map_add' X Y := Subtype.ext (by
    change ρ s * (X + Y : Matrix (Fin N) (Fin N) K) * ρ s⁻¹ = _
    rw [mul_add, add_mul]
    rfl)
  map_smul' a X := Subtype.ext (by
    change ρ s * (a • X : Matrix (Fin N) (Fin N) K) * ρ s⁻¹ = _
    rw [mul_smul_comm, smul_mul_assoc]
    rfl)
  map_lie' {X Y} := Subtype.ext (by
    change ρ s * ⁅(X : Matrix (Fin N) (Fin N) K), (Y : Matrix (Fin N) (Fin N) K)⁆ * ρ s⁻¹ =
      ⁅ρ s * X * ρ s⁻¹, ρ s * Y * ρ s⁻¹⁆
    have h₁ : ∀ A B : Matrix (Fin N) (Fin N) K,
        ρ s * A * ρ s⁻¹ * (ρ s * B * ρ s⁻¹) = ρ s * (A * B) * ρ s⁻¹ := fun A B => by
      calc ρ s * A * ρ s⁻¹ * (ρ s * B * ρ s⁻¹) = ρ s * A * (ρ s⁻¹ * ρ s) * B * ρ s⁻¹ := by
            simp only [mul_assoc]
        _ = ρ s * (A * B) * ρ s⁻¹ := by rw [map_inv_mul_map, mul_one, mul_assoc (ρ s)]
    rw [Ring.lie_def, Ring.lie_def, h₁, h₁, mul_sub, sub_mul])
  invFun X := ⟨ρ s⁻¹ * X * ρ s, by
    have h₁ := h s⁻¹ X X.2
    rwa [inv_inv] at h₁⟩
  left_inv X := Subtype.ext (by
    change ρ s⁻¹ * (ρ s * X * ρ s⁻¹) * ρ s = X
    calc ρ s⁻¹ * (ρ s * X * ρ s⁻¹) * ρ s = (ρ s⁻¹ * ρ s) * X * (ρ s⁻¹ * ρ s) := by
          simp only [mul_assoc]
      _ = X := by rw [map_inv_mul_map, one_mul, mul_one])
  right_inv X := Subtype.ext (by
    change ρ s * (ρ s⁻¹ * X * ρ s) * ρ s⁻¹ = X
    calc ρ s * (ρ s⁻¹ * X * ρ s) * ρ s⁻¹ = (ρ s * ρ s⁻¹) * X * (ρ s * ρ s⁻¹) := by
          simp only [mul_assoc]
      _ = X := by rw [map_mul_map_inv, one_mul, mul_one])

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K]
  [PointGroup L K S n] in
theorem coe_conjEquiv (s : S) (X : 𝔤) :
    (conjEquiv h s X : Matrix (Fin N) (Fin N) K) = ρ s * X * ρ s⁻¹ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K]
  [PointGroup L K S n] in
theorem conjEquiv_mul (s t : S) (X : 𝔤) :
    conjEquiv h (s * t) X = conjEquiv h s (conjEquiv h t X) := by
  refine Subtype.ext ?_
  simp only [coe_conjEquiv, map_mul, mul_inv_rev, mul_assoc]

end Action

/-! ### The main theorem -/

/-- The data that describe a group `S` as a group of automorphisms of a Lie algebra with
non-degenerate Killing form: the structure constants `c` of the Lie algebra, the matrix `M s` of the
automorphism that belongs to `s ∈ S`, and finitely many automorphisms `F i` such that every
automorphism is of the form `F i * M s`. -/
structure IsLieData {K S : Type*} [Field K] [Group S] {n m : ℕ} (c : Fin n → Fin n → Fin n → K)
    (M : S → Matrix (Fin n) (Fin n) K) (F : Fin m → Matrix (Fin n) (Fin n) K) : Prop where
  isLieConst : IsLieConst c
  isNondegConst : IsNondegConst c
  map_mul : ∀ s t, M (s * t) = M s * M t
  injective : Function.Injective M
  isConstAut : ∀ s, IsConstAut c (M s)
  isConstAut_rep : ∀ i, IsConstAut c (F i)
  exists_eq : ∀ A, IsConstAut c A → ∃ i s, A = F i * M s

/-- **Groups without normal abelian subgroups are linear and semisimple.** Let `S` be a group of
points of dimension `n`. Suppose that elements with finitely many conjugates and definable abelian
normal subgroups are trivial. Then `S` is a group of automorphisms of finite index of
an `n`-dimensional Lie algebra over `K` with non-degenerate Killing form. -/
theorem exists_lieData (hK : IsBig L K κ) (hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s))
    (H1 : ∀ g : S, {x | ∃ z : S, z * g * z⁻¹ = x}.Finite → g = 1)
    (H2 : ∀ H : Subgroup S, H.Normal → L.DefinableOver (univ : Set K) (fun s : S => s ∈ H) →
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → H = ⊥) :
    ∃ (c : Fin n → Fin n → Fin n → K) (M : S → Matrix (Fin n) (Fin n) K) (m : ℕ)
      (F : Fin m → Matrix (Fin n) (Fin n) K),
      (∀ i j, L.DefinableOver (univ : Set K) fun s => M s i j) ∧ IsLieData c M F := by
  -- the adjoint representation is injective
  obtain ⟨b, hb⟩ := hS
  have hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s) := ⟨b, hb⟩
  let ρ := adHom hK hS hb
  let D : Set K := crd (pt L K b)
  have hD : #D < κ := hK.mk_crd_lt _
  have hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j := definableOver_adHom hK hS hb
  have hinj : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun g hg =>
    H1 g (finite_conj_of_adHom_eq_one hK hS hb hg)
  -- its tangent space is a Lie algebra `𝔤` of dimension `n`
  obtain ⟨z₀, hz₀⟩ := exists_isGen_pt hK hS hD
  obtain ⟨T₀, hT₀⟩ := exists_hasDiff_repMap hK ρ hD hρ hz₀
  let 𝔤 : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    { tangent ρ z₀ T₀ with
      lie_mem' := fun {X Y} hX hY => by
        rw [Ring.lie_def]
        exact lie_mem_tangent hK hS hD hρ hz₀ hT₀ hX hY }
  have h𝔤 : ∀ {X}, X ∈ 𝔤 ↔ X ∈ tangent ρ z₀ T₀ := Iff.rfl
  have hconj : ∀ s, ∀ X ∈ 𝔤, ρ s * X * ρ s⁻¹ ∈ 𝔤 := fun s X hX =>
    conj_mem_tangent hK hS hD hρ hz₀ hT₀ s hX
  have hrank : Module.finrank K 𝔤 = n := by
    have h₁ : Function.Injective (LinearMap.mulRight K (ρ z₀⁻¹) ∘ₗ T₀) := by
      refine Function.Injective.comp (g := LinearMap.mulRight K (ρ z₀⁻¹)) (fun X Y hXY => ?_)
        (injective_of_hasDiff_repMap hK hD hρ hinj hz₀ hT₀)
      have h₂ := congrArg (· * ρ z₀) hXY
      simpa only [LinearMap.mulRight_apply, mul_assoc, map_inv_mul_map, mul_one] using h₂
    have h₂ := LinearMap.finrank_range_of_inj h₁
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h₂
    exact h₂
  -- `𝔤` is semisimple
  have hrad : LieAlgebra.HasTrivialRadical K 𝔤 := by
    refine hasTrivialRadical_of_forall_invariant fun I hI hinv => ?_
    have h₁ : I.toSubmodule.map 𝔤.toSubmodule.subtype = ⊥ := by
      refine eq_bot_of_invariant hK hS hD H1 H2 hρ hinj hz₀ hT₀ ?_ ?_ ?_
      · rintro _ ⟨X, -, rfl⟩
        exact X.2
      · rintro g _ ⟨X, hX, rfl⟩
        exact ⟨conjEquiv hconj g X, hinv _ X hX, rfl⟩
      · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
        have h₂ : (⁅(⟨X, hX⟩ : I), (⟨Y, hY⟩ : I)⁆ : I) = 0 := trivial_lie_zero _ _ _ _
        have h₃ : ⁅(X : Matrix (Fin n) (Fin n) K), (Y : Matrix (Fin n) (Fin n) K)⁆ = 0 :=
          congrArg (fun Z : I => ((Z : 𝔤) : Matrix (Fin n) (Fin n) K)) h₂
        rw [Ring.lie_def] at h₃
        exact sub_eq_zero.1 h₃
    rw [LieSubmodule.eq_bot_iff]
    intro X hX
    have h₂ : (X : Matrix (Fin n) (Fin n) K) ∈ I.toSubmodule.map 𝔤.toSubmodule.subtype :=
      ⟨X, hX, rfl⟩
    rw [h₁, Submodule.mem_bot] at h₂
    exact Subtype.ext h₂
  -- the matrices of the adjoint action
  let B : Module.Basis (Fin n) K 𝔤 := Module.finBasisOfFinrankEq K 𝔤 hrank
  let c := constOfBasis B
  let M : S → Matrix (Fin n) (Fin n) K := fun s =>
    LinearMap.toMatrix B B (conjEquiv hconj s).toLinearEquiv.toLinearMap
  have hM : ∀ s x, B.equivFun.symm ((M s).mulVec x) = conjEquiv hconj s (B.equivFun.symm x) := by
    intro s x
    rw [LinearEquiv.symm_apply_eq]
    have h₁ := LinearMap.toMatrix_mulVec_repr B B (conjEquiv hconj s).toLinearEquiv.toLinearMap
      (B.equivFun.symm x)
    have h₂ : (⇑(B.repr (B.equivFun.symm x)) : Fin n → K) = x := B.equivFun.apply_symm_apply x
    rw [h₂] at h₁
    exact h₁
  have hφ := B.equivFun.symm.injective
  have hmul : ∀ s t, M (s * t) = M s * M t := by
    intro s t
    refine Matrix.ext_iff_mulVec.2 fun x => hφ ?_
    rw [hM, conjEquiv_mul, ← Matrix.mulVec_mulVec, hM, hM]
  have hone : M 1 = 1 := by
    refine Matrix.ext_iff_mulVec.2 fun x => hφ ?_
    rw [hM, Matrix.one_mulVec]
    refine Subtype.ext ?_
    rw [coe_conjEquiv, inv_one, map_one, one_mul, mul_one]
  have hc : IsLieConst c := isLieConst_constOfBasis B
  have hn : IsNondegConst c := isNondegConst_constOfBasis B
  have haut : ∀ s, IsConstAut c (M s) := by
    refine fun s => ⟨⟨M s⁻¹, ?_, ?_⟩, fun x y => hφ ?_⟩
    · rw [← hmul, mul_inv_cancel, hone]
    · rw [← hmul, inv_mul_cancel, hone]
    · rw [hM, equivFun_symm_brk, equivFun_symm_brk, hM, hM]
      exact LieEquiv.map_lie _ _ _
  have hMinj : Function.Injective M := by
    intro s t hst
    have h₁ : t⁻¹ * s = 1 := by
      refine eq_one_of_commute_tangent hK hS hD H1 hρ hinj hz₀ hT₀ fun X hX => ?_
      have h₂ : M (t⁻¹ * s) = 1 := by rw [hmul, hst, ← hmul, inv_mul_cancel, hone]
      have h₃ := hM (t⁻¹ * s) (B.equivFun ⟨X, hX⟩)
      rw [h₂, Matrix.one_mulVec, LinearEquiv.symm_apply_apply] at h₃
      have h₄ : X = ρ (t⁻¹ * s) * X * ρ (t⁻¹ * s)⁻¹ := congrArg Subtype.val h₃
      conv_lhs => rw [h₄]
      rw [mul_assoc, map_inv_mul_map, mul_one]
    rwa [inv_mul_eq_one, eq_comm] at h₁
  -- the parameters: the entries of the basis, and the coefficients of the coordinate functionals
  have hl : ∀ i, ∃ l : Module.Dual K (Matrix (Fin n) (Fin n) K), ∀ X : 𝔤, l X = B.coord i X := by
    intro i
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := 𝔤.toSubmodule) (B.coord i)
    exact ⟨l, fun X => LinearMap.congr_fun hl X⟩
  choose l hl using hl
  let E : Set K := range (fun p : Fin n × Fin n × Fin n => (B p.1 : Matrix _ _ K) p.2.1 p.2.2) ∪
    range (fun p : Fin n × Fin n × Fin n => l p.1 (Matrix.single p.2.1 p.2.2 1)) ∪
      range fun p : Fin n × Fin n × Fin n => c p.1 p.2.1 p.2.2
  have hDE : #(D ∪ E : Set K) < κ := hK.mk_union_lt hD (hK.mk_lt_of_finite
    (((finite_range _).union (finite_range _)).union (finite_range _)))
  have hB : ∀ j a b, (B j : Matrix _ _ K) a b ∈ L.dcl K (D ∪ E) := fun j a b =>
    (L.dcl K).le_closure _ (.inr (.inl (.inl ⟨(j, a, b), rfl⟩)))
  have hlE : ∀ i a b, l i (Matrix.single a b 1) ∈ L.dcl K (D ∪ E) := fun i a b =>
    (L.dcl K).le_closure _ (.inr (.inl (.inr ⟨(i, a, b), rfl⟩)))
  have hcE : ∀ i j k, c i j k ∈ L.dcl K (D ∪ E) := fun i j k =>
    (L.dcl K).le_closure _ (.inr (.inr ⟨(i, j, k), rfl⟩))
  have hMdef : ∀ i j, L.DefinableOver (D ∪ E) fun s => M s i j := by
    intro i j
    have h₁ : ∀ s, M s i j = ∑ a, ∑ b, (∑ d, (∑ e, ρ s a e * (B j : Matrix _ _ K) e d) *
        ρ s⁻¹ d b) * l i (Matrix.single a b 1) := fun s => by
      have h₂ : M s i j = l i (ρ s * (B j : Matrix _ _ K) * ρ s⁻¹) := by
        rw [← coe_conjEquiv hconj, hl]
        exact LinearMap.toMatrix_apply _ _ _ _ _
      rw [h₂, dual_matrix_apply]
      simp only [Matrix.mul_apply]
    have h₂ : ∀ a b, L.DefinableOver (D ∪ E) fun s => ρ s a b := fun a b =>
      (hρ a b).mono subset_union_left
    have h₃ : ∀ a b, L.DefinableOver (D ∪ E) fun s => ρ s⁻¹ a b := fun a b =>
      (h₂ a b).comp (.inv_pointGroup .id)
    simp only [h₁]
    fun_prop (disch := first | exact hB _ _ _ | exact hlE _ _ _)
  obtain ⟨m, F, hF, hF'⟩ := exists_finite_representatives hK hS hDE hcE hc hn hMdef hmul hMinj haut
  exact ⟨c, M, m, F, fun i j => (hMdef i j).mono (subset_univ _),
    ⟨hc, hn, hmul, hMinj, haut, hF, hF'⟩⟩

end P0109.General
