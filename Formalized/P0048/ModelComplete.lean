module

public import Formalized.P0048.Hypersurface
public import Formalized.P0048.Models
public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness
import Formalized.P0048.Orders
import Formalized.P0048.PointsTransfer
import Formalized.P0048.RegularPoint

/-!
# P0048: model completeness

Let `K` be a bounded pseudo real closed field of characteristic `0`. Then the complete theory of `K`
in the language of rings with constants for the elements of `K` is model complete
(`P0048.isModelComplete`). In fact, let `M ⊆ M'` be models. Then `M` is algebraically closed in
`M'`, and all orders of `M` extend to `M'`. So every finitely generated subalgebra of `M'` has a
homomorphism to `M` over `M`, because `M` has points on hypersurfaces.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u

namespace P0048

variable {K : Type u} [Field K]

/-- **Existential closedness of models.** -/
theorem exists_algHom_of_isElementaryExtension [CharZero K] (hK : HasHypersurfacePoints K)
    (hb : IsBounded K) {M M' : Type u} [Field M] [Field M'] [Algebra K M] [Algebra K M']
    [Algebra M M'] [IsScalarTower K M M'] (hM : IsElementaryExtension K M)
    (hM' : IsElementaryExtension K M') (S : Finset M') :
    Nonempty (Algebra.adjoin M (S : Set M') →ₐ[M] M) := by
  obtain ⟨r, d, hd₁, hd₂⟩ := hb.exists_isSquare
  have hd : IsSquareClasses d := ⟨hd₁, hd₂⟩
  have := hd.finite_orderingSpace
  have hMp : HasHypersurfacePoints M := by
    obtain ⟨_, _, j, -⟩ := hM
    exact hK.of_elementaryEmbedding j
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  refine hMp.exists_algHom (hb.isIntegrallyClosedIn hM hM') (fun R _ _ _ _ => ?_) S
  obtain ⟨Q, hQ⟩ := hd.exists_comap_eq hM hM' (OrderingSpace.comap (algebraMap M R) default)
  exact exists_realClosed_of_comap_eq hQ

/-- An existential formula is `∃ y, θ` with a quantifier-free formula `θ`. -/
theorem exists_eq_exs {L : Language} {α : Type*} {φ : L.Formula α} (h : φ.IsExistential) :
    ∃ (m : ℕ) (θ : L.BoundedFormula α m), θ.IsQF ∧ φ = θ.exs := by
  have key {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
      ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsQF ∧ φ.exs = ψ.exs := by
    induction h with
    | of_isQF h => exact ⟨_, _, h, rfl⟩
    | ex _ ih => exact ih
  exact key h

/-- **Model completeness.** -/
theorem isModelComplete [CharZero K] [CompatibleRing K] (hK : HasHypersurfacePoints K)
    (hb : IsBounded K) : (Language.ring[[K]].completeTheory K).IsModelComplete := by
  refine (Theory.isModelComplete_tfae.out 1 2).2 ?_
  intro M N _ _ _ _ _ _ f n φ hφ x hx
  obtain ⟨m, θ, hθ, rfl⟩ := exists_eq_exs hφ
  obtain ⟨_, _, hM, hM'⟩ := exists_isFieldStructure K M
  obtain ⟨_, _, hN, hN'⟩ := exists_isFieldStructure K N
  obtain ⟨y, hy⟩ := BoundedFormula.realize_exs.1 hx
  obtain ⟨g, hg⟩ := exists_algHom_eq_embedding (K := K) f
  let := g.toRingHom.toAlgebra
  have : IsScalarTower K M N := .of_algebraMap_eq fun a => (g.commutes a).symm
  -- The values of the variables lie in a finitely generated subalgebra `A` of `N` over `M`, and
  -- there is a homomorphism from `A` to `M` over `M`.
  classical
  obtain ⟨S, hS⟩ := exists_finset_realize_iff hθ (f ∘ x) y
  obtain ⟨h⟩ := exists_algHom_of_isElementaryExtension hK hb hM' hN' (S ∪ Finset.univ.image y)
  let A : Subalgebra K N :=
    (Algebra.adjoin M ((S ∪ Finset.univ.image y : Finset N) : Set N)).restrictScalars K
  let h' : A →ₐ[K] M := h.restrictScalars K
  have hyA : ∀ i, y i ∈ A := fun i => Algebra.subset_adjoin (by simp)
  let y' (i : Fin m) : A := ⟨y i, hyA i⟩
  let x' (i : Fin n) : A := algebraMap M
    (Algebra.adjoin M ((S ∪ Finset.univ.image y : Finset N) : Set N)) (x i)
  have key := (hS A (fun s hs => Algebra.subset_adjoin (by
    rw [Finset.coe_union]
    exact Or.inl hs)) x' y' (fun i => hg (x i)) (fun _ => rfl) M h').2 hy
  refine BoundedFormula.realize_exs.2 ⟨fun i => h' (y' i), ?_⟩
  rwa [show (fun i => h' (x' i)) = x from funext fun i => h.commutes (x i)] at key

/-- **Formulas and homomorphisms.** Let `φ` hold for a tuple `v` in a model `U`. Then `φ` is
preserved by all homomorphisms over `K` to models from sufficiently large subalgebras of `U`. -/
theorem exists_finset_realize [CharZero K] [CompatibleRing K] (hK : HasHypersurfacePoints K)
    (hb : IsBounded K) {α : Type*} {φ : Language.ring[[K]].Formula α} {U : Type u} [Field U]
    [Algebra K U] [Language.ring[[K]].Structure U] [IsFieldStructure K U]
    [U ⊨ Language.ring[[K]].completeTheory K] {v : α → U} (hv : φ.Realize v) :
    ∃ S : Finset U, ∀ A : Subalgebra K U, (S : Set U) ⊆ A → ∀ v' : α → A,
      (∀ i, (v' i : U) = v i) → ∀ (P : Type u) [Field P] [Algebra K P]
        [Language.ring[[K]].Structure P] [IsFieldStructure K P]
        [P ⊨ Language.ring[[K]].completeTheory K] (f : A →ₐ[K] P),
        φ.Realize fun i => f (v' i) := by
  classical
  obtain ⟨ψ, hψ, hφψ⟩ := (isModelComplete hK hb).exists_isExistential φ
  obtain ⟨m, θ, hθ, rfl⟩ := exists_eq_exs hψ
  obtain ⟨y, hy⟩ := BoundedFormula.realize_exs.1 (hφψ.realize_bd_iff.1 hv)
  obtain ⟨S, hS⟩ := exists_finset_realize_iff hθ v y
  refine ⟨S ∪ Finset.univ.image y, fun A hA v' hv' P _ _ _ _ _ f => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hA
  have hyA : ∀ i, y i ∈ A := fun i => hA.2 (by simp)
  have key := (hS A hA.1 v' (fun i => ⟨y i, hyA i⟩) hv' (fun _ => rfl) P f).2 hy
  exact hφψ.realize_bd_iff.2 (BoundedFormula.realize_exs.2 ⟨_, key⟩)

end P0048
