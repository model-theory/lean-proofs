module

public import Formalized.P0109.Definable
public import Formalized.P0109.General.Main
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# From the main induction to the question

Let `G` be a definable group in an o-minimal structure `M`, and let `Γ` be a finite commutative
group. The main induction gives a definable cocycle for every central extension
`1 → Γ → E → G → 1`, but only if the abstract groups `Γ` and `E` belong to the universe of `M`. Here
we show that this is no restriction, and that an extension with a definable cocycle is equivalent to
an extension whose middle group is a definable set of tuples (`hasDefinableModel_of_nice'`).

For o-minimal expansions of ordered fields the theorem on central extensions follows at once
(`question_of_field`). The general case is the theorem `question` in the file `Answer`. In both
theorems the group `G` need not be definably connected.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ} {G : Set (Fin n → M)} [Group G]

open scoped Classical in
/-- The element of `G` with a given underlying tuple, and `1` for the tuples outside of `G`. -/
noncomputable def toGroup (G : Set (Fin n → M)) [Group G] (x : Fin n → M) : G :=
  if h : x ∈ G then ⟨x, h⟩ else 1

omit [L.Structure M] in
theorem coe_toGroup {x : Fin n → M} (hx : x ∈ G) : (toGroup G x : Fin n → M) = x := by
  rw [toGroup, dite_eq_left hx]

omit [L.Structure M] in
theorem toGroup_coe (x : G) : toGroup G x = x := Subtype.ext (coe_toGroup x.2)

/-- A definable group `G ⊆ M ^ n`, as a group that is given by representatives. -/
noncomputable def ofDefinable (hG : (univ : Set M).Definable L G)
    (hmul : (univ : Set M).Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, p = Sum.elim (Sum.elim x y) (x * y : G)}) : L.InterpGroup M G where
  n := n
  carrier := G
  proj := toGroup G
  surjOn := fun x _ => ⟨x, x.2, toGroup_coe x⟩
  definable_carrier := hG
  definable_eq := by
    refine (congrArg _ (Set.ext fun z => ?_)).mp
      (((hG.preimage_comp Sum.inl).inter (hG.preimage_comp Sum.inr)).inter
        (definable_iInter_of_finite fun i : Fin n =>
          ((Definable.diagonal (L := L) (univ : Set M)).preimage_comp
            (![Sum.inl i, Sum.inr i] : Fin 2 → Fin n ⊕ Fin n))))
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, congrArg _ (funext fun i => ?_)⟩
      exact mem_iInter.1 h' i
    · rintro ⟨h, h'⟩
      refine ⟨h, mem_iInter.2 fun i => ?_⟩
      have h₁ := congrArg Subtype.val h'
      rw [coe_toGroup h.1, coe_toGroup h.2] at h₁
      exact congrFun h₁ i
  definable_mul := by
    refine (congrArg _ (Set.ext fun z => ?_)).mp hmul
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨⟨x.2, y.2, (x * y).2⟩, ?_⟩
      exact (congrArg₂ (· * ·) (toGroup_coe x) (toGroup_coe y)).trans (toGroup_coe (x * y)).symm
    · rintro ⟨⟨h₁, h₂, h₃⟩, h⟩
      refine ⟨toGroup G (z ∘ Sum.inl ∘ Sum.inl), toGroup G (z ∘ Sum.inl ∘ Sum.inr), ?_⟩
      rw [h, coe_toGroup h₁, coe_toGroup h₂, coe_toGroup h₃]
      ext ((i | i) | i) <;> rfl

theorem isDefinableGroup_ofDefinable (hG : (univ : Set M).Definable L G)
    (hmul : (univ : Set M).Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, p = Sum.elim (Sum.elim x y) (x * y : G)}) :
    (ofDefinable hG hmul).IsDefinableGroup := by
  intro x hx y hy h
  have h' : (toGroup G x : Fin n → M) = toGroup G y := congrArg Subtype.val h
  exact (coe_toGroup (G := G) hx).symm.trans (h'.trans (coe_toGroup (G := G) hy))

variable [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
  [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

omit [DenselyOrdered M] [NoMinOrder M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] in
/-- An extension of `G` with a definable cocycle is equivalent to a definable extension. Here all
groups live in the universe of `M`. -/
theorem hasDefinableModel_of_nice (hG : (univ : Set M).Definable L G)
    (hmul : (univ : Set M).Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, p = Sum.elim (Sum.elim x y) (x * y : G)})
    (h : Nice (ofDefinable hG hmul)) {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E G) (hS : S.inl.range ≤ Subgroup.center E) :
    HasDefinableModel L univ S (fun g : G => (g : Fin n → M)) := by
  obtain ⟨σ, hσ, hσD⟩ := h.isDefinableExt Γ E S hS
  have h₁ : HasDefinableCocycle L univ S (fun g : G => (g : Fin n → M)) := by
    refine ⟨σ, hσ, fun g γ => Subgroup.mem_center_iff.1 (hS ⟨γ, rfl⟩) (σ g), fun γ => ?_⟩
    refine (congrArg _ (Set.ext fun z => ?_)).mp (hσD γ)
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h⟩
      have h₁ : z ∘ Sum.inl ∈ G := h₁
      have h₂ : z ∘ Sum.inr ∈ G := h₂
      refine ⟨toGroup G (z ∘ Sum.inl), toGroup G (z ∘ Sum.inr), ?_, h⟩
      beta_reduce
      rw [coe_toGroup h₁, coe_toGroup h₂]
      ext (i | i) <;> rfl
    · rintro ⟨x, y, rfl, h⟩
      refine ⟨⟨x.2, y.2⟩, ?_⟩
      change σ (toGroup G x) * σ (toGroup G y) = S.inl γ * σ (toGroup G x * toGroup G y)
      rw [toGroup_coe, toGroup_coe]
      exact h
  have : Infinite M := NoMaxOrder.infinite
  refine h₁.hasDefinableModel Subtype.val_injective (by rwa [Subtype.range_coe]) hmul
    ⟨fun γ => Infinite.natEmbedding M (Finite.equivFin Γ γ), ?_, fun γ => ?_⟩
  · exact (Infinite.natEmbedding M).injective.comp
      (Fin.val_injective.comp (Finite.equivFin Γ).injective)
  · exact Definable.singleton_of_mem _ (mem_univ _)

omit [L.Structure M] [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
  [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] in
/-- An extension of `G` by a finite group is isomorphic to an extension in the universe of `G`. -/
theorem exists_small_extension {Γ E : Type*} [CommGroup Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E G) (hS : S.inl.range ≤ Subgroup.center E) :
    ∃ (Γ' E' : Type w) (_ : CommGroup Γ') (_ : Finite Γ') (_ : Group E')
      (S' : GroupExtension Γ' E' G) (φ : E ≃* E'), S'.inl.range ≤ Subgroup.center E' ∧
        ∀ e, S'.rightHom (φ e) = S.rightHom e := by
  have hsmall : Small.{w} E := by
    -- An element of `E` is determined by its image in `G` and an element of `Γ`.
    let σ : G → E := Function.surjInv S.rightHom_surjective
    have hσ : ∀ g, S.rightHom (σ g) = g := Function.surjInv_eq S.rightHom_surjective
    have h : ∀ e, ∃ γ, S.inl γ = e * (σ (S.rightHom e))⁻¹ := fun e => by
      have h : e * (σ (S.rightHom e))⁻¹ ∈ S.rightHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]
      rw [← S.range_inl_eq_ker_rightHom] at h
      exact h
    choose c hc using h
    refine small_of_injective (β := G × Γ) (f := fun e => (S.rightHom e, c e)) fun e e' h => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₃ := (hc e).symm.trans ((congrArg S.inl h₂).trans (hc e'))
    rw [h₁] at h₃
    exact mul_right_cancel h₃
  let ψ : Shrink.{w} Γ ≃* Γ := Shrink.mulEquiv
  let φ : E ≃* Shrink.{w} E := Shrink.mulEquiv.symm
  refine ⟨Shrink.{w} Γ, Shrink.{w} E, inferInstance, Finite.of_equiv Γ ψ.symm.toEquiv,
    inferInstance,
    { inl := φ.toMonoidHom.comp (S.inl.comp ψ.toMonoidHom)
      rightHom := S.rightHom.comp φ.symm.toMonoidHom
      inl_injective := φ.injective.comp (S.inl_injective.comp ψ.injective)
      range_inl_eq_ker_rightHom := ?_
      rightHom_surjective := S.rightHom_surjective.comp φ.symm.surjective }, φ, ?_, fun e => ?_⟩
  · ext x
    constructor
    · rintro ⟨γ, rfl⟩
      rw [MonoidHom.mem_ker]
      change S.rightHom (φ.symm (φ (S.inl (ψ γ)))) = 1
      rw [φ.symm_apply_apply, S.rightHom_inl]
    · intro hx
      have h : φ.symm x ∈ S.rightHom.ker := hx
      rw [← S.range_inl_eq_ker_rightHom] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨ψ.symm γ, ?_⟩
      change φ (S.inl (ψ (ψ.symm γ))) = x
      rw [ψ.apply_symm_apply, hγ, φ.apply_symm_apply]
  · rintro _ ⟨γ, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro x
    have h := Subgroup.mem_center_iff.1 (hS ⟨ψ γ, rfl⟩) (φ.symm x)
    change x * φ (S.inl (ψ γ)) = φ (S.inl (ψ γ)) * x
    have h' := congrArg φ h
    rwa [map_mul, map_mul, φ.apply_symm_apply] at h'
  · exact congrArg S.rightHom (φ.symm_apply_apply e)

omit [DenselyOrdered M] [NoMinOrder M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] in
/-- If the definable group `G` is `Nice`, then all its central extensions by finite groups, in any
universe, are equivalent to definable extensions. -/
theorem hasDefinableModel_of_nice' (hG : (univ : Set M).Definable L G)
    (hmul : (univ : Set M).Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, p = Sum.elim (Sum.elim x y) (x * y : G)})
    (h : Nice (ofDefinable hG hmul)) {Γ E : Type*} [CommGroup Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E G) (hS : S.inl.range ≤ Subgroup.center E) :
    HasDefinableModel L univ S (fun g : G => (g : Fin n → M)) := by
  obtain ⟨Γ', E', _, _, _, S', φ, hS', hφ⟩ := exists_small_extension S hS
  obtain ⟨m, c, hc, h₁, h₂, h₃⟩ := hasDefinableModel_of_nice hG hmul h S' hS'
  refine ⟨m, c ∘ φ, hc.comp φ.injective, ?_, ?_, ?_⟩
  · rwa [φ.surjective.range_comp]
  · refine (congrArg _ (Set.ext fun z => ?_)).mp h₂
    constructor
    · rintro ⟨e, f, rfl⟩
      obtain ⟨e, rfl⟩ := φ.surjective e
      obtain ⟨f, rfl⟩ := φ.surjective f
      exact ⟨e, f, by simp only [Function.comp_apply, map_mul]⟩
    · rintro ⟨e, f, rfl⟩
      exact ⟨φ e, φ f, by simp only [Function.comp_apply, map_mul]⟩
  · refine (congrArg _ (Set.ext fun z => ?_)).mp h₃
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨e, rfl⟩ := φ.surjective e
      exact ⟨e, by rw [hφ]; rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨φ e, by rw [hφ]; rfl⟩

/-- **Central extensions of definable groups by finite groups are definable**, over ordered fields.
Let `K` be an o-minimal expansion of an ordered field, let `G` be a definable group in `K`, and let
`Γ` be a finite commutative group. Then every central extension `1 → Γ → E → G → 1` of abstract
groups is equivalent to a central extension that is definable in `K`. (See
`P0109.hasDefinableModel_iff` for the meaning of `HasDefinableModel`.) For the field `ℝ` the theorem
contains the case of all compact Lie groups. -/
theorem question_of_field {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K]
    {G : Set (Fin n → K)} [Group G] (hG : (univ : Set K).Definable L G)
    (hmul : (univ : Set K).Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → K |
      ∃ x y : G, p = Sum.elim (Sum.elim x y) (x * y : G)})
    {Γ E : Type*} [CommGroup Γ] [Finite Γ] [Group E] (S : GroupExtension Γ E G)
    (hS : S.inl.range ≤ Subgroup.center E) :
    HasDefinableModel L univ S (fun g : G => (g : Fin n → K)) :=
  hasDefinableModel_of_nice' hG hmul
    (nice_of_hasStructure (fun _ _ _ hD hc hr => hasStructure_of_field hD hc hr) _
      (isTame_of_isDefinableGroup (isDefinableGroup_ofDefinable hG hmul))) S hS

end P0109.General
