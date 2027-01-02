module

public import Formalized.Common.InterpGroupOver
public import Formalized.P0010.General.Defs
import Formalized.Common.MinimalSubgroup
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.OrderOfElement

/-!
# An interpretable field that corresponds to the structure is strongly minimal

Let `U` be a strongly minimal structure, and let `F` be a field of characteristic zero that is
interpretable in `U`. Suppose that there is a relation between `F` and `U` that is definable in `U`
such that the fibres of the two projections and the complements of their images have a bounded
number of elements. Then the universe of `F` is a strongly minimal set
(`Trichotomy.InterpRing.isStronglyMinimal_of_correspondence`).

The additive group of `F` is an interpretable group (`Trichotomy.InterpRing.addGroup`). Because of
the correspondence it has a strongly minimal definable subgroup of finite index
(`FirstOrder.Language.InterpGroup.exists_isStronglyMinimal_subgroup`). Since `F` has characteristic
zero, the additive group of `F` is divisible, so it has no proper subgroup of finite index.

The universe of `F` is strongly minimal if and only if the additive group is a strongly minimal
group (`Trichotomy.InterpRing.isStronglyMinimal_addGroup_iff`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0010

universe u v w w'

namespace Trichotomy

namespace InterpRing

section Ring

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'} [Ring F]
  (D : InterpRing L U F)

/-- The additive group of an interpretable ring is an interpretable group. -/
def addGroup : L.InterpGroup U (Multiplicative F) where
  n := D.n
  carrier := D.carrier
  proj z := .ofAdd (D.proj z)
  surjOn x _ := by
    obtain ⟨z, hz, h⟩ := D.surjOn (mem_univ x.toAdd)
    exact ⟨z, hz, congrArg Multiplicative.ofAdd h⟩
  definable_carrier := D.definable_carrier
  definable_eq := D.definable_eq
  definable_mul := D.definable_add

/-- The universe of an interpretable ring is a strongly minimal set if and only if the additive
group is a strongly minimal group. -/
theorem isStronglyMinimal_addGroup_iff : D.addGroup.IsStronglyMinimal ↔ D.IsStronglyMinimal :=
  Iff.rfl

end Ring

section Field

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'} [Field F]
  (D : InterpRing L U F)

/-- Let `F` be a field of characteristic zero that is interpretable in a strongly minimal structure
`U`. If there is a definable relation between `F` and `U` such that the fibres of the projections
and the complements of their images have at most `l` elements, then the universe of `F` is a
strongly minimal set. -/
theorem isStronglyMinimal_of_correspondence [CharZero F] (hU : L.IsStronglyMinimal U)
    {Γ : Set (F × U)} {l : ℕ} (hΓ : D.IsDefinableRel Γ) (h₁ : ∀ x, {m | (x, m) ∈ Γ}.encard ≤ l)
    (h₂ : ∀ m, {x | (x, m) ∈ Γ}.encard ≤ l) (h₃ : {x | ∃ m, (x, m) ∈ Γ}ᶜ.encard ≤ l) :
    D.IsStronglyMinimal := by
  have _ : Infinite F := Infinite.of_injective ((↑) : ℕ → F) Nat.cast_injective
  have _ : Infinite (Multiplicative F) := ‹Infinite F›
  let G := D.addGroup
  have hG := G.isOver_univ
  -- the relations between `x` and the elements that are related to `x + a`
  let R : F → Multiplicative F → U → Prop := fun a g m => (g.toAdd + a, m) ∈ Γ
  have hR : ∀ a, L.DefinableOver (univ : Set U) fun p : (Fin D.n → U) × U =>
      p.1 ∈ D.carrier ∧ R a (G.proj p.1) p.2 := by
    intro a
    obtain ⟨c, hc, rfl⟩ := D.surjOn (mem_univ a)
    have h : L.DefinableOver (univ : Set U) fun p : (Fin D.n → U) × U => ∃ e : Fin D.n → U,
        ((p.1 ∈ D.carrier ∧ c ∈ D.carrier ∧ e ∈ D.carrier) ∧
          G.proj p.1 * G.proj c = G.proj e) ∧ Sum.elim e (fun _ => p.2) ∈
            {z : Fin D.n ⊕ Fin 1 → U | z ∘ Sum.inl ∈ D.carrier ∧
              (D.proj (z ∘ Sum.inl), z (Sum.inr 0)) ∈ Γ} := by
      refine .exists_tuple (.and ?_ ?_)
      · exact hG.definableOver_proj_mul.comp (g := fun q : ((Fin D.n → U) × U) × (Fin D.n → U) =>
          ((q.1.1, c), q.2)) (((DefinableOver.fst.comp .fst).prodMk (.const_univ c)).prodMk .snd)
      · have h' := isDefinableSetOver_iff_definable.2 hΓ
        exact h'.comp (g := fun q : ((Fin D.n → U) × U) × (Fin D.n → U) =>
          Sum.elim q.2 fun _ : Fin 1 => q.1.2) (by fun_prop)
    refine (congrArg _ (funext fun p => propext ?_)).mp h
    constructor
    · rintro ⟨e, ⟨⟨hp, -, he⟩, hpe⟩, -, h'⟩
      refine ⟨hp, ?_⟩
      change (D.proj p.1 + D.proj c, p.2) ∈ Γ
      rwa [show D.proj p.1 + D.proj c = D.proj e from hpe]
    · rintro ⟨hp, h'⟩
      obtain ⟨e, he, hpe⟩ := D.surjOn (mem_univ (D.proj p.1 + D.proj c))
      refine ⟨e, ⟨⟨hp, hc, he⟩, hpe.symm⟩, he, ?_⟩
      change (D.proj e, p.2) ∈ Γ
      rwa [hpe]
  obtain ⟨h₄, h₅⟩ := G.exists_bounds_of_correspondence (IsStronglyMinimal.self (A := univ) hU) R
    (k₀ := l) (m₁ := l) (m₂ := l) (fun a => by rw [SortOver.plotSpace_self]; exact hR a)
    (fun g => by
      refine le_trans ?_ h₃
      rw [← (add_right_injective g.toAdd).encard_image]
      exact encard_le_encard (by rintro _ ⟨a, ha, rfl⟩; exact ha))
    (fun a g => h₁ _) fun a m => by
      have hinj : Function.Injective fun g : Multiplicative F => g.toAdd + a :=
        fun g g' h => Multiplicative.toAdd.injective (add_right_cancel h)
      rw [← hinj.encard_image]
      exact (encard_le_encard (by rintro _ ⟨g, hg, rfl⟩; exact hg)).trans (h₂ m)
  obtain ⟨H, hH, hfin, hmin⟩ := G.exists_isStronglyMinimal_subgroup l h₄ h₅
  -- the additive group has no proper subgroup of finite index
  have htop : ∀ x, x ∈ H := by
    intro x
    have h := H.pow_index_mem (.ofAdd (x.toAdd / (H.index : F)))
    rwa [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _
      (Nat.cast_ne_zero.2 hfin.index_ne_zero), ofAdd_toAdd] at h
  have hval : ∀ z ∈ D.carrier, ((G.subgroup H hH).proj z : Multiplicative F) = G.proj z :=
    fun z _ => InterpGroup.coe_proj_subgroup hH (htop _)
  refine ⟨inferInstance, fun m S hS => ?_⟩
  obtain ⟨k, hk⟩ := hmin.2 m S hS
  refine ⟨k, fun c => ?_⟩
  have himage : D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S} =
      (fun h : H => (h : Multiplicative F).toAdd) '' ((G.subgroup H hH).proj ''
        {x | x ∈ (G.subgroup H hH).carrier ∧ Sum.elim x c ∈ S}) := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
      exact ⟨_, ⟨z, ⟨⟨hz, htop _⟩, hzS⟩, rfl⟩, congrArg Multiplicative.toAdd (hval z hz)⟩
    · rintro ⟨_, ⟨z, ⟨⟨hz, -⟩, hzS⟩, rfl⟩, rfl⟩
      exact ⟨z, ⟨hz, hzS⟩, (congrArg Multiplicative.toAdd (hval z hz)).symm⟩
  have hbij : Function.Bijective fun h : H => (h : Multiplicative F).toAdd :=
    ⟨fun h h' e => Subtype.ext (Multiplicative.toAdd.injective e),
      fun x => ⟨⟨.ofAdd x, htop _⟩, rfl⟩⟩
  rw [himage, ← image_compl_eq hbij, hbij.1.encard_image, hbij.1.encard_image]
  exact hk c

end Field

end InterpRing

end Trichotomy
