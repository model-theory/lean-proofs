module

public import Formalized.P0109.General.Structure
import Formalized.P0109.General.OMinimal.Dimension
import Formalized.P0109.General.OMinimal.Powers

/-!
# Dimension, the identity component and the radical of a tame group

This file states the general facts on tame groups in o-minimal structures that the main induction
uses:

* the dimension does not increase if one passes to a definable subgroup or to a quotient
  (`dim_subgroup_le`, `dim_subgroup_mono`, `dim_quotient_le`), it decreases if one passes to a
  definable subgroup of infinite index (`dim_subgroup_lt_of_index_eq_zero`, `dim_subgroup_lt`), and
  it is additive (`dim_subgroup_add_dim_quotient`);
* there is a definably connected definable normal subgroup of finite index, the smallest definable
  subgroup of finite index (`exists_identityComponent`);
* there is a definable normal solvable subgroup without elements of finite order such that the
  quotient by it has no nontrivial subgroup of this kind (`exists_radical`);
* centralizers are definable (`isDefinable_centralizer`);
* in a commutative tame group there are only finitely many elements `x` with `x ^ m = 1`
  (`finite_setOf_pow_eq_one`), and every element is an `m`-th power if the group is definably
  connected (`exists_pow_eq`);
* a definably connected group has only trivial homomorphisms with a definable kernel to finite
  groups (`IsDefinablyConnected.monoidHom_eq_one`), and its finite normal subgroups are central
  (`IsDefinablyConnected.le_center_of_finite`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.OrderedStructure M]
  [L.IsOMinimal M] in
/-- If the structure is empty, then all groups have dimension `0`. -/
theorem dim_eq_zero_of_isEmpty [IsEmpty M] (D : L.InterpGroup M Q) : dim D = 0 := by
  refine Nat.le_zero.1 (csSup_le' ?_)
  rintro d ⟨a, -⟩
  by_contra h
  exact isEmptyElim (a ⟨0, by omega⟩)

/-- The dimension of a definable subgroup is at most the dimension of the group. -/
theorem dim_subgroup_le {H : Subgroup Q} (hH : D.IsDefinable (H : Set Q)) :
    dim (D.subgroup H hH) ≤ dim D := by
  cases isEmpty_or_nonempty M with
  | inl h => simp only [dim_eq_zero_of_isEmpty, le_refl]
  | inr h =>
    exact dim_le_of_finite_fibers (φ := (Subtype.val : H → Q))
      (isDefinableHom_iff_plots.1 (isDefinableHom_subtype hH))
      fun q => (finite_singleton q).preimage Subtype.val_injective.injOn

/-- The dimension of a quotient is at most the dimension of the group. -/
theorem dim_quotient_le {H : Subgroup Q} [H.Normal] (hH : D.IsDefinable (H : Set Q)) :
    dim (D.quotient H hH) ≤ dim D := by
  cases isEmpty_or_nonempty M with
  | inl h => simp only [dim_eq_zero_of_isEmpty, le_refl]
  | inr h => exact dim_quotient_le' hH

/-- The dimension of definable subgroups is monotone. -/
theorem dim_subgroup_mono {H H' : Subgroup Q} (hH : D.IsDefinable (H : Set Q))
    (hH' : D.IsDefinable (H' : Set Q)) (h : H' ≤ H) :
    dim (D.subgroup H' hH') ≤ dim (D.subgroup H hH) := by
  cases isEmpty_or_nonempty M with
  | inl h => simp only [dim_eq_zero_of_isEmpty, le_refl]
  | inr _ =>
    let := plots (D.subgroup H' hH')
    refine dim_le_of_finite_fibers (φ := Subgroup.inclusion h)
      ((definableOver_subgroup_iff hH).2 ((definableOver_subgroup_iff hH').1 .id))
      fun q => (finite_singleton q).preimage (Subgroup.inclusion_injective h).injOn

/-- The dimension is additive. -/
theorem dim_subgroup_add_dim_quotient (hD : IsTame D) {H : Subgroup Q} [H.Normal]
    (hH : D.IsDefinable (H : Set Q)) :
    dim (D.subgroup H hH) + dim (D.quotient H hH) = dim D := by
  cases isEmpty_or_nonempty M with
  | inl h => simp only [dim_eq_zero_of_isEmpty, add_zero]
  | inr h =>
    obtain ⟨d, k, h₁, h₂, h₃, -⟩ := hD.exists_dim_eq
    have h₄ := h₁ H hH
    have h₅ := h₃ H hH
    omega

/-- A definable subgroup of infinite index of a tame group has smaller dimension. -/
theorem dim_subgroup_lt_of_index_eq_zero (hD : IsTame D) {H : Subgroup Q}
    (hH : D.IsDefinable (H : Set Q)) (h : H.index = 0) : dim (D.subgroup H hH) < dim D := by
  cases isEmpty_or_nonempty M with
  | inl h' =>
    let := plots D
    have := isSort_plots D
    have := subsingleton_of_isEmpty (L := L) (M := M) Q
    rw [Subsingleton.elim H ⊤, Subgroup.index_top] at h
    exact absurd h one_ne_zero
  | inr h' =>
    obtain ⟨d, k, h₁, h₂, -, h₃⟩ := hD.exists_dim_eq
    have h₄ := h₁ H hH
    have h₅ : d H ≠ d ⊤ := fun h' => h₃ H hH h' h
    have h₆ := dim_subgroup_le hH
    omega

/-- A proper definable subgroup of a definably connected tame group has smaller dimension. -/
theorem dim_subgroup_lt (hD : IsTame D) (hc : IsDefinablyConnected D) {H : Subgroup Q}
    (hH : D.IsDefinable (H : Set Q)) (h : H ≠ ⊤) : dim (D.subgroup H hH) < dim D :=
  dim_subgroup_lt_of_index_eq_zero hD hH (by_contra fun h' => h (hc H hH ⟨h'⟩))

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- Definable subsets of a definable subgroup are definable subsets of the group. -/
theorem isDefinable_image_subtype {H : Subgroup Q} (hH : D.IsDefinable (H : Set Q)) {S : Set H}
    (hS : (D.subgroup H hH).IsDefinable S) : D.IsDefinable (Subtype.val '' S) := by
  refine (congrArg _ (Set.ext fun x => ?_)).mp
    (IsDefinableRel.isDefinable_exists (IsDefinableRel.swap (isDefinableHom_subtype hH)) hS)
  exact Iff.rfl

/-- The identity component: a definably connected definable normal subgroup of finite index. -/
theorem exists_identityComponent (hD : IsTame D) :
    ∃ (H : Subgroup Q) (hH : D.IsDefinable (H : Set Q)), H.Normal ∧ H.FiniteIndex ∧
      IsDefinablyConnected (D.subgroup H hH) := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  -- We take the smallest definable subgroup of finite index.
  obtain ⟨H, hH, h₀, hmin⟩ := hD.isTameSort.exists_smallest_finiteIndex
  refine ⟨H, isDefinable_iff_plots.2 hH, ⟨fun n hn g => ?_⟩, ⟨h₀⟩, fun P hP hfin => ?_⟩
  · have h₁ : L.IsDefinableSetOver (univ : Set M) (H.comap (MulAut.conj g).toMonoidHom : Set Q) :=
      hH.comp (g := fun x : Q => g * x * g⁻¹) (by fun_prop)
    have h₂ : (H.comap (MulAut.conj g).toMonoidHom).index ≠ 0 := by
      rwa [Subgroup.index_comap_of_surjective H (MulAut.conj g).surjective]
    exact hmin _ h₁ h₂ hn
  · have h₁ : D.IsDefinable (P.map H.subtype : Set Q) := isDefinable_image_subtype _ hP
    have h₂ : (P.map H.subtype).index ≠ 0 := by
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hfin.index_ne_zero h₀
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ := hmin _ (isDefinable_iff_plots.1 h₁) h₂ x.2
    exact Subtype.ext hyx ▸ hy

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- A homomorphism from a definably connected group to a finite group is trivial if its kernel is
definable. -/
theorem IsDefinablyConnected.monoidHom_eq_one (hc : IsDefinablyConnected D) {F : Type*} [Group F]
    [Finite F] (φ : Q →* F) (hφ : D.IsDefinable (φ.ker : Set Q)) : φ = 1 := by
  have h := hc φ.ker hφ inferInstance
  ext x
  exact (h ▸ Subgroup.mem_top x : x ∈ φ.ker)

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- A finite normal subgroup of a definably connected group is central. -/
theorem IsDefinablyConnected.le_center_of_finite (hc : IsDefinablyConnected D) {F : Subgroup Q}
    [F.Normal] [Finite F] : F ≤ Subgroup.center Q := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  -- The group acts on `F` by conjugation, and the kernel of this action is definable.
  have hker : D.IsDefinable ((MulAut.conjNormal (H := F)).ker : Set Q) := by
    refine isDefinable_iff_plots.2 ?_
    have h : L.DefinableOver (univ : Set M) fun g : Q => ∀ x : F, g * x * g⁻¹ = x :=
      .forall_finite fun x => by fun_prop
    refine (congrArg (L.DefinableOver (univ : Set M)) (funext fun g => propext ?_)).mp h
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    constructor
    · intro h
      ext x
      rw [MulAut.conjNormal_apply, h x, MulAut.one_apply]
    · intro h x
      rw [← MulAut.conjNormal_apply, h, MulAut.one_apply]
  intro x hx
  refine Subgroup.mem_center_iff.2 fun g => ?_
  have h := congrArg Subtype.val (DFunLike.congr_fun (DFunLike.congr_fun
    (hc.monoidHom_eq_one (MulAut.conjNormal (H := F)) hker) g) ⟨x, hx⟩)
  rw [MulAut.conjNormal_apply, MonoidHom.one_apply, MulAut.one_apply] at h
  exact mul_inv_eq_iff_eq_mul.1 h

/-- The radical: a definable normal solvable subgroup without elements of finite order such that the
quotient has no nontrivial subgroup of this kind. -/
theorem exists_radical (hD : IsTame D) :
    ∃ (N : Subgroup Q) (_ : N.Normal) (hN : D.IsDefinable (N : Set Q)), Group.IsSolvable N ∧
      (∀ x ∈ N, IsOfFinOrder x → x = 1) ∧ HasTrivialRadical (D.quotient N hN) := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  let F : Set (Subgroup Q) := {N | (N.Normal ∧ D.IsDefinable (N : Set Q)) ∧ Group.IsSolvable N ∧
    ∀ x ∈ N, IsOfFinOrder x → x = 1}
  have hF : F.Nonempty := by
    refine ⟨⊥, ⟨inferInstance, ?_⟩, inferInstance, fun x hx _ => hx⟩
    rw [Subgroup.coe_bot]
    exact isDefinable_singleton_one
  obtain ⟨N, ⟨⟨hN, hND⟩, hNs, hNt⟩, hmax⟩ := hD.isTameSort.exists_maximal_torsionFree hF
    fun N hN => ⟨isDefinable_iff_plots.1 hN.1.2, hN.2.2⟩
  refine ⟨N, hN, hND, hNs, hNt, fun R hR hRD hRs hRt => ?_⟩
  -- The preimage of a subgroup `R` of the quotient belongs to the family.
  have hle : N ≤ R.comap (QuotientGroup.mk' N) := by
    intro x hx
    rw [Subgroup.mem_comap, show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact R.one_mem
  have h₁ : R.comap (QuotientGroup.mk' N) ∈ F := by
    refine ⟨⟨hR.comap _, (isDefinableHom_mk hND).preimage hRD⟩, ?_, fun x hx hfin => ?_⟩
    · refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle)
        ((QuotientGroup.mk' N).subgroupComap R) fun x hx => ?_
      have h : QuotientGroup.mk' N x = 1 := congrArg Subtype.val hx
      exact ⟨⟨x, (QuotientGroup.eq_one_iff _).1 h⟩, rfl⟩
    · exact hNt x ((QuotientGroup.eq_one_iff x).1
        (hRt _ hx ((QuotientGroup.mk' N).isOfFinOrder hfin))) hfin
  have h₂ := hmax _ h₁ hle
  refine eq_bot_iff.2 fun q hq => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
  have h₃ : x ∈ N := h₂ ▸ hq
  exact (QuotientGroup.eq_one_iff x).2 h₃

/-- The centralizer of an arbitrary subset of a tame group is definable. -/
theorem isDefinable_centralizer (hD : IsTame D) (A : Set Q) :
    D.IsDefinable (Subgroup.centralizer A : Set Q) := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  obtain ⟨F, -, h⟩ := hD.isTameSort.exists_finset_centralizer_eq A
  rw [← h]
  exact isDefinable_iff_plots.2 (isDefinableSetOver_centralizer F)

/-- In a commutative tame group only finitely many elements have an order that divides `m`. -/
theorem finite_setOf_pow_eq_one (hD : IsTame D) (hcomm : ∀ x y : Q, x * y = y * x) {m : ℕ}
    (hm : m ≠ 0) : {x : Q | x ^ m = 1}.Finite := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  exact hD.isTameSort.finite_setOf_pow_eq_one hcomm hm

/-- A commutative definably connected tame group is divisible. -/
theorem exists_pow_eq (hD : IsTame D) (hc : IsDefinablyConnected D)
    (hcomm : ∀ x y : Q, x * y = y * x) {m : ℕ} (hm : m ≠ 0) (x : Q) : ∃ y, y ^ m = x := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  let φ : Q →* Q :=
    { toFun := fun x => x ^ m
      map_one' := one_pow m
      map_mul' := fun x y => Commute.mul_pow (hcomm x y) m }
  have hφ : L.DefinableOver (univ : Set M) φ := .pow_group .id m
  -- The image of `φ` is a definable subgroup of the same dimension, because `φ` has finite fibres.
  have hR : D.IsDefinable (φ.range : Set Q) :=
    isDefinable_iff_plots.2 (.exists_sort (.eq_sort (hφ.comp .snd) .fst))
  by_contra h
  have h₁ : φ.range ≠ ⊤ := fun h' => h (h' ▸ Subgroup.mem_top x : x ∈ φ.range)
  refine (dim_subgroup_lt hD hc hR h₁).not_ge ?_
  cases isEmpty_or_nonempty M with
  | inl h => simp only [dim_eq_zero_of_isEmpty, le_refl]
  | inr _ =>
    refine dim_le_of_finite_fibers (φ := φ.rangeRestrict) ((definableOver_subgroup_iff hR).2 hφ) ?_
    rintro ⟨_, y, rfl⟩
    refine ((finite_setOf_pow_eq_one hD hcomm hm).image (y * ·)).subset fun z hz => ?_
    refine ⟨y⁻¹ * z, ?_, mul_inv_cancel_left y z⟩
    have h₂ : z ^ m = y ^ m := congrArg Subtype.val hz
    change (y⁻¹ * z) ^ m = 1
    rw [Commute.mul_pow (hcomm _ _), h₂, inv_pow, inv_mul_cancel]

end P0109.General
