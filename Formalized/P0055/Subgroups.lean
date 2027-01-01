module

public import Formalized.Common.DefinableGroup
public import Formalized.Common.SaturatedDefinable
public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import TauCeti.ModelTheory.Definability.Basic

/-!
# P0055: definable subgroups of ordered abelian groups with a half circle

Let `U` be a structure for a language `L`. Suppose that the set `U` is an ordered abelian group
whose multiplication and order are definable, and let `P0055.selfGroup` be this group as a definable
group. This file contains the two arguments of Section 3 of the paper in this general situation.
Here `κ` is an uncountable cardinal that is larger than `L`, and `U` is `κ`-saturated.

* `P0055.not_isFsg_selfGroup`: no definable subgroup `H ≠ 1` of the group is an fsg group. By
  `P0055.not_isFsg_quotient_bot_selfGroup`, the quotient by the trivial subgroup is not an fsg group
  either.
* `P0055.not_isDfg_selfGroup`: let `A` be a subset of `U` that is definable without parameters.
  Suppose that every definable subgroup `S ≠ 1` contains an element `t` such that, for every `x`, at
  least one of the elements `x`, `x t` and `x t t` belongs to `A`, and at least one of them does not
  (`P0055.TurnsAround`). Then no infinite definable subgroup of the group is a dfg group.

For the first result, suppose that `p` is a type on `H` all of whose left translates are finitely
satisfiable in a small `M₀`. By saturation, `H` contains an element `a` that is larger than all
elements of `H` that come from `M₀`, and than their inverses. The type `p` contains `x < 1` or
`1 ≤ x`. So the translate of `p` by `a⁻¹` contains `x < a⁻¹`, or the translate by `a` contains
`a ≤ x`. But no element that comes from `M₀` satisfies one of these formulas.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0055

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-! ### The group as a definable group -/

section Group

variable [Group U]

/-- Let the set `U` be a group whose multiplication is definable. This is the group as a definable
group: the underlying set is `U`, and every element represents itself. -/
def selfGroup (hmul : (univ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2}) :
    L.InterpGroup U U where
  n := 1
  carrier := univ
  proj x := x 0
  surjOn u _ := ⟨fun _ => u, mem_univ _, rfl⟩
  definable_carrier := definable_univ
  definable_eq := by
    convert (DefinableFun.proj L (A := (univ : Set U)) (i := (Sum.inl 0 : Fin 1 ⊕ Fin 1))).ofPred_eq
      (DefinableFun.proj L (i := Sum.inr 0)) using 1
    ext z
    simp
  definable_mul := by
    convert hmul.preimage_comp (![.inl (.inl 0), .inl (.inr 0), .inr 0] :
      Fin 3 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1) using 1
    ext z
    simp

variable (hmul : (univ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2})

theorem isDefinableGroup_selfGroup : (selfGroup hmul).IsDefinableGroup := by
  intro x _ y _ h
  funext i
  exact (congrArg x (Subsingleton.elim (α := Fin 1) i 0)).trans
    (Eq.trans h (congrArg y (Subsingleton.elim (α := Fin 1) 0 i)))

variable {hmul}

theorem isDefinable_selfGroup_iff {S : Set U} :
    (selfGroup hmul).IsDefinable S ↔ (univ : Set U).Definable₁ L S := by
  suffices {x | x ∈ (selfGroup hmul).carrier ∧ (selfGroup hmul).proj x ∈ S} =
    {x : Fin 1 → U | x 0 ∈ S} from iff_of_eq (congrArg _ this)
  ext x
  exact and_iff_right (mem_univ _)

/-- The trace on a definable subgroup of a definable set is definable. -/
theorem isDefinable_subgroup_selfGroup {H : Subgroup U}
    (hH : (selfGroup hmul).IsDefinable (H : Set U)) {S : Set U}
    (hS : (univ : Set U).Definable₁ L S) :
    ((selfGroup hmul).subgroup H hH).IsDefinable {h | (h : U) ∈ S} := by
  rw [InterpGroup.isDefinable_subgroup_iff]
  convert hH.inter (isDefinable_selfGroup_iff.2 hS) using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx⟩, hx', rfl⟩

end Group

/-! ### Nontrivial definable subgroups are not fsg groups -/

section Order

variable [CommGroup U] [LinearOrder U] [IsOrderedMonoid U] {κ : Cardinal.{w}}
  (hlt : (univ : Set U).Definable L {x : Fin 2 → U | x 0 < x 1})

include hlt

omit [CommGroup U] [IsOrderedMonoid U] in
theorem definable₁_Iio (a : U) : (univ : Set U).Definable₁ L {u : U | u < a} :=
  hlt.preimage_map (F := fun v : Fin 1 → U => ![v 0, a]) fun i => by
    match i with
    | 0 => exact DefinableFun.proj L
    | 1 => exact L.definableFun_const _ (mem_univ a)

omit [CommGroup U] [IsOrderedMonoid U] in
theorem definable₁_Ioi (a : U) : (univ : Set U).Definable₁ L {u : U | a < u} :=
  hlt.preimage_map (F := fun v : Fin 1 → U => ![a, v 0]) fun i => by
    match i with
    | 0 => exact L.definableFun_const _ (mem_univ a)
    | 1 => exact DefinableFun.proj L

/-- In a `κ`-saturated model, every subset with fewer than `κ` elements of a definable subgroup
`H ≠ 1` has a strict upper bound in `H`. -/
theorem exists_forall_lt_of_isSaturated (hκ : ℵ₀ ≤ κ) (hU : L.IsSaturated κ U) {H : Subgroup U}
    (hH : (univ : Set U).Definable₁ L (H : Set U)) (hne : H ≠ ⊥) {A : Set H} (hA : #A < κ) :
    ∃ a : H, ∀ m ∈ A, m < a := by
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
  obtain ⟨x, hx⟩ := hU.exists_forall_mem hκ (γ := Option A)
    (by rw [mk_option]; exact add_lt_of_lt hκ hA (one_lt_aleph0.trans_le hκ))
    (S := fun o => {x : Fin 1 → U | x 0 ∈ o.elim (H : Set U) fun m => {u : U | (m : H) < u}})
    (fun o => by cases o with
      | none => exact hH
      | some m => exact definable₁_Ioi hlt _)
    fun t => by
      obtain ⟨b, hb⟩ := ((Finset.eraseNone t).finite_toSet.image Subtype.val).bddAbove
      obtain ⟨c, hc⟩ := exists_gt b
      refine ⟨fun _ => c, fun k hk => ?_⟩
      rcases k with _ | m
      · exact c.2
      · exact (hb (mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_eraseNone.2 hk)))).trans_lt hc
  exact ⟨⟨x 0, hx none⟩, fun m hm => hx (some ⟨m, hm⟩)⟩

omit hlt in
/-- Let `Γ` be a group that is definable in `U`, with a homomorphism `f` to the ordered group `U`.
Suppose that the sets `{g | f g < f a}` are definable, and that every subset of `Γ` with fewer than
`κ` elements has a strict upper bound with respect to `f`. Then `Γ` is not an fsg group. -/
theorem not_isFsg_of_forall_exists_lt (hκ : ℵ₀ < κ) {Γ : Type w} [Group Γ] (D : L.InterpGroup U Γ)
    (f : Γ →* U) (hf : ∀ a : Γ, D.IsDefinable {g | f g < f a})
    (hb : ∀ A : Set Γ, #A < κ → ∃ a, ∀ m ∈ A, f m < f a) : ¬ D.IsFsg κ := by
  rintro ⟨p, M₀, hM₀, hp⟩
  -- the elements that are represented by tuples from `M₀`, and their inverses
  let A : Bool × (Fin D.n → M₀) → Γ := fun y => bif y.1 then D.proj (fun i => y.2 i) else
    (D.proj fun i => y.2 i)⁻¹
  have hA : #(range A) < κ := by
    refine mk_range_le.trans_lt ?_
    rw [mk_prod, lift_uzero, mk_bool, lift_ofNat]
    refine mul_lt_of_lt hκ.le (ofNat_lt_aleph0.trans hκ) ?_
    rw [mk_arrow, mk_fin, lift_natCast, lift_uzero]
    exact power_nat_le_max.trans_lt (max_lt hM₀ hκ)
  obtain ⟨a, ha⟩ := hb _ hA
  rcases p.mem_or_compl_mem (hf 1) with h | h
  · -- `p` contains `x < 1`, and its translate by `a⁻¹` contains `x < a⁻¹`
    obtain ⟨x, -, hx, hx'⟩ := hp a⁻¹ _ (hf a⁻¹) (by simpa using h)
    have hx₁ : f (D.proj x) < (f a)⁻¹ := by simpa using hx'
    have hx₂ : (f (D.proj x))⁻¹ < f a := by
      simpa [A] using ha _ ⟨(false, fun i => ⟨x i, hx i⟩), rfl⟩
    exact lt_asymm hx₁ (inv_lt.1 hx₂)
  · -- `p` contains `1 ≤ x`, and its translate by `a` contains `a ≤ x`
    obtain ⟨x, -, hx, hx'⟩ := hp a _ (hf a).compl (by simpa using h)
    exact hx' (ha _ ⟨(true, fun i => ⟨x i, hx i⟩), rfl⟩)

/-- **No nontrivial definable subgroup is an fsg group**, because of the order. -/
theorem not_isFsg_selfGroup {hmul : (univ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2}}
    (hκ : ℵ₀ < κ) (hU : L.IsSaturated κ U) {H : Subgroup U}
    (hH : (selfGroup hmul).IsDefinable (H : Set U)) (hne : H ≠ ⊥) :
    ¬ ((selfGroup hmul).subgroup H hH).IsFsg κ :=
  not_isFsg_of_forall_exists_lt hκ _ H.subtype
    (fun a => isDefinable_subgroup_selfGroup hH (definable₁_Iio hlt (a : U)))
    fun _ hA => exists_forall_lt_of_isSaturated hlt hκ.le hU (isDefinable_selfGroup_iff.1 hH) hne hA

/-- **The quotient of the whole group by the trivial subgroup is not an fsg group.** This quotient
is isomorphic to the group itself. -/
theorem not_isFsg_quotient_bot_selfGroup [Nontrivial U]
    {hmul : (univ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2}} (hκ : ℵ₀ < κ)
    (hU : L.IsSaturated κ U)
    (hH : (selfGroup hmul).IsDefinable ((⊥ : Subgroup U) : Set U)) :
    ¬ ((selfGroup hmul).quotient ⊥ hH).IsFsg κ := by
  let e : U ⧸ (⊥ : Subgroup U) ≃* U := QuotientGroup.quotientBot
  refine not_isFsg_of_forall_exists_lt hκ _ e.toMonoidHom (fun a => ?_) fun A hA => ?_
  · rw [InterpGroup.isDefinable_quotient_iff]
    exact isDefinable_selfGroup_iff.2 (definable₁_Iio hlt (e a))
  · obtain ⟨a, ha⟩ := exists_forall_lt_of_isSaturated hlt hκ.le hU (H := ⊤) definable_univ
      top_ne_bot (A := (fun q => ⟨e q, Subgroup.mem_top _⟩) '' A) (mk_image_le.trans_lt hA)
    refine ⟨e.symm a, fun m hm => ?_⟩
    have : e m < (a : U) := ha _ (mem_image_of_mem _ hm)
    simpa using this

end Order

/-! ### Nontrivial definable subgroups are not dfg groups -/

section Turning

/-- The element `t` of a group **turns around** the set `A`: for every `x`, at least one of the
elements `x`, `x t` and `x t t` belongs to `A`, and at least one of them does not. -/
def TurnsAround [Group U] (A : Set U) (t : U) : Prop :=
  ∀ x : U, (x ∈ A ∨ x * t ∈ A ∨ x * t * t ∈ A) ∧ ¬ (x ∈ A ∧ x * t ∈ A ∧ x * t * t ∈ A)

variable [CommGroup U] {κ : Cardinal.{w}} {A : Set U}

/-- The set of all `h ∈ H` with `h u ∈ A`. -/
def translateIn (A : Set U) (H : Subgroup U) (u : U) : Set H := {h | (h : U) * u ∈ A}

/-- The graph of the multiplication is definable, and so are the sets of all `x` with `x u ∈ A`. -/
theorem definable₁_mul_mem {B : Set U} (hmul : B.Definable L {x : Fin 3 → U | x 0 * x 1 = x 2})
    (hA : B.Definable₁ L A) :
    B.Definable L {x : Fin 1 ⊕ Fin 1 → U | x (.inl 0) * x (.inr 0) ∈ A} := by
  have h : B.DefinableFun L fun x : Fin 1 ⊕ Fin 1 → U => x (.inl 0) * x (.inr 0) := by
    have := hmul.preimage_comp (![some (.inl 0), some (.inr 0), none] :
      Fin 3 → Option (Fin 1 ⊕ Fin 1))
    exact this
  exact Definable.preimage_map (F := fun (x : Fin 1 ⊕ Fin 1 → U) (_ : Fin 1) =>
    x (.inl 0) * x (.inr 0)) (fun _ => h) hA

/-- **No nontrivial definable subgroup is a dfg group**, because of the set `A`. Suppose that `p` is
a type on `H` all of whose left translates are definable over `M₀`. Let `D` be the set of all `u`
for which `p` contains the formula `x u ∈ A`. Then `D` is definable. The stabilizer of `D` in `H` is
trivial, since otherwise it would contain an element that turns around `A`. For `g ∈ H`, the set of
all `u` for which the translate `g p` contains the formula `x u ∈ A` is `g⁻¹ D`. So the elements of
`H` give pairwise different sets, and all of them are definable over `M₀`. But there are fewer than
`κ` definable sets over `M₀`, and the infinite definable set `H` has at least `κ` elements. -/
theorem not_isDfg_selfGroup {hmul : (univ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2}}
    (hmul₀ : (∅ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2})
    (hA : (∅ : Set U).Definable₁ L A)
    (hturn : ∀ S : Set U, (univ : Set U).Definable₁ L S → (∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) →
      ∀ g ∈ S, g ≠ 1 → ∃ t ∈ S, TurnsAround A t)
    (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsSaturated κ U)
    {H : Subgroup U} (hH : (selfGroup hmul).IsDefinable (H : Set U)) (hne : Infinite H) :
    ¬ ((selfGroup hmul).subgroup H hH).IsDfg κ := by
  rintro ⟨p, M₀, hM₀, hdef⟩
  -- the formula `x u ∈ A`
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 (definable₁_mul_mem hmul₀ hA)
  have hφ (x b : Fin 1 → U) : φ.Realize (Sum.elim x b) ↔ x 0 * b 0 ∈ A :=
    (Set.ext_iff.1 hφ (Sum.elim x b)).symm
  -- the sets that the translates of `p` give are definable over `M₀`
  have hE (g : H) : (M₀ : Set U).Definable L
      {b : Fin 1 → U | translateIn A H (g * b 0) ∈ p.sets} := by
    convert hdef g 1 φ using 1
    ext b
    refine iff_of_eq (congrArg (· ∈ p.sets) ?_)
    ext h
    constructor
    · intro h'
      have h' : (h : U) * (g * b 0) ∈ A := h'
      refine ⟨fun _ => ((g * h : H) : U), ⟨⟨mem_univ _, (g * h).2⟩, (hφ _ b).2 ?_⟩, ?_⟩
      · rwa [Subgroup.coe_mul, mul_comm (g : U) h, mul_assoc]
      · exact Subtype.ext (InterpGroup.coe_proj_subgroup hH (g * h).2)
    · rintro ⟨x, ⟨hx, hx'⟩, h'⟩
      have h' : ((selfGroup hmul).subgroup H hH).proj x = g * h := h'
      have h₁ : x (0 : Fin 1) = g * h := by
        rw [← Subgroup.coe_mul, ← h']
        exact (InterpGroup.coe_proj_subgroup hH hx.2).symm
      have h₂ : x (0 : Fin 1) * b 0 ∈ A := (hφ x b).1 hx'
      rw [h₁] at h₂
      change (h : U) * (g * b 0) ∈ A
      rwa [← mul_assoc, mul_comm (h : U) g]
  -- the set `D` of the paper
  let D : Set U := {u | translateIn A H u ∈ p.sets}
  have hD : (univ : Set U).Definable₁ L D := by
    have := (hE 1).mono (subset_univ _)
    simp only [Subgroup.coe_one, one_mul] at this
    exact this
  -- its stabilizer in `H`
  let S : Set U := {s | s ∈ H ∧ ∀ u, u ∈ D ↔ s * u ∈ D}
  have hS : (univ : Set U).Definable₁ L S := by
    have h₁ : (univ : Set U).Definable L {w : Fin 1 ⊕ Unit → U | w (Sum.inr ()) ∈ D} :=
      hD.preimage_comp fun _ => Sum.inr ()
    have h₂ : (univ : Set U).Definable L
        {w : Fin 1 ⊕ Unit → U | w (Sum.inl 0) * w (Sum.inr ()) ∈ D} :=
      (definable₁_mul_mem hmul hD).preimage_comp
        (Sum.elim (fun _ => .inl 0) fun _ => .inr () : Fin 1 ⊕ Fin 1 → Fin 1 ⊕ Unit)
    have h₃ : (univ : Set U).Definable L {x : Fin 1 → U | ∀ u, u ∈ D ↔ x 0 * u ∈ D} :=
      Definable.ofPred_forall (p := fun (x : Fin 1 → U) u => u ∈ D ↔ x 0 * u ∈ D) (h₁.ofPred_iff h₂)
    exact (isDefinable_selfGroup_iff.1 hH).inter h₃
  have hsub : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    refine ⟨H.mul_mem hx (H.inv_mem hy), fun u => ?_⟩
    rw [mul_assoc, ← hx', hy' (y⁻¹ * u), mul_inv_cancel_left]
  have htr (u : U) : ((selfGroup hmul).subgroup H hH).IsDefinable (translateIn A H u) := by
    have h₁ : (univ : Set U).Definable₁ L {x : U | x * u ∈ A} := by
      have h₂ := definable₁_mul_mem hmul (hA.mono (empty_subset _))
      exact h₂.preimage_map (F := fun (x : Fin 1 → U) =>
        (Sum.elim (fun _ => x 0) fun _ => u : Fin 1 ⊕ Fin 1 → U)) fun i => by
          rcases i with i | i
          · exact DefinableFun.proj L
          · exact L.definableFun_const _ (mem_univ u)
    exact isDefinable_subgroup_selfGroup hH h₁
  have hS1 : ∀ s ∈ S, s = 1 := by
    intro s hs
    by_contra hs1
    obtain ⟨t, ⟨htH, ht⟩, ht'⟩ := hturn S hS hsub s hs hs1
    have h₁ : (1 : U) ∈ D ↔ t ∈ D := by simpa using ht 1
    have h₂ : t ∈ D ↔ t * t ∈ D := ht t
    have key (h : H) :
        (h ∈ translateIn A H 1 ∨ h ∈ translateIn A H t ∨ h ∈ translateIn A H (t * t)) ∧
          ¬ (h ∈ translateIn A H 1 ∧ h ∈ translateIn A H t ∧ h ∈ translateIn A H (t * t)) := by
      have := ht' h
      simp only [translateIn, mem_ofPred_eq, mul_one, ← mul_assoc]
      exact this
    by_cases h : (1 : U) ∈ D
    · refine p.empty_notMem ?_
      convert p.inter_mem (p.inter_mem h (h₁.1 h)) (h₂.1 (h₁.1 h)) using 1
      ext x
      have := (key x).2
      simp only [mem_empty_iff_false, mem_inter_iff]
      tauto
    · have h' (u : U) (hu : u ∉ D) : (translateIn A H u)ᶜ ∈ p.sets :=
        (p.mem_or_compl_mem (htr u)).resolve_left hu
      refine p.empty_notMem ?_
      convert p.inter_mem (p.inter_mem (h' 1 h) (h' t fun h₀ => h (h₁.2 h₀)))
        (h' (t * t) fun h₀ => h (h₁.2 (h₂.2 h₀))) using 1
      ext x
      have := (key x).1
      simp only [mem_empty_iff_false, mem_inter_iff, mem_compl_iff]
      tauto
  -- different elements of `H` give different definable sets over `M₀`
  let f : H → {X : Set (Fin 1 → U) // (M₀ : Set U).Definable L X} := fun g => ⟨_, hE g⟩
  have hf : Function.Injective f := by
    intro g g' h
    have h' (u : U) : (g : U) * u ∈ D ↔ (g' : U) * u ∈ D :=
      Set.ext_iff.1 (congrArg Subtype.val h) fun _ => u
    have := hS1 (g' * (g : U)⁻¹) ⟨H.mul_mem g'.2 (H.inv_mem g.2), fun u => by
      rw [mul_assoc, ← h', mul_inv_cancel_left]⟩
    exact Subtype.ext (mul_inv_eq_one.1 this).symm
  have h₁ : #H < κ := (mk_le_of_injective hf).trans_lt (mk_definable_lt hκ hL hM₀ 1)
  -- but `H` is infinite, and so it has at least `κ` elements
  have h₂ : κ ≤ #{x : Fin 1 → U | x 0 ∈ (H : Set U)} :=
    hU.le_mk_of_definable hκ.le (isDefinable_selfGroup_iff.1 hH)
      (infinite_of_injective_forall_mem (f := fun (h : H) (_ : Fin 1) => (h : U))
        (fun h h' hh => Subtype.ext (congrFun hh 0)) fun h => h.2)
  have h₃ : #{x : Fin 1 → U | x 0 ∈ (H : Set U)} ≤ #H :=
    mk_le_of_injective (f := fun x => ⟨x.1 0, x.2⟩) fun x y h =>
      Subtype.ext (funext fun i => by
        rw [Subsingleton.elim i 0]; exact congrArg Subtype.val h)
  exact (h₂.trans h₃).not_gt h₁

end Turning

end P0055
