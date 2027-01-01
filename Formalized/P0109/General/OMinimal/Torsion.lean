module

public import Formalized.P0109.General.OMinimal.Sorts
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Groups without elements of finite order

Let `M` be an o-minimal expansion of a dense linear order without endpoints. This file has the facts
on definable groups without elements of finite order that follow from the Euler characteristic. By
Cauchy's theorem (`FirstOrder.Language.exists_orderOf_eq_of_dvd_euler`) the Euler characteristic of
such a group is `1` or `-1` (`natAbs_euler_eq_one`).

For a tame group `Q` (see `P0109.General.IsTameSort`) we conclude:

* `IsTameSort.eq_of_relIndex_ne_zero`: a definable subgroup without elements of finite order has no
  proper definable subgroup of finite index.
* `IsTameSort.mem_of_pow_mem`: if `R ≤ N` are definable subgroups, `R` is normalized by `N`, and `N`
  has no elements of finite order, then `N / R` has no elements of finite order.
* `IsTameSort.torsionFree_sup`: the product of two definable normal subgroups without elements of
  finite order has no elements of finite order.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

section Definable

variable [Nonempty M] {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G]
  [HasCoordinates L M G] [DefinableMul L M G]

/-- The Euler characteristic of a definable subgroup without elements of finite order is `1` or
`-1`. -/
theorem natAbs_euler_eq_one {H : Subgroup G} (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G))
    (htor : ∀ x ∈ H, IsOfFinOrder x → x = 1) : (L.euler M (H : Set G)).natAbs = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  let := subgroupPlots L M H
  have := isSort_subgroupPlots hH
  have := hasCoordinates_subgroupPlots (L := L) (M := M) (H := H)
  have := definableMul_subgroupPlots (L := L) (M := M) (H := H)
  have h₁ : L.euler M (univ : Set H) = L.euler M (H : Set G) := by
    rw [← euler_image (definableOver_subtype_val (L := L) (M := M) (H := H))
      isDefinableSetOver_univ Subtype.val_injective.injOn, image_univ, Subtype.range_coe]
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_orderOf_eq_of_dvd_euler (L := L) (M := M) (G := H) (p := p)
    (by rw [h₁]; exact Int.natCast_dvd.2 hdvd)
  have h₂ : IsOfFinOrder (x : G) :=
    Submonoid.isOfFinOrder_coe.2 (orderOf_pos_iff.1 (hx ▸ hp.pos))
  have h₃ : x = 1 := Subtype.ext (htor x x.2 h₂)
  rw [h₃, orderOf_one] at hx
  exact hp.one_lt.ne hx

/-- Left translates of definable sets are definable, with the same Euler characteristic. -/
theorem euler_smul {A : Set G} (hA : L.IsDefinableSetOver (univ : Set M) A) (g : G) :
    L.IsDefinableSetOver (univ : Set M) ((g * ·) '' A) ∧
      L.euler M ((g * ·) '' A) = L.euler M A := by
  have hg : L.DefinableOver (univ : Set M) fun x : G => g * x := by fun_prop
  exact ⟨.exists_sort (.and (hA.comp .snd) (.eq_sort (hg.comp .snd) .fst)),
    euler_image hg hA (mul_right_injective g).injOn⟩

/-- A definable group without elements of finite order has no proper definable subgroup of finite
index. -/
theorem eq_of_relIndex_ne_zero {H N : Subgroup G}
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G))
    (hN : L.IsDefinableSetOver (univ : Set M) (N : Set G)) (hHN : H ≤ N)
    (htor : ∀ x ∈ N, IsOfFinOrder x → x = 1) (hfin : H.relIndex N ≠ 0) : H = N := by
  refine hHN.antisymm (Subgroup.relIndex_eq_one.1 ?_)
  have := Subgroup.index_ne_zero_iff_finite.1 hfin
  have := Fintype.ofFinite (N ⧸ H.subgroupOf N)
  -- `N` is the disjoint union of the cosets of `H`.
  let s (q : N ⧸ H.subgroupOf N) : Set G := ((q.out : G) * ·) '' (H : Set G)
  have hmem (q : N ⧸ H.subgroupOf N) (x : N) : (x : G) ∈ s q ↔ (x : N ⧸ H.subgroupOf N) = q := by
    have h₀ : (x : N ⧸ H.subgroupOf N) = q ↔ q.out⁻¹ * x ∈ H.subgroupOf N := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      exact eq_comm
    rw [h₀, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨h, hh, hx⟩
      have h₁ : ((q.out⁻¹ * x : N) : G) = h := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hx, inv_mul_cancel_left]
      exact h₁ ▸ hh
    · intro h
      exact ⟨_, h, mul_inv_cancel_left _ _⟩
  have hsN (q : N ⧸ H.subgroupOf N) : s q ⊆ N := by
    rintro _ ⟨h, hh, rfl⟩
    exact N.mul_mem q.out.2 (hHN hh)
  have hunion : (N : Set G) = ⋃ q, s q := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => ⟨_, (hmem _ ⟨x, hx⟩).2 rfl⟩, fun ⟨q, hx⟩ => hsN q hx⟩
  have hdisj : Pairwise fun q q' => Disjoint (s q) (s q') := fun q q' hq =>
    disjoint_left.2 fun x hx hx' => hq <| by
      rw [← (hmem q ⟨x, hsN q hx⟩).1 hx, ← (hmem q' ⟨x, hsN q hx⟩).1 hx']
  have h₁ : L.euler M (N : Set G) =
      (H.relIndex N : ℤ) * L.euler M (H : Set G) := by
    rw [hunion, euler_iUnion (fun q => (euler_smul hH _).1) hdisj,
      Finset.sum_congr rfl fun q _ => (euler_smul hH _).2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have h₂ := congrArg Int.natAbs h₁
  rw [Int.natAbs_mul, natAbs_euler_eq_one hN htor, natAbs_euler_eq_one hH fun x hx =>
    htor x (hHN hx), mul_one, Int.natAbs_natCast] at h₂
  exact h₂.symm

end Definable

/-! ### Tame groups -/

section Tame

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- If the structure is empty, then every sort has at most one element. -/
theorem subsingleton_of_isEmpty [IsEmpty M] (Y : Type*) [PlotSpace L M Y] [IsSort L M Y] :
    Subsingleton Y := by
  obtain ⟨n, π, hπ, -⟩ := IsSort.exists_param L M Y
  refine ⟨fun y y' => ?_⟩
  obtain ⟨u, rfl⟩ := hπ y
  obtain ⟨u', rfl⟩ := hπ y'
  exact congrArg π (funext fun i => (IsEmpty.false (u i)).elim)

variable {Q : Type w} [Group Q] [PlotSpace L M Q] [IsSort L M Q] [DefinableMul L M Q]

namespace IsTameSort

/-- A definable subgroup without elements of finite order of a tame group has no proper definable
subgroup of finite index. -/
theorem eq_of_relIndex_ne_zero (hQ : IsTameSort L M Q) {H N : Subgroup Q}
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set Q))
    (hN : L.IsDefinableSetOver (univ : Set M) (N : Set Q)) (hHN : H ≤ N)
    (htor : ∀ x ∈ N, IsOfFinOrder x → x = 1) (hfin : H.relIndex N ≠ 0) : H = N := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have := subsingleton_of_isEmpty (L := L) (M := M) Q
    exact Subsingleton.elim _ _
  | inr hM =>
    obtain ⟨G, _, _, f, _, _, _, hf, hfD, hker⟩ := hQ
    refine Subgroup.comap_injective hf (General.eq_of_relIndex_ne_zero (L := L) (M := M)
      (hH.comp hfD) (hN.comp hfD) (Subgroup.comap_mono hHN) (fun x hx hx' => ?_) ?_)
    · exact hker x (htor _ hx (f.isOfFinOrder hx')) hx'
    · rwa [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hf]

/-- Quotients of groups without elements of finite order: let `R ≤ N` be subgroups of a tame group,
let `R` be definable, let `N` normalize `R`, and let `N` have no elements of finite order. Then the
quotient of `N` by `R` has no elements of finite order. -/
theorem mem_of_pow_mem (hQ : IsTameSort L M Q) {R N : Subgroup Q}
    (hR : L.IsDefinableSetOver (univ : Set M) (R : Set Q)) (hRN : R ≤ N)
    (hnorm : N ≤ Subgroup.normalizer (R : Set Q)) (htor : ∀ x ∈ N, IsOfFinOrder x → x = 1) {x : Q}
    (hx : x ∈ N) {m : ℕ} (hm : m ≠ 0) (hxm : x ^ m ∈ R) : x ∈ R := by
  let K : Subgroup Q := Subgroup.zpowers x ⊔ R
  have hKN : K ≤ N := sup_le ((Subgroup.zpowers_le).2 hx) hRN
  -- The subgroup generated by `x` and `R` is a union of `m` cosets of `R`.
  have hK (y : Q) : y ∈ K ↔ ∃ i : Fin m, (x ^ (i : ℕ))⁻¹ * y ∈ R := by
    have h₁ : (K : Set Q) = (Subgroup.zpowers x : Set Q) * (R : Set Q) :=
      Subgroup.coe_mul_of_left_le_normalizer_right _ _
        (((Subgroup.zpowers_le).2 hx).trans hnorm)
    constructor
    · intro hy
      rw [← SetLike.mem_coe, h₁] at hy
      obtain ⟨_, ⟨k, rfl⟩, r, hr, rfl⟩ := hy
      have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
      refine ⟨⟨(k % m).toNat, ?_⟩, ?_⟩
      · have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < m)
        have := Int.emod_nonneg k hm'
        omega
      · have h₂ : x ^ k = x ^ (k % m).toNat * (x ^ m) ^ (k / m) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hm'), ← zpow_natCast,
            ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
        change (x ^ (k % m).toNat)⁻¹ * (x ^ k * r) ∈ R
        rw [h₂, mul_assoc, inv_mul_cancel_left]
        exact R.mul_mem (R.zpow_mem hxm _) hr
    · rintro ⟨i, hi⟩
      rw [← mul_inv_cancel_left (x ^ (i : ℕ)) y]
      exact K.mul_mem ((le_sup_left : _ ≤ K) (Subgroup.npow_mem_zpowers x i))
        ((le_sup_right : _ ≤ K) hi)
  have hKD : L.IsDefinableSetOver (univ : Set M) (K : Set Q) := by
    refine (congrArg _ (funext fun y => propext (hK y))).mpr (.exists_finite fun i => ?_)
    exact hR.comp (g := fun y : Q => (x ^ (i : ℕ))⁻¹ * y) (by fun_prop)
  have hfin : R.relIndex K ≠ 0 := by
    have : Finite (K ⧸ R.subgroupOf K) := by
      refine Finite.of_surjective (α := Fin m) (fun i => ((⟨x ^ (i : ℕ), (le_sup_left : _ ≤ K)
        (Subgroup.npow_mem_zpowers x i)⟩ : K) : K ⧸ R.subgroupOf K)) fun q => ?_
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨i, hi⟩ := (hK y).1 hy
      exact ⟨i, QuotientGroup.eq.2 hi⟩
    exact Subgroup.index_ne_zero_of_finite
  have h := hQ.eq_of_relIndex_ne_zero hR hKD le_sup_right
    (fun y hy => htor y (hKN hy)) hfin
  rw [h]
  exact (le_sup_left : _ ≤ K) (Subgroup.mem_zpowers x)

/-- Let `N₁` and `N₂` be definable subgroups without elements of finite order such that `N₁`
normalizes `N₂`. Then their product has no elements of finite order. -/
theorem torsionFree_sup_of_le_normalizer (hQ : IsTameSort L M Q) {N₁ N₂ : Subgroup Q}
    (hn : N₁ ≤ Subgroup.normalizer (N₂ : Set Q))
    (h₁ : L.IsDefinableSetOver (univ : Set M) (N₁ : Set Q))
    (h₂ : L.IsDefinableSetOver (univ : Set M) (N₂ : Set Q))
    (htor₁ : ∀ x ∈ N₁, IsOfFinOrder x → x = 1) (htor₂ : ∀ x ∈ N₂, IsOfFinOrder x → x = 1) :
    L.IsDefinableSetOver (univ : Set M) ((N₁ ⊔ N₂ : Subgroup Q) : Set Q) ∧
      ∀ x ∈ N₁ ⊔ N₂, IsOfFinOrder x → x = 1 := by
  have hmem (x : Q) : x ∈ N₁ ⊔ N₂ ↔ ∃ a, a ∈ N₁ ∧ a⁻¹ * x ∈ N₂ := by
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, by rwa [inv_mul_cancel_left]⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, _, h, mul_inv_cancel_left a x⟩
  refine ⟨(congrArg _ (funext fun x => propext (hmem x))).mpr (.exists_sort (.and (h₁.comp .snd)
    (h₂.comp (g := fun p : Q × Q => p.2⁻¹ * p.1) (by fun_prop)))), fun x hx hfin => ?_⟩
  obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
  obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  -- `a` has finite order modulo `N₂`, so it belongs to `N₂`.
  have h₃ (k : ℕ) : (a ^ k)⁻¹ * x ^ k ∈ N₂ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : (a ^ (k + 1))⁻¹ * x ^ (k + 1) =
          a⁻¹ * ((a ^ k)⁻¹ * x ^ k) * a⁻¹⁻¹ * (a⁻¹ * x) := by
        rw [pow_succ, pow_succ]
        group
      rw [h]
      exact N₂.mul_mem ((Subgroup.mem_normalizer_iff.1 (inv_mem (hn ha)) _).1 ih) hax
  have h₄ : a ^ m ∈ N₂ := by
    have h := h₃ m
    rwa [hxm, mul_one, inv_mem_iff] at h
  have h₅ : a ∈ N₁ ⊓ N₂ := by
    refine hQ.mem_of_pow_mem (R := N₁ ⊓ N₂) (h₁.and h₂) inf_le_left (fun y hy => ?_) htor₁ ha hm.ne'
      ⟨N₁.pow_mem ha m, h₄⟩
    refine Subgroup.mem_normalizer_iff.2 fun z => ?_
    have h₆ := Subgroup.mem_normalizer_iff.1 (hn hy) z
    have h₇ := Subgroup.mem_normalizer_iff.1 (Subgroup.le_normalizer hy) z
    rw [Subgroup.mem_inf, Subgroup.mem_inf, h₆, h₇]
  refine htor₂ x ?_ hfin
  rw [← mul_inv_cancel_left a x]
  exact N₂.mul_mem h₅.2 hax

/-- The product of two definable normal subgroups without elements of finite order has no elements
of finite order. -/
theorem torsionFree_sup (hQ : IsTameSort L M Q) {N₁ N₂ : Subgroup Q} [N₁.Normal] [N₂.Normal]
    (h₁ : L.IsDefinableSetOver (univ : Set M) (N₁ : Set Q))
    (h₂ : L.IsDefinableSetOver (univ : Set M) (N₂ : Set Q))
    (htor₁ : ∀ x ∈ N₁, IsOfFinOrder x → x = 1) (htor₂ : ∀ x ∈ N₂, IsOfFinOrder x → x = 1) :
    L.IsDefinableSetOver (univ : Set M) ((N₁ ⊔ N₂ : Subgroup Q) : Set Q) ∧
      ∀ x ∈ N₁ ⊔ N₂, IsOfFinOrder x → x = 1 :=
  hQ.torsionFree_sup_of_le_normalizer Subgroup.le_normalizer_of_normal h₁ h₂ htor₁ htor₂

end IsTameSort

end Tame

end P0109.General
