module

public import Formalized.P0109.General.OMinimal.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Elements of finite order in commutative groups

Let `Q` be a commutative tame group in an o-minimal expansion of a dense linear order without
endpoints. We show that for `m ≠ 0` there are only finitely many elements `x` of `Q` with
`x ^ m = 1` (`IsTameSort.finite_setOf_pow_eq_one`).

For the proof let `f : G → Q` be the homomorphism from the definable group `G`, let `A` be the group
of all `x` with `x ^ m = 1`, and let `e` be the Euler characteristic of `f⁻¹(A)`. The order of every
finite subgroup of `A` divides `e`, because the subgroup acts freely on `A` by translations, and the
fibres of `f` have the Euler characteristic `1` or `-1`. And `e` is not `0`: otherwise the group
`f⁻¹(A)` has an element of order `q` for every prime number `q`, by Cauchy's theorem, and this is
not possible if `q` does not divide `m`.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

section Definable

variable [Nonempty M] {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G]
  [HasCoordinates L M G] [DefinableMul L M G]

/-- **Cauchy's theorem for definable subgroups.** If a prime number divides the Euler characteristic
of a definable subgroup, then it is the order of an element of the subgroup. -/
theorem exists_mem_orderOf_eq {H : Subgroup G}
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G)) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ L.euler M (H : Set G)) : ∃ x ∈ H, orderOf x = p := by
  let := subgroupPlots L M H
  have := isSort_subgroupPlots hH
  have := hasCoordinates_subgroupPlots (L := L) (M := M) (H := H)
  have := definableMul_subgroupPlots (L := L) (M := M) (H := H)
  have h₁ : L.euler M (univ : Set H) = L.euler M (H : Set G) := by
    rw [← euler_image (definableOver_subtype_val (L := L) (M := M) (H := H))
      isDefinableSetOver_univ Subtype.val_injective.injOn, image_univ, Subtype.range_coe]
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_orderOf_eq_of_dvd_euler (L := L) (M := M) (G := H) (p := p)
    (by rwa [h₁])
  exact ⟨x, x.2, by rw [← hx, Subgroup.orderOf_coe]⟩

end Definable

section Tame

variable {Q : Type w} [Group Q] [PlotSpace L M Q] [IsSort L M Q] [DefinableMul L M Q]

/-- In a commutative tame group there are only finitely many elements `x` with `x ^ m = 1`. -/
theorem IsTameSort.finite_setOf_pow_eq_one (hQ : IsTameSort L M Q)
    (hcomm : ∀ x y : Q, x * y = y * x) {m : ℕ} (hm : m ≠ 0) : {x : Q | x ^ m = 1}.Finite := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have := subsingleton_of_isEmpty (L := L) (M := M) Q
    exact Set.toFinite _
  | inr hM =>
    obtain ⟨G, _, _, f, _, _, _, hf, hfD, hker⟩ := hQ
    let A : Subgroup Q :=
      { carrier := {x | x ^ m = 1}
        one_mem' := one_pow m
        mul_mem' := fun {x y} (hx : x ^ m = 1) (hy : y ^ m = 1) => by
          change (x * y) ^ m = 1
          rw [Commute.mul_pow (hcomm x y), hx, hy, one_mul]
        inv_mem' := fun {x} (hx : x ^ m = 1) => by
          change x⁻¹ ^ m = 1
          rw [inv_pow, hx, inv_one] }
    have hA : L.IsDefinableSetOver (univ : Set M) (A : Set Q) :=
      .eq_sort (.pow_group .id m) (.const_sort 1)
    have hAf : L.IsDefinableSetOver (univ : Set M) (A.comap f : Set G) := hA.comp hfD
    -- The Euler characteristic of the preimage of `A` is not `0`.
    have h₀ : L.euler M (A.comap f : Set G) ≠ 0 := by
      intro h
      obtain ⟨q, hmq, hq⟩ := Nat.exists_infinite_primes (m + 1)
      obtain ⟨g, hg, hgq⟩ := exists_mem_orderOf_eq hAf hq (h ▸ dvd_zero _)
      have h₁ : f g ^ m = 1 := hg
      have h₂ : f g ^ q = 1 := by rw [← map_pow, ← hgq, pow_orderOf_eq_one, map_one]
      have h₃ : f g = 1 := by
        have h₄ : Nat.Coprime m q :=
          (hq.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) hmq)).symm
        have h₅ := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
        rwa [h₄.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h₅
      have h₄ := hker g h₃ (orderOf_pos_iff.1 (hgq ▸ hq.pos))
      rw [h₄, orderOf_one] at hgq
      exact hq.one_lt.ne hgq
    -- So the number of elements of finite subsets of `A` is bounded.
    by_contra hinf
    obtain ⟨S, hSA, hS⟩ := (show {x : Q | x ^ m = 1}.Infinite from hinf).exists_subset_card_eq
      ((L.euler M (A.comap f : Set G)).natAbs + 1)
    let F : Subgroup Q := Subgroup.closure (S : Set Q)
    have hFA : F ≤ A := (Subgroup.closure_le A).2 hSA
    have hFfin : Finite F := by
      let : CommGroup F :=
        { (inferInstance : Group F) with mul_comm := fun x y => Subtype.ext (hcomm x y) }
      have : IsMulFG F := Subgroup.isMulFG_iff.2 ⟨S, rfl⟩
      refine CommGroup.finite_of_fg_isMulTorsion F fun x => ?_
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, Subtype.ext (hFA x.2)⟩
    -- The group `F` acts freely on `A` by translations.
    have hkerD : L.IsDefinableSetOver (univ : Set M) (f.ker : Set G) := .eq_sort hfD (.const_sort 1)
    have hkerE := natAbs_euler_eq_one hkerD hker
    have h₁ : (Nat.card F : ℤ) ∣ L.euler M (f ⁻¹' (A : Set Q)) := by
      refine card_dvd_euler_preimage hfD hA (e := L.euler M (f.ker : Set G))
        (fun h => by simp [h] at hkerE) (fun z _ => ?_) (P := F) (fun g => ?_) (fun g z hz => ?_)
        fun z _ g hg => ?_
      · obtain ⟨g, rfl⟩ := hf z
        rw [← (euler_smul hkerD g).2]
        refine congrArg _ (Set.ext fun x => ⟨fun hx => ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩, ?_⟩)
        · change f (g⁻¹ * x) = 1
          rw [map_mul, map_inv, show f x = f g from hx, inv_mul_cancel]
        · rintro ⟨y, hy, rfl⟩
          change f (g * y) = f g
          rw [map_mul, show f y = 1 from hy, mul_one]
      · exact .mul_group (.const_sort (g : Q)) .id
      · exact A.mul_mem (hFA g.2) hz
      · exact Subtype.ext (mul_eq_right.1 (show (g : Q) * z = z from hg))
    have h₂ : Nat.card F ≤ (L.euler M (A.comap f : Set G)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 h₀) (Int.natCast_dvd.1 h₁)
    have h₃ : S.card ≤ Nat.card F := by
      have h := Nat.card_mono (Set.toFinite (F : Set Q))
        (Subgroup.subset_closure : (S : Set Q) ⊆ F)
      rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
    omega

end Tame

end P0109.General
