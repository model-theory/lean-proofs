module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Subgroups of a torus that contain all elements of finite order

Let `U` be a divisible commutative group with infinitely many elements of finite order, for example
the group of all complex numbers of absolute value `1`. Let `T` be a commutative group with finitely
many homomorphisms `χ i : T → U` that together are injective. We think of a compact commutative
group with its characters. Suppose that a class of subgroups of `T` is given, for example the
definable subgroups, such that the image of each of these subgroups under `χ i` is finite or equal
to `U`.

* `exists_pow_eq_pow_pow`: every subgroup of this class has a divisible subgroup of finite
  exponent.
* `relIndex_ne_zero_of_isOfFinOrder`: if a subgroup `K` of this class contains all elements of
  finite order of a subgroup `H` of this class, then `K` has finite index in `H`.

Both proofs are inductions on the number of the homomorphisms.
-/

@[expose] public section

namespace P0109.Twist

variable {T U ι : Type*} [CommGroup T] [CommGroup U] {χ : ι → T →* U} {𝒟 : Subgroup T → Prop}
  (hker : ∀ H, 𝒟 H → ∀ i, 𝒟 (H ⊓ (χ i).ker))
  (hdich : ∀ H, 𝒟 H → ∀ i, Finite (H.map (χ i)) ∨ H.map (χ i) = ⊤)
  (hdiv : ∀ (u : U) (N : ℕ), 0 < N → ∃ w, w ^ N = u)

include hker hdich hdiv in
theorem exists_pow_eq_pow_pow (S : Finset ι) : ∀ H : Subgroup T, 𝒟 H →
    (∀ x ∈ H, (∀ i ∈ S, χ i x = 1) → x = 1) →
      ∃ j, 0 < j ∧ ∀ x ∈ H, ∀ N, 0 < N → ∃ y ∈ H, x ^ j = (y ^ j) ^ N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro H _ h
    refine ⟨1, one_pos, fun x hx N _ => ⟨1, H.one_mem, ?_⟩⟩
    rw [h x hx (by simp)]
    simp
  | insert a S _ ih =>
    intro H hH h
    obtain ⟨j, hj, hj'⟩ := ih (H ⊓ (χ a).ker) (hker H hH a) fun x hx hx' =>
      h x hx.1 fun i hi => by
        obtain rfl | hi := Finset.mem_insert.1 hi
        · exact hx.2
        · exact hx' i hi
    obtain hfin | htop := hdich H hH a
    · -- A power of every element is in the kernel.
      have hf : ∀ x ∈ H, x ^ Nat.card (H.map (χ a)) ∈ H ⊓ (χ a).ker := fun x hx => by
        refine ⟨H.pow_mem hx _, MonoidHom.mem_ker.2 ?_⟩
        have h₁ : (⟨χ a x, x, hx, rfl⟩ : H.map (χ a)) ^ Nat.card (H.map (χ a)) = 1 :=
          pow_card_eq_one'
        rw [map_pow]
        exact congrArg Subtype.val h₁
      refine ⟨Nat.card (H.map (χ a)) * j, Nat.mul_pos Nat.card_pos hj, fun x hx N hN => ?_⟩
      obtain ⟨y, hy, hxy⟩ := hj' _ (hf x hx) _ (Nat.mul_pos (Nat.card_pos (α := H.map (χ a))) hN)
      refine ⟨y, hy.1, ?_⟩
      rw [pow_mul, hxy, ← pow_mul, ← pow_mul]
      congr 1
      ring
    · refine ⟨j, hj, fun x hx N hN => ?_⟩
      obtain ⟨w, hw⟩ := hdiv (χ a x) N hN
      obtain ⟨z, hz, rfl⟩ : w ∈ H.map (χ a) := htop ▸ Subgroup.mem_top w
      obtain ⟨y, hy, hxy⟩ := hj' (x * (z ^ N)⁻¹)
        ⟨H.mul_mem hx (H.inv_mem (H.pow_mem hz N)), MonoidHom.mem_ker.2 (by
          rw [map_mul, map_inv, map_pow, hw, mul_inv_cancel])⟩ N hN
      refine ⟨z * y, H.mul_mem hz hy.1, ?_⟩
      rw [mul_pow, mul_pow, ← hxy, ← pow_mul, mul_comm j N, pow_mul, ← mul_pow, mul_comm x,
        mul_inv_cancel_left]

include hker hdich hdiv in
/-- **Subgroups that contain all elements of finite order.** Let `H` be a subgroup of the class `𝒟`
on which the homomorphisms `χ i`, `i ∈ S`, are together injective, and let `K` be a subgroup of `H`
of the class `𝒟`. If `K` contains all elements of finite order of `H`, then `K` has finite index in
`H`. -/
theorem relIndex_ne_zero_of_isOfFinOrder (hinf : {u : U | IsOfFinOrder u}.Infinite)
    (S : Finset ι) : ∀ H K : Subgroup T, 𝒟 H → 𝒟 K → K ≤ H →
      (∀ x ∈ H, (∀ i ∈ S, χ i x = 1) → x = 1) → (∀ x ∈ H, IsOfFinOrder x → x ∈ K) →
        K.relIndex H ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro H K _ _ _ h _
    have h₁ : H = ⊥ := (Subgroup.eq_bot_iff_forall H).2 fun x hx => h x hx (by simp)
    rw [h₁, Subgroup.relIndex_bot_right]
    exact one_ne_zero
  | insert a S _ ih =>
    intro H K hH hK hKH h htor
    have hinj : ∀ x ∈ H ⊓ (χ a).ker, (∀ i ∈ S, χ i x = 1) → x = 1 := fun x hx hx' =>
      h x hx.1 fun i hi => by
        obtain rfl | hi := Finset.mem_insert.1 hi
        · exact hx.2
        · exact hx' i hi
    have h₁ := ih (H ⊓ (χ a).ker) (K ⊓ (χ a).ker) (hker H hH a) (hker K hK a)
      (inf_le_inf_right _ hKH) hinj fun x hx hx' => ⟨htor x hx.1 hx', hx.2⟩
    have h₂ : K.relIndex (H ⊓ (χ a).ker) ≠ 0 := fun h₂ =>
      h₁ (Subgroup.relIndex_eq_zero_of_le_left inf_le_left h₂)
    obtain hfin | htop := hdich H hH a
    · have h₃ : (H ⊓ (χ a).ker).relIndex H ≠ 0 := by
        rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_ker]
        exact Nat.card_pos.ne'
      exact Subgroup.relIndex_ne_zero_trans h₂ h₃
    · -- The image of `K` contains all elements of finite order, so it is everything.
      obtain ⟨j, hj, hj'⟩ := exists_pow_eq_pow_pow hker hdich hdiv S _ (hker H hH a) hinj
      have h₃ : ∀ u : U, IsOfFinOrder u → u ∈ K.map (χ a) := fun u hu => by
        obtain ⟨N, hN, hu⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
        obtain ⟨x, hx, rfl⟩ : u ∈ H.map (χ a) := htop ▸ Subgroup.mem_top u
        obtain ⟨y, hy, hxy⟩ := hj' (x ^ N) ⟨H.pow_mem hx N, MonoidHom.mem_ker.2 (by
          rw [map_pow, hu])⟩ N hN
        refine ⟨x * y⁻¹, htor _ (H.mul_mem hx (H.inv_mem hy.1)) ?_, ?_⟩
        · refine isOfFinOrder_iff_pow_eq_one.2 ⟨N * j, Nat.mul_pos hN hj, ?_⟩
          rw [mul_pow, inv_pow, pow_mul, hxy, ← pow_mul, mul_comm j N, mul_inv_cancel]
        · rw [map_mul, map_inv, hy.2, inv_one, mul_one]
      have h₄ : K.map (χ a) = ⊤ := (hdich K hK a).resolve_left fun h₄ =>
        hinf ((Set.toFinite (K.map (χ a) : Set U)).subset h₃)
      have h₅ : H ≤ K ⊔ (H ⊓ (χ a).ker) := fun x hx => by
        obtain ⟨k, hk, hkx⟩ : χ a x ∈ K.map (χ a) := h₄ ▸ Subgroup.mem_top _
        rw [← mul_inv_cancel_left k x]
        refine Subgroup.mul_mem_sup hk ⟨H.mul_mem (H.inv_mem (hKH hk)) hx, MonoidHom.mem_ker.2 ?_⟩
        rw [map_mul, map_inv, hkx, inv_mul_cancel]
      intro h₆
      have h₇ := Subgroup.relIndex_eq_zero_of_le_right h₅ h₆
      rw [Subgroup.relIndex_sup_left] at h₇
      exact h₂ h₇

end P0109.Twist
