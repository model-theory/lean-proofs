module

public import Formalized.P0109.General.Compact.Balls
public import Formalized.P0109.General.Compact.Characters
public import Formalized.P0109.General.Linear.AutGroup
import Formalized.P0109.General.Compact.Torus
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Commuting lifts to central extensions of compact groups

Let `𝔰` be a Lie algebra with negative definite Killing form over a definable real closed field `F`
in an o-minimal structure `M`, and let `φ : Q → Aut 𝔰` be a definable homomorphism with a central
kernel whose image has finite index. If `φ x` and `φ y` commute, then `x` and `y` need not commute.
We show that there is one number `m > 0` such that `x ^ m` and `y` commute for all these pairs
(`exists_commute_pow`).

The proof uses a fact on commutative definable groups `T` of automorphisms of `𝔰`: a definable
subgroup of `T` that contains all elements of finite order has finite index in `T`
(`relIndex_ne_zero_of_definable`). Now let `a = φ x` and `p = φ y` be near `1`, let `T` be the
centre of the centralizer of `p`, and let `K` be the group of all `q ∈ T` such that lifts of `q`
commute with `x`. The element `a` has roots of all orders that commute with `T`. So `K` contains all
elements of finite order, and `K` has finite index in `T`. Since `p` has roots of all orders in `T`,
it lies in `K`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0109.Twist

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {F : Type w} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {𝔰 : Type w} [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰]

/-- **Definable subgroups that contain all elements of finite order.** Let `T` be a commutative
definable group of automorphisms of a Lie algebra with negative definite Killing form, over a
definable real closed field. If a definable subgroup `K` contains all elements of finite order of
`T`, then `K` has finite index in `T`. -/
theorem relIndex_ne_zero_of_definable (C : DefField L M F)
    (hneg : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) {T K : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰)}
    (hcomm : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x)
    (hT : letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) (T : Set (𝔰 ≃ₗ⁅F⁆ 𝔰)))
    (hK : letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) (K : Set (𝔰 ≃ₗ⁅F⁆ 𝔰)))
    (hKT : K ≤ T) (htor : ∀ x ∈ T, IsOfFinOrder x → x ∈ K) : K.relIndex T ≠ 0 := by
  let := C.plotSpace
  have := C.isFieldSort
  let : CommGroup T := { (inferInstance : Group T) with
    mul_comm := fun x y => Subtype.ext (hcomm x x.2 y y.2) }
  -- The characters of `T`.
  let ρ : T →* Module.End F 𝔰 :=
    { toFun := fun t => autToEnd (t : 𝔰 ≃ₗ⁅F⁆ 𝔰), map_one' := rfl, map_mul' := fun _ _ => rfl }
  obtain ⟨n, χ, l, l', hχ, hinj⟩ := exists_characters (B := -killingForm F 𝔰)
    (fun x y => congrArg Neg.neg (LieModule.traceForm_comm F 𝔰 𝔰 x y))
    (fun x hx => neg_pos.2 (hneg x hx)) ρ
    (fun t t' h => Subtype.ext (autToEnd_injective h))
    (fun t x y => congrArg Neg.neg (killingForm_map_map (t : 𝔰 ≃ₗ⁅F⁆ 𝔰) x y))
  -- The definable subgroups of `T`.
  let 𝒟 (H : Subgroup T) : Prop :=
    L.IsDefinableSetOver (univ : Set M) ((H.map T.subtype : Subgroup _) : Set (𝔰 ≃ₗ⁅F⁆ 𝔰))
  have hker : ∀ H, 𝒟 H → ∀ i, 𝒟 (H ⊓ (χ i).ker) := fun H hH i => by
    refine (congrArg _ (funext fun g => propext ?_)).mp (DefinableOver.and hH
      (?_ : L.DefinableOver (univ : Set M) fun g : 𝔰 ≃ₗ⁅F⁆ 𝔰 =>
        l i (autToEnd g) = 1 ∧ l' i (autToEnd g) = 0))
    · constructor
      · rintro ⟨⟨t, ht, rfl⟩, h₁, h₂⟩
        refine ⟨t, ⟨ht, MonoidHom.mem_ker.2 (Subtype.ext (QuadraticAlgebra.ext ?_ ?_))⟩, rfl⟩
        · exact (hχ i t).1.trans h₁
        · exact (hχ i t).2.trans h₂
      · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
        have h₁ : χ i t = 1 := ht'
        refine ⟨⟨t, ht, rfl⟩, (hχ i t).1.symm.trans ?_, (hχ i t).2.symm.trans ?_⟩
        · rw [h₁]
          rfl
        · rw [h₁]
          rfl
    · fun_prop
  have hdich : ∀ H, 𝒟 H → ∀ i, Finite (H.map (χ i)) ∨ H.map (χ i) = ⊤ := fun H hH i => by
    refine circle_dichotomy C.strictMono.injective C.definableOver_code ?_
    refine (congrArg _ (funext fun u => propext ?_)).mp (?_ : L.DefinableOver (univ : Set M)
      fun u : Circle F => ∃ g : 𝔰 ≃ₗ⁅F⁆ 𝔰, g ∈ ((H.map T.subtype : Subgroup _) : Set _) ∧
        (u : QuadraticAlgebra F (-1) 0).re = l i (autToEnd g) ∧
          (u : QuadraticAlgebra F (-1) 0).im = l' i (autToEnd g))
    · constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, h₁, h₂⟩
        refine ⟨t, ht, Subtype.ext (QuadraticAlgebra.ext ?_ ?_)⟩
        · exact (hχ i t).1.trans h₁.symm
        · exact (hχ i t).2.trans h₂.symm
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ⟨t, ht, rfl⟩, (hχ i t).1, (hχ i t).2⟩
    · refine .exists_sort (.and (hH.comp .snd) ?_)
      fun_prop
  have h₁ := relIndex_ne_zero_of_isOfFinOrder hker hdich exists_circle_pow_eq
    infinite_setOf_isOfFinOrder_circle Finset.univ ⊤ (K.subgroupOf T) ?_ ?_ le_top
    (fun x _ hx => hinj x fun i => hx i (Finset.mem_univ i))
    (fun x _ hx => htor x x.2 (Submonoid.isOfFinOrder_coe.2 hx))
  · rwa [Subgroup.relIndex_top_right] at h₁
  · change L.IsDefinableSetOver (univ : Set M) _
    rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · change L.IsDefinableSetOver (univ : Set M) _
    rwa [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hKT]

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- If the commutator of `x` and `y` is central, and `x ^ i` and `y ^ k` commute, then `x ^ (i k)`
and `y` commute. -/
theorem commute_pow_mul_of_commutator_mem_center {G : Type*} [Group G] {x y : G}
    (hc : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G) {i k : ℕ} (h : Commute (x ^ i) (y ^ k)) :
    Commute (x ^ (i * k)) y := by
  set c := x * y * x⁻¹ * y⁻¹ with hcdef
  have hcent : ∀ (n : ℕ) (g : G), g * c ^ n = c ^ n * g := fun n =>
    Subgroup.mem_center_iff.1 (pow_mem hc n)
  have h₀ : x * y = c * (y * x) := by
    rw [hcdef]
    group
  have h₁ : ∀ n : ℕ, x ^ n * y = c ^ n * (y * x ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := hcent 1 (x ^ n)
      rw [pow_one] at h₁
      rw [pow_succ, mul_assoc, h₀, ← mul_assoc, h₁, mul_assoc, ← mul_assoc (x ^ n), ih, pow_succ' c]
      simp only [mul_assoc]
  have h₂ : ∀ n m : ℕ, x ^ n * y ^ m = c ^ (n * m) * (y ^ m * x ^ n) := fun n m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, h₁, ← mul_assoc (y ^ m), hcent,
        Nat.mul_succ, pow_add]
      simp only [mul_assoc]
  have h₃ : c ^ (i * k) = 1 := by
    have h₄ := (h₂ i k).symm.trans h.eq
    exact mul_eq_right.1 h₄
  have h₄ := h₁ (i * k)
  rwa [h₃, one_mul] at h₄

section Mild

variable {C : DefField L M F} {Q : Type w} [Group Q] {D : L.InterpGroup M Q}
  {φ : Q →* (𝔰 ≃ₗ⁅F⁆ 𝔰)} (hφ : C.IsDefinableRep D φ)
  (hneg : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) (hcent : φ.ker ≤ Subgroup.center Q)

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  [Module.Finite F 𝔰] in
include hcent in
/-- If the images of `x` and `y` commute, then their commutator is central. -/
theorem commutator_mem_center {x y : Q} (h : Commute (φ x) (φ y)) :
    x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center Q := by
  refine hcent (MonoidHom.mem_ker.2 ?_)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, h.eq, mul_inv_cancel_right, mul_inv_cancel]

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  [Module.Finite F 𝔰] in
include hcent in
/-- Two elements with the same image commute with the same elements. -/
theorem Commute.congr_of_map_eq {x y y' : Q} (h : Commute x y) (hyy' : φ y = φ y') :
    Commute x y' := by
  have h₁ : y⁻¹ * y' ∈ Subgroup.center Q := hcent (MonoidHom.mem_ker.2 (by
    rw [map_mul, map_inv, hyy', inv_mul_cancel]))
  have h₂ : Commute x (y⁻¹ * y') := Subgroup.mem_center_iff.1 h₁ x
  have h₃ := h.mul_right h₂
  rwa [mul_inv_cancel_left] at h₃

include hφ hneg hcent in
/-- Let `a` and `p` be commuting automorphisms near `1`. Then lifts of `a ^ e` and `p ^ e` commute,
if they exist. -/
theorem commute_of_mem_killBall {e : ℕ} (he : ∀ a, a ^ e ∈ φ.range) {r : ℚ}
    (hroot : ∀ g ∈ killBall F 𝔰 (r : F), ∀ m : ℕ, 0 < m →
      ∃ a, a ^ m = g ∧ ∀ k, Commute k g → Commute k a)
    {a p : 𝔰 ≃ₗ⁅F⁆ 𝔰} (hap : Commute a p) (ha : a ∈ killBall F 𝔰 (r : F))
    (hp : p ∈ killBall F 𝔰 (r : F)) {x y : Q} (hx : φ x = a ^ e) (hy : φ y = p ^ e) :
    Commute x y := by
  -- The centre `T` of the centralizer of `p`.
  let T : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰) :=
    Subgroup.centralizer (Subgroup.centralizer {p} : Set (𝔰 ≃ₗ⁅F⁆ 𝔰))
  have hTiff : ∀ {q}, q ∈ T ↔ ∀ k, Commute k p → Commute k q := fun {q} => by
    rw [Subgroup.mem_centralizer_iff]
    refine forall_congr' fun k => imp_congr ?_ Iff.rfl
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  have hcomm : ∀ q ∈ T, ∀ q' ∈ T, q * q' = q' * q := fun q hq q' hq' =>
    hTiff.1 hq' q (hTiff.1 hq p (Commute.refl p)).symm
  -- The group `K` of all elements of `T` whose lifts commute with `x`.
  let K : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰) :=
    { carrier := {q | q ∈ T ∧ ∀ y, φ y = q ^ e → Commute x y}
      one_mem' := ⟨T.one_mem, fun y hy => by
        refine Commute.congr_of_map_eq hcent (Commute.one_right x) ?_
        rw [map_one, hy, one_pow]⟩
      mul_mem' := fun {q q'} hq hq' => ⟨T.mul_mem hq.1 hq'.1, fun y hy => by
        obtain ⟨y₁, hy₁⟩ := he q
        obtain ⟨y₂, hy₂⟩ := he q'
        refine Commute.congr_of_map_eq hcent ((hq.2 y₁ hy₁).mul_right (hq'.2 y₂ hy₂)) ?_
        have h : Commute q q' := hcomm q hq.1 q' hq'.1
        rw [map_mul, hy₁, hy₂, hy, h.mul_pow]⟩
      inv_mem' := fun {q} hq => ⟨T.inv_mem hq.1, fun y hy => by
        obtain ⟨y₁, hy₁⟩ := he q
        refine Commute.congr_of_map_eq hcent (hq.2 y₁ hy₁).inv_right ?_
        rw [map_inv, hy₁, hy, inv_pow]⟩ }
  have hKT : K ≤ T := fun q hq => hq.1
  -- The element `x` is a power, up to a central element.
  have htor : ∀ q ∈ T, IsOfFinOrder q → q ∈ K := fun q hq hq' => by
    refine ⟨hq, fun y hy => ?_⟩
    obtain ⟨j, hj, hqj⟩ := isOfFinOrder_iff_pow_eq_one.1 hq'
    obtain ⟨a', ha', hcomm'⟩ := hroot a ha j hj
    obtain ⟨x', hx'⟩ := he a'
    have h₁ : Commute (φ x') (φ y) := by
      rw [hx', hy]
      exact ((hcomm' q (hTiff.1 hq a hap).symm).symm).pow_pow e e
    have h₂ : Commute (x' ^ 1) (y ^ j) := by
      refine Commute.congr_of_map_eq hcent (Commute.one_right _) ?_
      rw [map_one, map_pow, hy, ← pow_mul, mul_comm, pow_mul, hqj, one_pow]
    have h₃ := commute_pow_mul_of_commutator_mem_center (commutator_mem_center hcent h₁) h₂
    refine (Commute.congr_of_map_eq hcent h₃.symm ?_).symm
    rw [one_mul, map_pow, hx', hx, ← ha', ← pow_mul, ← pow_mul, mul_comm]
  have hindex : K.relIndex T ≠ 0 := by
    let := C.plotSpace
    have := C.isFieldSort
    let := plots D
    have := isSort_plots D
    have := definableMul_plots D
    have hφ' := C.isDefinableRep_iff.1 hφ
    have hT : L.IsDefinableSetOver (univ : Set M) (T : Set (𝔰 ≃ₗ⁅F⁆ 𝔰)) := by
      refine (congrArg _ (funext fun q => propext hTiff.symm)).mp (?_ : L.DefinableOver
        (univ : Set M) fun q : 𝔰 ≃ₗ⁅F⁆ 𝔰 => ∀ k : 𝔰 ≃ₗ⁅F⁆ 𝔰, k * p = p * k → k * q = q * k)
      fun_prop
    refine relIndex_ne_zero_of_definable C hneg hcomm hT ?_ hKT htor
    refine DefinableOver.and hT (?_ : L.DefinableOver (univ : Set M) fun q : 𝔰 ≃ₗ⁅F⁆ 𝔰 =>
      ∀ y : Q, φ y = q ^ e → x * y = y * x)
    fun_prop
  -- So a root of `p` shows that `p` is in `K`.
  obtain ⟨p', hp', hcomm'⟩ := hroot p hp _ (Nat.pos_of_ne_zero hindex)
  have hp'T : p' ∈ T := hTiff.2 hcomm'
  have hpK : p ∈ K := by
    have hnormal : (K.subgroupOf T).Normal := ⟨fun q hq g => by
      have h₁ : g * q * g⁻¹ = q := by
        rw [show g * q = q * g from Subtype.ext (hcomm g g.2 q q.2), mul_inv_cancel_right]
      rwa [h₁]⟩
    have h₁ := Subgroup.pow_index_mem (K.subgroupOf T) ⟨p', hp'T⟩
    rw [← hp']
    exact h₁
  exact hpK.2 y hy

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
/-- A power of every element lies in a given subgroup of finite index. The exponent does not depend
on the element. -/
theorem exists_pow_mem_of_finiteIndex {A : Type*} [Group A] (H : Subgroup A) (h : H.FiniteIndex) :
    ∃ e, 0 < e ∧ ∀ a : A, a ^ e ∈ H := by
  refine ⟨H.index.factorial, Nat.factorial_pos _, fun a => ?_⟩
  obtain ⟨n, hn, hn', ha⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h.index_ne_zero a
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn hn'
  rw [hk, pow_mul]
  exact H.pow_mem ha k

include hφ hneg hcent in
/-- **Commuting lifts.** Let `φ : Q → Aut 𝔰` be a definable homomorphism with a central kernel and
an image of finite index, where the Killing form of `𝔰` is negative definite. There is a number
`m > 0` such that `x ^ m` and `y` commute for all elements `x` and `y` of `Q` whose images
commute. -/
theorem exists_commute_pow (hfin : φ.range.FiniteIndex) :
    ∃ m, 0 < m ∧ ∀ x y : Q, Commute (φ x) (φ y) → Commute (x ^ m) y := by
  obtain ⟨e, he₀, he⟩ := exists_pow_mem_of_finiteIndex φ.range hfin
  obtain ⟨r, hr, hroot⟩ := exists_killBall_root hneg
  obtain ⟨N, hN⟩ := exists_pow_mem_killBall hneg hr
  refine ⟨N.factorial * e * (N.factorial * e), by positivity, fun x y hxy => ?_⟩
  obtain ⟨i, hi, hiN, hxi⟩ := hN (φ x)
  obtain ⟨k, hk, hkN, hyk⟩ := hN (φ y)
  have h₁ : Commute (x ^ (i * e)) (y ^ (k * e)) :=
    commute_of_mem_killBall hφ hneg hcent he hroot (hxy.pow_pow i k) hxi hyk
      (by rw [map_pow, pow_mul]) (by rw [map_pow, pow_mul])
  have h₂ := commute_pow_mul_of_commutator_mem_center (commutator_mem_center hcent hxy) h₁
  obtain ⟨i', hi'⟩ := Nat.dvd_factorial hi hiN
  obtain ⟨k', hk'⟩ := Nat.dvd_factorial hk hkN
  have h₃ : N.factorial * e * (N.factorial * e) = i * e * (k * e) * (i' * k') := by
    calc N.factorial * e * (N.factorial * e) = i * i' * e * (k * k' * e) := by rw [← hi', ← hk']
      _ = i * e * (k * e) * (i' * k') := by ring
  rw [h₃, pow_mul]
  exact h₂.pow_left _

end Mild

end P0109.General
