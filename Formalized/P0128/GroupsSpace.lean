module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Subgroup.Center
public import Formalized.P0128.Functionals
public import Formalized.P0128.GroupsLifting
import Formalized.P0128.Pseudofinite
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# P0128: groups whose `p`-th powers are not commutators with one element

Let `p` be an odd prime. We consider the groups `G` with the following properties
(`P0128.PowerNotInner`). The centre `Z` has `p` elements, all `p`-th powers and all commutators are
in the centre, and there is no element `a` with `x ^ p = [x, a]` for all `x`. For such a group the
quotient `V = G / Z` is a vector space over the field with `p` elements. The commutator gives an
alternating form `B` on `V`, and the `p`-th power gives a linear functional `f`, because `p` is odd.
The form `B` is nondegenerate, because `Z` is the whole centre. The last property says that `f` is
not of the form `B(·, a)`. Together this is the axiom (S) of `Formalized.P0128.Functionals` for `B`
and `f`. The commutator in Mathlib is `[x, y] = x y x⁻¹ y⁻¹`. If all commutators are central, then
this is equal to `x⁻¹ y⁻¹ x y`.

* `P0128.exists_isExtension`: the space of a group with a central elementary abelian subgroup that
  contains all commutators and all `p`-th powers.
* `P0128.PowerNotInner.exists_extension`: the space with the form and the functional.
* `P0128.PowerNotInner.infinite`: all these groups are infinite.
* `P0128.IsExtension.exists_mulEquiv_of_isometric`: finite tuples in two countable groups whose
  images in the spaces are isometric are mapped to each other by an isomorphism of the groups,
  modulo the centres. The isometry extends to an isomorphism of the spaces, and by the lifting lemma
  this isomorphism comes from an isomorphism of the groups.
* `P0128.PowerNotInner.nonempty_mulEquiv`: so any two countable groups with these properties are
  isomorphic.
-/

@[expose] public section

namespace P0128

open Subgroup
open scoped commutatorElement

universe u

/-- **The class of groups that is studied here.** The centre of `G` has `p` elements, the quotient
by the centre is an elementary abelian `p`-group, and there is no `a` in `G` with `x ^ p = [x, a]`
for all `x`. -/
structure PowerNotInner (p : ℕ) (G : Type*) [Group G] : Prop where
  card_center : Nat.card (center G) = p
  pow_mem : ∀ x : G, x ^ p ∈ center G
  commutator_mem : ∀ x y : G, ⁅x, y⁆ ∈ center G
  not_inner : ¬ ∃ a : G, ∀ x : G, x ^ p = ⁅x, a⁆

/-! ### Groups in which commutators are central -/

section ClassTwo

variable {G : Type*} [Group G] (hG : ∀ x y : G, ⁅x, y⁆ ∈ center G)

include hG

/-- The commutator is multiplicative in the first argument, if commutators are central. -/
theorem commutator_mul_left (x y z : G) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, mem_center_iff.1 (hG y z) x, mul_inv_cancel_right,
    ← mem_center_iff.1 (hG y z)]

/-- The commutator is multiplicative in the second argument, if commutators are central. -/
theorem commutator_mul_right (x y z : G) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc, ← mul_assoc y,
    mem_center_iff.1 (hG x z) y, mul_inv_cancel_right]

/-- The power of a product in a group in which commutators are central. -/
theorem mul_pow_choose (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 := by
  set c := ⁅y, x⁆ with hcdef
  have hc (k : ℕ) (g : G) : c ^ k * g = g * c ^ k :=
    (mem_center_iff.1 (pow_mem (hG y x) k) g).symm
  have hc' (g : G) : c * g = g * c := (mem_center_iff.1 (hG y x) g).symm
  have hyx : y * x = x * y * c := by
    rw [← hc', hcdef]
    simp [commutatorElement_def, mul_assoc]
  have h (k : ℕ) : y ^ k * x = x * y ^ k * c ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc y ^ (k + 1) * x = y * (y ^ k * x) := by rw [pow_succ', mul_assoc]
        _ = y * x * y ^ k * c ^ k := by rw [ih]; simp only [mul_assoc]
        _ = x * y * (c * y ^ k) * c ^ k := by rw [hyx]; simp only [mul_assoc]
        _ = x * y ^ (k + 1) * c ^ (k + 1) := by
          rw [hc', pow_succ' y, pow_succ' c]; simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    calc (x * y) ^ (n + 1) = x ^ n * y ^ n * (c ^ n.choose 2 * (x * y)) := by
          rw [pow_succ, ih, mul_assoc]
      _ = x ^ n * (y ^ n * x) * y * c ^ n.choose 2 := by rw [hc]; simp only [mul_assoc]
      _ = x ^ n * x * y ^ n * (c ^ n * y) * c ^ n.choose 2 := by rw [h]; simp only [mul_assoc]
      _ = x ^ (n + 1) * y ^ (n + 1) * c ^ (n + 1).choose 2 := by
        rw [hc, Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add c, pow_succ x, pow_succ y]
        simp only [mul_assoc]

end ClassTwo

/-! ### The space of a group -/

/-- **The space of a group.** Let `p` be an odd prime, and let `ι` be an embedding of a vector space
`C` over the field with `p` elements into the centre of a group `G`, such that the image contains
all commutators and all `p`-th powers. Then `G` is an extension of a space `V` by `C`. The
commutators are given by an alternating bilinear map `b`, and the `p`-th powers by a linear map `q`,
because `p` is odd. -/
theorem exists_isExtension {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type u} [Group G] {C : Type*}
    [AddCommGroup C] [Module (ZMod p) C] {ι : Multiplicative C →* G} (hι : Function.Injective ι)
    (hιc : ∀ z x, Commute (ι z) x) (hcomm : ∀ x y : G, ∃ z, ι z = ⁅x, y⁆)
    (hpow : ∀ x : G, ∃ z, ι z = x ^ p) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (π : G →* Multiplicative V)
      (b : V →ₗ[ZMod p] V →ₗ[ZMod p] C) (q : V →ₗ[ZMod p] C),
      (∀ v, b v v = 0) ∧ IsExtension p π ι (fun u v => b u v) q := by
  have hG (x y : G) : ⁅x, y⁆ ∈ center G := by
    obtain ⟨z, hz⟩ := hcomm x y
    exact hz ▸ mem_center_iff.2 fun g => (hιc z g).eq.symm
  have hz (z) : ι z ^ p = 1 := by
    rw [← map_pow, ← map_one ι]
    exact congrArg (fun c => ι (.ofAdd c)) (ZModModule.char_nsmul_eq_zero p z.toAdd)
  have hmul (x y : G) : (x * y) ^ p = x ^ p * y ^ p := by
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).dvd_choose_self two_ne_zero
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm)
    obtain ⟨z, hz'⟩ := hcomm y x
    rw [mul_pow_choose hG, hk, pow_mul, ← hz', hz, one_pow, mul_one]
  -- the quotient is a vector space
  have : ι.range.Normal := ⟨by
    rintro _ ⟨z, rfl⟩ x
    exact ⟨z, eq_mul_inv_of_mul_eq (hιc z x)⟩⟩
  let mk := QuotientGroup.mk' ι.range
  have hmk (x : G) : mk x = 1 ↔ x ∈ ι.range := QuotientGroup.eq_one_iff x
  let _ : CommGroup (G ⧸ ι.range) :=
    { (inferInstance : Group (G ⧸ ι.range)) with
      mul_comm := fun a a' => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ a'
        rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
        exact (hmk _).2 (hcomm x y) }
  let _ : Module (ZMod p) (Additive (G ⧸ ι.range)) := AddCommGroup.zmodModule fun a => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective _ a.toMul
    exact congrArg Additive.ofMul ((congrArg (· ^ p) hx.symm).trans
      ((map_pow mk x p).symm.trans ((hmk _).2 (hpow x))))
  let v (x : G) : Additive (G ⧸ ι.range) := .ofMul (mk x)
  have hv (u) : ∃ x, v x = u := QuotientGroup.mk'_surjective ι.range u.toMul
  have hvm (x y : G) : v (x * y) = v x + v y := rfl
  -- commutators and powers depend only on the classes
  have hv' {x y : G} (h : v x = v y) : ∃ z, x = y * ι z := by
    obtain ⟨z, hz⟩ := (hmk (y⁻¹ * x)).1 (by
      rw [map_mul, map_inv, show mk x = mk y from h, inv_mul_cancel])
    exact ⟨z, by rw [hz, mul_inv_cancel_left]⟩
  have hcomm' {x x' y y' : G} (h : v x = v x') (h' : v y = v y') : ⁅x, y⁆ = ⁅x', y'⁆ := by
    obtain ⟨z, rfl⟩ := hv' h
    obtain ⟨w, rfl⟩ := hv' h'
    rw [commutator_mul_left hG, commutator_mul_right hG x',
      commutatorElement_eq_one_iff_commute.2 (hιc w x').symm,
      commutatorElement_eq_one_iff_commute.2 (hιc z _), mul_one, mul_one]
  have hpow' {x y : G} (h : v x = v y) : x ^ p = y ^ p := by
    obtain ⟨z, rfl⟩ := hv' h
    rw [hmul, hz, mul_one]
  choose r hr using hv
  choose B hB using fun u w => hcomm (r u) (r w)
  choose f hf using fun u => hpow (r u)
  have hB' (x y : G) : ι (B (v x) (v y)) = ⁅x, y⁆ := (hB _ _).trans (hcomm' (hr _) (hr _))
  have hf' (x : G) : ι (f (v x)) = x ^ p := (hf _).trans (hpow' (hr _))
  have hB₁ (a a' c) : B (a + a') c = B a c * B a' c := hι (by
    rw [map_mul, ← hr a, ← hr a', ← hr c, ← hvm, hB', hB', hB', commutator_mul_left hG])
  have hB₂ (a c c') : B a (c + c') = B a c * B a c' := hι (by
    rw [map_mul, ← hr a, ← hr c, ← hr c', ← hvm, hB', hB', hB', commutator_mul_right hG])
  have hf₁ (a a') : f (a + a') = f a * f a' := hι (by
    rw [map_mul, ← hr a, ← hr a', ← hvm, hf', hf', hf', hmul])
  let b₁ (c) : Additive (G ⧸ ι.range) →+ C := AddMonoidHom.mk' (fun a => (B a c).toAdd) (hB₁ · · c)
  let b₂ (a) : Additive (G ⧸ ι.range) →+ C := AddMonoidHom.mk' (fun c => (B a c).toAdd) (hB₂ a)
  let q : Additive (G ⧸ ι.range) →+ C := AddMonoidHom.mk' (fun a => (f a).toAdd) hf₁
  refine ⟨_, inferInstance, inferInstance, MonoidHom.mk' (fun x => .ofAdd (v x)) fun _ _ => rfl,
    LinearMap.mk₂ (ZMod p) (fun a c => b₂ a c) (fun a a' c => (b₁ c).map_add a a')
      (fun k a c => ZMod.map_smul (b₁ c) k a) (fun a => (b₂ a).map_add)
      fun k a c => ZMod.map_smul (b₂ a) k c, q.toZModLinearMap p, fun a => ?_, fun a => ?_, hι,
    fun x => ?_, hιc, fun x y => (hB' x y).symm, fun x => (hf' x).symm⟩
  · have : B a a = 1 := hι (by rw [← hr a, hB', commutatorElement_self, map_one])
    exact congrArg Multiplicative.toAdd this
  · exact ⟨r a.toAdd, congrArg Multiplicative.ofAdd (hr _)⟩
  · exact hmk x

namespace PowerNotInner

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **The space of a group in the class.** Let `p` be odd. A group with the property
`P0128.PowerNotInner` is an extension of a space `V` with an alternating form `B` and a functional
`f` that satisfy (S). The commutators are given by `B`, and the `p`-th powers by `f`. -/
theorem exists_extension {G : Type u} [Group G] (hp : p ≠ 2) (hG : PowerNotInner p G) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
      (F : MixedForms (ZMod p) (Fin 1) (Fin 1) V) (π : G →* Multiplicative V)
      (ι : Multiplicative (ZMod p) →* G),
      IsExtension p π ι (fun u v => F.B 0 u v) (F.f 0) ∧ F.Separates := by
  let ζ : Multiplicative (ZMod p) ≃* center G :=
    mulEquivOfPrimeCardEq (p := p) (by simp) hG.card_center
  let ι : Multiplicative (ZMod p) →* G := (center G).subtype.comp ζ.toMonoidHom
  have hιs {z : G} (hz : z ∈ center G) : ∃ c, ι c = z := by
    obtain ⟨c, hc⟩ := ζ.surjective ⟨z, hz⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨V, _, _, π, b, q, hb, h⟩ := exists_isExtension hp (ι := ι)
    (Subtype.val_injective.comp ζ.injective) (fun z g => (mem_center_iff.1 (ζ z).2 g).symm)
    (fun x y => hιs (hG.commutator_mem x y)) fun x => hιs (hG.pow_mem x)
  refine ⟨V, _, _, ⟨⟨fun _ => b, fun _ => hb⟩, fun _ => q⟩, π, ι, h, fun a l hal => ?_⟩
  -- the axiom (S)
  by_contra! h₀
  have h₁ (x : V) : b x (a 0) + l 0 * q x = 0 := by
    have := h₀ x
    rwa [Fin.sum_univ_one, Fin.sum_univ_one] at this
  by_cases hl : l 0 = 0
  · -- then `a 0` is the class of a central element
    obtain ⟨y, hy⟩ := h.surjective (.ofAdd (a 0))
    have hy' : y ∈ center G := mem_center_iff.2 fun x => by
      have := h₁ (π x).toAdd
      rw [hl, zero_mul, add_zero] at this
      rw [← commutatorElement_eq_one_iff_mul_comm, h.commutator, hy, toAdd_ofAdd, this, ofAdd_zero,
        map_one]
    have ha : a 0 = 0 :=
      congrArg Multiplicative.toAdd (hy.symm.trans ((h.exact y).2 (hιs hy')))
    refine hal.elim (fun h₁ => h₁ ?_) fun h₁ => h₁ ?_ <;> funext i <;> rw [Subsingleton.elim i 0]
    exacts [ha, hl]
  · -- then the functional is of the form `B(·, a)`
    obtain ⟨y, hy⟩ := h.surjective (.ofAdd (-(l 0)⁻¹ • a 0))
    refine hG.not_inner ⟨y, fun x => ?_⟩
    rw [h.pow, h.commutator, hy, toAdd_ofAdd, map_smul, eq_neg_of_add_eq_zero_left (h₁ _),
      smul_eq_mul, neg_mul_neg, inv_mul_cancel_left₀ hl]

/-- **All groups with these properties are infinite**, because the axiom (S) implies that the space
is infinite. -/
theorem infinite (hp : p ≠ 2) (hG : PowerNotInner p G) : Infinite G := by
  obtain ⟨V, _, _, F, π, ι, h, hF⟩ := hG.exists_extension hp
  have : Infinite (Multiplicative V) := hF.infinite
  exact .of_surjective π h.surjective

end PowerNotInner

/-! ### Homogeneity -/

/-- **Isometric tuples are conjugate modulo the centre.** Let `G` and `H` be countable groups that
are extensions of two spaces with (S), such that the commutators and the `p`-th powers are given by
the forms and the functionals. Let `x` and `y` be finite tuples of elements of `G` and `H` whose
images in the spaces are isometric. Then there is an isomorphism `Φ` of `G` onto `H` such that
`Φ(xᵢ)` and `yᵢ` have the same image for all `i`. -/
theorem IsExtension.exists_mulEquiv_of_isometric {p : ℕ} [Fact p.Prime] {G H : Type} [Group G]
    [Group H] [Countable G] [Countable H] {V W : Type} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] {F : MixedForms (ZMod p) (Fin 1) (Fin 1) V}
    {E : MixedForms (ZMod p) (Fin 1) (Fin 1) W} {π : G →* Multiplicative V}
    {ι : Multiplicative (ZMod p) →* G} {ρ : H →* Multiplicative W}
    {κ : Multiplicative (ZMod p) →* H} (h : IsExtension p π ι (fun u v => F.B 0 u v) (F.f 0))
    (hF : F.Separates) (h' : IsExtension p ρ κ (fun u v => E.B 0 u v) (E.f 0)) (hE : E.Separates)
    {n : ℕ} {x : Fin n → G} {y : Fin n → H}
    (hxy : MixedIsometric F E (fun i => (π (x i)).toAdd) fun i => (ρ (y i)).toAdd) :
    ∃ Φ : G ≃* H, ∀ i, ρ (Φ (x i)) = ρ (y i) := by
  have := hF.infinite
  have := hE.infinite
  have : Countable V := h.surjective.countable
  have : Countable W := h'.surjective.countable
  -- the isometry extends to an isomorphism of the spaces, which can be lifted
  obtain ⟨e, he₁, he₂, he⟩ := hxy.exists_linearEquiv hF hE
  have h₀ (z) : ρ (κ z) = .ofAdd (e (π (ι z)).toAdd) := by
    rw [(h.exact _).2 ⟨z, rfl⟩, (h'.exact _).2 ⟨z, rfl⟩, toAdd_one, map_zero, ofAdd_zero]
  obtain ⟨Φ, hΦ, -⟩ := h.exists_mulEquiv_of_addEquiv h' e.toAddEquiv (he₁ 0) (he₂ 0) h₀
    (fun z hz => by rw [h.injective (hz.trans ι.map_one.symm), map_one]) fun z => ⟨z, rfl, rfl⟩
  exact ⟨Φ, fun i => (hΦ _).trans (congrArg Multiplicative.ofAdd (he i))⟩

/-- **Any two countable groups with the property `P0128.PowerNotInner` are isomorphic.** -/
theorem PowerNotInner.nonempty_mulEquiv {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]
    [Countable G] [Countable H] (hp : p ≠ 2) (hG : PowerNotInner p G) (hH : PowerNotInner p H) :
    Nonempty (G ≃* H) := by
  obtain ⟨V, _, _, F, π, ι, h, hF⟩ := hG.exists_extension hp
  obtain ⟨W, _, _, E, ρ, κ, h', hE⟩ := hH.exists_extension hp
  obtain ⟨Φ, -⟩ := h.exists_mulEquiv_of_isometric hF h' hE (x := Fin.elim0) (y := Fin.elim0)
    ⟨⟨by simp, fun _ i => i.elim0⟩, fun _ i => i.elim0⟩
  exact ⟨Φ⟩

end P0128
