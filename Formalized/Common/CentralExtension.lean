module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.GroupTheory.GroupExtension.Pullback
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.GroupExtension.Commutator

/-!
# Central extensions in which commuting elements have commuting lifts

Let `1 → A → E → G → 1` be a central extension of abstract groups, that is, an extension
`S : GroupExtension A E G` with `S.inl.range ≤ Subgroup.center E`. The kernel `A` may be infinite.
This file contains some general facts about the question whether such an extension splits, and a
reduction of more general extensions to central ones.

* `GroupExtension.HasCommutingLifts S`: two elements of `E` commute as soon as their images in `G`
  commute. For a central extension this means that any two commuting elements of `G` have commuting
  lifts (`GroupExtension.hasCommutingLifts_iff_exists`). A central extension that splits has this
  property (`GroupExtension.Splitting.hasCommutingLifts`). In such an extension, two conjugate
  elements of `E` with the same image in `G` are equal
  (`GroupExtension.HasCommutingLifts.eq_of_isConj`).
* `GroupExtension.commutatorElement_congr`: in a central extension, the commutator of two elements
  of `E` depends only on their images in `G`.
* `GroupExtension.commute_of_forall_monoidHom_eq_one`: a way to show that two elements commute, if
  the image of one of them lies in a group that has only trivial homomorphisms to the kernel `A`.
  For example, a divisible group has only trivial homomorphisms to a finite group
  (`MonoidHom.eq_one_of_forall_exists_pow_eq`).
* `GroupExtension.prodLift`: if a homomorphism `q : K → G` has a lift `ℓ : K → E`, then
  `(a, x) ↦ a ℓ(x)` is a homomorphism from `A × K` to `E`. If `q` is surjective, then so is this
  homomorphism, and hence `E` is a quotient of `A × K`. If `ℓ` is a section, then `E` is isomorphic
  to `A × G` (`GroupExtension.exists_mulEquiv_prod`).
* `GroupExtension.HasCentralizingLifts S`: every element of `G` has a lift that commutes with all
  elements of the kernel `A`. This is so if `A` is finite and `G` has no proper normal subgroup of
  finite index (`GroupExtension.hasCentralizingLifts_of_finite`). In this situation, the question
  whether the extension splits reduces to the central extension of `G` by the centre of `A` whose
  middle group is the centralizer of `A` in `E` (`GroupExtension.centralizerExtension`).
* `GroupExtension.nonempty_splitting_of_mulEquiv`: the question whether an extension splits is
  compatible with isomorphisms of the quotient `G`.
-/

@[expose] public section

/-- If every element of `D` is an `n`-th power and `a ^ n = 1` for all `a` in `A`, then every
homomorphism from `D` to `A` is trivial. -/
theorem MonoidHom.eq_one_of_forall_exists_pow_eq {D A : Type*} [Monoid D] [Monoid A] {n : ℕ}
    (hD : ∀ d : D, ∃ c : D, c ^ n = d) (hA : ∀ a : A, a ^ n = 1) (χ : D →* A) : χ = 1 := by
  ext d
  obtain ⟨c, rfl⟩ := hD d
  rw [map_pow, hA, MonoidHom.one_apply]

/-- If every element of `D` is a square and every element of `A` has order a power of two, with a
common bound, then every homomorphism from `D` to `A` is trivial. -/
theorem MonoidHom.eq_one_of_forall_exists_sq_eq {D A : Type*} [Monoid D] [Monoid A] {k : ℕ}
    (hD : ∀ d : D, ∃ c : D, c ^ 2 = d) (hA : ∀ a : A, a ^ 2 ^ k = 1) (χ : D →* A) : χ = 1 := by
  refine χ.eq_one_of_forall_exists_pow_eq (fun d => ?_) hA
  clear hA
  induction k generalizing d with
  | zero => exact ⟨d, by simp⟩
  | succ k ih =>
    obtain ⟨c, rfl⟩ := hD d
    obtain ⟨b, rfl⟩ := ih c
    exact ⟨b, by rw [pow_succ, pow_mul]⟩

/-- If `D` is divisible and `A` has no nontrivial divisible subgroup, then every homomorphism from
`D` to `A` is trivial. -/
theorem MonoidHom.eq_one_of_forall_divisible_subgroup {D A : Type*} [Group D] [Group A]
    (hD : ∀ n : ℕ, n ≠ 0 → ∀ d : D, ∃ c : D, c ^ n = d)
    (hA : ∀ B : Subgroup A, (∀ n : ℕ, n ≠ 0 → ∀ b ∈ B, ∃ c ∈ B, c ^ n = b) → B = ⊥)
    (χ : D →* A) : χ = 1 := by
  rw [← MonoidHom.range_eq_bot_iff]
  refine hA _ ?_
  rintro n hn _ ⟨d, rfl⟩
  obtain ⟨c, rfl⟩ := hD n hn d
  exact ⟨χ c, ⟨c, rfl⟩, (map_pow χ c n).symm⟩

/-- If for every `n ≠ 0` every element of `G` is an `n`-th power, then `G` is its only normal
subgroup of finite index. -/
theorem Subgroup.eq_top_of_forall_exists_pow_eq {G : Type*} [Group G]
    (hG : ∀ n : ℕ, n ≠ 0 → ∀ g : G, ∃ h : G, h ^ n = g) (H : Subgroup G) (hN : H.Normal)
    (hF : H.FiniteIndex) : H = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨h, rfl⟩ := hG H.index hF.index_ne_zero g
  exact H.pow_index_mem h

namespace GroupExtension

variable {A E G : Type*} [Group A] [Group E] [Group G] {S : GroupExtension A E G}

open scoped commutatorElement

/-! ### Commuting lifts -/

/-- In a central extension, the elements of the kernel `A` commute with all elements of `E`. -/
theorem commute_inl (hS : S.inl.range ≤ Subgroup.center E) (e : E) (a : A) : Commute e (S.inl a) :=
  Subgroup.mem_center_iff.1 (hS ⟨a, rfl⟩) e

/-- In a central extension, the commutator of two elements of `E` depends only on their images in
`G`. -/
theorem commutatorElement_congr (hS : S.inl.range ≤ Subgroup.center E) {e e' f f' : E}
    (he : S.rightHom e = S.rightHom e') (hf : S.rightHom f = S.rightHom f') :
    ⁅e, f⁆ = ⁅e', f'⁆ :=
  MonoidHom.commutatorElement_eq_of_ker_le_center (S.range_inl_eq_ker_rightHom ▸ hS) he hf

/-- In a central extension, whether two elements of `E` commute depends only on their images. -/
theorem commute_congr (hS : S.inl.range ≤ Subgroup.center E) {e e' f f' : E}
    (he : S.rightHom e = S.rightHom e') (hf : S.rightHom f = S.rightHom f') (h : Commute e f) :
    Commute e' f' := by
  rw [← commutatorElement_eq_one_iff_commute] at h ⊢
  rw [← commutatorElement_congr hS he hf, h]

/-- Two elements of the middle group `E` commute as soon as their images in `G` commute. This
implies that the extension is central. -/
def HasCommutingLifts (S : GroupExtension A E G) : Prop :=
  ∀ e f : E, Commute (S.rightHom e) (S.rightHom f) → Commute e f

/-- If commuting elements have commuting lifts, then the extension is central. -/
theorem HasCommutingLifts.range_inl_le_center (hS : S.HasCommutingLifts) :
    S.inl.range ≤ Subgroup.center E := by
  rintro _ ⟨a, rfl⟩
  exact Subgroup.mem_center_iff.2 fun e => (hS e (S.inl a) (by simp)).eq

/-- A central extension has commuting lifts if and only if any two commuting elements of `G` have
two lifts that commute. -/
theorem hasCommutingLifts_iff_exists (hS : S.inl.range ≤ Subgroup.center E) :
    S.HasCommutingLifts ↔ ∀ x y : G, Commute x y →
      ∃ e f : E, S.rightHom e = x ∧ S.rightHom f = y ∧ Commute e f := by
  constructor
  · intro h x y hxy
    obtain ⟨e, rfl⟩ := S.rightHom_surjective x
    obtain ⟨f, rfl⟩ := S.rightHom_surjective y
    exact ⟨e, f, rfl, rfl, h e f hxy⟩
  · intro h e f hef
    obtain ⟨e', f', he, hf, h'⟩ := h _ _ hef
    exact commute_congr hS he hf h'

/-- If a central extension splits, then commuting elements have commuting lifts. -/
theorem Splitting.hasCommutingLifts (s : S.Splitting) (hS : S.inl.range ≤ Subgroup.center E) :
    S.HasCommutingLifts :=
  (hasCommutingLifts_iff_exists hS).2 fun x y h =>
    ⟨s x, s y, s.rightHom_splitting x, s.rightHom_splitting y, h.map s.toMonoidHom⟩

/-- Suppose that commuting elements have commuting lifts. Then two conjugate elements of `E` with
the same image in `G` are equal. -/
theorem HasCommutingLifts.eq_of_isConj (hS : S.HasCommutingLifts) {e f : E}
    (h : _root_.IsConj e f) (hef : S.rightHom e = S.rightHom f) : e = f := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  have h1 : Commute g e := by
    apply hS
    rw [map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq] at hef
    exact hef.symm
  rw [h1.eq, mul_inv_cancel_right]

/-- The property that commuting elements have commuting lifts passes to pullbacks. -/
theorem HasCommutingLifts.pullback (hS : S.HasCommutingLifts) {G' : Type*} [Group G']
    (q : G' →* G) : (S.pullback q).HasCommutingLifts := by
  rintro ⟨⟨x, e⟩, he⟩ ⟨⟨y, f⟩, hf⟩ h
  rw [pullback_rightHom_apply, pullback_rightHom_apply] at h
  rw [mem_pullbackSubgroup] at he hf
  have h1 : Commute e f := hS e f (by rw [← he, ← hf]; exact h.map q)
  exact Subtype.ext (Prod.ext h.eq h1.eq)

/-! ### Kernels without homomorphisms from a given group -/

/-- Let `e` and `f` be elements of a central extension of `G` by `A`. Suppose that the image of `e`
is in the image of a homomorphism `φ : D → G`, that all values of `φ` commute with the image of
`f`, and that `D` has only trivial homomorphisms to `A`. Then `e` and `f` commute.

Indeed, the commutator of `f` with a lift of `φ(d)` depends only on `d`, and it defines a
homomorphism from `D` to `A`. -/
theorem commute_of_forall_monoidHom_eq_one (hS : S.inl.range ≤ Subgroup.center E) {D : Type*}
    [Group D] (hD : ∀ χ : D →* A, χ = 1) (φ : D →* G) {e f : E} {d : D}
    (hd : φ d = S.rightHom e) (hφ : ∀ d, Commute (φ d) (S.rightHom f)) : Commute e f := by
  let χ : D →* A := MonoidHom.mk' (fun d => S.liftCommutator (hφ d)) fun c d => by
    rw [← liftCommutator_mul_left S hS (hφ c) (hφ d)]
    simp only [map_mul]
  have h : S.liftCommutator (hφ d) = 1 := DFunLike.congr_fun (hD χ) d
  exact (S.liftCommutator_eq_one_iff_commute hS (hφ d) hd.symm rfl).1 h

/-! ### Extensions of a quotient -/

section Lift

variable {K : Type*} [Group K]

/-- Let `S` be an extension of `G` by `A`, and let `ℓ : K → E` be a homomorphism whose values
commute with the elements of `A`. Then `(a, x) ↦ a ℓ(x)` is a homomorphism from `A × K` to `E`. -/
def prodLift (ℓ : K →* E) (hℓ : ∀ x a, Commute (ℓ x) (S.inl a)) : A × K →* E :=
  S.inl.noncommCoprod ℓ fun a x => (hℓ x a).symm

variable (ℓ : K →* E) (hℓ : ∀ x a, Commute (ℓ x) (S.inl a))

@[simp]
theorem prodLift_apply (p : A × K) : prodLift ℓ hℓ p = S.inl p.1 * ℓ p.2 := rfl

/-- The homomorphism `(a, x) ↦ a ℓ(x)` lies over the homomorphism `K → G` that is induced by
`ℓ`. -/
theorem rightHom_prodLift (p : A × K) : S.rightHom (prodLift ℓ hℓ p) = S.rightHom (ℓ p.2) := by
  simp

/-- If the homomorphism `K → G` that is induced by `ℓ` is surjective, then every element of `E` is
of the form `a ℓ(x)`. -/
theorem prodLift_surjective (h : Function.Surjective (S.rightHom.comp ℓ)) :
    Function.Surjective (prodLift ℓ hℓ) := by
  intro e
  obtain ⟨x, hx⟩ := h (S.rightHom e)
  obtain ⟨a, ha⟩ : e * (ℓ x)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, ← hx,
      MonoidHom.comp_apply, mul_inv_cancel]
  exact ⟨(a, x), by rw [prodLift_apply, ha, inv_mul_cancel_right]⟩

end Lift

/-- If an extension of `G` by `A` has a splitting whose values commute with the elements of `A`,
then it is equivalent to the direct product `A × G`. -/
theorem exists_mulEquiv_prod (s : S.Splitting) (hs : ∀ (g : G) (a : A), Commute (s g) (S.inl a)) :
    ∃ e : A × G ≃* E, (∀ a, e (a, 1) = S.inl a) ∧ ∀ p, S.rightHom (e p) = p.2 := by
  have h : ∀ p, S.rightHom (prodLift s.toMonoidHom hs p) = p.2 := fun p =>
    (rightHom_prodLift _ _ p).trans (s.rightHom_splitting p.2)
  refine ⟨MulEquiv.ofBijective (prodLift s.toMonoidHom hs) ⟨?_, ?_⟩, fun a => ?_, h⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨a, g⟩ hp
    obtain rfl : g = 1 := by simpa [hp] using (h (a, g)).symm
    refine Prod.ext (S.inl_injective ?_) rfl
    simpa using hp
  · exact prodLift_surjective _ _ fun g => ⟨g, s.rightHom_splitting g⟩
  · exact (congrArg (S.inl a * ·) (map_one s)).trans (mul_one _)

/-! ### Kernels that are not central -/

/-- Every element of `G` has a lift to `E` that commutes with all elements of the kernel `A`. -/
def HasCentralizingLifts (S : GroupExtension A E G) : Prop :=
  ∀ g : G, ∃ e : E, S.rightHom e = g ∧ ∀ a : A, Commute e (S.inl a)

/-- In a central extension, every lift commutes with the elements of the kernel. -/
theorem hasCentralizingLifts_of_range_inl_le_center (hS : S.inl.range ≤ Subgroup.center E) :
    S.HasCentralizingLifts := by
  intro g
  obtain ⟨e, he⟩ := S.rightHom_surjective g
  exact ⟨e, he, commute_inl hS e⟩

/-- Suppose that the kernel is commutative and that every element of `G` has a lift that commutes
with the elements of the kernel. Then the extension is central. -/
theorem HasCentralizingLifts.range_inl_le_center (hS : S.HasCentralizingLifts)
    (hA : ∀ a b : A, Commute a b) : S.inl.range ≤ Subgroup.center E := by
  rintro _ ⟨a, rfl⟩
  refine Subgroup.mem_center_iff.2 fun f => ?_
  obtain ⟨e, he, h⟩ := hS (S.rightHom f)
  obtain ⟨b, hb⟩ : f * e⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [← inv_mul_cancel_right f e, ← hb]
  exact (((hA b a).map S.inl).mul_left (h a)).eq

/-- Let `A` be a finite group, and suppose that `G` is its only normal subgroup of finite index. In
every extension of `G` by `A`, every element of `G` has a lift that commutes with all elements of
`A`. The reason is that `E` acts on the finite group `A` by conjugation, so that the centralizer of
`A` has finite index in `E`. -/
theorem hasCentralizingLifts_of_finite [Finite A]
    (hG : ∀ H : Subgroup G, H.Normal → H.FiniteIndex → H = ⊤) (S : GroupExtension A E G) :
    S.HasCentralizingLifts := by
  intro g
  have h : S.conjAct.ker.map S.rightHom = ⊤ := hG _
    (Subgroup.Normal.map inferInstance _ S.rightHom_surjective)
    (Subgroup.FiniteIndex.map_of_surjective _ S.rightHom_surjective)
  obtain ⟨e, he, rfl⟩ := (Subgroup.eq_top_iff' _).1 h g
  refine ⟨e, rfl, fun a => ?_⟩
  have h1 := S.inl_conjAct_comm (e := e) (n := a)
  rw [MonoidHom.mem_ker.1 he, MulAut.one_apply, eq_mul_inv_iff_mul_eq] at h1
  exact h1.symm

/-- If every element of `G` has a lift that commutes with the elements of the kernel `A`, then the
centralizer of `A` in `E` is a central extension of `G` by the centre of `A`. -/
def centralizerExtension (S : GroupExtension A E G) (hS : S.HasCentralizingLifts) :
    GroupExtension (Subgroup.center A) (Subgroup.centralizer (S.inl.range : Set E)) G where
  inl := (S.inl.comp (Subgroup.center A).subtype).codRestrict _ fun a => by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    change S.inl b * S.inl a = S.inl a * S.inl b
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 a.2 b]
  rightHom := S.rightHom.comp (Subgroup.subtype _)
  inl_injective a b h := Subtype.ext (S.inl_injective (congrArg Subtype.val h))
  range_inl_eq_ker_rightHom := by
    ext e
    constructor
    · rintro ⟨a, rfl⟩
      exact S.rightHom_inl a
    · intro h
      obtain ⟨a, ha⟩ : (e : E) ∈ S.inl.range := S.range_inl_eq_ker_rightHom.ge h
      refine ⟨⟨a, Subgroup.mem_center_iff.2 fun b => S.inl_injective ?_⟩, Subtype.ext ha⟩
      rw [map_mul, map_mul, ha]
      exact Subgroup.mem_centralizer_iff.1 e.2 _ ⟨b, rfl⟩
  rightHom_surjective g := by
    obtain ⟨e, he, h⟩ := hS g
    refine ⟨⟨e, Subgroup.mem_centralizer_iff.2 ?_⟩, he⟩
    rintro _ ⟨a, rfl⟩
    exact (h a).symm.eq

theorem range_inl_centralizerExtension_le_center (hS : S.HasCentralizingLifts) :
    (S.centralizerExtension hS).inl.range ≤ Subgroup.center _ := by
  rintro _ ⟨a, rfl⟩
  refine Subgroup.mem_center_iff.2 fun e => Subtype.ext ?_
  exact (Subgroup.mem_centralizer_iff.1 e.2 (S.inl a) ⟨a, rfl⟩).symm

/-- A homomorphism `q : K → G` that lifts to the centralizer of the kernel `A` has a lift to `E`
whose values commute with the elements of `A`. -/
theorem exists_lift_of_centralizerExtension {K : Type*} [Group K] (hS : S.HasCentralizingLifts)
    {q : K →* G} (h : ∃ ℓ, (S.centralizerExtension hS).rightHom.comp ℓ = q) :
    ∃ ℓ : K →* E, S.rightHom.comp ℓ = q ∧ ∀ x a, Commute (ℓ x) (S.inl a) := by
  obtain ⟨ℓ, rfl⟩ := h
  exact ⟨(Subgroup.subtype _).comp ℓ, rfl, fun x a =>
    (Subgroup.mem_centralizer_iff.1 (ℓ x).2 (S.inl a) ⟨a, rfl⟩).symm⟩

/-- If the central extension of `G` by the centre of `A` splits, then the given extension has a
splitting whose values commute with the elements of `A`. -/
theorem exists_splitting_of_centralizerExtension (hS : S.HasCentralizingLifts)
    (h : Nonempty (S.centralizerExtension hS).Splitting) :
    ∃ s : S.Splitting, ∀ (g : G) (a : A), Commute (s g) (S.inl a) := by
  obtain ⟨s⟩ := h
  obtain ⟨ℓ, hℓ, h⟩ := exists_lift_of_centralizerExtension hS (q := MonoidHom.id G)
    ⟨s.toMonoidHom, MonoidHom.ext s.rightHom_splitting⟩
  exact ⟨{ ℓ with rightInverse_rightHom := DFunLike.congr_fun hℓ }, h⟩

/-! ### Isomorphic quotients -/

/-- Let `S` be an extension of `G`, and let `S'` be the extension of `G'` with the same middle group
that is given by an isomorphism from `G` onto `G'`. If `S'` splits, then `S` splits. -/
theorem nonempty_splitting_of_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G')
    (h : Nonempty (S.relabelQuotient e).Splitting) : Nonempty S.Splitting := by
  obtain ⟨s⟩ := h
  refine ⟨{ s.toMonoidHom.comp e.toMonoidHom with
    rightInverse_rightHom := fun g => e.injective ?_ }⟩
  have h := s.rightHom_splitting (e g)
  rwa [relabelQuotient_rightHom] at h

end GroupExtension
