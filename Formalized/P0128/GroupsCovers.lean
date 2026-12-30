module

public import TauCeti.ModelTheory.Algebra.Group.Basic
public import Formalized.P0128.Covers
public import Formalized.P0128.GroupsLifting
public import Mathlib.Algebra.Field.ZMod
import Formalized.Common.GroupFormula
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# P0128: groups as finite covers of their spaces

Let `p` be an odd prime. As in `Formalized.P0128.GroupsLifting` we consider extensions `G` of `V` by
`C`, where `V` and `C` are vector spaces over the field with `p` elements. Let `V` be infinite, with
finitely many alternating forms, at least one, and finitely many linear functionals that satisfy
(S). For vectors `u` and `v` let `B(u, v)` be the family of the values of the forms, and let `f(v)`
be the family of the values of the functionals. Suppose that the commutator of two elements of `G`
over `u` and `v` is `b(B(u, v))`, where `b` is an injective homomorphism to `C`, and that the `p`-th
power of an element over `v` is `Q(f(v))`, where `Q` is a map to `C`. This file shows that `G` is
then a finite cover of `V` in the sense of `Formalized.P0128.Covers`, if `C` is finite.

For this we need labels for the elements of `G`. Let `A` be an abelian group that contains `C`. Let
`ρ` be a homomorphism from `A` onto the group of all functions from the set `J` of the functionals
to the field, such that `C` is the kernel of `ρ`, and such that `p a = Q(ρ(a))` for all `a` in `A`
(`P0128.IsLabelGroup`). For example, `A = C` if there are no functionals, and `A = ℤ/p²` if
`C = ℤ/p`, if there is one functional, and if `Q` is the identity. Then `G` is isomorphic to the
group of all pairs `(v, a)` in `V × A` with `ρ(a) = f(v)`, with the product
`(v, a) (w, a') = (v + w, a + a' + b(B(v, w)) / 2)`. This follows from the lifting lemma. The label
of the pair `(v, a)` is `a`.

* `P0128.IsExtension.exists_isGroupCover`: every extension of this kind has such a description.
* `P0128.IsGroupCover.sameAtomic`: if the images of two finite tuples in the spaces are isometric
  and if the labels are the same, then the tuples satisfy the same equations.
* `P0128.IsGroupCover.mem_center_iff`: the centre of the group is the kernel of `π`, by (S). So a
  linear equation between the images of a tuple says that a certain word in the entries of the
  tuple is central. This is a formula in the language of groups.
* `P0128.IsLabelGroup.exists_isCoverTheory`: so a theory of groups of this kind is a theory of
  covers.
-/

@[expose] public section

namespace P0128

open Subgroup FirstOrder
open scoped commutatorElement

/-! ### Groups that are covers of their spaces -/

/-- Let `ρ` be a homomorphism from the abelian group `A` to the group of functions on `J`, and let
`β` be a homomorphism from the group of functions on `I` to `A`. The property says that the
multiplication of the group `G` is given by the cover `c` and by `ρ` and `β`, in the following
sense.

1. The space is infinite and satisfies (S).
2. The map `π` is a homomorphism to the additive group of the space, and the label of a product
   `x y` is `lab(x) + lab(y) + β(B(π(x), π(y)))`. Here `B(u, v)` is the family of the values of the
   forms at `u` and `v`.
3. The map `x ↦ (π(x), lab(x))` is a bijection from `G` to the set of all pairs `(v, a)` with
   `ρ(a) = f(v)`. Here `f(v)` is the family of the values of the functionals at `v`. -/
structure IsGroupCover {p : ℕ} [Fact p.Prime] {I J A : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] (ρ : A →+ J → ZMod p) (β : (I → ZMod p) →+ A) {G : Type} [Group G]
    (c : Cover (ZMod p) I J A G) : Prop where
  separates : c.F.Separates
  infinite : Infinite c.V
  π_mul : ∀ x y, c.π (x * y) = c.π x + c.π y
  lab_mul : ∀ x y, c.lab (x * y) = c.lab x + c.lab y + β fun i => c.F.B i (c.π x) (c.π y)
  injective : ∀ x y, c.π x = c.π y → c.lab x = c.lab y → x = y
  exists_iff : ∀ v a, (∃ x, c.π x = v ∧ c.lab x = a) ↔ ρ a = fun j => c.F.f j v

namespace IsGroupCover

variable {p : ℕ} [Fact p.Prime] {I J A : Type} [Fintype I] [Fintype J] [AddCommGroup A]
  {ρ : A →+ J → ZMod p} {β : (I → ZMod p) →+ A} {G H : Type} [Group G] [Group H]
  {c : Cover (ZMod p) I J A G} {d : Cover (ZMod p) I J A H}

theorem π_one (h : IsGroupCover ρ β c) : c.π 1 = 0 := by
  have := h.π_mul 1 1
  rwa [mul_one, left_eq_add] at this

theorem lab_one (h : IsGroupCover ρ β c) : c.lab 1 = 0 := by
  have := h.lab_mul 1 1
  rw [mul_one, h.π_one] at this
  have h₀ : (fun i => c.F.B i (0 : c.V) 0) = 0 := funext fun i => by simp
  rwa [h₀, map_zero, add_zero, left_eq_add] at this

theorem π_inv (h : IsGroupCover ρ β c) (x : G) : c.π x⁻¹ = -c.π x := by
  have := h.π_mul x⁻¹ x
  rw [inv_mul_cancel, h.π_one] at this
  exact (neg_eq_of_add_eq_zero_left this.symm).symm

theorem lab_inv (h : IsGroupCover ρ β c) (x : G) : c.lab x⁻¹ = -c.lab x := by
  have := h.lab_mul x⁻¹ x
  have h₀ : (fun i => c.F.B i (c.π x⁻¹) (c.π x)) = 0 :=
    funext fun i => by simp [h.π_inv, c.F.alt i (c.π x)]
  rw [inv_mul_cancel, h.lab_one, h₀, map_zero, add_zero] at this
  exact (neg_eq_of_add_eq_zero_left this.symm).symm

/-- The map `π` as a homomorphism of groups. -/
def hom (h : IsGroupCover ρ β c) : G →* Multiplicative c.V where
  toFun x := .ofAdd (c.π x)
  map_one' := congrArg _ h.π_one
  map_mul' x y := congrArg _ (h.π_mul x y)

/-- If `ρ` is surjective, then so is `π`. -/
theorem surjective (h : IsGroupCover ρ β c) (hρ : Function.Surjective ρ) :
    Function.Surjective c.π := fun v => by
  obtain ⟨a, ha⟩ := hρ fun j => c.F.f j v
  obtain ⟨x, hx, -⟩ := (h.exists_iff v a).2 ha
  exact ⟨x, hx⟩

/-- If `p` is odd, `ρ` is surjective and `β` is injective, and if there is at least one form, then
the centre of the group is the kernel of `π`, by the axiom (S). -/
theorem mem_center_iff (h : IsGroupCover ρ β c) (hp : p ≠ 2) (hρ : Function.Surjective ρ)
    (hβ : Function.Injective β) [Nonempty I] {x : G} : x ∈ center G ↔ c.π x = 0 := by
  classical
  refine ⟨fun hx => ?_, fun hx => Subgroup.mem_center_iff.2 fun y => ?_⟩
  · by_contra hx'
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨v, hv⟩ := h.separates (Pi.single i (c.π x) : I → c.V) 0
      (.inl fun h₀ => hx' (by simpa using congrFun h₀ i))
    obtain ⟨y, rfl⟩ := h.surjective hρ v
    have h₁ : (fun i => c.F.B i (c.π y) (c.π x)) = fun i => c.F.B i (c.π x) (c.π y) := by
      have h₂ := congrArg c.lab (Subgroup.mem_center_iff.1 hx y)
      rw [h.lab_mul, h.lab_mul, add_comm (c.lab x), add_right_inj] at h₂
      exact hβ h₂
    -- so the value of the form at the two vectors is its own negative
    have h₂ : c.F.B i (c.π y) (c.π x) = 0 := by
      have h₃ := (congrFun h₁ i).trans (c.F.swap i (c.π y) (c.π x))
      have h₄ : (2 : ZMod p) * c.F.B i (c.π y) (c.π x) = 0 := by linear_combination h₃
      refine (mul_eq_zero.1 h₄).resolve_left fun h₂ => hp ?_
      exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h₂))
    refine hv ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
      fun hi => (hi (Finset.mem_univ i)).elim]
    simpa using h₂
  · refine h.injective _ _ ?_ ?_
    · rw [h.π_mul, h.π_mul, add_comm]
    · rw [h.lab_mul, h.lab_mul, hx, add_comm (c.lab y)]
      simp

/-! ### Formulas -/

section Formulas

open Language

attribute [local instance] TauCeti.Group.structureOfGroup

private theorem realize_one {ι : Type} (x : ι → G) (ts : Fin 0 → Language.group.Term ι) :
    (Term.func TauCeti.groupFunc.one ts : Language.group.Term ι).realize x = 1 :=
  TauCeti.Group.funMap_one _

private theorem realize_inv {ι : Type} (x : ι → G) (ts : Fin 1 → Language.group.Term ι) :
    (Term.func TauCeti.groupFunc.inv ts : Language.group.Term ι).realize x =
      ((ts 0).realize x)⁻¹ :=
  TauCeti.Group.funMap_inv _

private theorem realize_mul {ι : Type} (x : ι → G) (ts : Fin 2 → Language.group.Term ι) :
    (Term.func TauCeti.groupFunc.mul ts : Language.group.Term ι).realize x =
      (ts 0).realize x * (ts 1).realize x :=
  TauCeti.Group.funMap_mul _

variable {ι : Type} [Fintype ι] {x : ι → G} {y : ι → H}

/-- The values of a term at two tuples `x` and `y`, if the images of the tuples are isometric and
the labels are the same: the images of the values are linear combinations of the images of the
tuples with the same coefficients, and the labels of the values are the same. -/
private theorem exists_realize_term (h : IsGroupCover ρ β c) (h' : IsGroupCover ρ β d)
    (hxy : MixedIsometric c.F d.F (c.π ∘ x) (d.π ∘ y)) (hl : c.lab ∘ x = d.lab ∘ y)
    (t : Language.group.Term ι) : ∃ s : ι → ZMod p, c.π (t.realize x) = ∑ i, s i • c.π (x i) ∧
      d.π (t.realize y) = ∑ i, s i • d.π (y i) ∧ c.lab (t.realize x) = d.lab (t.realize y) := by
  classical
  induction t with
  | var i => exact ⟨Pi.single i 1, by simp [Pi.single_apply], by simp [Pi.single_apply],
      congrFun hl i⟩
  | func f ts ih =>
    cases f with
    | one =>
      rw [realize_one, realize_one]
      exact ⟨0, by simpa using h.π_one, by simpa using h'.π_one, h.lab_one.trans h'.lab_one.symm⟩
    | inv =>
      obtain ⟨s, hs, hs', hs''⟩ := ih 0
      rw [realize_inv, realize_inv]
      refine ⟨-s, (h.π_inv _).trans ?_, (h'.π_inv _).trans ?_, (h.lab_inv _).trans
        ((congrArg _ hs'').trans (h'.lab_inv _).symm)⟩
      · simp [hs]
      · simp [hs']
    | mul =>
      obtain ⟨s, hs, hs', hs''⟩ := ih 0
      obtain ⟨t, ht, ht', ht''⟩ := ih 1
      rw [realize_mul, realize_mul]
      refine ⟨s + t, (h.π_mul _ _).trans ?_, (h'.π_mul _ _).trans ?_, (h.lab_mul _ _).trans
        (Eq.trans ?_ (h'.lab_mul _ _).symm)⟩
      · simp [hs, ht, add_smul, Finset.sum_add_distrib]
      · simp [hs', ht', add_smul, Finset.sum_add_distrib]
      · have h₁ (i : I) : c.F.B i (∑ k, s k • c.π (x k)) (∑ k, t k • c.π (x k)) =
            d.F.B i (∑ k, s k • d.π (y k)) (∑ k, t k • d.π (y k)) :=
          hxy.toIsometric.form_sum i s t
        rw [hs'', ht'', hs, ht, hs', ht', funext h₁]

/-- If the images of two finite tuples are isometric and if the labels are the same, then the tuples
satisfy the same atomic formulas. -/
theorem sameAtomic (h : IsGroupCover ρ β c) (h' : IsGroupCover ρ β d)
    (hxy : MixedIsometric c.F d.F (c.π ∘ x) (d.π ∘ y)) (hl : c.lab ∘ x = d.lab ∘ y) :
    SameAtomic Language.group x y := by
  refine ⟨fun s t => ?_, fun R _ => isEmptyElim R⟩
  obtain ⟨a, ha, ha', ha''⟩ := h.exists_realize_term h' hxy hl s
  obtain ⟨b, hb, hb', hb''⟩ := h.exists_realize_term h' hxy hl t
  constructor
  · intro hst
    refine h'.injective _ _ ?_ (by rw [← ha'', ← hb'', hst])
    rw [ha', hb']
    exact (hxy.sum_eq_sum_iff a b).1 (by simpa [← ha, ← hb] using congrArg c.π hst)
  · intro hst
    refine h.injective _ _ ?_ (by rw [ha'', hb'', hst])
    rw [ha, hb]
    exact (hxy.sum_eq_sum_iff a b).2 (by simpa [← ha', ← hb'] using congrArg d.π hst)

/-- **Theories of groups that are covers.** Let `T` be a theory in the language of groups such that
every model of `T` is a group whose multiplication is given by a cover, with fixed homomorphisms `ρ`
and `β`. Suppose that `p` is odd, that `ρ` is surjective, that `β` is injective, and that there is
at least one form. Then `T` is a theory of covers in the sense of `P0128.IsCoverTheory`. -/
theorem isCoverTheory [Nonempty I] (hp : p ≠ 2) (hρ : Function.Surjective ρ)
    (hβ : Function.Injective β) {T : Language.group.Theory}
    (hT : ∀ (N : Type) [σ : Language.group.Structure N], N ⊨ T →
      ∃ (_ : Group N) (c : Cover (ZMod p) I J A N),
        TauCeti.Group.structureOfGroup N = σ ∧ IsGroupCover ρ β c) :
    IsCoverTheory T fun N σ c =>
      ∃ _ : Group N, TauCeti.Group.structureOfGroup N = σ ∧ IsGroupCover ρ β c where
  exists_cover N σ _ hN := by
    obtain ⟨g, c, h⟩ := hT N hN
    exact ⟨c, g, h⟩
  separates := fun ⟨_, _, h⟩ => h.separates
  infinite := fun ⟨_, _, h⟩ => h.infinite
  surjective := fun ⟨_, _, h⟩ => h.surjective hρ
  injective := fun ⟨_, _, h⟩ => h.injective
  exists_lift := by
    rintro N N' _ _ c d ⟨_, _, h⟩ ⟨_, _, h'⟩ x v hv
    refine (h'.exists_iff v (c.lab x)).2 (((h.exists_iff _ _).1 ⟨x, rfl, rfl⟩).trans ?_)
    exact funext fun j => (hv j).symm
  sameAtomic := by
    rintro N N' _ _ c d ⟨_, rfl, h⟩ ⟨_, rfl, h'⟩ ι _ x y hxy hl
    exact h.sameAtomic h' hxy hl
  sum_eq_zero_iff := by
    rintro N N' _ _ c d ⟨_, rfl, h⟩ ⟨_, rfl, h'⟩ ι _ x y hxy s
    -- the word whose image is the linear combination
    let w : FreeGroup ι := (Finset.univ.toList.map fun i => FreeGroup.of i ^ (s i).val).prod
    have key {G : Type} [Group G] {c : Cover (ZMod p) I J A G} (h : IsGroupCover ρ β c)
        (x : ι → G) : FreeGroup.lift x w ∈ center G ↔ ∑ i, s i • c.π (x i) = 0 := by
      have h₁ : h.hom (FreeGroup.lift x w) = .ofAdd (∑ i, s i • c.π (x i)) := by
        simp only [w, map_list_prod, List.map_map, ofAdd_sum]
        rw [← Finset.prod_map_toList]
        refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
        simp only [Function.comp_apply, map_pow, FreeGroup.lift_apply_of]
        refine (ofAdd_nsmul (s i).val (c.π (x i))).symm.trans (congrArg _ ?_)
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [h.mem_center_iff hp hρ hβ]
      exact Eq.congr_left (congrArg Multiplicative.toAdd h₁)
    have hZ : Group.IsFOSet.{0} fun (G : Type) [Group G] => (center G : Set G) :=
      (Group.IsFO.forall_elem (P := fun G _ v g => Commute g (v ()))
        ((Group.IsWord.var _).isFO_commute (.var _))).congr fun G _ v =>
          Subgroup.mem_center_iff.symm
    obtain ⟨φ, hφ⟩ := hZ.isFO_mem (Group.IsWord.lift w)
    rw [← key h, ← key h']
    exact (hφ N x).symm.trans ((hxy φ).trans (hφ N' y))

end Formulas

end IsGroupCover

/-! ### Covers from extensions -/

/-- The conditions on the group `A` of labels, with a homomorphism `κ` from `C` to `A` and a
homomorphism `ρ` from `A` to the group of functions from `J` to the field with `p` elements. The map
`κ` is injective, `ρ` is surjective, the kernel of `ρ` is the image of `κ`, and
`p a = κ(Q(ρ(a)))` for all `a` in `A`. -/
structure IsLabelGroup (p : ℕ) {J A C : Type} [AddCommGroup A] [AddCommGroup C] (κ : C →+ A)
    (ρ : A →+ J → ZMod p) (Q : (J → ZMod p) → C) : Prop where
  injective : Function.Injective κ
  surjective : Function.Surjective ρ
  exact : ∀ a, ρ a = 0 ↔ ∃ z, κ z = a
  nsmul : ∀ a, p • a = κ (Q (ρ a))

section Extension

variable {p : ℕ} [Fact p.Prime] {I J A C : Type} [Fintype I] [Fintype J] [AddCommGroup A]
  [AddCommGroup C] [Module (ZMod p) C] {κ : C →+ A} {ρ : A →+ J → ZMod p} {Q : (J → ZMod p) → C}

/-- **Extensions are covers.** Let `G` be an extension of an infinite space `V` with (S) by `C` such
that the commutator of two elements over `u` and `v` is `2 γ(B(u, v))`, where `B(u, v)` is the
family of the values of the forms and `γ` is a homomorphism, and such that the `p`-th power of an
element over `v` is `Q(f(v))`, where `f(v)` is the family of the values of the functionals. Let `A`
be a group of labels for `C` and `Q`. Then the multiplication of `G` is given by a cover with labels
in `A`.

For the proof we define a second extension of this kind: the group of all pairs `(v, a)` in `V × A`
with `ρ(a) = f(v)` and with the product `(v, a) (w, a') = (v + w, a + a' + κ(γ(B(v, w))))`. By the
lifting lemma it is isomorphic to `G`. -/
theorem IsExtension.exists_isGroupCover (hA : IsLabelGroup p κ ρ Q) (γ : (I → ZMod p) →+ C)
    {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod p) V] [Infinite V]
    {F : MixedForms (ZMod p) I J V} (hF : F.Separates) {π : G →* Multiplicative V}
    {ι : Multiplicative C →* G} (h : IsExtension p π ι
      (fun u v => γ (fun i => F.B i u v) + γ fun i => F.B i u v) fun v => Q fun j => F.f j v) :
    ∃ c : Cover (ZMod p) I J A G, IsGroupCover ρ (κ.comp γ) c := by
  have hρκ (z : C) : ρ (κ z) = 0 := (hA.exact _).2 ⟨z, rfl⟩
  let β : V →+ V →+ A := AddMonoidHom.mk' (fun v => AddMonoidHom.mk'
    (fun w => κ (γ fun i => F.B i v w)) fun w w' => by
      rw [← map_add, ← map_add]
      exact congrArg _ (congrArg _ (funext fun i => map_add _ _ _))) fun v v' => by
    ext w
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
    rw [← map_add, ← map_add]
    exact congrArg _ (congrArg _ (funext fun i => LinearMap.map_add₂ _ _ _ _))
  have hβ₀ (v w : V) : β v w = κ (γ fun i => F.B i v w) := rfl
  have hβ₁ (v : V) : β v v = 0 := by
    rw [hβ₀, show (fun i => F.B i v v) = 0 from funext fun i => F.alt i v, map_zero, map_zero]
  obtain ⟨_, hβ⟩ := exists_group_of_biadditive β
  have h1 := one_eq_of_biadditive hβ
  -- the group of the pairs `(v, a)` with `ρ(a) = f(v)`
  let E : Subgroup (V × A) :=
    { carrier := {x | ρ x.2 = fun j => F.f j x.1}
      one_mem' := by
        rw [h1]
        exact (map_zero ρ).trans (funext fun j => (map_zero _).symm)
      mul_mem' := fun {x y} hx hy => by
        have hx : ρ x.2 = fun j => F.f j x.1 := hx
        have hy : ρ y.2 = fun j => F.f j y.1 := hy
        rw [Set.mem_ofPred_eq, hβ, map_add, map_add, hβ₀, hρκ, add_zero, hx, hy]
        exact funext fun j => (map_add _ _ _).symm
      inv_mem' := fun {x} hx => by
        have hx : ρ x.2 = fun j => F.f j x.1 := hx
        have h₂ : x⁻¹ = (-x.1, -x.2) := by
          refine inv_eq_of_mul_eq_one_left ?_
          rw [hβ, h1, map_neg, AddMonoidHom.neg_apply, hβ₁]
          simp
        rw [Set.mem_ofPred_eq, h₂, map_neg, hx]
        exact funext fun j => (map_neg _ _).symm }
  have hE (x : E) : ρ x.1.2 = fun j => F.f j x.1.1 := x.2
  let πE : E →* Multiplicative V :=
    { toFun := fun x => .ofAdd x.1.1
      map_one' := by rw [Subgroup.coe_one, h1]; rfl
      map_mul' := fun x y => by rw [Subgroup.coe_mul, hβ]; rfl }
  let ιE : Multiplicative C →* E :=
    { toFun := fun z => ⟨(0, κ z.toAdd), (hρκ _).trans (funext fun j => (map_zero _).symm)⟩
      map_one' := Subtype.ext
        ((congrArg (Prod.mk (0 : V)) (map_zero κ) : ((0 : V), κ 0) = (0, 0)).trans h1.symm)
      map_mul' := fun x y => Subtype.ext ((Prod.ext (add_zero 0).symm (by
        simp only [map_zero, add_zero]
        exact map_add κ _ _)).trans (hβ _ _).symm) }
  have hE' : IsExtension p πE ιE
      (fun u v => γ (fun i => F.B i u v) + γ fun i => F.B i u v) fun v => Q fun j => F.f j v := by
    refine ⟨fun v => ?_, fun z z' hz => ?_, fun x => ⟨fun hx => ?_, ?_⟩, fun z x => ?_,
      fun x y => ?_, fun x => ?_⟩
    · obtain ⟨a, ha⟩ := hA.surjective fun j => F.f j v.toAdd
      exact ⟨⟨(v.toAdd, a), ha⟩, rfl⟩
    · exact hA.injective (Prod.ext_iff.1 (Subtype.ext_iff.1 hz)).2
    · have hx : x.1.1 = 0 := hx
      obtain ⟨z, hz⟩ := (hA.exact x.1.2).1
        ((hE x).trans (funext fun j => by rw [hx, map_zero]; rfl))
      exact ⟨.ofAdd z, Subtype.ext (Prod.ext hx.symm hz)⟩
    · rintro ⟨z, rfl⟩
      rfl
    · refine Subtype.ext ?_
      change (0, κ z.toAdd) * x.1 = x.1 * (0, κ z.toAdd)
      rw [hβ, hβ, map_zero, map_zero, AddMonoidHom.zero_apply]
      simp [add_comm]
    · refine Subtype.ext ((commutator_eq_of_biadditive hβ x.1 y.1).trans (Prod.ext rfl ?_))
      change β x.1.1 y.1.1 - β y.1.1 x.1.1 =
        κ (γ (fun i => F.B i x.1.1 y.1.1) + γ fun i => F.B i x.1.1 y.1.1)
      have h₂ : (fun i => F.B i y.1.1 x.1.1) = -fun i => F.B i x.1.1 y.1.1 :=
        funext fun i => F.swap i _ _
      rw [hβ₀, hβ₀, h₂, map_neg, map_neg, sub_neg_eq_add, map_add]
    · refine Subtype.ext ((pow_eq_of_biadditive hβ hβ₁ x.1 p).trans (Prod.ext ?_ ?_))
      · exact ZModModule.char_nsmul_eq_zero p x.1.1
      · exact (hA.nsmul _).trans (congrArg (fun e => κ (Q e)) (hE x))
  obtain ⟨Φ, hΦ, -⟩ := h.exists_mulEquiv hE'
  have hΦ' (x : G) : (Φ x).1.1 = (π x).toAdd := congrArg Multiplicative.toAdd (hΦ x)
  refine ⟨⟨V, F, fun x => (π x).toAdd, fun x => (Φ x).1.2⟩, hF, ‹_›, fun x y => ?_, fun x y => ?_,
    fun x y hxy hxy' => ?_, fun v a => ⟨?_, fun hv => ?_⟩⟩
  · exact congrArg Multiplicative.toAdd (map_mul π x y)
  · change (Φ (x * y)).1.2 = (Φ x).1.2 + (Φ y).1.2 + β (π x).toAdd (π y).toAdd
    rw [map_mul, Subgroup.coe_mul, hβ, hΦ', hΦ']
  · exact Φ.injective (Subtype.ext (Prod.ext ((hΦ' x).trans (hxy.trans (hΦ' y).symm)) hxy'))
  · rintro ⟨x, rfl, rfl⟩
    exact (hE (Φ x)).trans (funext fun j => congrArg _ (hΦ' x))
  · have h₂ := Φ.apply_symm_apply ⟨(v, a), hv⟩
    exact ⟨Φ.symm ⟨(v, a), hv⟩, (hΦ' _).symm.trans (congrArg (fun x : E => x.1.1) h₂),
      congrArg (fun x : E => x.1.2) h₂⟩

open Language in
/-- **Theories of extensions.** Let `p` be odd, and let `T` be a theory in the language of groups.
Suppose that every model of `T` is a group that is an extension of an infinite space `V` with (S) by
a fixed space `C`, such that the commutator of two elements over `u` and `v` is `b(B(u, v))` and the
`p`-th power of an element over `v` is `Q(f(v))`. Here `B(u, v)` and `f(v)` are the families of the
values of the forms and of the functionals, and `b` is a fixed injective homomorphism. Suppose that
there is at least one form, and that `A` is a group of labels for `C` and `Q`. Then `T` is a theory
of covers in the sense of `P0128.IsCoverTheory`, with labels in `A`. -/
theorem IsLabelGroup.exists_isCoverTheory [Nonempty I] (hp : p ≠ 2) (hA : IsLabelGroup p κ ρ Q)
    {b : (I → ZMod p) →+ C} (hb : Function.Injective b) {T : Language.group.Theory}
    (hT : ∀ (N : Type) [σ : Language.group.Structure N], N ⊨ T → ∃ (_ : Group N) (V : Type)
      (_ : AddCommGroup V) (_ : Module (ZMod p) V) (F : MixedForms (ZMod p) I J V)
      (π : N →* Multiplicative V) (ι : Multiplicative C →* N),
        TauCeti.Group.structureOfGroup N = σ ∧ Infinite V ∧ F.Separates ∧
          IsExtension p π ι (fun u v => b fun i => F.B i u v) fun v => Q fun j => F.f j v) :
    ∃ Φ : ∀ (N : Type) [Language.group.Structure N], Cover (ZMod p) I J A N → Prop,
      IsCoverTheory T Φ := by
  -- one half of the homomorphism `b`
  let γ : (I → ZMod p) →+ C := (DistribSMul.toAddMonoidHom C (2⁻¹ : ZMod p)).comp b
  have h2 : (2 : ZMod p) ≠ 0 := fun h2 => hp <|
    (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h2))
  have hγ (e : I → ZMod p) : γ e + γ e = b e := by
    change (2⁻¹ : ZMod p) • b e + (2⁻¹ : ZMod p) • b e = b e
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  have hγ' : Function.Injective γ := fun e e' h => hb (by rw [← hγ, ← hγ, h])
  refine ⟨_, IsGroupCover.isCoverTheory (β := κ.comp γ) hp hA.surjective
    (hA.injective.comp hγ') fun N σ hN => ?_⟩
  obtain ⟨g, V, _, _, F, π, ι, hσ, _, hF, hπ⟩ := hT N hN
  obtain ⟨c, hc⟩ := IsExtension.exists_isGroupCover hA γ hF (π := π) (ι := ι)
    (by simpa only [hγ] using hπ)
  exact ⟨g, c, hσ, hc⟩

end Extension

end P0128
