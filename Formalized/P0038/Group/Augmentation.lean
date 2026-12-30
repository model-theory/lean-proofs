module

public import Formalized.P0038.Frame.Finsupp

/-!
# Finitely supported functions with sum zero

Let `X` be a module for the action of a group `G` on a division ring `Q`, and let `T` be a set with
an action of `G`. The finitely supported functions `T → X` with sum zero are a submodule of the
module of all finitely supported functions. A family `c y : X → V` of additive maps for `y` in `T`
defines the additive map `u ↦ ∑ c y (u y)`. On the functions with sum zero this map is equivariant
also if the family is equivariant only up to a summand that does not depend on `y`. In this way
cocycles that vanish on a subgroup become linear maps.

* `P0038.SMod.sub`: a stable subgroup of a module as a module.
* `P0038.SMod.IsLin.exists_quotient`: the quotient by the image of a linear map as a module.
* `P0038.Aug`, `P0038.SMod.aug`: the module of the functions with sum zero.
* `P0038.Aug.diff`: the difference of two point masses.
* `P0038.Aug.lift`: the additive map that is defined by a family of additive maps.
-/

@[expose] public section

namespace P0038

variable {G Q : Type} [Group G] [DivisionRing Q] {act : G →* RingAut Q}
  {T X Y V : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V]

/-- A subgroup of a module that is stable under the coefficients and the group as a module. -/
def SMod.sub (A : SMod act X) (S : AddSubgroup X) (hq : ∀ r, ∀ x ∈ S, A.q r x ∈ S)
    (hg : ∀ a, ∀ x ∈ S, A.g a x ∈ S) : SMod act S where
  q :=
    { toFun := fun r => (AddMonoidHom.comp (A.q r) S.subtype).codRestrict S fun x => hq r x x.2
      map_one' := AddMonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one A.q) (x : X))
      map_mul' := fun r s => AddMonoidHom.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (map_mul A.q r s) (x : X))
      map_zero' := AddMonoidHom.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (map_zero A.q) (x : X))
      map_add' := fun r s => AddMonoidHom.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (map_add A.q r s) (x : X)) }
  g :=
    { toFun := fun a => (AddMonoidHom.comp (A.g a) S.subtype).codRestrict S fun x => hg a x x.2
      map_one' := AddMonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one A.g) (x : X))
      map_mul' := fun a b => AddMonoidHom.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (map_mul A.g a b) (x : X)) }
  comm a r x := Subtype.ext (A.comm a r x)

/-- The quotient of a module by the image of a linear map as a module. -/
theorem SMod.IsLin.exists_quotient {A : SMod act X} {B : SMod act Y} {j : X →+ Y}
    (hj : A.IsLin B j) : ∃ (Z : Type) (_ : AddCommGroup Z) (C : SMod act Z) (π : Y →+ Z),
      B.IsLin C π ∧ Function.Surjective π ∧ (∀ y, π y = 0 ↔ y ∈ j.range) ∧
        ∀ {V : Type} [AddCommGroup V] (u : Y →+ V), (∀ x, u (j x) = 0) →
          ∃ v : Z →+ V, ∀ y, v (π y) = u y := by
  refine ⟨Y ⧸ j.range, inferInstance, B.quot hj, QuotientAddGroup.mk' j.range,
    B.isLin_mk hj, QuotientAddGroup.mk'_surjective _, QuotientAddGroup.eq_zero_iff,
    fun u hu => ⟨QuotientAddGroup.lift _ u ?_, fun _ => rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  exact hu x

/-- Every nonzero element of a vector space over the rational numbers has a nonzero image under
some additive map to the rational numbers. -/
theorem exists_rat_ne_zero {X : Type*} [AddCommGroup X] [Module ℚ X] {x : X} (hx : x ≠ 0) :
    ∃ s : X →+ ℚ, s x ≠ 0 :=
  have ⟨f, hf, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℚ X)) (v := x)
    (by simpa using hx)
  ⟨f.toAddMonoidHom, hf⟩

/-- The finitely supported functions `T → X` with sum zero. -/
noncomputable def Aug (T X : Type) [AddCommGroup X] : AddSubgroup (T →₀ X) :=
  (Finsupp.liftAddHom fun _ : T => AddMonoidHom.id X).ker

namespace Aug

/-- The difference of two point masses. -/
noncomputable def diff (y z : T) : X →+ Aug T X :=
  (Finsupp.singleAddHom y - Finsupp.singleAddHom z : X →+ T →₀ X).codRestrict (Aug T X)
    fun x => by
      rw [Aug, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, map_sub,
        Finsupp.singleAddHom_apply, Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single,
        Finsupp.liftAddHom_apply_single]
      exact sub_self x

@[simp] theorem coe_diff (y z : T) (x : X) :
    (diff y z x : T →₀ X) = Finsupp.single y x - Finsupp.single z x := rfl

theorem diff_self (y : T) (x : X) : diff y y x = 0 := Subtype.ext (sub_self _)

theorem diff_add_diff (y z w : T) (x : X) : diff y z x + diff z w x = diff y w x :=
  Subtype.ext (sub_add_sub_cancel _ _ _)

/-- A family of additive maps defines an additive map on the functions with sum zero. -/
noncomputable def lift (c : T → X →+ V) : Aug T X →+ V :=
  (Finsupp.liftAddHom c).comp (Aug T X).subtype

theorem lift_apply (c : T → X →+ V) (u : Aug T X) :
    lift c u = (u : T →₀ X).sum fun y x => c y x := rfl

theorem lift_zero (u : Aug T X) : lift (0 : T → X →+ V) u = 0 :=
  DFunLike.congr_fun (map_zero (Finsupp.liftAddHom (α := T) (M := X) (N := V))) (u : T →₀ X)

@[simp] theorem lift_diff (c : T → X →+ V) (y z : T) (x : X) :
    lift c (diff y z x) = c y x - c z x := by
  change Finsupp.liftAddHom c (Finsupp.single y x - Finsupp.single z x) = _
  rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]

/-- An additive map acts on the values of the functions with sum zero. -/
noncomputable def map (T : Type) (f : X →+ Y) : Aug T X →+ Aug T Y :=
  ((Finsupp.mapRange.addMonoidHom f).comp (Aug T X).subtype).codRestrict (Aug T Y) fun u => by
    have h : Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id Y) (Finsupp.mapRange.addMonoidHom f u)
        = f (Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) u) :=
      DFunLike.congr_fun (f := (Finsupp.liftAddHom fun _ : T => AddMonoidHom.id Y).comp
        (Finsupp.mapRange.addMonoidHom f))
        (g := f.comp (Finsupp.liftAddHom fun _ : T => AddMonoidHom.id X))
        (Finsupp.addHom_ext fun y x => by simp) (u : T →₀ X)
    exact h.trans ((congrArg f u.2).trans (map_zero f))

@[simp] theorem map_apply (f : X →+ Y) (u : Aug T X) (y : T) :
    (map T f u : T →₀ Y) y = f ((u : T →₀ X) y) := rfl

@[simp] theorem map_diff (f : X →+ Y) (y z : T) (x : X) :
    map T f (diff y z x) = diff y z (f x) :=
  Subtype.ext <| by
    change Finsupp.mapRange.addMonoidHom f (Finsupp.single y x - Finsupp.single z x) = _
    rw [map_sub]
    simp

theorem map_injective {f : X →+ Y} (hf : Function.Injective f) :
    Function.Injective (map T f) := fun _ _ h =>
  Subtype.ext (Finsupp.ext fun y => hf (DFunLike.congr_fun (congrArg Subtype.val h) y))

theorem mem_range_map {f : X →+ Y} (hf : Function.Injective f) {u : Aug T Y}
    (hu : ∀ y, (u : T →₀ Y) y ∈ f.range) : u ∈ (map T f).range := by
  choose v hv using hu
  let w : T →₀ X := Finsupp.onFinset (u : T →₀ Y).support v fun y hy =>
    Finsupp.mem_support_iff.2 fun h => hy (hf (by rw [hv, h, map_zero]))
  have hw : Finsupp.mapRange.addMonoidHom f w = (u : T →₀ Y) := Finsupp.ext hv
  have h : f (Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) w) =
      Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id Y) (Finsupp.mapRange.addMonoidHom f w) :=
    DFunLike.congr_fun (f := f.comp (Finsupp.liftAddHom fun _ : T => AddMonoidHom.id X))
      (g := (Finsupp.liftAddHom fun _ : T => AddMonoidHom.id Y).comp
        (Finsupp.mapRange.addMonoidHom f)) (Finsupp.addHom_ext fun y x => by simp) w
  rw [hw, show Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id Y) (u : T →₀ Y) = 0 from u.2,
    ← map_zero f] at h
  exact ⟨⟨w, hf h⟩, Subtype.ext hw⟩

theorem map_lift {V' : Type} [AddCommGroup V'] (f : V →+ V') (c : T → X →+ V) (u : Aug T X) :
    f (lift c u) = lift (fun y => f.comp (c y)) u :=
  DFunLike.congr_fun (Finsupp.comp_liftAddHom f c) (u : T →₀ X)

theorem lift_map (f : X →+ Y) (c : T → Y →+ V) (u : Aug T X) :
    lift c (map T f u) = lift (fun y => (c y).comp f) u :=
  DFunLike.congr_fun (f := (Finsupp.liftAddHom c).comp (Finsupp.mapRange.addMonoidHom f))
    (g := Finsupp.liftAddHom fun y => (c y).comp f)
    (Finsupp.addHom_ext fun y x => by simp) (u : T →₀ X)

end Aug

variable [MulAction G T]

theorem SMod.sum_finsupp_q (A : SMod act X) (r : Q) (u : T →₀ X) :
    Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) ((A.finsupp T).q r u) =
      A.q r (Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) u) :=
  (SMod.isLin_liftAddHom (A := A) (B := A) (T := T) (f := fun _ => AddMonoidHom.id X)
    (fun _ _ _ => rfl) fun _ _ _ => rfl).map_q r u

theorem SMod.sum_finsupp_g (A : SMod act X) (a : G) (u : T →₀ X) :
    Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) ((A.finsupp T).g a u) =
      A.g a (Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) u) :=
  (SMod.isLin_liftAddHom (A := A) (B := A) (T := T) (f := fun _ => AddMonoidHom.id X)
    (fun _ _ _ => rfl) fun _ _ _ => rfl).map_g a u

/-- The module of the finitely supported functions on a `G`-set with sum zero. -/
noncomputable def SMod.aug (A : SMod act X) (T : Type) [MulAction G T] : SMod act (Aug T X) :=
  (A.finsupp T).sub (Aug T X)
    (fun r u hu => (A.sum_finsupp_q r u).trans ((congrArg _ hu).trans (map_zero _)))
    fun a u hu => (A.sum_finsupp_g a u).trans ((congrArg _ hu).trans (map_zero _))

namespace Aug

variable {A : SMod act X} {B : SMod act Y}

@[simp] theorem q_diff (r : Q) (y z : T) (x : X) :
    (A.aug T).q r (diff y z x) = diff y z (A.q r x) :=
  Subtype.ext <| by
    change (A.finsupp T).q r (Finsupp.single y x - Finsupp.single z x) = _
    rw [map_sub, SMod.finsupp_q_single, SMod.finsupp_q_single]
    rfl

@[simp] theorem g_diff (a : G) (y z : T) (x : X) :
    (A.aug T).g a (diff y z x) = diff (a • y) (a • z) (A.g a x) :=
  Subtype.ext <| by
    change (A.finsupp T).g a (Finsupp.single y x - Finsupp.single z x) = _
    rw [map_sub, SMod.finsupp_g_single, SMod.finsupp_g_single]
    rfl

theorem isLin_map {f : X →+ Y} (hf : A.IsLin B f) : (A.aug T).IsLin (B.aug T) (map T f) :=
  ⟨fun r u => Subtype.ext ((hf.finsupp T).map_q r u),
    fun a u => Subtype.ext ((hf.finsupp T).map_g a u)⟩

theorem lift_q {c : T → X →+ V} {r : Q} {e : V →+ V} (h : ∀ y x, c y (A.q r x) = e (c y x))
    (u : Aug T X) : lift c ((A.aug T).q r u) = e (lift c u) :=
  DFunLike.congr_fun (f := (Finsupp.liftAddHom c).comp ((A.finsupp T).q r))
    (g := e.comp (Finsupp.liftAddHom c)) (Finsupp.addHom_ext fun y x => by
      change Finsupp.liftAddHom c ((A.finsupp T).q r (Finsupp.single y x)) =
        e (Finsupp.liftAddHom c (Finsupp.single y x))
      rw [SMod.finsupp_q_single, Finsupp.liftAddHom_apply_single,
        Finsupp.liftAddHom_apply_single, h]) (u : T →₀ X)

/-- The additive map that is defined by a family `c` of additive maps commutes with the group on
the functions with sum zero, if the family `c` is equivariant up to a summand that does not depend
on the point of `T`. -/
theorem lift_g {c : T → X →+ V} {a : G} {d : X →+ V} {e : V →+ V}
    (h : ∀ y x, c (a • y) (A.g a x) = d x + e (c y x)) (u : Aug T X) :
    lift c ((A.aug T).g a u) = e (lift c u) := by
  have h1 : Finsupp.liftAddHom c ((A.finsupp T).g a u) =
      d (Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) u) + e (Finsupp.liftAddHom c u) :=
    DFunLike.congr_fun (f := (Finsupp.liftAddHom c).comp ((A.finsupp T).g a))
      (g := d.comp (Finsupp.liftAddHom fun _ : T => AddMonoidHom.id X) +
        e.comp (Finsupp.liftAddHom c)) (Finsupp.addHom_ext fun y x => by
      change Finsupp.liftAddHom c ((A.finsupp T).g a (Finsupp.single y x)) =
        d (Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) (Finsupp.single y x)) +
          e (Finsupp.liftAddHom c (Finsupp.single y x))
      rw [SMod.finsupp_g_single, Finsupp.liftAddHom_apply_single,
        Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single, h]
      rfl) (u : T →₀ X)
  have h2 : Finsupp.liftAddHom (fun _ : T => AddMonoidHom.id X) (u : T →₀ X) = 0 := u.2
  rw [h2, map_zero, zero_add] at h1
  exact h1

end Aug

end P0038
