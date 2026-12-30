module

public import Formalized.P0038.Frame.Basic
public import Formalized.P0038.Frame.StepDefs

/-!
# Finitely supported functions on a set with a group action

Let `X` be a module for the action of a group `G` on a division ring `Q`, and let `T` be a set with
an action of `G`. The finitely supported functions `T → X` are again a module: the coefficients act
on the values, and `(g u) y = g (u (g⁻¹ y))`.

* `P0038.SMod.finsupp`: this module.
* `P0038.SMod.IsLin.finsupp`, `P0038.SMod.isLin_liftAddHom`: linear maps between such modules, and
  linear maps that are given by an equivariant family of additive maps.
* `P0038.Frame.coeff`: the coefficients of a frame as a module.
-/

@[expose] public section

namespace P0038

variable {G H Q : Type} [Group G] [Group H] [DivisionRing Q] {act : G →* RingAut Q}
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- The module of the finitely supported functions on a `G`-set `T` with values in a module: the
coefficients act on the values, and `(g u) y = g (u (g⁻¹ y))`. -/
noncomputable def SMod.finsupp (A : SMod act X) (T : Type) [MulAction G T] :
    SMod act (T →₀ X) where
  q :=
    { toFun := fun r => mapFinsupp T X (A.q r)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun r s => by rw [map_mul, map_mul]
      map_zero' := AddMonoidHom.ext fun u => Finsupp.ext fun y =>
        DFunLike.congr_fun (map_zero A.q) (u y)
      map_add' := fun r s => AddMonoidHom.ext fun u => Finsupp.ext fun y =>
        DFunLike.congr_fun (map_add A.q r s) (u y) }
  g :=
    { toFun := fun a => (Finsupp.domCongr (MulAction.toPerm a)).toAddMonoidHom.comp
        (mapFinsupp T X (A.g a))
      map_one' := AddMonoidHom.ext fun u => Finsupp.ext fun y => by
        change A.g 1 (u ((1 : G)⁻¹ • y)) = u y
        rw [map_one, inv_one, one_smul]
        rfl
      map_mul' := fun a b => AddMonoidHom.ext fun u => Finsupp.ext fun y => by
        change A.g (a * b) (u ((a * b)⁻¹ • y)) = A.g a (A.g b (u (b⁻¹ • a⁻¹ • y)))
        rw [map_mul, mul_inv_rev, mul_smul]
        rfl }
  comm a r u := Finsupp.ext fun y => A.comm a r (u (a⁻¹ • y))

namespace SMod

variable {A : SMod act X} {B : SMod act Y} {T : Type} [MulAction G T]

@[simp] theorem finsupp_q_apply (r : Q) (u : T →₀ X) (y : T) :
    (A.finsupp T).q r u y = A.q r (u y) := rfl

@[simp] theorem finsupp_g_apply (a : G) (u : T →₀ X) (y : T) :
    (A.finsupp T).g a u y = A.g a (u (a⁻¹ • y)) := rfl

@[simp] theorem finsupp_q_single (r : Q) (y : T) (x : X) :
    (A.finsupp T).q r (Finsupp.single y x) = Finsupp.single y (A.q r x) :=
  Finsupp.mapRange_single (hf := map_zero (A.q r))

@[simp] theorem finsupp_g_single (a : G) (y : T) (x : X) :
    (A.finsupp T).g a (Finsupp.single y x) = Finsupp.single (a • y) (A.g a x) :=
  (congrArg (Finsupp.equivMapDomain (MulAction.toPerm a))
    (Finsupp.mapRange_single (hf := map_zero (A.g a)))).trans (Finsupp.equivMapDomain_single _ _ _)

/-- A linear map acts on the values of the finitely supported functions. -/
theorem IsLin.finsupp {f : X →+ Y} (hf : A.IsLin B f) (T : Type) [MulAction G T] :
    (A.finsupp T).IsLin (B.finsupp T) (Finsupp.mapRange.addMonoidHom f) :=
  ⟨fun r u => Finsupp.ext fun y => hf.map_q r (u y),
    fun a u => Finsupp.ext fun y => hf.map_g a (u (a⁻¹ • y))⟩

/-- A family of additive maps `f y` for `y` in the `G`-set defines a linear map on the finitely
supported functions, if the family is equivariant. -/
theorem isLin_liftAddHom {f : T → X →+ Y} (hq : ∀ y r x, f y (A.q r x) = B.q r (f y x))
    (hg : ∀ a y x, f (a • y) (A.g a x) = B.g a (f y x)) :
    (A.finsupp T).IsLin B (Finsupp.liftAddHom f) := by
  constructor
  · intro r u
    refine DFunLike.congr_fun (f := (Finsupp.liftAddHom f).comp ((A.finsupp T).q r))
      (g := AddMonoidHom.comp (B.q r) (Finsupp.liftAddHom f))
      (Finsupp.addHom_ext fun y x => ?_) u
    change Finsupp.liftAddHom f ((A.finsupp T).q r (Finsupp.single y x)) =
      B.q r (Finsupp.liftAddHom f (Finsupp.single y x))
    rw [finsupp_q_single, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single, hq]
  · intro a u
    refine DFunLike.congr_fun (f := (Finsupp.liftAddHom f).comp ((A.finsupp T).g a))
      (g := AddMonoidHom.comp (B.g a) (Finsupp.liftAddHom f))
      (Finsupp.addHom_ext fun y x => ?_) u
    change Finsupp.liftAddHom f ((A.finsupp T).g a (Finsupp.single y x)) =
      B.g a (Finsupp.liftAddHom f (Finsupp.single y x))
    rw [finsupp_g_single, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single, hg]

end SMod

/-- The coefficients of a frame as a module: the ring acts by left multiplication. -/
def Frame.coeff (F : Frame G) : SMod F.act F.Q where
  q := Module.toAddMonoidEnd F.Q F.Q
  g :=
    { toFun := fun a => (F.act a : F.Q ≃+* F.Q).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun x => by
        change F.act 1 x = x
        rw [map_one]
        rfl
      map_mul' := fun a b => AddMonoidHom.ext fun x => by
        change F.act (a * b) x = F.act a (F.act b x)
        rw [map_mul]
        rfl }
  comm a r x := map_mul (F.act a) r x

@[simp] theorem Frame.coeff_q (F : Frame G) (r x : F.Q) : F.coeff.q r x = r * x := rfl

@[simp] theorem Frame.coeff_g (F : Frame G) (a : G) (x : F.Q) : F.coeff.g a x = F.act a x := rfl

end P0038
