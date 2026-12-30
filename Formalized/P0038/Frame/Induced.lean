module

public import Formalized.P0038.Frame.Finsupp
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The extension property for subgroups

Let `(Q, L)` be a frame for the group `G` with the extension property and `H` a subgroup of `G`. If
the linear maps to `L` separate the points of the module of the finitely supported functions on
`G / H` with values in `L`, then the restriction of the frame to `H` has the extension property.

The proof uses induced modules. For a module `X` for the group `H` the induced module consists of
the functions `u : G → X` with `u (g h) = h⁻¹ (u g)` for `h ∈ H` that vanish outside of finitely
many cosets of `H`. The coefficients act by `(q u) g = (g⁻¹ q) (u g)`, and the group `G` acts by
`(a u) g = u (a⁻¹ g)`.

* `P0038.SMod.ind`, `P0038.SMod.indMod`: the induced module.
* `P0038.Frame.indMap`: a linear map from `X` to a vector space `V` over `L` defines a linear map
  from the induced module to the finitely supported functions on `G / H` with values in `V`.
* `P0038.Frame.Star.res`: the extension property for a subgroup.
-/

@[expose] public section

namespace P0038

variable {G H Q : Type} [Group G] [Group H] [DivisionRing Q] {X Y : Type} [AddCommGroup X]
  [AddCommGroup Y]

/-- The set of the cosets on which a function on the group does not vanish identically. -/
def cosetSupport (φ : H →* G) (u : G → X) : Set (G ⧸ φ.range) :=
  {y | ∃ g : G, (g : G ⧸ φ.range) = y ∧ u g ≠ 0}

namespace SMod

variable {act : G →* RingAut Q} {φ : H →* G}

/-- The additive group of the **induced module**: the functions `u : G → X` with
`u (g h) = h⁻¹ (u g)` for `h ∈ H` that vanish outside of finitely many cosets. -/
def ind (A : SMod (act.comp φ) X) : AddSubgroup (G → X) where
  carrier := {u | (∀ g h, u (g * φ h) = A.g h⁻¹ (u g)) ∧ (cosetSupport φ u).Finite}
  zero_mem' := ⟨fun _ h => (map_zero (A.g h⁻¹)).symm,
    Set.finite_empty.subset fun _ ⟨_, _, h⟩ => h rfl⟩
  add_mem' {u v} hu hv := ⟨fun g h => by
    rw [Pi.add_apply, Pi.add_apply, hu.1, hv.1, map_add], (hu.2.union hv.2).subset (by
      rintro _ ⟨g, rfl, hg⟩
      by_cases h : u g = 0
      · exact Or.inr ⟨g, rfl, fun h' => hg (by rw [Pi.add_apply, h, h', add_zero])⟩
      · exact Or.inl ⟨g, rfl, h⟩)⟩
  neg_mem' {u} hu := ⟨fun g h => by rw [Pi.neg_apply, Pi.neg_apply, hu.1, map_neg],
    hu.2.subset (by
      rintro _ ⟨g, rfl, hg⟩
      exact ⟨g, rfl, fun h => hg (by rw [Pi.neg_apply, h, neg_zero])⟩)⟩

variable {A : SMod (act.comp φ) X} {B : SMod (act.comp φ) Y}

theorem ind_apply_mul (u : A.ind) (g : G) (h : H) : u.1 (g * φ h) = A.g h⁻¹ (u.1 g) := u.2.1 g h

/-- The induced module as a module for the larger group. -/
def indMod (A : SMod (act.comp φ) X) : SMod act A.ind where
  q :=
    { toFun := fun r => AddMonoidHom.mk' (fun u => ⟨fun g => A.q (act g⁻¹ r) (u.1 g), fun g h => by
          have h1 : act (g * φ h)⁻¹ r = act (φ h⁻¹) (act g⁻¹ r) := by
            rw [mul_inv_rev, ← map_inv, map_mul]
            rfl
          beta_reduce
          rw [ind_apply_mul, A.comm, h1]
          rfl, u.2.2.subset (by
          rintro _ ⟨g, rfl, hg⟩
          exact ⟨g, rfl, fun h => hg (by beta_reduce; rw [h, map_zero])⟩)⟩)
        fun u v => Subtype.ext (funext fun g => map_add (A.q (act g⁻¹ r)) (u.1 g) (v.1 g))
      map_one' := AddMonoidHom.ext fun u => Subtype.ext (funext fun g => by
        change A.q (act g⁻¹ 1) (u.1 g) = u.1 g
        rw [map_one, map_one]
        rfl)
      map_mul' := fun r s => AddMonoidHom.ext fun u => Subtype.ext (funext fun g => by
        change A.q (act g⁻¹ (r * s)) (u.1 g) = A.q (act g⁻¹ r) (A.q (act g⁻¹ s) (u.1 g))
        rw [map_mul, map_mul]
        rfl)
      map_zero' := AddMonoidHom.ext fun u => Subtype.ext (funext fun g => by
        change A.q (act g⁻¹ 0) (u.1 g) = 0
        rw [map_zero, map_zero]
        rfl)
      map_add' := fun r s => AddMonoidHom.ext fun u => Subtype.ext (funext fun g => by
        change A.q (act g⁻¹ (r + s)) (u.1 g) = A.q (act g⁻¹ r) (u.1 g) + A.q (act g⁻¹ s) (u.1 g)
        rw [map_add, map_add]
        rfl) }
  g :=
    { toFun := fun a => AddMonoidHom.mk' (fun u => ⟨fun g => u.1 (a⁻¹ * g), fun g h => by
          beta_reduce
          rw [← mul_assoc, ind_apply_mul], (u.2.2.image (a • ·)).subset (by
          rintro _ ⟨g, rfl, hg⟩
          exact ⟨((a⁻¹ * g : G) : G ⧸ φ.range), ⟨_, rfl, hg⟩,
            congrArg (QuotientGroup.mk (s := φ.range)) (mul_inv_cancel_left a g)⟩)⟩)
        fun _ _ => rfl
      map_one' := AddMonoidHom.ext fun u => Subtype.ext (funext fun g => by
        change u.1 (1⁻¹ * g) = u.1 g
        rw [inv_one, one_mul])
      map_mul' := fun a b => AddMonoidHom.ext fun u => Subtype.ext (funext fun g => by
        change u.1 ((a * b)⁻¹ * g) = u.1 (b⁻¹ * (a⁻¹ * g))
        rw [mul_inv_rev, mul_assoc]) }
  comm a r u := by
    refine Subtype.ext (funext fun g => ?_)
    change A.q (act (a⁻¹ * g)⁻¹ r) (u.1 (a⁻¹ * g)) = A.q (act g⁻¹ (act a r)) (u.1 (a⁻¹ * g))
    rw [mul_inv_rev, inv_inv, map_mul]
    rfl

@[simp] theorem indMod_q_apply (r : Q) (u : A.ind) (g : G) :
    (A.indMod.q r u).1 g = A.q (act g⁻¹ r) (u.1 g) := rfl

@[simp] theorem indMod_g_apply (a : G) (u : A.ind) (g : G) :
    (A.indMod.g a u).1 g = u.1 (a⁻¹ * g) := rfl

/-- A linear map induces an additive map of the induced modules. -/
def IsLin.ind {f : X →+ Y} (hf : A.IsLin B f) : A.ind →+ B.ind :=
  AddMonoidHom.mk' (fun u => ⟨fun g => f (u.1 g), fun g h => by
      beta_reduce
      rw [ind_apply_mul, hf.map_g], u.2.2.subset (by
      rintro _ ⟨g, rfl, hg⟩
      exact ⟨g, rfl, fun h => hg (by beta_reduce; rw [h, map_zero])⟩)⟩)
    fun u v => Subtype.ext (funext fun g => map_add f (u.1 g) (v.1 g))

theorem IsLin.isLin_ind {f : X →+ Y} (hf : A.IsLin B f) : A.indMod.IsLin B.indMod hf.ind :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => hf.map_q _ _), fun _ _ => rfl⟩

open Classical in
/-- The embedding of a module in the induced module: the element `x` is mapped to the function that
is `h⁻¹ x` at the elements `h` of the subgroup and `0` elsewhere. -/
noncomputable def toInd (A : SMod (act.comp φ) X) (hφ : Function.Injective φ) : X →+ A.ind :=
  AddMonoidHom.mk' (fun x => ⟨fun g => if h : ∃ h, φ h = g then A.g h.choose⁻¹ x else 0,
    fun g h => by
      beta_reduce
      by_cases hg : ∃ k, φ k = g
      · obtain ⟨k, rfl⟩ := hg
        have h1 : ∃ l, φ l = φ k * φ h := ⟨k * h, map_mul φ k h⟩
        have h2 : ∃ l, φ l = φ k := ⟨k, rfl⟩
        rw [dite_eq_left h1, dite_eq_left h2, ← A.g_mul_apply]
        congr 2
        rw [hφ (h1.choose_spec.trans (map_mul φ k h).symm), hφ h2.choose_spec, mul_inv_rev]
      · have h1 : ¬ ∃ l, φ l = g * φ h := fun ⟨l, hl⟩ =>
          hg ⟨l * h⁻¹, by rw [map_mul, hl, map_inv, mul_inv_cancel_right]⟩
        rw [dite_eq_right h1, dite_eq_right hg, map_zero],
    (Set.finite_singleton ((1 : G) : G ⧸ φ.range)).subset (by
      rintro _ ⟨g, rfl, hg⟩
      by_cases h : ∃ k, φ k = g
      · obtain ⟨k, rfl⟩ := h
        exact (QuotientGroup.eq.2 (by rw [inv_one, one_mul]; exact ⟨k, rfl⟩)).symm
      · exact absurd (dite_eq_right h) hg)⟩)
    fun x y => Subtype.ext (funext fun g => by
      change (if h : ∃ h, φ h = g then A.g h.choose⁻¹ (x + y) else 0) =
        (if h : ∃ h, φ h = g then A.g h.choose⁻¹ x else 0) +
          if h : ∃ h, φ h = g then A.g h.choose⁻¹ y else 0
      split_ifs
      · exact map_add _ x y
      · exact (add_zero 0).symm)

theorem toInd_apply (hφ : Function.Injective φ) (x : X) (h : H) :
    (A.toInd hφ x).1 (φ h) = A.g h⁻¹ x := by
  have h1 : ∃ k, φ k = φ h := ⟨h, rfl⟩
  refine (dite_eq_left h1).trans ?_
  rw [hφ h1.choose_spec]

theorem toInd_apply_of_notMem (hφ : Function.Injective φ) (x : X) {g : G} (hg : ¬ ∃ h, φ h = g) :
    (A.toInd hφ x).1 g = 0 := dite_eq_right hg

/-- The embedding in the induced module is linear for the subgroup. -/
theorem isLin_toInd (A : SMod (act.comp φ) X) (hφ : Function.Injective φ) :
    A.IsLin (A.indMod.res φ) (A.toInd hφ) := by
  refine ⟨fun r x => Subtype.ext (funext fun g => ?_), fun a x => Subtype.ext (funext fun g => ?_)⟩
  · change (A.toInd hφ (A.q r x)).1 g = A.q (act g⁻¹ r) ((A.toInd hφ x).1 g)
    by_cases hg : ∃ h, φ h = g
    · obtain ⟨h, rfl⟩ := hg
      rw [toInd_apply, toInd_apply, A.comm, MonoidHom.comp_apply, map_inv]
    · rw [toInd_apply_of_notMem hφ _ hg, toInd_apply_of_notMem hφ _ hg, map_zero]
  · change (A.toInd hφ (A.g a x)).1 g = (A.toInd hφ x).1 ((φ a)⁻¹ * g)
    by_cases hg : ∃ h, φ h = g
    · obtain ⟨h, rfl⟩ := hg
      rw [← map_inv, ← map_mul, toInd_apply, toInd_apply, ← A.g_mul_apply, mul_inv_rev, inv_inv]
    · rw [toInd_apply_of_notMem hφ _ hg, toInd_apply_of_notMem hφ _ fun ⟨h, hh⟩ =>
        hg ⟨a * h, by rw [map_mul, hh, mul_inv_cancel_left]⟩]

end SMod

namespace Frame

variable {F : Frame G} {φ : H →* G} {V : Type} [AddCommGroup V] [Module F.L V]
  {A : SMod (F.res φ).act X}

/-- A linear map `f` from a module for the subgroup to a vector space over `L` defines the additive
map from the induced module to the finitely supported functions on the cosets that maps `u` to the
function with the value `g (f (u g))` at the coset of `g`. -/
noncomputable def indMap (f : X →+ V) (hf : A.IsLin ((F.res φ).space V) f) :
    A.ind →+ (G ⧸ φ.range →₀ V) :=
  AddMonoidHom.mk' (fun u => Finsupp.ofSupportFinite
    (fun y => Quotient.liftOn' y (fun g => F.γ g • f (u.1 g)) fun g g' h => by
      obtain ⟨k, hk⟩ := QuotientGroup.leftRel_apply.1 h
      have h1 : g' = g * φ k := by rw [hk, mul_inv_cancel_left]
      have h2 := hf.map_g k⁻¹ (u.1 g)
      rw [h1, SMod.ind_apply_mul, h2]
      change F.γ g • f (u.1 g) = F.γ (g * φ k) • F.γ (φ k⁻¹) • f (u.1 g)
      rw [smul_smul, ← map_mul, map_inv, mul_inv_cancel_right])
    (u.2.2.subset fun y hy => by
      induction y using QuotientGroup.induction_on with
      | _ g => exact ⟨g, rfl, fun h => hy (by
          change F.γ g • f (u.1 g) = 0
          rw [h, map_zero, smul_zero])⟩))
    fun u v => Finsupp.ext fun y => by
      induction y using QuotientGroup.induction_on with
      | _ g =>
        change F.γ g • f (u.1 g + v.1 g) = F.γ g • f (u.1 g) + F.γ g • f (v.1 g)
        rw [map_add, smul_add]

@[simp] theorem indMap_apply (f : X →+ V) (hf : A.IsLin ((F.res φ).space V) f) (u : A.ind)
    (g : G) : F.indMap f hf u (g : G ⧸ φ.range) = F.γ g • f (u.1 g) := rfl

theorem isLin_indMap (f : X →+ V) (hf : A.IsLin ((F.res φ).space V) f) :
    (SMod.indMod (act := F.act) A).IsLin ((F.space V).finsupp (G ⧸ φ.range)) (F.indMap f hf) := by
  constructor
  · intro r u
    ext y
    induction y using QuotientGroup.induction_on with
    | _ g =>
      change F.γ g • f (A.q (F.act g⁻¹ r) (u.1 g)) = F.ι r • F.γ g • f (u.1 g)
      rw [hf.map_q]
      change F.γ g • F.ι (F.act g⁻¹ r) • f (u.1 g) = _
      have h : F.act g (F.act g⁻¹ r) = r := by
        rw [map_inv]
        exact (F.act g).apply_symm_apply r
      rw [smul_smul, smul_smul, F.conj, h]
  · intro a u
    ext y
    induction y using QuotientGroup.induction_on with
    | _ g =>
      change F.γ g • f (u.1 (a⁻¹ * g)) = F.γ a • F.γ (a⁻¹ * g) • f (u.1 (a⁻¹ * g))
      rw [smul_smul, ← map_mul, mul_inv_cancel_left]

/-- **The extension property for subgroups.** -/
theorem Star.res (hF : F.Star) {φ : H →* G} (hφ : Function.Injective φ)
    (hTF : F.TF ((F.space F.L).finsupp (G ⧸ φ.range))) : (F.res φ).Star := by
  intro P M _ _ A B j hj hjl hTFq f hf
  let σ : (G ⧸ φ.range →₀ F.L) →+ F.L := Finsupp.liftAddHom fun _ => AddMonoidHom.id F.L
  have hσ : ((F.space F.L).finsupp (G ⧸ φ.range)).IsLin (F.space F.L) σ :=
    SMod.isLin_liftAddHom (fun _ _ _ => rfl) fun _ _ _ => rfl
  have hinj : Function.Injective hjl.ind := fun u v h =>
    Subtype.ext (funext fun g => hj (congrFun (congrArg Subtype.val h) g))
  -- the quotient of the induced modules
  have hTF' : F.TFQuot (SMod.indMod (act := F.act) B) hjl.ind := by
    intro u hu
    have h1 : ∃ g, u.1 g ∉ j.range := by
      by_contra! h
      choose v hv using h
      refine hu ⟨⟨v, fun g h => hj ?_, u.2.2.subset ?_⟩, Subtype.ext (funext hv)⟩
      · rw [hv, SMod.ind_apply_mul, hjl.map_g, hv]
      · rintro _ ⟨g, rfl, hg⟩
        exact ⟨g, rfl, fun h => hg (hj (by rw [hv, h, map_zero]))⟩
    obtain ⟨g, hg⟩ := h1
    obtain ⟨f₁, hf₁, h0, hne⟩ := hTFq _ hg
    have h2 : F.indMap f₁ hf₁ u ≠ 0 := fun h => by
      have h3 := DFunLike.congr_fun h (g : G ⧸ φ.range)
      rw [indMap_apply] at h3
      exact hne ((smul_eq_zero.1 h3).resolve_left (F.γ_ne_zero g))
    obtain ⟨f₂, hf₂, hne'⟩ := hTF _ h2
    refine ⟨f₂.comp (F.indMap f₁ hf₁), hf₂.comp (F.isLin_indMap f₁ hf₁), fun p => ?_, hne'⟩
    have h3 : F.indMap f₁ hf₁ (hjl.ind p) = 0 := by
      ext y
      induction y using QuotientGroup.induction_on with
      | _ k =>
        change F.γ k • f₁ (j (p.1 k)) = 0
        rw [h0, smul_zero]
    rw [AddMonoidHom.comp_apply, h3, map_zero]
  obtain ⟨R, hR, hRj⟩ := hF _ _ (SMod.indMod (act := F.act) A) (SMod.indMod (act := F.act) B)
    hjl.ind hinj hjl.isLin_ind hTF' (σ.comp (F.indMap f hf)) (hσ.comp (F.isLin_indMap f hf))
  refine ⟨R.comp (SMod.toInd (act := F.act) B hφ),
    (hR.res φ).comp (SMod.isLin_toInd (act := F.act) B hφ), fun p => ?_⟩
  have h1 : SMod.toInd (act := F.act) B hφ (j p) =
      hjl.ind (SMod.toInd (act := F.act) A hφ p) := by
    refine Subtype.ext (funext fun g => ?_)
    change _ = j ((SMod.toInd (act := F.act) A hφ p).1 g)
    by_cases hg : ∃ h, φ h = g
    · obtain ⟨h, rfl⟩ := hg
      rw [SMod.toInd_apply, SMod.toInd_apply, hjl.map_g]
    · rw [SMod.toInd_apply_of_notMem hφ _ hg, SMod.toInd_apply_of_notMem hφ _ hg, map_zero]
  have h2 : F.indMap f hf (SMod.toInd (act := F.act) A hφ p) =
      Finsupp.single ((1 : G) : G ⧸ φ.range) (f p) := by
    ext y
    induction y using QuotientGroup.induction_on with
    | _ g =>
      rw [indMap_apply]
      by_cases hg : ∃ h, φ h = g
      · obtain ⟨h, rfl⟩ := hg
        have h3 : ((φ h : G) : G ⧸ φ.range) = ((1 : G) : G ⧸ φ.range) :=
          (QuotientGroup.eq.2 (by rw [inv_one, one_mul]; exact ⟨h, rfl⟩)).symm
        rw [h3, Finsupp.single_eq_same, SMod.toInd_apply, hf.map_g]
        change F.γ (φ h) • F.γ (φ h⁻¹) • f p = f p
        rw [smul_smul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_smul]
      · have h3 : ((g : G) : G ⧸ φ.range) ≠ ((1 : G) : G ⧸ φ.range) := fun h => by
          obtain ⟨k, hk⟩ := QuotientGroup.eq.1 h.symm
          exact hg ⟨k, by rw [hk, inv_one, one_mul]⟩
        rw [Finsupp.single_eq_of_ne h3, SMod.toInd_apply_of_notMem hφ _ hg, map_zero, smul_zero]
  rw [AddMonoidHom.comp_apply, h1, hRj, AddMonoidHom.comp_apply, h2]
  exact Finsupp.liftAddHom_apply_single _ _ _

end Frame

end P0038
