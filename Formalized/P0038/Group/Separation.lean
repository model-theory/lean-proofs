module

public import Formalized.P0038.Group.Closure
import Mathlib.Tactic.LinearCombination

/-!
# Cocycles that vanish on a closed subgroup

Let `D` be a good pair for the group `G` and `C` a closed subgroup of `G`. A cocycle that vanishes
on `C` is constant on the left cosets `g C`, so it is a function on `G / C`. This file shows that
these functions satisfy only the trivial relations: if rational numbers `a y`, for `y` in a finite
subset `S` of `G / C`, have the sum zero, and `∑ a y • c y = 0` for all cocycles `c` that vanish on
`C`, then all `a y` are zero.

For the proof consider two cocycles `c` and `c'` that vanish on `C`. The function
`y ↦ (c y ⊗ c' y, (c y, c' y))` is again a cocycle, with values in the group `(D ⊗ D) × (D × D)`
with a suitable action of `G`, and the linear maps from this module to `D` separate its points. So
the relation holds for `c y ⊗ c' y` too, and for every additive map `s : D → ℚ` the numbers
`a y * s (c y)` are again a relation. As the cocycles separate the points of `G / C`, the claim
follows by induction on `S`.

* `P0038.SMod.twist`, `P0038.Frame.Star.tf_twist`: the extension of modules that is defined by a
  cocycle.
* `P0038.Pair.IsCosetCocycle`: cocycles that vanish on `C` as functions on `G / C`.
* `P0038.Pair.IsCosetCocycle.eq_zero_of_relation`: the theorem.
-/

@[expose] public section

namespace P0038

open TensorProduct

variable {G : Type} [Group G]

section Twist

variable {Q : Type} [DivisionRing Q] {act : G →* RingAut Q} {X Y : Type} [AddCommGroup X]
  [AddCommGroup Y]

/-- The extension of the module `X` by the module `Y` that is defined by a cocycle `e` with values
in the additive maps from `X` to `Y`: the group acts on `Y × X` by
`g (y, x) = (g y + e g (g x), g x)`. -/
def SMod.twist (A : SMod act X) (B : SMod act Y) (e : G → X →+ Y)
    (hq : ∀ a r x, e a (A.q r x) = B.q r (e a x))
    (hg : ∀ a b x, e (a * b) x = e a x + B.g a (e b (A.g a⁻¹ x))) : SMod act (Y × X) where
  q :=
    { toFun := fun r => AddMonoidHom.prodMap (B.q r) (A.q r)
      map_one' := AddMonoidHom.ext fun x => Prod.ext (DFunLike.congr_fun (map_one B.q) x.1)
        (DFunLike.congr_fun (map_one A.q) x.2)
      map_mul' := fun r s => AddMonoidHom.ext fun x =>
        Prod.ext (DFunLike.congr_fun (map_mul B.q r s) x.1)
          (DFunLike.congr_fun (map_mul A.q r s) x.2)
      map_zero' := AddMonoidHom.ext fun x => Prod.ext (DFunLike.congr_fun (map_zero B.q) x.1)
        (DFunLike.congr_fun (map_zero A.q) x.2)
      map_add' := fun r s => AddMonoidHom.ext fun x =>
        Prod.ext (DFunLike.congr_fun (map_add B.q r s) x.1)
          (DFunLike.congr_fun (map_add A.q r s) x.2) }
  g :=
    { toFun := fun a =>
        (AddMonoidHom.comp (B.g a) (AddMonoidHom.fst Y X) +
          (e a).comp (AddMonoidHom.comp (A.g a) (AddMonoidHom.snd Y X))).prod
            (AddMonoidHom.comp (A.g a) (AddMonoidHom.snd Y X))
      map_one' := AddMonoidHom.ext fun x => by
        have h1 : ∀ x, A.g 1 x = x := DFunLike.congr_fun (map_one A.g)
        have h2 : ∀ y, B.g 1 y = y := DFunLike.congr_fun (map_one B.g)
        have h3 : e 1 x.2 = 0 := by simpa [h1, h2] using hg 1 1 x.2
        change (B.g 1 x.1 + e 1 (A.g 1 x.2), A.g 1 x.2) = x
        rw [h1, h2, h3, add_zero]
      map_mul' := fun a b => AddMonoidHom.ext fun x => by
        have h1 : ∀ x, A.g (a * b) x = A.g a (A.g b x) := DFunLike.congr_fun (map_mul A.g a b)
        have h2 : ∀ y, B.g (a * b) y = B.g a (B.g b y) := DFunLike.congr_fun (map_mul B.g a b)
        have h3 : ∀ x, A.g a⁻¹ (A.g a x) = x := fun x => by
          have h := DFunLike.congr_fun (map_mul A.g a⁻¹ a) x
          rw [inv_mul_cancel, map_one] at h
          exact h.symm
        change (B.g (a * b) x.1 + e (a * b) (A.g (a * b) x.2), A.g (a * b) x.2) =
          (B.g a (B.g b x.1 + e b (A.g b x.2)) + e a (A.g a (A.g b x.2)), A.g a (A.g b x.2))
        rw [h1, h2, hg, h3, map_add, add_assoc, add_comm (e a _)] }
  comm a r x := Prod.ext (by
    change B.g a (B.q r x.1) + e a (A.g a (A.q r x.2)) =
      B.q (act a r) (B.g a x.1 + e a (A.g a x.2))
    rw [B.comm, A.comm, hq, map_add]) (A.comm a r x.2)

/-- If the points of `X` and of `Y` are separated by the linear maps to `L`, then also the points of
an extension of `X` by `Y`. -/
theorem Frame.Star.tf_twist {F : Frame G} (hF : F.Star) {A : SMod F.act X} {B : SMod F.act Y}
    (hA : F.TF A) (hB : F.TF B) {e : G → X →+ Y} (hq : ∀ a r x, e a (A.q r x) = B.q r (e a x))
    (hg : ∀ a b x, e (a * b) x = e a x + B.g a (e b (A.g a⁻¹ x))) :
    F.TF (A.twist B e hq hg) := by
  refine hF.tf (j := AddMonoidHom.inl Y X) (fun x y h => congrArg Prod.fst h)
    ⟨fun r y => ?_, fun a y => ?_⟩ hB fun m hm => ?_
  · exact Prod.ext rfl (map_zero (A.q r)).symm
  · refine Prod.ext ?_ (map_zero (A.g a)).symm
    change B.g a y = B.g a y + e a (A.g a 0)
    rw [map_zero, map_zero, add_zero]
  · obtain ⟨f, hf, hne⟩ := hA m.2 fun h => hm ⟨m.1, Prod.ext rfl h.symm⟩
    exact ⟨f.comp (AddMonoidHom.snd Y X), ⟨fun r x => hf.map_q r x.2, fun a x => hf.map_g a x.2⟩,
      fun _ => map_zero f, hne⟩

end Twist

namespace Pair

variable {P : Pair G} {C : Subgroup G}

/-- The function `c` on the left cosets of `C` comes from a **cocycle** with values in `D` that
vanishes on `C`. -/
def IsCosetCocycle (P : Pair G) (C : Subgroup G) (c : G ⧸ C → P.D) : Prop :=
  c (1 : G) = 0 ∧ ∀ (g : G) (y : G ⧸ C), c (g • y) = c g + P.γ g * c y

/-- A cocycle that vanishes on `C` is a function on the left cosets of `C`. -/
theorem IsCocycle.exists_isCosetCocycle {c : G → P.D} (hc : P.IsCocycle c)
    (h0 : ∀ x ∈ C, c x = 0) :
    ∃ c' : G ⧸ C → P.D, P.IsCosetCocycle C c' ∧ ∀ g : G, c' g = c g := by
  have h : ∀ a b, QuotientGroup.leftRel C a b → c a = c b := fun a b hab => by
    have h1 := hc a (a⁻¹ * b)
    rw [mul_inv_cancel_left, h0 _ (QuotientGroup.leftRel_apply.1 hab), smul_zero, add_zero] at h1
    exact h1.symm
  refine ⟨Quotient.lift c h, ⟨hc.map_one, ?_⟩, fun _ => rfl⟩
  rintro g ⟨y⟩
  exact hc g y

/-- The cocycles that vanish on a closed subgroup separate the points of the coset space. -/
theorem exists_isCosetCocycle_ne (hC : P.cl C = C) {y z : G ⧸ C} (hyz : y ≠ z) :
    ∃ c, P.IsCosetCocycle C c ∧ c y ≠ c z := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective z
  have hgh : g⁻¹ * h ∉ P.cl C := fun H => hyz (QuotientGroup.eq.2 (by rwa [hC] at H))
  obtain ⟨c, hc, hc0, hc1⟩ := exists_cocycle_one_of_notMem_cl hgh
  obtain ⟨c', hc', hcc'⟩ := hc.exists_isCosetCocycle hc0
  refine ⟨c', hc', fun H => ?_⟩
  have h1 := hc g (g⁻¹ * h)
  rw [mul_inv_cancel_left, hc1, ← hcc', ← hcc', ← H, smul_eq_mul, mul_one, left_eq_add] at h1
  exact P.frame.γ_ne_zero g h1

namespace IsCosetCocycle

variable {c c' : G ⧸ C → P.D}

/-- The additive maps `(d, d') ↦ c g ⊗ d' + d ⊗ c' g` from `D × D` to `D ⊗ D`. -/
noncomputable def cross (c c' : G ⧸ C → P.D) (g : G) : P.D × P.D →+ P.D ⊗[ℚ] P.D :=
  (TensorProduct.mk ℚ P.D P.D (c g)).toAddMonoidHom.comp (AddMonoidHom.snd P.D P.D) +
    ((TensorProduct.mk ℚ P.D P.D).flip (c' g)).toAddMonoidHom.comp (AddMonoidHom.fst P.D P.D)

theorem cross_apply (c c' : G ⧸ C → P.D) (g : G) (d d' : P.D) :
    cross c c' g (d, d') = c g ⊗ₜ[ℚ] d' + d ⊗ₜ[ℚ] c' g := rfl

theorem cross_q (c c' : G ⧸ C → P.D) (g : G) (r : ℚ) (x : P.D × P.D) :
    cross c c' g ((P.frame.space (P.D × P.D)).q r x) =
      (P.tensor (P.frame.space P.D)).q r (cross c c' g x) := by
  change c g ⊗ₜ[ℚ] (algebraMap ℚ P.D r * x.2) + (algebraMap ℚ P.D r * x.1) ⊗ₜ[ℚ] c' g =
    (P.tensor (P.frame.space P.D)).q r (c g ⊗ₜ[ℚ] x.2 + x.1 ⊗ₜ[ℚ] c' g)
  rw [map_add, tensor_q_tmul, tensor_q_tmul, ← Algebra.smul_def, ← Algebra.smul_def,
    TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def]
  rfl

theorem cross_g (hc : P.IsCosetCocycle C c) (hc' : P.IsCosetCocycle C c') (g h : G)
    (x : P.D × P.D) : cross c c' (g * h) x = cross c c' g x +
      (P.tensor (P.frame.space P.D)).g g (cross c c' h ((P.frame.space (P.D × P.D)).g g⁻¹ x)) := by
  have h1 : ∀ d : P.D, P.γ g * (P.γ g⁻¹ * d) = d := fun d => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  change c (g • (h : G ⧸ C)) ⊗ₜ[ℚ] x.2 + x.1 ⊗ₜ[ℚ] c' (g • (h : G ⧸ C)) =
    c g ⊗ₜ[ℚ] x.2 + x.1 ⊗ₜ[ℚ] c' g + (P.tensor (P.frame.space P.D)).g g
      (c h ⊗ₜ[ℚ] (P.γ g⁻¹ * x.2) + (P.γ g⁻¹ * x.1) ⊗ₜ[ℚ] c' h)
  rw [hc.2, hc'.2, map_add, tensor_g_tmul, tensor_g_tmul, h1]
  change _ = _ + ((P.γ g * c h) ⊗ₜ[ℚ] (P.γ g * (P.γ g⁻¹ * x.2)) + x.1 ⊗ₜ[ℚ] (P.γ g * c' h))
  rw [h1, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

/-- If a relation holds for all cocycles that vanish on `C`, then its product with the function
`s ∘ c` is again a relation, for every cocycle `c` that vanishes on `C` and every additive map
`s : D → ℚ`. -/
theorem relation_mul (hP : P.frame.Good) {S : Finset (G ⧸ C)} {a : G ⧸ C → ℚ}
    (ha : ∀ c, P.IsCosetCocycle C c → ∑ y ∈ S, a y • c y = 0) (hc : P.IsCosetCocycle C c)
    (hc' : P.IsCosetCocycle C c') (s : P.D →+ ℚ) : ∑ y ∈ S, (a y * s (c y)) • c' y = 0 := by
  let M := (P.frame.space (P.D × P.D)).twist (P.tensor (P.frame.space P.D)) (cross c c')
    (cross_q c c') (cross_g hc hc')
  have hM : P.frame.TF M := hP.star.tf_twist (Frame.tf_space _) (tf_tensor hP .refl _) _ _
  let b : G ⧸ C → (P.D ⊗[ℚ] P.D) × (P.D × P.D) := fun y => (c y ⊗ₜ[ℚ] c' y, (c y, c' y))
  have hb : ∀ (g : G) (y : G ⧸ C), b (g • y) = b g + M.g g (b y) := fun g y => by
    refine Prod.ext ?_ (Prod.ext (hc.2 g y) (hc'.2 g y))
    change c (g • y) ⊗ₜ[ℚ] c' (g • y) = c g ⊗ₜ[ℚ] c' g +
      ((P.γ g * c y) ⊗ₜ[ℚ] (P.γ g * c' y) + (c g ⊗ₜ[ℚ] (P.γ g * c' y) +
        (P.γ g * c y) ⊗ₜ[ℚ] c' g))
    rw [hc.2, hc'.2, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  have hz : ∑ y ∈ S, a y • b y = 0 := by
    by_contra h
    obtain ⟨f, hf, hne⟩ := hM _ h
    refine hne ?_
    rw [map_sum, ← ha (fun y => f (b y)) ⟨?_, fun g y => ?_⟩]
    · exact Finset.sum_congr rfl fun y _ => map_rat_smul f (a y) (b y)
    · change f (c (1 : G) ⊗ₜ[ℚ] c' (1 : G), (c (1 : G), c' (1 : G))) = 0
      rw [hc.1, hc'.1, TensorProduct.zero_tmul]
      exact map_zero f
    · change f (b (g • y)) = f (b g) + P.γ g * f (b y)
      rw [hb, map_add, hf.map_g]
      rfl
  let T : P.D ⊗[ℚ] P.D →ₗ[ℚ] P.D :=
    TensorProduct.lift ((LinearMap.lsmul ℚ P.D).comp s.toRatLinearMap)
  have h := congrArg (fun m : (P.D ⊗[ℚ] P.D) × (P.D × P.D) => T m.1) hz
  change T (∑ y ∈ S, a y • b y).1 = T 0 at h
  rw [Prod.fst_sum, map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ = T (a y • (c y ⊗ₜ[ℚ] c' y))
  rw [map_smul, mul_smul]
  rfl

/-- The cocycles that vanish on a closed subgroup satisfy only the trivial relations. -/
theorem eq_zero_of_relation (hP : P.frame.Good) (hC : P.cl C = C) (S : Finset (G ⧸ C)) :
    ∀ a : G ⧸ C → ℚ, ∑ y ∈ S, a y = 0 →
      (∀ c, P.IsCosetCocycle C c → ∑ y ∈ S, a y • c y = 0) → ∀ y ∈ S, a y = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ _ _ y hy => absurd hy (Finset.notMem_empty y)
  | insert z S hz ih =>
    intro a h0 ha
    have h1 : ∀ y ∈ S, a y = 0 := fun y hy => by
      obtain ⟨c, hc, hyz⟩ := exists_isCosetCocycle_ne hC (ne_of_mem_of_not_mem hy hz)
      obtain ⟨s, hs⟩ := exists_rat_ne_zero (sub_ne_zero.2 hyz)
      rw [map_sub] at hs
      refine (mul_eq_zero.1 (ih (fun x => a x * (s (c x) - s (c z))) ?_ (fun c' hc' => ?_) y
        hy)).resolve_right hs
      · have h2 := congrArg s (ha c hc)
        rw [map_zero, map_sum, Finset.sum_congr rfl fun y _ => map_rat_smul s (a y) (c y),
          Finset.sum_insert hz] at h2
        rw [Finset.sum_insert hz] at h0
        rw [Finset.sum_congr rfl fun x _ => mul_sub (a x) (s (c x)) (s (c z)),
          Finset.sum_sub_distrib, ← Finset.sum_mul]
        simp only [smul_eq_mul] at h2
        linear_combination h2 - s (c z) * h0
      · have h2 := relation_mul hP ha hc hc' s
        have h3 := ha c' hc'
        rw [Finset.sum_insert hz] at h2 h3
        rw [Finset.sum_congr rfl fun x _ => show (a x * (s (c x) - s (c z))) • c' x =
          (a x * s (c x)) • c' x - s (c z) • a x • c' x by
            rw [smul_smul, ← sub_smul]; congr 1; ring, Finset.sum_sub_distrib, ← Finset.smul_sum,
          eq_neg_of_add_eq_zero_right h2, eq_neg_of_add_eq_zero_right h3, smul_neg, smul_smul,
          mul_comm (s (c z)), sub_neg_eq_add, neg_add_cancel]
    refine Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, h1⟩
    rwa [Finset.sum_insert hz, Finset.sum_eq_zero h1, add_zero] at h0

end IsCosetCocycle

end Pair

end P0038
