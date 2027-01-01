module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# P0086: crossed homomorphisms with values in a field of characteristic `p`

Let `G` be a finite group that acts on a field `ℓ` of characteristic `p`, and let `W` be a normal
subgroup of `G` that acts trivially on `ℓ`. Assume that some element of `ℓ` has the trace `1` for
the action of `G ⧸ W`. We write `D` for the group of all homomorphisms `W → 𝔽_p`. Then the
"identity" of `W`, that is, the map `w ↦ (χ ↦ χ w)`, extends to a crossed homomorphism `c` from `G`
to the module of all homomorphisms `D → ℓ`, and `c ^ p - c` is principal
(`P0086.Tame.exists_crossedHom`).

We use this as follows (`P0086.Tame.exists_subgroup_sup_eq_top`). Let `W` be commutative of exponent
`p` and not trivial, let `G₂ → G` be a homomorphism, and let `R₂` be a subgroup of `G₂` that is
mapped onto `W` and that acts trivially on an extension `ℓ₂` of `ℓ` in which finitely many equations
`x ^ p - x = a` are solvable. Then there is a proper subgroup `Y` of `G₂` such that `Y` and `R₂`
generate `G₂`.
-/

@[expose] public section

namespace P0086.Tame

variable {G : Type*} [Group G] (W : Subgroup G) [W.Normal] (p : ℕ)

/-- The action of `σ` on the homomorphisms from `W` to `𝔽_p` by conjugation. -/
def conjHom (σ : G) (χ : Additive W →+ ZMod p) : Additive W →+ ZMod p :=
  χ.comp (MonoidHom.toAdditive (MulAut.conjNormal (H := W) σ).toMonoidHom)

theorem conjHom_apply (σ : G) (χ : Additive W →+ ZMod p) (w : W) :
    conjHom W p σ χ (Additive.ofMul w) = χ (Additive.ofMul (MulAut.conjNormal σ w)) := rfl

theorem conjHom_mul (σ τ : G) (χ : Additive W →+ ZMod p) :
    conjHom W p (σ * τ) χ = conjHom W p τ (conjHom W p σ χ) := by
  refine AddMonoidHom.ext fun w => ?_
  obtain ⟨w, rfl⟩ := Additive.ofMul.surjective w
  rw [conjHom_apply, conjHom_apply, conjHom_apply, map_mul, MulAut.mul_apply]

theorem conjHom_add (σ : G) (χ χ' : Additive W →+ ZMod p) :
    conjHom W p σ (χ + χ') = conjHom W p σ χ + conjHom W p σ χ' := rfl

/-- The element `σ s(t) s(σt)⁻¹` of `W`, where `s` is a section of `G → G ⧸ W`. -/
noncomputable def sectionShift (σ : G) (t : G ⧸ W) : W :=
  ⟨σ * t.out * (σ • t).out⁻¹, by
    rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' t]
    rfl⟩

theorem sectionShift_mul (σ τ : G) (t : G ⧸ W) :
    sectionShift W (σ * τ) t =
      MulAut.conjNormal σ (sectionShift W τ t) * sectionShift W σ (τ • t) := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, MulAut.conjNormal_apply]
  simp only [sectionShift, mul_smul]
  group

theorem sectionShift_of_mem {w : G} (hw : w ∈ W) (t : G ⧸ W) : sectionShift W w t = ⟨w, hw⟩ := by
  have h : w • t = t := by
    conv_lhs => rw [← QuotientGroup.out_eq' t]
    conv_rhs => rw [← QuotientGroup.out_eq' t]
    change ((w * t.out : G) : G ⧸ W) = _
    rw [QuotientGroup.eq_iff_div_mem]
    simpa using hw
  refine Subtype.ext ?_
  simp only [sectionShift, h]
  group

section Duality

private theorem exists_forall_dual_eq {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    [Finite M] (F : (M →ₗ[k] k) → k) (h1 : ∀ f g, F (f + g) = F f + F g)
    (h2 : ∀ (a : k) f, F (a • f) = a * F f) : ∃ w : M, ∀ f, F f = f w := by
  have : FiniteDimensional k M := Module.Finite.of_finite
  obtain ⟨w, hw⟩ := (Module.evalEquiv k M).surjective
    { toFun := F, map_add' := h1, map_smul' := h2 }
  exact ⟨w, fun f => (congrArg (fun g => g f) hw).symm⟩

private theorem exists_dual_apply_ne_zero {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {w : M} (hw : w ≠ 0) : ∃ f : M →ₗ[k] k, f w ≠ 0 := by
  by_contra! h1
  exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 h1)

/-- A finite commutative group of exponent `p` is the dual of its dual. -/
theorem exists_forall_eq_apply_of_smul_eq_zero {M : Type*} [AddCommGroup M] [Finite M] {p : ℕ}
    [Fact p.Prime] (h : ∀ x : M, p • x = 0) (F : (M →+ ZMod p) →+ ZMod p) :
    ∃ w : M, ∀ χ, F χ = χ w := by
  let _ : Module (ZMod p) M := AddCommGroup.zmodModule h
  obtain ⟨w, hw⟩ := exists_forall_dual_eq (k := ZMod p) (M := M) (fun f => F f.toAddMonoidHom)
    (fun f g => map_add F f.toAddMonoidHom g.toAddMonoidHom) (fun a f => by
      have h1 : (a • f).toAddMonoidHom = a.val • f.toAddMonoidHom := by
        ext x
        change a * f x = a.val • f x
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      rw [h1, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val])
  exact ⟨w, fun χ => hw (χ.toZModLinearMap p)⟩

/-- The homomorphisms to `𝔽_p` separate the points of a commutative group of exponent `p`. -/
theorem exists_apply_ne_zero_of_smul_eq_zero {M : Type*} [AddCommGroup M] {p : ℕ}
    [Fact p.Prime] (h : ∀ x : M, p • x = 0) {w : M} (hw : w ≠ 0) :
    ∃ χ : M →+ ZMod p, χ w ≠ 0 := by
  let _ : Module (ZMod p) M := AddCommGroup.zmodModule h
  obtain ⟨f, hf⟩ := exists_dual_apply_ne_zero (k := ZMod p) hw
  exact ⟨f.toAddMonoidHom, hf⟩

variable {W : Subgroup G} {p : ℕ} [Fact p.Prime]

theorem exists_forall_eq_apply [Finite W] (hcomm : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a)
    (hexp : ∀ a ∈ W, a ^ p = 1) (F : (Additive W →+ ZMod p) →+ ZMod p) :
    ∃ w : W, ∀ χ, F χ = χ (Additive.ofMul w) := by
  let _ : AddCommGroup (Additive W) :=
    { (inferInstance : AddGroup (Additive W)) with
      add_comm := fun a b => Additive.toMul.injective
        (Subtype.ext (hcomm a.toMul a.toMul.2 b.toMul b.toMul.2)) }
  have : Finite (Additive W) := inferInstanceAs (Finite W)
  obtain ⟨w, hw⟩ := exists_forall_eq_apply_of_smul_eq_zero (M := Additive W)
    (fun x => Additive.toMul.injective (Subtype.ext (hexp x.toMul x.toMul.2))) F
  exact ⟨w.toMul, hw⟩

theorem exists_apply_ne_zero (hcomm : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a)
    (hexp : ∀ a ∈ W, a ^ p = 1) {w : W} (hw : w ≠ 1) :
    ∃ χ : Additive W →+ ZMod p, χ (Additive.ofMul w) ≠ 0 := by
  let _ : AddCommGroup (Additive W) :=
    { (inferInstance : AddGroup (Additive W)) with
      add_comm := fun a b => Additive.toMul.injective
        (Subtype.ext (hcomm a.toMul a.toMul.2 b.toMul b.toMul.2)) }
  exact exists_apply_ne_zero_of_smul_eq_zero (M := Additive W)
    (fun x => Additive.toMul.injective (Subtype.ext (hexp x.toMul x.toMul.2)))
    (w := Additive.ofMul w) fun h => hw (Additive.ofMul.injective h)

end Duality

section PGroup

variable {p : ℕ} [Fact p.Prime]

/-- A nontrivial finite `p`-group has a surjective homomorphism to the group with `p` elements. -/
theorem exists_surjective_of_isPGroup {R : Type*} [Group R] [Finite R] [Nontrivial R]
    (hR : IsPGroup p R) : ∃ χ : R →* Multiplicative (ZMod p), Function.Surjective χ := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hR
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h, pow_zero] at hn
    exact (Finite.one_lt_card (α := R)).ne' hn
  obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := R) p (n := n)
    (by rw [hn]; exact pow_dvd_pow p n.le_succ)
  have hindex : M.index = p := by
    have h1 := M.card_mul_index
    rw [hM, hn, pow_succ] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) h1
  have : M.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hindex, hn, hp.pow_minFac n.succ_ne_zero])
  have hcard : Nat.card (R ⧸ M) = p := by rw [← Subgroup.index_eq_card, hindex]
  let e : (R ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' M),
    e.surjective.comp (QuotientGroup.mk'_surjective M)⟩

/-- **An elementary abelian quotient.** A nontrivial normal `p`-subgroup `R` of a finite group `G`
has a proper subgroup `D`, normal in `G`, such that `R ⧸ D` is commutative of exponent `p`. -/
theorem exists_normal_lt_of_isPGroup [Finite G] {R : Subgroup G} [hn : R.Normal]
    (hR : IsPGroup p R) (h : R ≠ ⊥) : ∃ D : Subgroup G, D.Normal ∧ D < R ∧
      (∀ a ∈ R, ∀ b ∈ R, a * b * a⁻¹ * b⁻¹ ∈ D) ∧ ∀ a ∈ R, a ^ p ∈ D := by
  let D : Subgroup G := (⨅ χ : R →* Multiplicative (ZMod p), χ.ker).map R.subtype
  have hD (a : G) : a ∈ D ↔ ∃ ha : a ∈ R, ∀ χ : R →* Multiplicative (ZMod p), χ ⟨a, ha⟩ = 1 := by
    simp [D, Subgroup.mem_iInf, MonoidHom.mem_ker]
  refine ⟨D, ⟨fun a ha g => ?_⟩, lt_of_le_of_ne (Subgroup.map_subtype_le _) fun hDR => ?_,
    fun a ha b hb => ?_, fun a ha => ?_⟩
  · rw [hD] at ha ⊢
    obtain ⟨haR, ha⟩ := ha
    exact ⟨hn.conj_mem a haR g, fun χ => ha (χ.comp (MulAut.conjNormal g).toMonoidHom)⟩
  · have : Nontrivial R := (Subgroup.nontrivial_iff_ne_bot R).2 h
    obtain ⟨χ, hχ⟩ := exists_surjective_of_isPGroup hR
    obtain ⟨a, ha⟩ := hχ (Multiplicative.ofAdd 1)
    have h1 : (a : G) ∈ D := by rw [hDR]; exact a.2
    obtain ⟨_, h2⟩ := (hD a).1 h1
    exact one_ne_zero (α := ZMod p) (Multiplicative.ofAdd.injective (ha.symm.trans (h2 χ)))
  · rw [hD]
    refine ⟨R.mul_mem (R.mul_mem (R.mul_mem ha hb) (R.inv_mem ha)) (R.inv_mem hb), fun χ => ?_⟩
    have h1 : (⟨a * b * a⁻¹ * b⁻¹, R.mul_mem (R.mul_mem (R.mul_mem ha hb) (R.inv_mem ha))
      (R.inv_mem hb)⟩ : R) = ⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹ := rfl
    rw [h1, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (χ _) (χ _),
      mul_inv_cancel_right, mul_inv_cancel]
  · rw [hD]
    refine ⟨R.pow_mem ha p, fun χ => ?_⟩
    have h1 : (⟨a ^ p, R.pow_mem ha p⟩ : R) = ⟨a, ha⟩ ^ p := rfl
    rw [h1, map_pow]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

end PGroup

section Field

variable [Fact p.Prime] {l : Type*} [Field l] [CharP l p] (α : G →* (l ≃+* l))

/-- **A crossed homomorphism that extends the identity of `W`.** Let `W` act trivially on `l`, and
let `z` be an element whose trace for the action of `G ⧸ W` is `1`. There are a crossed homomorphism
`c` from `G` to the group of homomorphisms from `Hom(W, 𝔽_p)` to `l` and a homomorphism `e` such
that `c w χ = χ w` for `w ∈ W`, and `c σ ^ p - c σ = σ e - e`. -/
theorem exists_crossedHom (hα : ∀ w ∈ W, α w = 1) [Fintype (G ⧸ W)] {z : l}
    (hz : ∑ t : G ⧸ W, α t.out z = 1) :
    ∃ (c : G → (Additive W →+ ZMod p) →+ l) (e : (Additive W →+ ZMod p) →+ l),
      (∀ σ τ χ, c (σ * τ) χ = c σ χ + α σ (c τ (conjHom W p σ χ))) ∧
      (∀ (w : W) χ, c w χ = ZMod.castHom dvd_rfl l (χ (Additive.ofMul w))) ∧
      ∀ σ χ, c σ χ ^ p - c σ χ = α σ (e (conjHom W p σ χ)) - e χ := by
  set j := ZMod.castHom dvd_rfl l
  have hαj (σ : G) (a : ZMod p) : α σ (j a) = j a :=
    congrFun (congrArg DFunLike.coe (Subsingleton.elim ((α σ).toRingHom.comp j) j)) a
  have hαW (σ : G) (w : G) (hw : w ∈ W) (x : l) : α (σ * w) x = α σ x := by
    rw [map_mul, hα w hw, mul_one]
  have hαout (σ : G) (t : G ⧸ W) : α (σ • t).out z = α (σ * t.out) z := by
    have h : (σ * t.out)⁻¹ * (σ • t).out ∈ W := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' t]
      rfl
    rw [← hαW (σ * t.out) _ h, mul_inv_cancel_left]
  let c (σ : G) : (Additive W →+ ZMod p) →+ l :=
    { toFun := fun χ => ∑ t : G ⧸ W, α (σ * t.out) z * j (χ (Additive.ofMul (sectionShift W σ t)))
      map_zero' := by simp
      map_add' := fun χ χ' => by
        simp only [AddMonoidHom.add_apply, map_add, mul_add, Finset.sum_add_distrib] }
  have hc (σ : G) (χ) : c σ χ =
    ∑ t : G ⧸ W, α (σ * t.out) z * j (χ (Additive.ofMul (sectionShift W σ t))) := rfl
  have hmul (σ τ : G) (χ) : c (σ * τ) χ = c σ χ + α σ (c τ (conjHom W p σ χ)) := by
    have h1 : c σ χ = ∑ t : G ⧸ W, α (σ * τ * t.out) z *
        j (χ (Additive.ofMul (sectionShift W σ (τ • t)))) := by
      rw [hc, ← Equiv.sum_comp (MulAction.toPerm τ)]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [MulAction.toPerm_apply]
      rw [← hαout, smul_smul, hαout]
    rw [h1, hc, hc, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2 : α σ (α (τ * t.out) z) = α (σ * τ * t.out) z := by
      rw [mul_assoc σ, map_mul α σ]
      rfl
    rw [map_mul (α σ), h2, hαj, conjHom_apply, sectionShift_mul, ofMul_mul, map_add, map_add,
      mul_add, add_comm]
  have hw (w : W) (χ) : c w χ = j (χ (Additive.ofMul w)) := by
    rw [hc]
    have h1 (t : G ⧸ W) : α ((w : G) * t.out) z * j (χ (Additive.ofMul (sectionShift W w t))) =
        α t.out z * j (χ (Additive.ofMul w)) := by
      rw [sectionShift_of_mem W w.2, map_mul, hα w w.2, one_mul]
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← Finset.sum_mul, hz, one_mul]
  -- the map `x ^ p - x`
  have hcp : ExpChar l p := ExpChar.prime Fact.out
  let P : l →+ l := (frobenius l p).toAddMonoidHom - AddMonoidHom.id l
  have hP (x : l) : P x = x ^ p - x := rfl
  have hPα (σ : G) (x : l) : P (α σ x) = α σ (P x) := by rw [hP, hP, map_sub, map_pow]
  have hPj (a : ZMod p) : P (j a) = 0 := by rw [hP, ← map_pow, ZMod.pow_card, sub_self]
  have hδ (σ τ : G) (χ) : P (c (σ * τ) χ) = P (c σ χ) + α σ (P (c τ (conjHom W p σ χ))) := by
    rw [hmul, map_add, hPα]
  have hδW (σ : G) (w : G) (hwW : w ∈ W) (χ) : P (c (σ * w) χ) = P (c σ χ) := by
    rw [hδ, show c w (conjHom W p σ χ) = _ from hw ⟨w, hwW⟩ _, hPj, map_zero, add_zero]
  have hδout (σ : G) (t : G ⧸ W) (χ) : P (c (σ • t).out χ) = P (c (σ * t.out) χ) := by
    have h : (σ * t.out)⁻¹ * (σ • t).out ∈ W := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' t]
      rfl
    rw [← hδW (σ * t.out) _ h, mul_inv_cancel_left]
  let e : (Additive W →+ ZMod p) →+ l :=
    -∑ t : G ⧸ W, (AddMonoidHom.mulLeft (α t.out z)).comp (P.comp (c t.out))
  have he (χ) : e χ = -∑ t : G ⧸ W, α t.out z * P (c t.out χ) := by
    simp only [e, AddMonoidHom.neg_apply, AddMonoidHom.finsetSum_apply]
    rfl
  refine ⟨c, e, hmul, hw, fun σ χ => ?_⟩
  have hz' : ∑ t : G ⧸ W, α (σ * t.out) z = 1 := by
    have h1 : ∑ t : G ⧸ W, α (σ * t.out) z = α σ (∑ t : G ⧸ W, α t.out z) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul]
      rfl
    rw [h1, hz, map_one]
  have h2 : e χ = -∑ t : G ⧸ W, α (σ * t.out) z * P (c (σ * t.out) χ) := by
    rw [he, ← Equiv.sum_comp (MulAction.toPerm σ)]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    simp only [MulAction.toPerm_apply]
    rw [hαout, hδout]
  have h3 : α σ (e (conjHom W p σ χ)) =
      -∑ t : G ⧸ W, α (σ * t.out) z * (P (c (σ * t.out) χ) - P (c σ χ)) := by
    rw [he, map_neg, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [hδ, add_sub_cancel_left, map_mul (α σ), map_mul α]
    rfl
  rw [← hP, h2, h3]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz', one_mul]
  ring

/-- **A subgroup that generates everything together with `R₂`.** Let `c` and `e` be as in
`exists_crossedHom`, and let `W` be commutative of exponent `p` and not trivial. Let `G₂ → G` be a
homomorphism, and let `R₂` be a subgroup of `G₂` that is mapped onto `W` and that acts trivially on
an extension `l₂` of `l` in which the equations `x ^ p - x = e χ` are solvable. Then there is a
proper subgroup `Y` of `G₂` such that `Y` and `R₂` generate `G₂`. -/
theorem exists_subgroup_sup_eq_top [Finite W] (hcomm : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a)
    (hexp : ∀ a ∈ W, a ^ p = 1) (hW : W ≠ ⊥) {c : G → (Additive W →+ ZMod p) →+ l}
    {e : (Additive W →+ ZMod p) →+ l}
    (h1 : ∀ σ τ χ, c (σ * τ) χ = c σ χ + α σ (c τ (conjHom W p σ χ)))
    (h2 : ∀ (w : W) χ, c w χ = ZMod.castHom dvd_rfl l (χ (Additive.ofMul w)))
    (h3 : ∀ σ χ, c σ χ ^ p - c σ χ = α σ (e (conjHom W p σ χ)) - e χ)
    {G₂ : Type*} [Group G₂] (π : G₂ →* G) {l₂ : Type*} [Field l₂] (i : l →+* l₂)
    (α₂ : G₂ →* (l₂ ≃+* l₂)) (hαi : ∀ σ x, α₂ σ (i x) = i (α (π σ) x))
    (hroot : ∀ χ, ∃ x : l₂, x ^ p - x = i (e χ))
    (R₂ : Subgroup G₂) (hR₂ : ∀ r ∈ R₂, α₂ r = 1) (hπ : R₂.map π = W) :
    ∃ Y : Subgroup G₂, Y ≠ ⊤ ∧ Y ⊔ R₂ = ⊤ := by
  have hchar : CharP l₂ p := charP_of_injective_ringHom i.injective p
  have hexpchar : ExpChar l₂ p := .prime Fact.out
  let P : l₂ →+ l₂ := (frobenius l₂ p).toAddMonoidHom - AddMonoidHom.id l₂
  have hP (x : l₂) : P x = x ^ p - x := rfl
  have hPα (σ : G₂) (x : l₂) : P (α₂ σ x) = α₂ σ (P x) := by rw [hP, hP, map_sub, map_pow]
  -- an additive solution of the equations
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Additive W →+ ZMod p) →+ l₂, ∀ χ, P (ρ χ) = i (e χ) := by
    let _ : Algebra (ZMod p) l₂ := ZMod.algebra l₂ p
    let b := Module.Basis.ofVectorSpace (ZMod p) (Additive W →+ ZMod p)
    choose r hr using hroot
    let ρ := b.constr ℕ fun k => r (b k)
    refine ⟨ρ.toAddMonoidHom, fun χ => ?_⟩
    have h4 : (P.comp ρ.toAddMonoidHom).toZModLinearMap p =
        (i.toAddMonoidHom.comp e).toZModLinearMap p := b.ext fun k => by
      change P (ρ (b k)) = i (e (b k))
      rw [show ρ (b k) = r (b k) from b.constr_basis ℕ _ k, hP, hr]
    exact congrArg (fun f => f χ) h4
  -- the crossed homomorphism `c₂` with values in `W`
  let c₂ (σ : G₂) : (Additive W →+ ZMod p) →+ l₂ :=
    i.toAddMonoidHom.comp (c (π σ)) -
      ((α₂ σ).toRingHom.toAddMonoidHom.comp
        (ρ.comp { toFun := conjHom W p (π σ), map_zero' := rfl, map_add' := fun _ _ => rfl }) - ρ)
  have hc₂ (σ : G₂) (χ) : c₂ σ χ = i (c (π σ) χ) - (α₂ σ (ρ (conjHom W p (π σ) χ)) - ρ χ) := rfl
  have hmul (σ τ : G₂) (χ) : c₂ (σ * τ) χ = c₂ σ χ + α₂ σ (c₂ τ (conjHom W p (π σ) χ)) := by
    rw [hc₂, hc₂, hc₂, map_mul π, h1, conjHom_mul, map_mul α₂, map_add, map_sub, map_sub, hαi]
    change _ - (α₂ σ (α₂ τ _) - _) = _
    ring
  have hfix (σ : G₂) (χ) : P (c₂ σ χ) = 0 := by
    rw [hc₂, map_sub, map_sub, hPα, hρ, hρ, hαi, ← map_sub, ← h3, hP, map_sub, map_pow, sub_self]
  -- the values are given by elements of `W`
  have hval (σ : G₂) : ∃ w : W, ∀ χ, c₂ σ χ = ZMod.castHom dvd_rfl l₂ (χ (Additive.ofMul w)) := by
    have h4 (χ) : ∃ a : ZMod p, ZMod.castHom dvd_rfl l₂ a = c₂ σ χ := by
      have h5 : c₂ σ χ ∈ (⊥ : Subfield l₂) :=
        (Subfield.mem_bot_iff_pow_eq_self (F := l₂) (p := p)).2 (sub_eq_zero.1 (hfix σ χ))
      rw [← ZMod.fieldRange_castHom_eq_bot p] at h5
      exact h5
    choose F hF using h4
    have hinj : Function.Injective (ZMod.castHom dvd_rfl l₂ : ZMod p →+* l₂) :=
      RingHom.injective _
    let F' : (Additive W →+ ZMod p) →+ ZMod p :=
      { toFun := F
        map_zero' := hinj (by rw [hF, map_zero, map_zero])
        map_add' := fun χ χ' => hinj (by rw [hF, map_add, map_add, hF, hF]) }
    obtain ⟨w, hw⟩ := exists_forall_eq_apply hcomm hexp F'
    exact ⟨w, fun χ => by rw [← hF, ← hw]; rfl⟩
  -- on `R₂` the crossed homomorphism is the given map to `W`
  have hR (r : G₂) (hr : r ∈ R₂) (w : W) (hw : (w : G) = π r) (χ) :
      c₂ r χ = ZMod.castHom dvd_rfl l₂ (χ (Additive.ofMul w)) := by
    have h4 : conjHom W p (π r) χ = χ := by
      refine AddMonoidHom.ext fun v => ?_
      obtain ⟨v, rfl⟩ := Additive.ofMul.surjective v
      rw [conjHom_apply]
      refine congrArg (fun v => χ (Additive.ofMul v)) (Subtype.ext ?_)
      rw [MulAut.conjNormal_apply, ← hw, hcomm w w.2 v v.2, mul_inv_cancel_right]
    rw [hc₂, h4, hR₂ r hr, ← hw, h2]
    simp only [RingAut.one_apply, sub_self, sub_zero]
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
      (i.comp (ZMod.castHom dvd_rfl l)) (ZMod.castHom dvd_rfl l₂))) _
  have hone (χ) : c₂ 1 χ = 0 := by
    have h4 := hmul 1 1 χ
    have h5 : conjHom W p (π 1) χ = χ := by
      refine AddMonoidHom.ext fun v => ?_
      obtain ⟨v, rfl⟩ := Additive.ofMul.surjective v
      rw [conjHom_apply, map_one, map_one]
      rfl
    rw [h5, mul_one, map_one α₂] at h4
    simpa using h4
  let Y : Subgroup G₂ :=
    { carrier := {σ | ∀ χ, c₂ σ χ = 0}
      one_mem' := hone
      mul_mem' := fun {σ τ} hσ hτ χ => by rw [hmul, hσ, hτ, map_zero, add_zero]
      inv_mem' := fun {σ} hσ χ => by
        have h4 := hmul σ⁻¹ σ χ
        rw [inv_mul_cancel, hone, hσ, map_zero, add_zero] at h4
        exact h4.symm }
  have hY (σ : G₂) : σ ∈ Y ↔ ∀ χ, c₂ σ χ = 0 := Iff.rfl
  refine ⟨Y, fun hYtop => hW ?_, ?_⟩
  · rw [Subgroup.eq_bot_iff_forall]
    intro w hw
    obtain ⟨r, hr, hrw⟩ := (hπ ▸ hw : w ∈ R₂.map π)
    by_contra hne
    obtain ⟨χ, hχ⟩ := exists_apply_ne_zero hcomm hexp (w := ⟨w, hw⟩) fun h =>
      hne (congrArg Subtype.val h)
    have h4 : c₂ r χ = 0 := (hY r).1 (hYtop ▸ Subgroup.mem_top r) χ
    rw [hR r hr ⟨w, hw⟩ hrw.symm, map_eq_zero] at h4
    exact hχ h4
  · rw [eq_top_iff]
    intro σ _
    obtain ⟨w, hw⟩ := hval σ
    have h4 : (π σ)⁻¹ * (w⁻¹ : W) * π σ ∈ W := by
      have h6 := ‹W.Normal›.conj_mem _ (w⁻¹ : W).2 (π σ)⁻¹
      rwa [inv_inv] at h6
    obtain ⟨r, hr, hrw⟩ := (hπ ▸ h4 : (π σ)⁻¹ * (w⁻¹ : W) * π σ ∈ R₂.map π)
    have h5 : σ * r ∈ Y := by
      rw [hY]
      intro χ
      have h6 : MulAut.conjNormal (π σ) (⟨_, h4⟩ : W) = w⁻¹ := by
        refine Subtype.ext ?_
        rw [MulAut.conjNormal_apply]
        group
      have h7 (a : ZMod p) : α₂ σ (ZMod.castHom dvd_rfl l₂ a) = ZMod.castHom dvd_rfl l₂ a :=
        congrFun (congrArg DFunLike.coe (Subsingleton.elim
          ((α₂ σ).toRingHom.comp (ZMod.castHom dvd_rfl l₂)) (ZMod.castHom dvd_rfl l₂))) a
      rw [hmul, hw, hR r hr ⟨_, h4⟩ hrw.symm, conjHom_apply, h6, h7, ofMul_inv, map_neg, map_neg,
        add_neg_cancel]
    rw [← mul_inv_cancel_right σ r]
    exact Subgroup.mul_mem_sup h5 (inv_mem hr)

end Field

end P0086.Tame
