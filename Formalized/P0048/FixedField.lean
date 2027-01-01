module

public import Formalized.P0048.RealInvolution
public import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Galois.Infinite

/-!
# P0048: conjugates of an element in a common regular extension

Let `N ≤ B ≤ U₀` be subfields of an algebraically closed field `Ω` that is algebraic over `B`, and
let `σ` be an automorphism of `Ω` that maps `N` and `B` to themselves. We assume that `σ` commutes
with the automorphisms over `U₀` on all elements that are algebraic over `N`, and that `U₀` has only
finitely many extensions of each degree, in the form of the assumption `hbd` below. Let `α ∈ U₀`.

We show that some conjugates `σ ^ j α`, for `k` different numbers `j`, lie in a subfield `L` that
contains `B` and that has no elements that are algebraic over `N`, except for those of `N`. So `L`
is a regular extension of `N`, if `N` is perfect. Moreover, let `R i` be finitely many real closed
subfields that contain `U₀` and induce on `B` orders that `σ` respects. Then the orders extend to
`L`, in the strong form that `L` embeds into `R i` over `B` and the maps `σ ^ j` from `B(α)` to `L`
preserve the orders (`P0048.exists_fixedField`).
-/

@[expose] public section

open Polynomial

namespace P0048

variable {Ω : Type*} [Field Ω]

/-- The subfield of the elements that are fixed by a group of automorphisms. -/
def fixedSubfield (H : Subgroup (RingAut Ω)) : Subfield Ω where
  carrier := {x | ∀ γ ∈ H, γ x = x}
  one_mem' γ _ := map_one γ
  zero_mem' γ _ := map_zero γ
  add_mem' hx hy γ hγ := by rw [map_add, hx γ hγ, hy γ hγ]
  mul_mem' hx hy γ hγ := by rw [map_mul, hx γ hγ, hy γ hγ]
  neg_mem' hx γ hγ := by rw [map_neg, hx γ hγ]
  inv_mem' _ hx γ hγ := by rw [map_inv₀, hx γ hγ]

theorem mem_fixedSubfield {H : Subgroup (RingAut Ω)} {x : Ω} :
    x ∈ fixedSubfield H ↔ ∀ γ ∈ H, γ x = x := Iff.rfl

/-- An automorphism that maps a subfield to itself preserves the algebraic elements. -/
theorem isAlgebraic_apply_iff {N : Subfield Ω} {σ : RingAut Ω} (hσ : ∀ x, σ x ∈ N ↔ x ∈ N) (x : Ω) :
    IsAlgebraic N (σ x) ↔ IsAlgebraic N x := by
  have key : ∀ τ : RingAut Ω, (∀ x, x ∈ N → τ x ∈ N) → ∀ x, IsAlgebraic N x →
      IsAlgebraic N (τ x) := fun τ hτ x hx =>
    hx.ringHom_of_comp_eq ((τ.toRingHom.comp N.subtype).codRestrict N fun y => hτ _ y.2) τ.toRingHom
      (RingHom.injective _) (RingHom.ext fun _ => rfl)
  refine ⟨fun h => ?_, key σ (fun x hx => (hσ x).2 hx) x⟩
  simpa only [aut_inv_apply] using key σ⁻¹ (fun y hy => (hσ _).1 (by rwa [aut_apply_inv])) _ h

/-- Automorphisms over `B` permute the roots of a polynomial over `B`. -/
theorem aeval_apply_eq_zero {B : Subfield Ω} {γ : RingAut Ω} (hγ : γ ∈ fixer (B : Set Ω))
    {p : B[X]} {z : Ω} (hz : aeval z p = 0) : aeval (γ z) p = 0 := by
  have h := aeval_algHom_apply
    (AlgEquiv.ofCommutes γ fun y : B => hγ y y.2 : Ω ≃ₐ[B] Ω).toAlgHom z p
  rw [hz, map_zero] at h
  exact h

variable [IsAlgClosed Ω]

/-- An element that is fixed by all automorphisms over a perfect subfield lies in it. -/
theorem mem_of_forall_fixer {U₀ : Subfield Ω} [PerfectField U₀] [Algebra.IsAlgebraic U₀ Ω] {x : Ω}
    (hx : ∀ g ∈ fixer (U₀ : Set Ω), g x = x) : x ∈ U₀ := by
  have : IsAlgClosure U₀ Ω := ⟨inferInstance, inferInstance⟩
  have : Normal U₀ Ω := IsAlgClosure.normal U₀ Ω
  have : IsGalois U₀ Ω := .mk
  have h := (InfiniteGalois.mem_bot_iff_fixed (k := U₀) x).2 fun g =>
    hx g.toRingEquiv fun y hy => g.commutes ⟨y, hy⟩
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 h
  exact y.2

/-- An element of a finite set that is stable under the automorphisms over a perfect subfield `U₀`
has at most the degree of this set over `U₀`. -/
theorem natDegree_minpoly_le {U₀ : Subfield Ω} [PerfectField U₀] [Algebra.IsAlgebraic U₀ Ω]
    {Z : Finset Ω} (hZ : ∀ g ∈ fixer (U₀ : Set Ω), ∀ z ∈ Z, g z ∈ Z) {z : Ω} (hz : z ∈ Z) :
    (minpoly U₀ z).natDegree ≤ Z.card := by
  classical
  let Q : Ω[X] := ∏ y ∈ Z, (X - C y)
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hQZ : Q.natDegree = Z.card := by simp [Q]
  have hlift : Q ∈ lifts (algebraMap U₀ Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨Q.coeff n, mem_of_forall_fixer fun g hg => ?_⟩, rfl⟩
    have hmap : Q.map g.toRingHom = Q := by
      rw [Polynomial.map_prod]
      refine Finset.prod_bij (fun y _ => g y) (fun y hy => hZ g hg y hy)
        (fun _ _ _ _ h => g.injective h) (fun y hy => ⟨g⁻¹ y, hZ _ (Subgroup.inv_mem _ hg) y hy,
          aut_apply_inv g y⟩) fun y _ => by simp
    conv_rhs => rw [← hmap, coeff_map]
    rfl
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift hQ
  rw [← hQZ, ← hqd]
  refine natDegree_le_of_dvd (minpoly.dvd _ _ ?_) hqm.ne_zero
  rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod]
  exact Finset.prod_eq_zero hz (by simp)

/-- **Conjugates of an element in a common regular extension.** See the explanations at the
beginning of the file. -/
theorem exists_fixedField {N B U₀ : Subfield Ω} [PerfectField U₀] [Algebra.IsAlgebraic B Ω]
    (hNB : N ≤ B) (hBU : B ≤ U₀) (hNU : ∀ x ∈ U₀, IsAlgebraic N x → x ∈ N) {σ : RingAut Ω}
    (hσN : ∀ x, σ x ∈ N ↔ x ∈ N) (hσB : ∀ x, σ x ∈ B ↔ x ∈ B)
    (hσ : ∀ g ∈ fixer (U₀ : Set Ω), ∀ x, IsAlgebraic N x → σ (g x) = g (σ x))
    (hbd : ∀ m : ℕ, ∃ κ : Ω, ∀ g ∈ fixer (U₀ : Set Ω), g κ = κ →
      ∀ z : Ω, (minpoly U₀ z).natDegree ≤ m → g z = z)
    {I : Type*} [Finite I] {R : I → Subfield Ω} [∀ i, IsRealClosed (R i)] (hR : ∀ i, U₀ ≤ R i)
    (hσR : ∀ i, ∀ b ∈ B, (∃ y ∈ R i, y * y = b) → ∃ y ∈ R i, y * y = σ b)
    {α : Ω} (hα : α ∈ U₀) (k : ℕ) :
    ∃ j : Fin k → ℕ, StrictMono j ∧ ∃ L : Subfield Ω, B ≤ L ∧
      (∀ x ∈ L, IsAlgebraic N x → x ∈ N) ∧ (∀ r, (σ ^ j r) α ∈ L) ∧
      ∀ i, ∃ δ ∈ fixer (B : Set Ω), (∀ x ∈ L, δ x ∈ R i) ∧
        ∀ r, ∀ y ∈ Subfield.closure (insert α (B : Set Ω)), (∃ w ∈ R i, w * w = y) →
          ∃ w ∈ R i, w * w = δ ((σ ^ j r) y) := by
  classical
  have halg : Algebra.IsAlgebraic U₀ Ω := by
    let := (Subfield.inclusion hBU).toAlgebra
    have : IsScalarTower B U₀ Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := B) U₀
  have halgR : ∀ i, Algebra.IsAlgebraic (R i) Ω := fun i => by
    let := (Subfield.inclusion (hR i)).toAlgebra
    have : IsScalarTower U₀ (R i) Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := U₀) (R i)
  have hpow : ∀ (j : ℕ) (S : Set Ω), (∀ x, σ x ∈ S ↔ x ∈ S) → ∀ x, (σ ^ j) x ∈ S ↔ x ∈ S := by
    intro j S hS
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ j ih => exact fun x => by rw [pow_succ', RingAut.mul_apply, hS, ih]
  choose ι hι hι₂ using fun i => exists_involution (R i)
  have hιU : ∀ i, ι i ∈ fixer (U₀ : Set Ω) := fun i x hx => (hι i x).2 (hR i hx)
  -- The shifted real closed fields have the same elements that are algebraic over `N`.
  have hιpow : ∀ i (j : ℕ) x, IsAlgebraic N x → (σ ^ j) (ι i x) = ι i ((σ ^ j) x) := by
    intro i j x hx
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih, hσ _ (hιU i) _
        ((hpow j {x | IsAlgebraic N x} (isAlgebraic_apply_iff hσN) x).2 hx)]
  have hsq : ∀ i (j : ℕ), ∀ b ∈ B, (∃ y ∈ R i, y * y = b) → ∃ y ∈ R i, y * y = (σ ^ j) b := by
    intro i j b hb h
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [pow_succ', RingAut.mul_apply]
      exact hσR i _ ((hpow j B hσB b).2 hb) ih
  have hconj : ∀ i (j : ℕ), ∃ δ ∈ fixer (B : Set Ω) ⊓ fixer {x | IsAlgebraic N x},
      ∀ x, δ x ∈ R i ↔ x ∈ (R i).map (σ ^ j : RingAut Ω).toRingHom := by
    intro i j
    let f : R i →+* (R i).map (σ ^ j : RingAut Ω).toRingHom :=
      ((σ ^ j : RingAut Ω).toRingHom.comp (R i).subtype).codRestrict _ fun y => ⟨y, y.2, rfl⟩
    have : IsRealClosed ((R i).map (σ ^ j : RingAut Ω).toRingHom) :=
      (RingEquiv.ofBijective f ⟨f.injective, by
        rintro ⟨_, y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩⟩).isRealClosed
    refine exists_conj hNB (fun b hb => ?_) (hBU.trans (hR i)) ?_ ?_
    · exact Subfield.mem_map.2 ⟨(σ ^ j)⁻¹ b, hR i (hBU ((hpow j B hσB _).1
        (by rwa [aut_apply_inv]))), aut_apply_inv _ b⟩
    · rintro b hb ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hmap : (σ ^ j : RingAut Ω) (y * y) = (σ ^ j : RingAut Ω).toRingHom y *
        (σ ^ j : RingAut Ω).toRingHom y := map_mul _ _ _
      rw [← hmap] at hb ⊢
      exact hsq i j _ ((hpow j B hσB _).1 hb) ⟨y, hy, rfl⟩
    · rintro _ hx ⟨y, hy, rfl⟩
      have hy' : IsAlgebraic N y :=
        (hpow j {x | IsAlgebraic N x} (isAlgebraic_apply_iff hσN) y).1 hx
      refine (hι i _).1 ((hιpow i j y hy').symm.trans ?_)
      rw [(hι i y).2 hy]
      rfl
  choose δ hδ hδR using hconj
  let Z : Finset Ω := ((minpoly B α).aroots Ω).toFinset
  have hmem : ∀ z, z ∈ Z ↔ aeval z (minpoly B α) = 0 := fun z => by
    rw [Multiset.mem_toFinset, mem_aroots,
      and_iff_right (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))]
  let s : ShiftSystem Ω I :=
    { B := B
      A := {x | IsAlgebraic N x}
      G := fixer U₀
      σ := σ
      Z := Z
      ι := ι
      δ := δ
      G_le := fun g hg x hx => hg x (hBU hx)
      σ_mem_B := hσB
      σ_mem_A := isAlgebraic_apply_iff hσN
      apply_mem_A := fun γ hγ x hx => isAlgebraic_apply (fun y hy => hγ y (hNB hy)) hx
      σ_comm := hσ
      apply_mem_Z := fun γ hγ z hz => (hmem _).2 (aeval_apply_eq_zero hγ ((hmem z).1 hz))
      exists_bound := by
        obtain ⟨κ, hκ⟩ := hbd Z.card
        refine ⟨κ, ?_, fun g hg hgκ Z' hZ' hstab z hz =>
          hκ g hg hgκ z ((natDegree_minpoly_le hstab hz).trans hZ')⟩
        refine ((minpoly U₀ κ).aroots Ω).toFinset.finite_toSet.subset ?_
        rintro _ ⟨g, hg, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots]
        exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral κ),
          aeval_apply_eq_zero hg (minpoly.aeval _ _)⟩
      ι_mem := hιU
      δ_mem := hδ
      δ_conj := fun i j => by
        refine conj_involution (R := (R i).map (σ ^ j : RingAut Ω).toRingHom) (R' := R i)
          (fun x => ?_) (hι i) (hδR i j)
        change (σ ^ j) (ι i ((σ ^ j)⁻¹ x)) = x ↔ _
        rw [eq_comm, ← inv_apply_eq, eq_comm, hι]
        exact ⟨fun h => ⟨_, h, aut_apply_inv _ x⟩, by
          rintro ⟨y, hy, rfl⟩
          exact (aut_inv_apply (σ ^ j) y).symm ▸ hy⟩ }
  obtain ⟨j, hj, H, hH, hHA, hHZ, hHδ⟩ := s.exists_subgroup k
  refine ⟨j, hj, fixedSubfield H, fun b hb γ hγ => hH hγ b hb, fun x hx hxN => ?_, fun r γ hγ => ?_,
    fun i => ?_⟩
  · -- An algebraic element is fixed by all automorphisms over `U₀`.
    refine hNU x (mem_of_forall_fixer fun g hg => ?_) hxN
    obtain ⟨γ, hγ, hγA⟩ := hHA g hg
    rw [← hγA x hxN, hx γ hγ]
  · obtain ⟨g, hg, -, hgZ⟩ := hHZ γ hγ
    rw [hgZ r _ (s.pow_apply_mem_Zs ((hmem α).2 (minpoly.aeval _ _))), s.shift_apply]
    change (σ ^ j r) (g ((σ ^ j r)⁻¹ ((σ ^ j r) α))) = (σ ^ j r) α
    rw [aut_inv_apply, hg α hα]
  · obtain ⟨δ', hδ', hδH, hδZ⟩ := hHδ i
    refine ⟨δ', hδ'.1, fun x hx => (hι i _).1 ?_, fun r y hy => ?_⟩
    · exact (inv_apply_eq (γ := δ')).1 (hx _ hδH)
    · rintro ⟨w, hw, rfl⟩
      -- On `B(α)` the two conjugations agree.
      have hagree : δ' ((σ ^ j r) (w * w)) = δ i (j r) ((σ ^ j r) (w * w)) := by
        refine RingHom.eqOn_field_closure (f := (δ' * σ ^ j r : RingAut Ω).toRingHom)
          (g := (δ i (j r) * σ ^ j r : RingAut Ω).toRingHom) ?_ hy
        rintro z (rfl | hz)
        · exact hδZ r _ (s.pow_apply_mem_Zs ((hmem z).2 (minpoly.aeval _ _)))
        · have hz' := (hpow (j r) B hσB z).2 hz
          exact (hδ'.1 _ hz').trans ((hδ i (j r)).1 _ hz').symm
      refine ⟨δ i (j r) ((σ ^ j r) w), (hδR i (j r) _).2 ⟨w, hw, rfl⟩, ?_⟩
      rw [hagree, map_mul, map_mul]

end P0048
