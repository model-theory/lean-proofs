module

public import Formalized.P0086.Tame.FiniteComplements
public import Formalized.P0086.Tame.Star
import Formalized.Common.ValuedExtension

/-!
# P0086: many copies in one immediate extension

Let `(K, V)` be a henselian field with a `p`-divisible value group and a perfect residue field, let
`Ω` be its algebraic closure, and let `E` be an algebraic immediate extension of `K` that is tame
and has an Artin–Schreier finite residue field. Let `(τ j)`, for `j ∈ ℤ`, be automorphisms of the
valued field `Ω` that map `K` to `K`, and let `B` be a finite subset of `E`. We show that for every
number `r` there are `r` indices `j` such that all sets `τ j '' B` lie in one algebraic immediate
extension of `K`, and that this extension can be chosen tame
(`P0086.Tame.exists_isTame_forall_mem`).
-/

@[expose] public section

open IntermediateField IsLocalRing Module ValuationSubring

universe u

namespace P0086.Tame

/-! ### Maximal immediate extensions -/

section Maximal

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap K Ω))]

/-- **Maximal immediate algebraic extensions.** Let `(K, V)` be a henselian field with a
`p`-divisible value group and a perfect residue field. Every algebraic immediate extension of `K`
lies in an algebraic immediate extension that is tame. -/
theorem exists_isTame_of_forall_exists (hK : (O.comap (algebraMap K Ω)).IsPerfectDivisible)
    {F₁ : IntermediateField K Ω}
    (h₁ : ∀ x ∈ F₁, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x) :
    ∃ F : IntermediateField K Ω, F₁ ≤ F ∧
      (∀ x ∈ F, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x) ∧
        (O.comap (algebraMap F Ω)).IsTame := by
  let s : Set (IntermediateField K Ω) :=
    {F | ∀ x ∈ F, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x}
  -- the union of a chain of immediate extensions is an immediate extension
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ F ∈ s, ∀ z ∈ c, z ≤ F := by
    intro c hcs hc y hy
    refine ⟨sSup c, fun x hx hx0 => ?_, fun z hz => le_sSup hz⟩
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    rw [← SetLike.mem_coe, sSup_eq_iSup', coe_iSup_of_directed hc.directedOn.directed_val,
      Set.mem_iUnion] at hx
    obtain ⟨F, hF⟩ := hx
    exact hcs F.2 x hF hx0
  obtain ⟨F, hF₁, hF⟩ := zorn_le_nonempty₀ s hchain F₁ h₁
  refine ⟨F, hF₁, hF.1, ?_⟩
  have hKF : (O.comap (algebraMap F Ω)).comap (algebraMap K F) = O.comap (algebraMap K Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have : HenselianLocalRing (O.comap (algebraMap F Ω)) :=
    henselianLocalRing_of_comap_eq (O.comap (algebraMap K Ω)) hKF
  have hpd : (O.comap (algebraMap F Ω)).IsPerfectDivisible := by
    refine .of_forall_exists hKF hK fun y hy => ?_
    obtain ⟨c, hc⟩ := hF.1 y y.2 fun h => hy (Subtype.ext h)
    exact ⟨c, (O.valuation_comap_lt_iff (algebraMap F Ω)).2 hc⟩
  refine isTame_iff.2 ⟨inferInstance, IsAlgebraicallyMaximal.isDefectless hpd ?_, hpd⟩
  -- the field is algebraically maximal
  intro L _ _ _ W hW y
  let ι : L →ₐ[F] Ω := IsAlgClosed.lift
  have hι : O.comap (ι : L →+* Ω) = W := by
    refine eq_of_comap_eq (O.comap (algebraMap F Ω)) ?_ hW.comap_eq
    rw [ValuationSubring.comap_comap, AlgHom.comp_algebraMap]
  have hL : ι.fieldRange.restrictScalars K ∈ s := by
    rintro _ ⟨z, rfl⟩ hz0
    have hz : z ≠ 0 := fun h => hz0 (by rw [h]; exact map_zero ι)
    obtain ⟨x, hx⟩ := hW.exists_valuation_sub_lt hz
    rw [← hι, O.valuation_comap_lt_iff] at hx
    have h1 : O.valuation (ι z - x) < O.valuation (ι z) := by
      have h2 : (ι : L →+* Ω) (z - algebraMap F L x) = ι z - x := by
        rw [map_sub]
        exact congrArg _ (ι.commutes x)
      rwa [h2] at hx
    have h2 : O.valuation (x : Ω) = O.valuation (ι z) :=
      Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have hx0 : (x : Ω) ≠ 0 := by
      intro h
      rw [h, map_zero, eq_comm, O.valuation.zero_iff] at h2
      exact hz0 h2
    obtain ⟨c, hc⟩ := hF.1 x x.2 hx0
    refine ⟨c, ?_⟩
    have h3 := Valuation.map_add_lt O.valuation h1 (h2 ▸ hc)
    rwa [sub_add_sub_cancel] at h3
  have h1 : F ≤ ι.fieldRange.restrictScalars K := fun x hx =>
    ⟨algebraMap F L ⟨x, hx⟩, ι.commutes ⟨x, hx⟩⟩
  have h2 : ι y ∈ F := hF.2 hL h1 ⟨y, rfl⟩
  exact ⟨⟨ι y, h2⟩, ι.injective (ι.commutes _)⟩

end Maximal

/-! ### Conjugation by an automorphism of the valued field -/

section Conjugation

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Conjugation of automorphisms over `K` by an automorphism `τ` of `Ω` that maps `K` to `K`: the
automorphism `g` is mapped to `τ⁻¹ ∘ g ∘ τ`. -/
def galConjHom (τ : Ω ≃+* Ω) (hτ : ∀ x : K, ∃ y : K, τ (algebraMap K Ω x) = algebraMap K Ω y) :
    (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω) where
  toFun g := AlgEquiv.ofCommutes ((τ.trans (g : Ω ≃+* Ω)).trans τ.symm) fun x => by
    obtain ⟨y, hy⟩ := hτ x
    have h1 : g (τ (algebraMap K Ω x)) = τ (algebraMap K Ω x) := by rw [hy, g.commutes]
    exact (congrArg τ.symm h1).trans (τ.symm_apply_apply _)
  map_one' := AlgEquiv.ext fun x => τ.symm_apply_apply x
  map_mul' g h := AlgEquiv.ext fun x => by
    change τ.symm (g (h (τ x))) = τ.symm (g (τ (τ.symm (h (τ x)))))
    rw [τ.apply_symm_apply]

theorem galConjHom_apply (τ : Ω ≃+* Ω)
    (hτ : ∀ x : K, ∃ y : K, τ (algebraMap K Ω x) = algebraMap K Ω y) (g : Ω ≃ₐ[K] Ω) (x : Ω) :
    galConjHom τ hτ g x = τ.symm (g (τ x)) := rfl

theorem galConjHom_surjective {τ : Ω ≃+* Ω}
    (hτ : ∀ x : K, ∃ y : K, τ (algebraMap K Ω x) = algebraMap K Ω y)
    (hτ' : ∀ x : K, ∃ y : K, τ.symm (algebraMap K Ω x) = algebraMap K Ω y) :
    Function.Surjective (galConjHom τ hτ) := fun g =>
  ⟨galConjHom τ.symm hτ' g, AlgEquiv.ext fun x => by
    rw [galConjHom_apply, galConjHom_apply, τ.symm_symm, τ.symm_apply_apply, τ.symm_apply_apply]⟩

end Conjugation

/-! ### Many copies -/

theorem IsOpenSubgroup.mono {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {𝒦 𝒦' : Subgroup (Ω ≃ₐ[K] Ω)} (h : IsOpenSubgroup 𝒦) (hle : 𝒦 ≤ 𝒦') : IsOpenSubgroup 𝒦' := by
  obtain ⟨T, hT, h⟩ := h
  exact ⟨T, hT, fun g hg => hle (h g hg)⟩

section Copies

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  [PerfectField K] {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap K Ω))]
  (hK : (O.comap (algebraMap K Ω)).IsPerfectDivisible)

include hK

/-- Let `X` be a subgroup of the Galois group of `Ω` that generates the Galois group together with
the ramification group. If the elements of a finite set are fixed by `X`, then they generate an
immediate extension of `K`. -/
theorem forall_exists_of_sup_eq_top {X : Subgroup (Ω ≃ₐ[K] Ω)}
    (hX : X ⊔ O.ramificationGroup K = ⊤) {T : Set Ω} (hT : T.Finite)
    (h : ∀ g ∈ X, ∀ x ∈ T, g x = x) :
    ∀ x ∈ adjoin K T, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  have := normal_ramificationGroup (K := K) (O := O)
  obtain ⟨L, _, _, hTL⟩ := exists_isGalois_forall_mem (C := K) hT
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have hB : (O.comap (algebraMap L Ω)).comap (algebraMap K L) = O.comap (algebraMap K Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  let E := (adjoin K T).comap L.val
  have hπ (g : Ω ≃ₐ[K] Ω) (x : L) : ((AlgEquiv.restrictNormalHom L g x : L) : Ω) = g x :=
    AlgEquiv.restrictNormal_commutes g L x
  have h1 : E.fixingSubgroup ⊔ (O.comap (algebraMap L Ω)).ramificationGroup K = ⊤ := by
    refine top_le_iff.1 fun g' _ => ?_
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E := Ω) g'
    obtain ⟨ρ, hρ, y, hy, rfl⟩ := exists_eq_mul_of_sup_eq_top hX g
    rw [map_mul]
    refine Subgroup.mul_mem _ (Subgroup.mem_sup_right ?_) (Subgroup.mem_sup_left ?_)
    · refine mem_ramificationGroup_comap_iff.2 fun x hx => ?_
      rw [hπ]
      exact mem_ramificationGroup_iff_forall.1 hρ x fun h => hx (Subtype.ext h)
    · refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => Subtype.ext ?_
      rw [hπ]
      have h2 : adjoin K T ≤ fixedField (Subgroup.zpowers y) := adjoin_le_iff.2 fun x hx =>
        mem_fixedField_zpowers_iff.2 (h y hy x hx)
      exact mem_fixedField_zpowers_iff.1 (h2 hx)
  intro x hx hx0
  have hxL : x ∈ L := adjoin_le_iff.2 hTL hx
  obtain ⟨c, hc⟩ := ((isImmediate_iff_fixingSubgroup_sup_eq_top hB hK E).2 h1)
    |>.exists_valuation_sub_lt (y := ⟨⟨x, hxL⟩, hx⟩) fun h =>
      hx0 (congrArg (fun z : E => ((z : L) : Ω)) h)
  rw [ValuationSubring.comap_comap, O.valuation_comap_lt_iff] at hc
  exact ⟨c, hc⟩

/-- **Many copies in one immediate extension.** Let `(K, V)` be a henselian field with a
`p`-divisible value group and a perfect residue field, and let `E` be an algebraic immediate
extension of `K` that is tame and has an Artin–Schreier finite residue field. Let `(τ j)`, for
`j ∈ ℤ`, be automorphisms of the valued field `Ω` that map `K` onto `K`, and let `B` be a finite
subset of `E`. Then for every `r` there are `r` indices `j` such that the sets `τ j '' B` lie in one
algebraic immediate extension `F` of `K` that is tame. -/
theorem exists_isTame_forall_mem {E : IntermediateField K Ω}
    (himm : ∀ x ∈ E, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x)
    (hE : (O.comap (algebraMap E Ω)).IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap E Ω))))
    {τ : ℤ → Ω ≃+* Ω} (hτO : ∀ j, O.comap (τ j : Ω →+* Ω) = O)
    (hτK : ∀ j (x : K), ∃ y : K, τ j (algebraMap K Ω x) = algebraMap K Ω y)
    (hτK' : ∀ j (x : K), ∃ y : K, (τ j).symm (algebraMap K Ω x) = algebraMap K Ω y)
    {B : Set Ω} (hB : B.Finite) (hBE : ∀ b ∈ B, b ∈ E) (r : ℕ) :
    ∃ (J : Finset ℤ) (F : IntermediateField K Ω), J.card = r ∧ (∀ j ∈ J, ∀ b ∈ B, τ j b ∈ F) ∧
      (∀ x ∈ F, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x) ∧
        (O.comap (algebraMap F Ω)).IsTame := by
  classical
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  have hRn := normal_ramificationGroup (K := K) (O := O)
  let R := O.ramificationGroup K
  -- the stabilizers of the sets
  let U₀ : Subgroup (Ω ≃ₐ[K] Ω) := fixingSubgroup (Ω ≃ₐ[K] Ω) B
  let U (j : ℤ) : Subgroup (Ω ≃ₐ[K] Ω) := U₀.comap (galConjHom (τ j) (hτK j))
  have hU₀ {g : Ω ≃ₐ[K] Ω} : g ∈ U₀ ↔ ∀ b ∈ B, g b = b := mem_fixingSubgroup_iff _
  have hU {j : ℤ} {g : Ω ≃ₐ[K] Ω} : g ∈ U j ↔ ∀ b ∈ B, g (τ j b) = τ j b := by
    rw [Subgroup.mem_comap, hU₀]
    refine forall₂_congr fun b _ => ?_
    rw [galConjHom_apply, RingEquiv.symm_apply_eq]
  -- the automorphisms preserve the ramification group
  have hval (j : ℤ) (x y : Ω) :
      O.valuation (τ j x) < O.valuation (τ j y) ↔ O.valuation x < O.valuation y := by
    have h1 := O.valuation_comap_lt_iff (τ j : Ω →+* Ω) (x := x) (y := y)
    rw [hτO] at h1
    exact h1.symm
  have hRc (j : ℤ) : R.comap (galConjHom (τ j) (hτK j)) = R := by
    ext g
    rw [Subgroup.mem_comap, mem_ramificationGroup_iff_forall, mem_ramificationGroup_iff_forall]
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have h1 := h ((τ j).symm x) (by simpa using hx)
      rwa [galConjHom_apply, ← hval j, map_sub, (τ j).apply_symm_apply,
        (τ j).apply_symm_apply] at h1
    · rw [galConjHom_apply, ← hval j, map_sub, (τ j).apply_symm_apply]
      exact h _ (by simpa using hx)
  have hU₀R : U₀ ⊔ R = ⊤ := by
    refine top_le_iff.1 fun g _ => ?_
    obtain ⟨ρ, hρ, h⟩ := exists_mem_ramificationGroup_forall_eq hK himm g
    rw [← mul_inv_cancel_left ρ g]
    refine Subgroup.mul_mem _ (Subgroup.mem_sup_right hρ)
      (Subgroup.mem_sup_left (hU₀.2 fun b hb => ?_))
    rw [AlgEquiv.mul_apply, ← h b (hBE b hb), ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]
  have hsurj (j : ℤ) := galConjHom_surjective (hτK j) (hτK' j)
  have hUR (j : ℤ) : U j ⊔ R = ⊤ := by
    have h1 := Subgroup.comap_sup_eq (galConjHom (τ j) (hτK j)) U₀ R (hsurj j)
    rwa [hRc, hU₀R, Subgroup.comap_top] at h1
  -- the index of the stabilizers
  have hU₀i : U₀.index ≠ 0 := by
    obtain ⟨L, _, _, hL⟩ := exists_isGalois_forall_mem (C := K) hB
      fun x _ => Algebra.IsAlgebraic.isAlgebraic x
    have h1 : (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker ≤ U₀ := fun g hg =>
      hU₀.2 fun b hb => mem_ker_restrictNormalHom_iff.1 hg b (hL hb)
    intro h0
    have h2 := Subgroup.index_dvd_of_le h1
    rw [h0] at h2
    exact Subgroup.FiniteIndex.index_ne_zero (Nat.eq_zero_of_zero_dvd h2)
  have hUi (j : ℤ) : (U j).index = U₀.index := Subgroup.index_comap_of_surjective _ (hsurj j)
  -- the family of normal subgroups
  let 𝒩 : Set (Subgroup (Ω ≃ₐ[K] Ω)) := {N | ∃ (L : IntermediateField K Ω)
    (_ : FiniteDimensional K L) (_ : IsGalois K L), N = R ⊓ (AlgEquiv.restrictNormalHom L).ker}
  have hopen {T : Set Ω} (hT : T.Finite) : ∃ (L : IntermediateField K Ω)
      (_ : FiniteDimensional K L) (_ : IsGalois K L), T ⊆ L := by
    obtain ⟨L, h1, h2, hL⟩ := exists_isGalois_forall_mem (C := K) hT
      fun x _ => Algebra.IsAlgebraic.isAlgebraic x
    exact ⟨L, h1, h2, hL⟩
  obtain ⟨J, hJ, hJR⟩ := exists_finset_inf_sup_eq_top (R := R) (𝒩 := 𝒩) (U := U)
    (by
      rintro _ ⟨L, _, _, rfl⟩
      infer_instance)
    (by
      rintro _ ⟨L, _, _, rfl⟩
      exact inf_le_left)
    (by
      rintro _ ⟨L, _, _, rfl⟩ _ ⟨L', _, _, rfl⟩
      refine ⟨L ⊔ L', inferInstance, inferInstance, ?_⟩
      ext g
      simp only [Subgroup.mem_inf, mem_ker_restrictNormalHom_iff]
      refine ⟨fun h => ⟨h.1.1, fun x hx => ?_⟩, fun h => ⟨⟨h.1, fun x hx => ?_⟩, h.1,
        fun x hx => ?_⟩⟩
      · have h1 : L ⊔ L' ≤ fixedField (Subgroup.zpowers g) :=
          sup_le (fun x hx => mem_fixedField_zpowers_iff.2 (h.1.2 x hx))
            fun x hx => mem_fixedField_zpowers_iff.2 (h.2.2 x hx)
        exact mem_fixedField_zpowers_iff.1 (h1 hx)
      · exact h.2 x ((le_sup_left : L ≤ L ⊔ L') hx)
      · exact h.2 x ((le_sup_right : L' ≤ L ⊔ L') hx))
    hUR (D := U₀.index) (fun j => (hUi j).symm ▸ hU₀i) (fun j => (hUi j).le)
    (fun j => by
      obtain ⟨L, h1, h2, hL⟩ := hopen (hB.image (τ j))
      exact ⟨_, ⟨L, h1, h2, rfl⟩, inf_le_right.trans fun g hg =>
        hU.2 fun b hb => mem_ker_restrictNormalHom_iff.1 hg _ (hL ⟨b, hb, rfl⟩)⟩)
    (by
      rintro _ ⟨L, _, _, rfl⟩
      refine (finite_setOf_sup_eq_top hK himm hE hAF (L := L)).subset ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨le_sup_right, ?_, ?_⟩
      · have h1 : R ⊓ (AlgEquiv.restrictNormalHom L).ker ≤ R := inf_le_left
        rw [sup_assoc, sup_eq_right.2 h1]
        exact hUR j
      · refine IsOpenSubgroup.mono ⟨τ j '' B, hB.image _, fun g hg => ?_⟩ le_sup_left
        exact hU.2 fun b hb => hg _ ⟨b, hb, rfl⟩) r
  -- the extension that is generated by the copies
  let T : Set Ω := ⋃ j ∈ J, τ j '' B
  have hT : T.Finite := J.finite_toSet.biUnion fun j _ => hB.image _
  have h1 := forall_exists_of_sup_eq_top hK hJR hT fun g hg x hx => by
    obtain ⟨j, hj, b, hb, rfl⟩ := Set.mem_iUnion₂.1 hx
    exact hU.1 ((Finset.inf_le hj : J.inf U ≤ U j) hg) b hb
  obtain ⟨F, hF, himmF, hFT⟩ := exists_isTame_of_forall_exists hK h1
  exact ⟨J, F, hJ, fun j hj b hb => hF (subset_adjoin K T (Set.mem_iUnion₂.2 ⟨j, hj, b, hb, rfl⟩)),
    himmF, hFT⟩

end Copies

end P0086.Tame
