module

public import Formalized.P0086.Tame.FiniteQuotients
public import Formalized.P0086.Tame.Splitting
import Formalized.Common.ValuedExtension
import Mathlib.FieldTheory.Galois.Profinite

/-!
# P0086: complements of the ramification group

Let `(K, V)` be a henselian field with a `p`-divisible value group and a perfect residue field, let
`Ω` be its algebraic closure, and let `R` be the ramification group of the Galois group of `Ω`. Let
`E` be an algebraic immediate extension of `K` that is tame and has an Artin–Schreier finite residue
field. We show that the Galois group of `Ω` over `K` is the product of `R` and the Galois group of
`Ω` over `E` (`P0086.Tame.exists_mem_ramificationGroup_forall_eq`), and that for every finite Galois
extension `L` of `K` there are only finitely many open subgroups `Y` that contain all elements of
`R` that fix `L` and that satisfy `Y ⊔ R = ⊤` (`P0086.Tame.finite_setOf_sup_eq_top`).
-/

@[expose] public section

open IntermediateField IsLocalRing Module ValuationSubring

universe u

namespace P0086.Tame

/-! ### Group theory -/

section Group

variable {G G₁ : Type*} [Group G] [Group G₁] {R S Y : Subgroup G}

/-- The commutators of elements of two normal subgroups lie in both groups. -/
theorem commutator_mem_inf [R.Normal] [S.Normal] {ρ s : G} (hρ : ρ ∈ R) (hs : s ∈ S) :
    (s * ρ)⁻¹ * (ρ * s) ∈ R ⊓ S := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · have h1 := R.mul_mem (R.inv_mem hρ) (‹R.Normal›.conj_mem ρ hρ s⁻¹)
    rwa [show ρ⁻¹ * (s⁻¹ * ρ * s⁻¹⁻¹) = (s * ρ)⁻¹ * (ρ * s) by group] at h1
  · have h1 := S.mul_mem (‹S.Normal›.conj_mem _ (S.inv_mem hs) ρ⁻¹) hs
    rwa [show ρ⁻¹ * s⁻¹ * ρ⁻¹⁻¹ * s = (s * ρ)⁻¹ * (ρ * s) by group] at h1

section Comap

variable [R.Normal] [S.Normal] (hY : Y ⊔ R = ⊤) (hRS : R ⊓ S ≤ Y) (f : G₁ →* G)
  (hf : ∀ h, f h ∈ S)

include hY in
/-- Every element is a product of an element of `R` and an element of `Y`. -/
theorem exists_eq_mul_of_sup_eq_top (g : G) : ∃ ρ ∈ R, ∃ y ∈ Y, g = ρ * y := by
  have h1 : g ∈ R ⊔ Y := by rw [sup_comm, hY]; exact Subgroup.mem_top g
  obtain ⟨ρ, hρ, y, hy, h2⟩ := Subgroup.mem_sup_of_normal_left.1 h1
  exact ⟨ρ, hρ, y, hy, h2.symm⟩

include hY hRS hf

/-- Let `Y` be a subgroup with `Y ⊔ R = ⊤` that contains `R ⊓ S`. Then `Y` induces a normal subgroup
on every group that is mapped to `S`. -/
theorem normal_comap_of_sup_eq_top : (Y.comap f).Normal where
  conj_mem k hk h := by
    rw [Subgroup.mem_comap] at hk ⊢
    obtain ⟨ρ, hρ, y, hy, h1⟩ := exists_eq_mul_of_sup_eq_top hY (f h)
    -- the conjugate by `y` lies in `Y` and in `S`
    have h2 : y * f k * y⁻¹ ∈ Y := Y.mul_mem (Y.mul_mem hy hk) (Y.inv_mem hy)
    have h3 : y * f k * y⁻¹ ∈ S := ‹S.Normal›.conj_mem _ (hf k) y
    have h4 := hRS (commutator_mem_inf (R.inv_mem hρ) h3)
    have h5 := Y.mul_mem h2 (Y.inv_mem h4)
    rw [map_mul, map_mul, map_inv, h1]
    convert h5 using 1
    group

omit [S.Normal] hf in
/-- The index of the induced subgroup is at most the index of `S`. -/
theorem index_comap_le_of_sup_eq_top (hS : S.index ≠ 0) :
    (Y.comap f).index ≠ 0 ∧ (Y.comap f).index ≤ S.index := by
  have : Finite (G ⧸ S) := Nat.finite_of_card_ne_zero hS
  choose ρ hρ y hy h using fun h => exists_eq_mul_of_sup_eq_top hY (f h)
  let F (x : G₁ ⧸ Y.comap f) : G ⧸ S := (ρ x.out : G)
  have hF : Function.Injective F := by
    intro x x' hx
    have h1 : (ρ x.out)⁻¹ * ρ x'.out ∈ S := QuotientGroup.eq.1 hx
    have h2 := hRS (Subgroup.mem_inf.2 ⟨R.mul_mem (R.inv_mem (hρ _)) (hρ _), h1⟩)
    rw [← x.out_eq', ← x'.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_comap, map_mul, map_inv, h, h x'.out]
    have h3 := Y.mul_mem (Y.mul_mem (Y.inv_mem (hy x.out)) h2) (hy x'.out)
    convert h3 using 1
    group
  have : Finite (G₁ ⧸ Y.comap f) := Finite.of_injective F hF
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective F hF⟩

/-- If the elements of `R` have powers with exponents `q ^ k` that lie in `S`, then every element
has a power with such an exponent that lies in the induced subgroup. -/
theorem exists_pow_mem_comap_of_sup_eq_top {q : ℕ} (hq : ∀ ρ ∈ R, ∃ k : ℕ, ρ ^ q ^ k ∈ S)
    (h : G₁) : ∃ k : ℕ, h ^ q ^ k ∈ Y.comap f := by
  obtain ⟨ρ, hρ, y, hy, h1⟩ := exists_eq_mul_of_sup_eq_top hY (f h)
  obtain ⟨k, hk⟩ := hq ρ hρ
  refine ⟨k, ?_⟩
  let π := QuotientGroup.mk' (R ⊓ S)
  have h2 : Commute (π ρ⁻¹) (π (f h)) := by
    have h3 := commutator_mem_inf (R.inv_mem hρ) (hf h)
    have h4 : π (f h * ρ⁻¹) = π (ρ⁻¹ * f h) := QuotientGroup.eq.2 h3
    rw [map_mul, map_mul] at h4
    exact h4.symm
  have h3 : π (y ^ q ^ k) = π (f h ^ q ^ k) := by
    have h4 : y = ρ⁻¹ * f h := by rw [h1, inv_mul_cancel_left]
    have h5 : π (ρ⁻¹ ^ q ^ k) = 1 := by
      refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_inf.2 ⟨R.pow_mem (R.inv_mem hρ) _, ?_⟩)
      rw [inv_pow]
      exact S.inv_mem hk
    rw [h4, map_pow, map_mul, h2.mul_pow, ← map_pow, h5, one_mul, map_pow]
  have h4 := Y.mul_mem (Y.pow_mem hy (q ^ k)) (hRS (QuotientGroup.eq.1 h3))
  rwa [mul_inv_cancel_left, ← map_pow] at h4

end Comap

/-- Let `G` be the product of a normal subgroup `R` and a subgroup `G₀`, and let `S` be a normal
subgroup of finite index. Then there are only finitely many subgroups that contain `R ⊓ S` and
`G₀ ⊓ S`. -/
theorem finite_of_forall_inf_le [R.Normal] [S.Normal] {G₀ : Subgroup G}
    (h : ∀ g, ∃ ρ ∈ R, ∃ g₀ ∈ G₀, g = ρ * g₀) (hS : S.index ≠ 0) {𝒴 : Set (Subgroup G)}
    (h𝒴 : ∀ Y ∈ 𝒴, R ⊓ S ≤ Y ∧ G₀ ⊓ S ≤ Y) : 𝒴.Finite := by
  have : Finite (G ⧸ S) := Nat.finite_of_card_ne_zero hS
  let Φ (Y : Subgroup G) : Set ((G ⧸ S) × (G ⧸ S)) :=
    {x | ∃ ρ ∈ R, ∃ g₀ ∈ G₀, x = ((ρ : G ⧸ S), (g₀ : G ⧸ S)) ∧ ρ * g₀ ∈ Y}
  have key {Y Y' : Subgroup G} (hY' : Y' ∈ 𝒴) (hΦ : Φ Y = Φ Y') : Y ≤ Y' := by
    intro g hg
    obtain ⟨ρ, hρ, g₀, hg₀, rfl⟩ := h g
    have h1 : ((ρ : G ⧸ S), (g₀ : G ⧸ S)) ∈ Φ Y' := hΦ ▸ ⟨ρ, hρ, g₀, hg₀, rfl, hg⟩
    obtain ⟨ρ', hρ', g₀', hg₀', h2, h3⟩ := h1
    have h4 : ρ'⁻¹ * ρ ∈ R ⊓ S := Subgroup.mem_inf.2 ⟨R.mul_mem (R.inv_mem hρ') hρ,
      QuotientGroup.eq.1 (congrArg Prod.fst h2).symm⟩
    have h5 : g₀'⁻¹ * g₀ ∈ G₀ ⊓ S := Subgroup.mem_inf.2 ⟨G₀.mul_mem (G₀.inv_mem hg₀') hg₀,
      QuotientGroup.eq.1 (congrArg Prod.snd h2).symm⟩
    have h6 : g₀'⁻¹ * (ρ'⁻¹ * ρ) * g₀'⁻¹⁻¹ ∈ R ⊓ S :=
      (inferInstance : (R ⊓ S).Normal).conj_mem _ h4 g₀'⁻¹
    have h7 := Y'.mul_mem (Y'.mul_mem h3 ((h𝒴 Y' hY').1 h6)) ((h𝒴 Y' hY').2 h5)
    convert h7 using 1
    group
  refine Set.Finite.of_finite_image (f := Φ) (Set.toFinite _) fun Y hY Y' hY' hΦ => ?_
  exact le_antisymm (key hY' hΦ) (key hY hΦ.symm)

end Group

/-! ### Immediate extensions and the ramification group -/

/-- An extension is immediate if every element `≠ 0` has the same leading term as an element of the
smaller field. -/
theorem _root_.ValuationSubring.IsImmediate.of_forall_exists {K L : Type*} [Field K] [Field L]
    [Algebra K L] {V : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = V)
    (h : ∀ y : L, y ≠ 0 → ∃ x : K, W.valuation (y - algebraMap K L x) < W.valuation y) :
    V.IsImmediate W where
  comap_eq := hW
  exists_valuation_eq y := by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero]⟩
    · obtain ⟨x, hx⟩ := h y hy
      exact ⟨x, Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])⟩
  exists_valuation_sub_lt_one y hy := by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, by simp⟩
    · obtain ⟨x, hx⟩ := h y hy0
      exact ⟨x, hx.trans_le ((W.valuation_le_one_iff y).2 hy)⟩

/-- **Immediate extensions and the ramification group.** Let `L` be a finite Galois extension of a
henselian field `K` with a `p`-divisible value group and a perfect residue field. A field `E`
between `K` and `L` is an immediate extension of `K` if and only if the Galois group of `L` over `E`
and the ramification group generate the Galois group of `L` over `K`. -/
theorem isImmediate_iff_fixingSubgroup_sup_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {V : ValuationSubring K} [HenselianLocalRing V]
    {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = V) (h : V.IsPerfectDivisible)
    (E : IntermediateField K L) :
    V.IsImmediate (B.comap (algebraMap E L)) ↔ E.fixingSubgroup ⊔ B.ramificationGroup K = ⊤ := by
  obtain ⟨Y, rfl⟩ : ∃ Y, E = fixedField Y :=
    ⟨E.fixingSubgroup, (IsGalois.fixedField_fixingSubgroup E).symm⟩
  rw [isImmediate_iff (comap_intermediateField hB (fixedField Y)), fixingSubgroup_fixedField,
    ← henselianDefect_fixedField_eq_finrank_iff hB h Y]
  have h1 := finrank_eq_henselianDefect_mul (comap_intermediateField hB (fixedField Y))
  have h2 : 0 < finrank K (fixedField Y) := finrank_pos
  constructor
  · rintro ⟨h3, h4⟩
    rw [h3, h4, mul_one, mul_one] at h1
    exact h1.symm
  · intro h3
    rw [h3, mul_assoc] at h1
    have h4 := Nat.eq_of_mul_eq_mul_left h2 ((mul_one _).trans h1)
    exact ⟨Nat.eq_one_of_mul_eq_one_right h4.symm, Nat.eq_one_of_mul_eq_one_left h4.symm⟩

/-- **Compactness of the Galois group.** Suppose that for every finite set of elements some
automorphism satisfies given conditions on the images of these elements. Then some automorphism
satisfies the conditions for all elements. -/
theorem exists_algEquiv_forall_mem {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (P : Ω → Set Ω) (h : ∀ T : Finset Ω, ∃ g : Ω ≃ₐ[K] Ω, ∀ x ∈ T, g x ∈ P x) :
    ∃ g : Ω ≃ₐ[K] Ω, ∀ x, g x ∈ P x := by
  have hopen (x : Ω) (Q : Set Ω) : IsOpen {g : Ω ≃ₐ[K] Ω | g x ∈ Q} := by
    refine isOpen_iff_mem_nhds.2 fun g hg => ?_
    have h1 : IsOpen ((g⁻¹ * ·) ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[K] Ω) x : Set (Ω ≃ₐ[K] Ω))) :=
      (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const_mul g⁻¹)
    refine Filter.mem_of_superset (h1.mem_nhds ?_) fun g' hg' => ?_
    · rw [Set.mem_preimage, inv_mul_cancel]
      exact Subgroup.one_mem _
    · have h2 : (g⁻¹ * g') x = x := hg'
      have h3 : g' x = g x := by
        have h4 := congrArg g h2
        rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h4
      change g' x ∈ Q
      rwa [h3]
  obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty (t := fun x => {g : Ω ≃ₐ[K] Ω | g x ∈ P x})
    (fun x => ⟨hopen x (P x)ᶜ⟩) fun T => by
      obtain ⟨g, hg⟩ := h T
      exact ⟨g, Set.mem_iInter₂.2 hg⟩
  exact ⟨g, fun x => Set.mem_iInter.1 hg x⟩

/-- The kernel of the restriction to a normal extension `L`. -/
theorem mem_ker_restrictNormalHom_iff {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {L : IntermediateField K Ω} [Normal K L] {g : Ω ≃ₐ[K] Ω} :
    g ∈ (AlgEquiv.restrictNormalHom L).ker ↔ ∀ x ∈ L, g x = x := by
  have hπ (g : Ω ≃ₐ[K] Ω) (x : L) : ((AlgEquiv.restrictNormalHom L g x : L) : Ω) = g x :=
    AlgEquiv.restrictNormal_commutes g L x
  refine ⟨fun h x hx => ?_, fun h => AlgEquiv.ext fun x => Subtype.ext ?_⟩
  · rw [← hπ g ⟨x, hx⟩, MonoidHom.mem_ker.1 h]
    rfl
  · rw [hπ]
    exact h x x.2

section Ramification

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap K Ω))]

theorem mem_ramificationGroup_iff_forall {g : Ω ≃ₐ[K] Ω} :
    g ∈ O.ramificationGroup K ↔ ∀ x : Ω, x ≠ 0 → O.valuation (g x - x) < O.valuation x :=
  mem_ramificationGroup_iff_of_henselian rfl

/-- The ramification group is normal. -/
theorem normal_ramificationGroup : (O.ramificationGroup K).Normal where
  conj_mem ρ hρ g := by
    rw [mem_ramificationGroup_iff_forall] at hρ ⊢
    intro x hx
    have h1 : (g * ρ * g⁻¹) x - x = g (ρ (g⁻¹ x) - g⁻¹ x) := by
      rw [map_sub, ← AlgEquiv.mul_apply g g⁻¹, mul_inv_cancel]
      rfl
    have h2 : O.valuation (g (g⁻¹ x)) = O.valuation (g⁻¹ x) := valuation_algEquiv_apply g _
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2
    rw [h1, valuation_algEquiv_apply, h2]
    exact hρ _ (by simpa using hx)

variable [IsAlgClosed Ω] [PerfectField K]
  (hK : (O.comap (algebraMap K Ω)).IsPerfectDivisible)

include hK

/-- **The Galois group of an immediate extension.** Let `(K, V)` be a henselian field with a
`p`-divisible value group and a perfect residue field, and let `E` be an algebraic immediate
extension of `K`. Then every automorphism of the algebraic closure of `K` agrees on `E` with an
element of the ramification group. -/
theorem exists_mem_ramificationGroup_forall_eq {E : IntermediateField K Ω}
    (hE : ∀ x ∈ E, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x)
    (g : Ω ≃ₐ[K] Ω) : ∃ ρ ∈ O.ramificationGroup K, ∀ x ∈ E, ρ x = g x := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  have : IsGalois K Ω := {}
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_forall_mem (K := K)
    (fun x => {y : Ω | (x ∈ E → y = g x) ∧ (x ≠ 0 → O.valuation (y - x) < O.valuation x)})
    fun T => by
      -- a finite Galois extension that contains the given elements
      obtain ⟨L, hL, hLG, hTL⟩ := exists_isGalois_forall_mem (C := K) T.finite_toSet
        fun x _ => Algebra.IsAlgebraic.isAlgebraic x
      let E' : IntermediateField K L := E.comap L.val
      have hB : (O.comap (algebraMap L Ω)).comap (algebraMap K L) = O.comap (algebraMap K Ω) := by
        rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
      have h1 : (O.comap (algebraMap K Ω)).IsImmediate
          ((O.comap (algebraMap L Ω)).comap (algebraMap E' L)) := by
        refine .of_forall_exists (comap_intermediateField hB E') fun y hy => ?_
        obtain ⟨c, hc⟩ := hE ((y : L) : Ω) y.2 (by simpa using hy)
        refine ⟨c, ?_⟩
        rw [ValuationSubring.comap_comap, ValuationSubring.valuation_comap_lt_iff]
        exact hc
      -- the decomposition of the restriction of `g`
      have : HenselianLocalRing ((O.comap (algebraMap L Ω)).comap (algebraMap K L)) := by
        rw [hB]
        infer_instance
      have := normal_ramificationGroup (K := K) (O := O.comap (algebraMap L Ω))
      let π : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
      have hπ (g : Ω ≃ₐ[K] Ω) (x : L) : ((π g x : L) : Ω) = g x :=
        AlgEquiv.restrictNormal_commutes g L x
      obtain ⟨ρ', hρ', y, hy, hg⟩ := exists_eq_mul_of_sup_eq_top
        ((isImmediate_iff_fixingSubgroup_sup_eq_top hB hK E').1 h1) (π g)
      obtain ⟨σ, hσ⟩ : ∃ σ, π σ = ρ' := AlgEquiv.restrictNormalHom_surjective Ω ρ'
      rw [mem_ramificationGroup_comap_iff] at hρ'
      refine ⟨σ, fun x hx => ⟨fun hxE => ?_, fun hx0 => ?_⟩⟩
      · have h2 : y ⟨x, hTL hx⟩ = ⟨x, hTL hx⟩ :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).1 hy ⟨x, hTL hx⟩ hxE
        rw [← hπ σ ⟨x, hTL hx⟩, ← hπ g ⟨x, hTL hx⟩, hσ, hg, AlgEquiv.mul_apply, h2]
      · have h2 := hρ' ⟨x, hTL hx⟩ fun h => hx0 (congrArg Subtype.val h)
        rwa [← hσ, hπ] at h2
  exact ⟨ρ, mem_ramificationGroup_iff_forall.2 fun x hx => (hρ x).2 hx, fun x hx => (hρ x).1 hx⟩

/-- **Finitely many complements.** Let `(K, V)` be a henselian field with a `p`-divisible value
group and a perfect residue field, and let `E` be an algebraic immediate extension of `K` that is
tame and has an Artin–Schreier finite residue field. Let `R` be the ramification group of the
algebraic closure, and let `L` be a finite Galois extension of `K`. Then there are only finitely
many open subgroups `Y` with `Y ⊔ R = ⊤` that contain all elements of `R` that are trivial on
`L`. -/
theorem finite_setOf_sup_eq_top {E : IntermediateField K Ω}
    (himm : ∀ x ∈ E, x ≠ 0 → ∃ c : K, O.valuation (x - algebraMap K Ω c) < O.valuation x)
    (hE : (O.comap (algebraMap E Ω)).IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap E Ω))))
    {L : IntermediateField K Ω} [FiniteDimensional K L] [IsGalois K L] :
    {Y : Subgroup (Ω ≃ₐ[K] Ω) |
      O.ramificationGroup K ⊓ (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker ≤ Y ∧
        Y ⊔ O.ramificationGroup K = ⊤ ∧ IsOpenSubgroup Y}.Finite := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  have := normal_ramificationGroup (K := K) (O := O)
  let R := O.ramificationGroup K
  let S := (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker
  have hS : S.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  -- the extension of `E` that is generated by `L`
  obtain ⟨T, hT, hTL⟩ : ∃ T : Set Ω, T.Finite ∧ adjoin K T = L :=
    IntermediateField.fg_def.1 (IntermediateField.essFiniteType_iff.1 inferInstance)
  let F := adjoin E T
  have : Finite T := hT
  have : FiniteDimensional E F :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hEF : (O.comap (algebraMap F Ω)).comap (algebraMap E F) = O.comap (algebraMap E Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hF := isTame_comap_intermediateField hE F
  have hAF' : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap F Ω))) := by
    have : HenselianLocalRing (O.comap (algebraMap E Ω)) := (isTame_iff.1 hE).1
    let _ : Algebra (ResidueField (O.comap (algebraMap E Ω)))
      (ResidueField (O.comap (algebraMap F Ω))) := (residueFieldMap hEF).toAlgebra
    have : FiniteDimensional (ResidueField (O.comap (algebraMap E Ω)))
      (ResidueField (O.comap (algebraMap F Ω))) := finiteDimensional_residueField_of_comap_eq hEF
    exact hAF.of_finiteDimensional
  have hLF (x : Ω) (hx : x ∈ L) : x ∈ F := by
    have h1 : adjoin K T ≤ F.restrictScalars K :=
      adjoin_le_iff.2 (subset_adjoin E T)
    exact h1 (hTL ▸ hx)
  have : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : (Ω ≃ₐ[F] Ω) →* (Ω ≃ₐ[K] Ω) := AlgEquiv.restrictScalarsHom K
  have hf (h : Ω ≃ₐ[F] Ω) : f h ∈ S := mem_ker_restrictNormalHom_iff.2 fun x hx =>
    h.commutes ⟨x, hLF x hx⟩
  -- the elements of `R` have finite order on `L`
  have hB : (O.comap (algebraMap L Ω)).comap (algebraMap K L) = O.comap (algebraMap K Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hq : ∀ ρ ∈ R, ∃ k : ℕ,
      ρ ^ ringExpChar (ResidueField (O.comap (algebraMap K Ω))) ^ k ∈ S := by
    intro ρ hρ
    have h1 : AlgEquiv.restrictNormalHom L ρ ∈ (O.comap (algebraMap L Ω)).ramificationGroup K := by
      refine mem_ramificationGroup_comap_iff.2 fun x hx => ?_
      have h2 := mem_ramificationGroup_iff_forall.1 hρ x fun h => hx (Subtype.ext h)
      rwa [show ((AlgEquiv.restrictNormalHom L ρ x : L) : Ω) = ρ x from
        AlgEquiv.restrictNormal_commutes ρ L x]
    obtain ⟨k, hk⟩ := isPGroup_ramificationGroup hB ⟨_, h1⟩
    refine ⟨k, ?_⟩
    rw [MonoidHom.mem_ker, map_pow]
    exact congrArg Subtype.val hk
  -- the subgroups that are induced on the Galois group of `F`
  let 𝒴 : Set (Subgroup (Ω ≃ₐ[K] Ω)) := {Y | R ⊓ S ≤ Y ∧ Y ⊔ R = ⊤ ∧ IsOpenSubgroup Y}
  obtain ⟨T₂, hT₂, h₂⟩ : ∃ T₂ : Set Ω, T₂.Finite ∧ ∀ Y ∈ 𝒴, ∀ g : Ω ≃ₐ[F] Ω,
      (∀ x ∈ T₂, g x = x) → f g ∈ Y := by
    obtain ⟨p, hp⟩ := CharP.exists (ResidueField O)
    have hp' : CharP (ResidueField (O.comap (algebraMap K Ω))) p :=
      (RingHom.charP_iff (residueFieldMap (rfl : O.comap (algebraMap K Ω) = _))
        (RingHom.injective _) p).2 hp
    rcases CharP.char_is_prime_or_zero (ResidueField O) p with hpp | rfl
    · have : Fact p.Prime := ⟨hpp⟩
      have : ExpChar (ResidueField (O.comap (algebraMap K Ω))) p := .prime hpp
      rw [ringExpChar.eq _ p] at hq
      obtain ⟨T₂, hT₂, h⟩ := exists_finite_forall_mem_of_index_le S.index F hF hAF'
      refine ⟨T₂, hT₂, fun Y hY g hg => ?_⟩
      obtain ⟨h1, h2⟩ := index_comap_le_of_sup_eq_top hY.2.1 hY.1 f hS
      refine h (Y.comap f) (normal_comap_of_sup_eq_top hY.2.1 hY.1 f hf) h1 h2
        (exists_pow_mem_comap_of_sup_eq_top hY.2.1 hY.1 f hf hq) ?_ g hg
      obtain ⟨T₁, hT₁, h3⟩ := hY.2.2
      exact ⟨T₁, hT₁, fun g hg => h3 (f g) hg⟩
    · have := CharP.charP_to_charZero (ResidueField (O.comap (algebraMap K Ω)))
      rw [ringExpChar.eq _ 1] at hq
      refine ⟨∅, Set.finite_empty, fun Y hY g _ => ?_⟩
      obtain ⟨k, hk⟩ := exists_pow_mem_comap_of_sup_eq_top hY.2.1 hY.1 f hf hq g
      rwa [one_pow, pow_one] at hk
  -- a finite Galois extension that contains both finite sets
  obtain ⟨L₂, _, _, hL₂⟩ := exists_isGalois_forall_mem (C := K) (hT.union hT₂)
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have hLL₂ : L ≤ L₂ := hTL ▸ adjoin_le_iff.2 (Set.subset_union_left.trans hL₂)
  refine finite_of_forall_inf_le (R := R) (G₀ := E.fixingSubgroup)
    (S := (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L₂).ker) (fun g => ?_)
      Subgroup.FiniteIndex.index_ne_zero fun Y hY => ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, h⟩ := exists_mem_ramificationGroup_forall_eq hK himm g
    refine ⟨ρ, hρ, ρ⁻¹ * g, ?_, (mul_inv_cancel_left ρ g).symm⟩
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    rw [AlgEquiv.mul_apply, ← h x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · refine le_trans (inf_le_inf_left _ fun g hg => ?_) hY.1
    exact mem_ker_restrictNormalHom_iff.2 fun x hx => mem_ker_restrictNormalHom_iff.1 hg x (hLL₂ hx)
  · rintro g ⟨hgE, hgL⟩
    have hgE' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgE
    have hgL' := mem_ker_restrictNormalHom_iff.1 hgL
    let g₀ : Ω ≃ₐ[E] Ω := AlgEquiv.ofCommutes (g : Ω ≃+* Ω) fun x => hgE' x x.2
    have h1 : F ≤ fixedField (Subgroup.zpowers g₀) := adjoin_le_iff.2 fun x hx =>
      mem_fixedField_zpowers_iff.2 (hgL' x (hL₂ (Or.inl hx)))
    let g₁ : Ω ≃ₐ[F] Ω := AlgEquiv.ofCommutes (g : Ω ≃+* Ω) fun x =>
      (mem_fixedField_zpowers_iff (g := g₀)).1 (h1 x.2)
    have h2 : f g₁ = g := AlgEquiv.ext fun _ => rfl
    exact h2 ▸ h₂ Y hY g₁ fun x hx => hgL' x (hL₂ (Or.inr hx))

end Ramification

end P0086.Tame
