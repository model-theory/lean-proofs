module

public import Formalized.P0109.General.Compact.FiniteIndex
public import Formalized.P0109.General.Compact.Section

/-!
# Central extensions of groups with a compact semisimple quotient

Let `Q` be a definably connected group in an o-minimal structure, let `F` be a definable real closed
field, let `𝔰` be a Lie algebra over `F` with negative definite Killing form, and let
`φ : Q → Aut 𝔰` be a definable homomorphism with a central kernel and an image of finite index. We
show that every central extension `1 → Γ → E → Q → 1` of abstract groups with a finite group `Γ` has
a definable cocycle (`isDefinableExt_of_killBall`).

The twist moves give a section `σ` of `E → φ(Q)` over a ball of rational radius around `1` that is a
local homomorphism. Finitely many translates of a ball of rational radius cover `φ(Q)`. So we obtain
finitely many charts of `E` in which the multiplication is given by the cocycle over the kernel of
`φ` and by finitely many constants.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0109.Twist

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {F : Type w} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {𝔰 : Type w} [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q} {φ : Q →* (𝔰 ≃ₗ⁅F⁆ 𝔰)} {C : DefField L M F}

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOMinimal M] [IsStrictOrderedRing F]
  [IsRealClosed F] in
/-- The balls are definable. -/
theorem isDefinableSetOver_killBall (C : DefField L M F) (r : F) :
    letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) (killBall F 𝔰 r) := by
  let := C.plotSpace
  have := C.isFieldSort
  let := vectorPlotSpace L M F 𝔰
  have : IsVectorSort L M F 𝔰 := isVectorSort_vectorPlotSpace
  have := IsVectorSort.isLieSort (L := L) (M := M) F (𝔰 := 𝔰)
  change L.DefinableOver (univ : Set M) fun g : 𝔰 ≃ₗ⁅F⁆ 𝔰 => ∃ s : F, 0 ≤ s ∧ s < r ∧
    ∀ x, -killingForm F 𝔰 (g x - x) (g x - x) ≤ s ^ 2 * -killingForm F 𝔰 x x
  fun_prop

/-! ### The section over a ball -/

section Section

variable (hφ : C.IsDefinableRep D φ)
  (hneg : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) (hcent : φ.ker ≤ Subgroup.center Q)
  (hfin : φ.range.FiniteIndex) (hc : IsDefinablyConnected D) (hU : FiniteIndexDefinable D)
  {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E Q}
  (hS : S.inl.range ≤ Subgroup.center E)

include hcent hc hU hS in
omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  [Module.Finite F 𝔰] in
/-- The kernel of `E → Aut 𝔰` is central. -/
theorem mem_center_of_map_eq_one {a : E} (ha : φ (S.rightHom a) = 1) : a ∈ Subgroup.center E :=
  mem_center_of_rightHom_mem_center hS hc hU (hcent (MonoidHom.mem_ker.2 ha))

include hφ hneg hcent hfin hc hU hS in
/-- **The section over a ball.** There are a rational number `δ > 0` and a section `σ` of
`E → Aut 𝔰` over the ball of radius `δ` with `σ (y y') = σ y σ y'` if `y`, `y'` and `y y'` are in
the ball. The composition of `σ` with `E → Q` is definable. -/
theorem exists_section_killBall : ∃ (δ : ℚ) (σ : (𝔰 ≃ₗ⁅F⁆ 𝔰) → E), 0 < δ ∧
    (∀ y ∈ killBall F 𝔰 (δ : F), φ (S.rightHom (σ y)) = y) ∧
    (∀ y ∈ killBall F 𝔰 (δ : F), ∀ y' ∈ killBall F 𝔰 (δ : F), y * y' ∈ killBall F 𝔰 (δ : F) →
      σ (y * y') = σ y * σ y') ∧
    letI := C.plotSpace; letI := plots D
    L.DefinableOver (univ : Set M) fun y => S.rightHom (σ y) := by
  classical
  let q : E →* φ.range := φ.rangeRestrict.comp S.rightHom
  have hq : Function.Surjective q :=
    φ.rangeRestrict_surjective.comp S.rightHom_surjective
  have hZ : q.ker ≤ Subgroup.center E := fun f hf =>
    mem_center_of_map_eq_one hcent hc hU hS (congrArg Subtype.val (MonoidHom.mem_ker.1 hf))
  obtain ⟨e, he₀, he⟩ := exists_pow_mem_of_finiteIndex φ.range hfin
  obtain ⟨m, hm₀, hm⟩ := exists_commute_pow hφ hneg hcent hfin
  -- Lifts of commuting elements commute, if one of them is a suitable power.
  have hmild : ∀ f g : E, ∀ a : φ.range, Commute a (q g) → q f = a ^ (m * Nat.card Γ) →
      Commute f g := fun f g a hag hf => by
    obtain ⟨f₀, rfl⟩ := hq a
    have h₁ : Commute (S.rightHom f₀ ^ m) (S.rightHom g) :=
      hm _ _ (congrArg Subtype.val hag.eq)
    have h₂ : Commute (f₀ ^ (m * Nat.card Γ)) g :=
      commute_of_pow_card S hS h₁ (by rw [map_pow, pow_mul])
    have h₃ : (f₀ ^ (m * Nat.card Γ))⁻¹ * f ∈ Subgroup.center E := hZ (MonoidHom.mem_ker.2 (by
      rw [map_mul, map_inv, map_pow, hf, inv_mul_cancel]))
    have h₄ : Commute ((f₀ ^ (m * Nat.card Γ))⁻¹ * f) g := (Subgroup.mem_center_iff.1 h₃ g).symm
    have h₅ := h₂.mul_left h₄
    rwa [mul_inv_cancel_left] at h₅
  obtain ⟨N, ε, δ, hε, hδ, hdata⟩ := exists_groupData hneg
    (Nat.mul_pos he₀ (Nat.mul_pos hm₀ (Nat.card_pos (α := Γ))))
  obtain ⟨b, σ, h₁, h₂, h₃, h₄⟩ := exists_section hq hZ
    (one_mem_killBall (Rat.cast_pos.2 hε)) he hmild hdata
  refine ⟨δ, fun y => if y ∈ killBall F 𝔰 (δ : F) then σ y else 1, hδ, fun y hy => ?_,
    fun y hy y' hy' hyy' => ?_, ?_⟩
  · beta_reduce
    rw [ite_eq_left hy]
    exact h₁ y hy
  · beta_reduce
    rw [ite_eq_left hy, ite_eq_left hy', ite_eq_left hyy']
    exact h₂ y hy y' hy' hyy'
  · let := C.plotSpace
    have := C.isFieldSort
    let := plots D
    have := isSort_plots D
    have := definableMul_plots D
    have : DefinableMul L M (𝔰 ≃ₗ⁅F⁆ 𝔰) := ⟨.aut_mul .fst .snd⟩
    have hφ' := C.isDefinableRep_iff.1 hφ
    have hballε := isDefinableSetOver_killBall (L := L) (M := M) C (𝔰 := 𝔰) (ε : F)
    have hballδ := isDefinableSetOver_killBall (L := L) (M := M) C (𝔰 := 𝔰) (δ : F)
    let b' : Fin N → Q := fun k => S.rightHom (b k)
    refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp (?_ : L.DefinableOver
      (univ : Set M) fun p : (𝔰 ≃ₗ⁅F⁆ 𝔰) × Q =>
        (p.1 ∈ killBall F 𝔰 (δ : F) ∧ ∃ u : Fin N → Q, (∀ k, φ (u k) ∈ killBall F 𝔰 (ε : F)) ∧
          (List.ofFn fun k => φ (u k * b' k * (u k)⁻¹)).prod = p.1 ∧
            (List.ofFn b').prod⁻¹ * (List.ofFn fun k => u k * b' k * (u k)⁻¹).prod = p.2) ∨
        (¬ p.1 ∈ killBall F 𝔰 (δ : F) ∧ 1 = p.2)))
    · obtain ⟨y, w⟩ := p
      have hprod : ∀ v : Fin N → E,
          (List.ofFn fun k => ((q (v k * b k * (v k)⁻¹) : φ.range) : 𝔰 ≃ₗ⁅F⁆ 𝔰)).prod =
            (List.ofFn fun k => φ (S.rightHom (v k) * b' k * (S.rightHom (v k))⁻¹)).prod :=
        fun v => congrArg (fun f => (List.ofFn f).prod) (funext fun k => by
          change φ (S.rightHom (v k * b k * (v k)⁻¹)) = _
          rw [map_mul S.rightHom, map_mul S.rightHom, map_inv S.rightHom])
      have hlift : ∀ v : Fin N → E, S.rightHom ((List.ofFn b).prod⁻¹ *
          (List.ofFn fun k => v k * b k * (v k)⁻¹).prod) = (List.ofFn b').prod⁻¹ *
            (List.ofFn fun k => S.rightHom (v k) * b' k * (S.rightHom (v k))⁻¹).prod := fun v => by
        rw [map_mul, map_inv, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
        congr 3
        ext1 k
        simp [b']
      by_cases hy : y ∈ killBall F 𝔰 (δ : F)
      · simp only [hy, ite_true, true_and, not_true_eq_false, false_and, or_false]
        constructor
        · rintro ⟨u, hu, huy, rfl⟩
          choose v hv using fun k => S.rightHom_surjective (u k)
          obtain rfl : (fun k => S.rightHom (v k)) = u := funext hv
          rw [h₄ y hy v hu (by rw [hprod, huy]), hlift]
        · rintro rfl
          obtain ⟨v, hv, hvy⟩ := h₃ y hy
          exact ⟨fun k => S.rightHom (v k), hv, by rw [← hprod, hvy], by
            rw [h₄ y hy v hv hvy, hlift]⟩
      · simp only [hy, ite_false, false_and, false_or, not_false_eq_true, true_and, map_one]
    · refine .or (.and (hballδ.comp .fst) (.exists_sort (.and ?_ (.and ?_ ?_)))) (.and ?_ ?_)
      · exact .forall_finite fun k => hballε.comp (by fun_prop)
      · exact .eq_sort (.prod_ofFn (.pi fun k => by fun_prop)) (by fun_prop)
      · exact .eq_sort (.mul_group (.const_sort _) (.prod_ofFn (.pi fun k => by fun_prop)))
          (by fun_prop)
      · exact (hballδ.comp .fst).not
      · fun_prop

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
include hneg hcent hc hU hS in
/-- The section over a ball is invariant under conjugation by all elements of `E`, on a smaller
ball. -/
theorem conj_section {δ : ℚ} (hδ : 0 < δ) {σ : (𝔰 ≃ₗ⁅F⁆ 𝔰) → E}
    (h₁ : ∀ y ∈ killBall F 𝔰 (δ : F), φ (S.rightHom (σ y)) = y)
    (h₂ : ∀ y ∈ killBall F 𝔰 (δ : F), ∀ y' ∈ killBall F 𝔰 (δ : F),
      y * y' ∈ killBall F 𝔰 (δ : F) → σ (y * y') = σ y * σ y')
    (f : E) {y : 𝔰 ≃ₗ⁅F⁆ 𝔰} (hy : y ∈ killBall F 𝔰 ((δ / 2 : ℚ) : F)) :
    f * σ y * f⁻¹ = σ (φ (S.rightHom f) * y * (φ (S.rightHom f))⁻¹) := by
  have hle : killBall F 𝔰 ((δ / 2 : ℚ) : F) ⊆ killBall F 𝔰 (δ : F) :=
    killBall_mono (Rat.cast_le.2 (by linarith))
  have hcong : ∀ {f f' : E}, φ (S.rightHom f) = φ (S.rightHom f') → ∀ g, f * g * f⁻¹ =
      f' * g * f'⁻¹ := fun {f f'} hff' g => by
    have h₃ : f'⁻¹ * f ∈ Subgroup.center E := mem_center_of_map_eq_one hcent hc hU hS (by
      rw [map_mul, map_mul, map_inv, map_inv, hff', inv_mul_cancel])
    have h₄ := Subgroup.mem_center_iff.1 h₃ g
    have h₅ : f * g = f' * g * (f'⁻¹ * f) := by
      rw [mul_assoc, h₄]
      group
    rw [h₅]
    group
  -- The elements of `Q` for which this holds form a subgroup that contains a ball.
  let W : Subgroup E :=
    { carrier := {f | ∀ y ∈ killBall F 𝔰 ((δ / 2 : ℚ) : F),
        f * σ y * f⁻¹ = σ (φ (S.rightHom f) * y * (φ (S.rightHom f))⁻¹)}
      one_mem' := fun y _ => by simp
      mul_mem' := fun {f g} hf hg y hy => by
        have h₃ := hf _ (conj_mem_killBall (φ (S.rightHom g)) hy)
        rw [← hg y hy] at h₃
        rw [map_mul, map_mul, mul_inv_rev, mul_inv_rev]
        simp only [mul_assoc] at h₃ ⊢
        exact h₃
      inv_mem' := fun {f} hf y hy => by
        have h₃ := hf _ (conj_mem_killBall (φ (S.rightHom f))⁻¹ hy)
        have h₄ : φ (S.rightHom f) * ((φ (S.rightHom f))⁻¹ * y * (φ (S.rightHom f))⁻¹⁻¹) *
            (φ (S.rightHom f))⁻¹ = y := by group
        rw [h₄] at h₃
        rw [map_inv, map_inv, ← h₃]
        group }
  have hW : W.map S.rightHom = ⊤ := by
    refine eq_top_of_killBall (φ := φ) hneg hc hU (half_pos hδ) fun g hg => ?_
    obtain ⟨f, rfl⟩ := S.rightHom_surjective g
    refine ⟨f, fun y hy => ?_, rfl⟩
    set x := φ (S.rightHom f) with hx
    have h₃ : x * y ∈ killBall F 𝔰 (δ : F) := by
      have h₄ := mul_mem_killBall hneg hg hy
      rwa [← Rat.cast_add, add_halves] at h₄
    have h₄ : x * y * x⁻¹ ∈ killBall F 𝔰 (δ : F) := conj_mem_killBall x (hle hy)
    have h₅ : σ (x * y * x⁻¹) * σ x = σ x * σ y := by
      rw [← h₂ x (hle hg) y (hle hy) h₃, ← h₂ _ h₄ x (hle hg) (by
        rwa [inv_mul_cancel_right]), inv_mul_cancel_right]
    rw [hcong (f' := σ x) (by rw [h₁ x (hle hg)]) (σ y), ← h₅, mul_inv_cancel_right]
  obtain ⟨f', hf', hff'⟩ : S.rightHom f ∈ W.map S.rightHom := hW ▸ Subgroup.mem_top _
  rw [hcong (congrArg φ hff'.symm), hf' y hy, hff']

end Section

/-! ### Charts -/

section Charts

variable (hφ : C.IsDefinableRep D φ)
  (hneg : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) (hcent : φ.ker ≤ Subgroup.center Q)
  (hfin : φ.range.FiniteIndex) (hc : IsDefinablyConnected D) (hU : FiniteIndexDefinable D)
  {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E Q}
  (hS : S.inl.range ≤ Subgroup.center E)

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- A product of three elements of a definable structure over a subgroup `H`, where the first one is
a constant `α` over `H`: the value of the cocycle is a definable function of the other two. -/
theorem IsStructureOn.definableOver_mul_mul_eq {H : Subgroup Q} {s : Q → E}
    (hs : IsStructureOn D S H s) {α : E} (hα : S.rightHom α ∈ H) (γ : Γ) : letI := plots D
      L.DefinableOver (univ : Set M) fun p : Q × Q => (p.1 ∈ H ∧ p.2 ∈ H) ∧
        α * s p.1 * s p.2 = S.inl γ * s (S.rightHom α * p.1 * p.2) := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  obtain ⟨γ₀, hγ₀⟩ := exists_eq_inl_mul S (hs.rightHom_eq _ hα).symm
  set a := S.rightHom α with ha
  -- The value of the product in terms of the values of the cocycle.
  have hprod : ∀ {x y : Q} {γ₁ γ₂ : Γ}, s a * s x = S.inl γ₁ * s (a * x) →
      s (a * x) * s y = S.inl γ₂ * s (a * x * y) →
        α * s x * s y = S.inl (γ₀ * γ₁ * γ₂) * s (a * x * y) := fun {x y γ₁ γ₂} h₁ h₂ => by
    rw [hγ₀, mul_assoc (S.inl γ₀), h₁, mul_assoc, mul_assoc, h₂, map_mul, map_mul]
    simp only [mul_assoc]
  have hR := fun γ : Γ => isDefinableRel_iff_plots.1 (hs.definable γ)
  refine (congrArg _ (funext fun p => propext ?_)).mp (.exists_finite fun γ₁ : Γ =>
    .exists_finite fun γ₂ : Γ => .and (.and ((hR γ₁).comp (g := fun p : Q × Q => (a, p.1))
      (by fun_prop)) ((hR γ₂).comp (g := fun p : Q × Q => (a * p.1, p.2)) (by fun_prop)))
        (.const_prop (γ₀ * γ₁ * γ₂ = γ)))
  constructor
  · rintro ⟨γ₁, γ₂, ⟨⟨⟨-, hx⟩, h₁⟩, ⟨-, hy⟩, h₂⟩, rfl⟩
    exact ⟨⟨hx, hy⟩, hprod h₁ h₂⟩
  · rintro ⟨⟨hx, hy⟩, h⟩
    have hax := H.mul_mem hα hx
    obtain ⟨γ₁, h₁⟩ := exists_eq_inl_mul S (e := s a * s p.1) (e' := s (a * p.1)) (by
      rw [map_mul, hs.rightHom_eq _ hα, hs.rightHom_eq _ hx, hs.rightHom_eq _ hax])
    obtain ⟨γ₂, h₂⟩ := exists_eq_inl_mul S (e := s (a * p.1) * s p.2) (e' := s (a * p.1 * p.2)) (by
      rw [map_mul, hs.rightHom_eq _ hax, hs.rightHom_eq _ hy,
        hs.rightHom_eq _ (H.mul_mem hax hy)])
    refine ⟨γ₁, γ₂, ⟨⟨⟨hα, hx⟩, h₁⟩, ⟨hax, hy⟩, h₂⟩, S.inl_injective ?_⟩
    exact mul_right_cancel ((hprod h₁ h₂).symm.trans h)

include hφ hneg hcent hfin hc hU hS in
/-- **Central extensions of groups with a compact semisimple quotient.** Let `s` be a definable
structure on the preimage of the kernel of `φ`. Then the central extension `E` of `Q` has a
definable cocycle. -/
theorem isDefinableExt_of_killBall {s : Q → E} (hs : IsStructureOn D S φ.ker s) :
    IsDefinableExt D S := by
  obtain ⟨δ, σ, hδ, h₁, h₂, hτ⟩ := exists_section_killBall hφ hneg hcent hfin hc hU hS
  have hconj := fun f y hy => conj_section hneg hcent hc hU hS hδ h₁ h₂ f (y := y) hy
  -- Finitely many translates of the ball of radius `r = δ / 3` cover the image of `φ`.
  set r : ℚ := δ / 3 with hr
  have hr₀ : 0 < r := by positivity
  have hball : ∀ {y y'}, y ∈ killBall F 𝔰 (r : F) → y' ∈ killBall F 𝔰 (r : F) →
      y * y' ∈ killBall F 𝔰 ((2 * r : ℚ) : F) := fun {y y'} hy hy' => by
    have h := mul_mem_killBall hneg hy hy'
    rwa [← Rat.cast_add, ← two_mul] at h
  have hle₁ : killBall F 𝔰 (r : F) ⊆ killBall F 𝔰 (δ : F) :=
    killBall_mono (Rat.cast_le.2 (by linarith))
  have hle₂ : killBall F 𝔰 ((2 * r : ℚ) : F) ⊆ killBall F 𝔰 (δ : F) :=
    killBall_mono (Rat.cast_le.2 (by linarith))
  have hle₃ : killBall F 𝔰 (r : F) ⊆ killBall F 𝔰 ((δ / 2 : ℚ) : F) :=
    killBall_mono (Rat.cast_le.2 (by linarith))
  obtain ⟨T, hT, hTφ, hcov⟩ := exists_finite_cover hneg hr₀ (φ.range : Set (𝔰 ≃ₗ⁅F⁆ 𝔰))
  have := hT.to_subtype
  have hlift : ∀ t : T, ∃ f : E, φ (S.rightHom f) = t := fun t => by
    obtain ⟨g, hg⟩ := hTφ t.2
    obtain ⟨f, rfl⟩ := S.rightHom_surjective g
    exact ⟨f, hg⟩
  choose c hc' using hlift
  -- The charts.
  let V (t : T) : Set Q := {g | φ g * (t : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹ ∈ killBall F 𝔰 (r : F)}
  let z (t : T) (g : Q) : Q :=
    (S.rightHom (σ (φ g * (t : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹)) * S.rightHom (c t))⁻¹ * g
  have hz : ∀ t, ∀ g ∈ V t, z t g ∈ φ.ker := fun t g hg => MonoidHom.mem_ker.2 (by
    rw [map_mul, map_inv, map_mul, h₁ _ (hle₁ hg), hc', inv_mul_cancel_right, inv_mul_cancel])
  have hsz : ∀ t, ∀ g ∈ V t, S.rightHom (s (z t g)) = z t g := fun t g hg =>
    hs.rightHom_eq _ (hz t g hg)
  refine isDefinableExt_of_charts hS (V := V)
    (s := fun t g => σ (φ g * (t : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) * c t * s (z t g)) (fun t => ?_) (fun g => ?_)
    (fun t g hg => ?_) fun i j k γ => ?_
  · let := C.plotSpace
    have := C.isFieldSort
    let := plots D
    have := isSort_plots D
    have hφ' := C.isDefinableRep_iff.1 hφ
    exact isDefinable_iff_plots.2 ((isDefinableSetOver_killBall C (r : F)).comp (by fun_prop :
      L.DefinableOver (univ : Set M) fun g : Q => φ g * (t : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹))
  · obtain ⟨t, ht, htg⟩ := hcov (φ g) ⟨g, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    have h := conj_mem_killBall t htg
    rwa [mul_inv_cancel_left] at h
  · rw [map_mul, map_mul, hsz t g hg, mul_inv_cancel_left]
  · -- The constant that describes the multiplication in the charts.
    set w : 𝔰 ≃ₗ⁅F⁆ 𝔰 := k * ((i : 𝔰 ≃ₗ⁅F⁆ 𝔰) * j)⁻¹ with hw
    set α : E := (c k)⁻¹ * σ w * c i * c j with hα
    have hcentral : ∀ t, ∀ g ∈ V t, ∀ f, f * s (z t g) = s (z t g) * f := fun t g hg =>
      Subgroup.mem_center_iff.1 (mem_center_of_map_eq_one hcent hc hU hS (by
        rw [hsz t g hg]
        exact MonoidHom.mem_ker.1 (hz t g hg)))
    have key : ∀ g h, g ∈ V i → h ∈ V j → g * h ∈ V k → w ∈ killBall F 𝔰 (δ : F) ∧
        σ (φ g * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) * c i * s (z i g) *
          (σ (φ h * (j : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) * c j * s (z j h)) =
            σ (φ (g * h) * (k : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) * c k * (α * s (z i g) * s (z j h)) := by
      intro g h hg hh hgh
      set x := φ g * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹ with hx
      set x' := φ h * (j : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹ with hx'
      set x'' := φ (g * h) * (k : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹ with hx''
      have hy : (i : 𝔰 ≃ₗ⁅F⁆ 𝔰) * x' * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹ ∈ killBall F 𝔰 (r : F) :=
        conj_mem_killBall _ hh
      have hxy : x * ((i : 𝔰 ≃ₗ⁅F⁆ 𝔰) * x' * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) = x'' * w := by
        rw [hx, hx', hx'', hw, map_mul]
        group
      have hwδ : w ∈ killBall F 𝔰 (δ : F) := by
        have h₃ : w = x''⁻¹ * (x * ((i : 𝔰 ≃ₗ⁅F⁆ 𝔰) * x' * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹)) := by
          rw [hxy, inv_mul_cancel_left]
        have h₄ := mul_mem_killBall hneg (inv_mem_killBall hgh) (hball hg hy)
        rw [← h₃, ← Rat.cast_add] at h₄
        exact killBall_mono (Rat.cast_le.2 (by rw [hr]; linarith)) h₄
      refine ⟨hwδ, ?_⟩
      have h₃ : c i * σ x' = σ ((i : 𝔰 ≃ₗ⁅F⁆ 𝔰) * x' * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) * c i := by
        have h₄ := hconj (c i) x' (hle₃ hh)
        rw [hc'] at h₄
        rw [← h₄, inv_mul_cancel_right]
      have h₄ : σ x * σ ((i : 𝔰 ≃ₗ⁅F⁆ 𝔰) * x' * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) = σ x'' * σ w := by
        rw [← h₂ _ (hle₁ hg) _ (hle₁ hy) (hle₂ (hball hg hy)), hxy,
          h₂ _ (hle₁ hgh) w hwδ (by rw [← hxy]; exact hle₂ (hball hg hy))]
      calc σ x * c i * s (z i g) * (σ x' * c j * s (z j h))
          = σ x * (c i * σ x') * c j * (s (z i g) * s (z j h)) := by
            rw [mul_assoc (σ x * c i), ← mul_assoc (s (z i g)), ← hcentral i g hg]
            simp only [mul_assoc]
        _ = σ x'' * σ w * c i * c j * (s (z i g) * s (z j h)) := by
            rw [h₃, ← mul_assoc (σ x), h₄]
        _ = σ x'' * c k * (α * s (z i g) * s (z j h)) := by
            rw [hα]
            group
    rw [isDefinableRel_iff_plots]
    let := C.plotSpace
    have := C.isFieldSort
    let := plots D
    have := isSort_plots D
    have := definableMul_plots D
    have hφ' := C.isDefinableRep_iff.1 hφ
    by_cases hwδ : w ∈ killBall F 𝔰 (δ : F)
    swap
    · -- In this case the product of the two charts does not meet the third one.
      refine (congrArg _ (funext fun p => propext ?_)).mp (DefinableOver.const_prop False)
      exact ⟨False.elim, fun h => hwδ (key p.1 p.2 h.1.1 h.1.2.1 h.1.2.2).1⟩
    have hαker : S.rightHom α ∈ φ.ker := MonoidHom.mem_ker.2 (by
      rw [hα, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, h₁ w hwδ, hc',
        hc', hc', hw]
      group)
    have hV : ∀ t : T, L.IsDefinableSetOver (univ : Set M) (V t) := fun t =>
      (isDefinableSetOver_killBall C (r : F)).comp (by fun_prop :
        L.DefinableOver (univ : Set M) fun g : Q => φ g * (t : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹)
    have hzD : ∀ t : T, L.DefinableOver (univ : Set M) (z t) := fun t => by
      have h₃ : L.DefinableOver (univ : Set M)
          fun g : Q => S.rightHom (σ (φ g * (t : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹)) := hτ.comp (by fun_prop)
      exact .mul_group (.inv_group (h₃.mul_group (.const_sort _))) .id
    refine (congrArg _ (funext fun p => propext (and_congr_right fun hp => ?_))).mp
      (.and (.and ((hV i).comp .fst) (.and ((hV j).comp .snd)
        ((hV k).comp (.mul_group .fst .snd))))
          ((hs.definableOver_mul_mul_eq hαker γ).comp (((hzD i).comp .fst).prodMk
            ((hzD j).comp .snd))) : L.DefinableOver (univ : Set M) fun p : Q × Q =>
              (p.1 ∈ V i ∧ p.2 ∈ V j ∧ p.1 * p.2 ∈ V k) ∧ (z i p.1 ∈ φ.ker ∧ z j p.2 ∈ φ.ker) ∧
                α * s (z i p.1) * s (z j p.2) =
                  S.inl γ * s (S.rightHom α * z i p.1 * z j p.2))
    obtain ⟨g, h⟩ := p
    obtain ⟨hg, hh, hgh⟩ := hp
    have h₃ := (key g h hg hh hgh).2
    -- The two sides differ by the lifts of the same element.
    have h₄ : S.rightHom α * z i g * z j h = z k (g * h) := by
      have h₅ := congrArg S.rightHom h₃
      simp only [map_mul S.rightHom, hsz i g hg, hsz j h hh] at h₅
      have h₆ : S.rightHom (σ (φ g * (i : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹)) * S.rightHom (c i) * z i g = g :=
        mul_inv_cancel_left _ _
      have h₇ : S.rightHom (σ (φ h * (j : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹)) * S.rightHom (c j) * z j h = h :=
        mul_inv_cancel_left _ _
      rw [h₆, h₇] at h₅
      exact (eq_inv_mul_of_mul_eq h₅.symm)
    have h₅ : S.inl γ * (σ (φ (g * h) * (k : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) * c k * s (z k (g * h))) =
        σ (φ (g * h) * (k : 𝔰 ≃ₗ⁅F⁆ 𝔰)⁻¹) * c k * (S.inl γ * s (z k (g * h))) := by
      rw [← mul_assoc, ← Subgroup.mem_center_iff.1 (hS ⟨γ, rfl⟩), mul_assoc]
    change (z i g ∈ φ.ker ∧ z j h ∈ φ.ker) ∧ α * s (z i g) * s (z j h) =
      S.inl γ * s (S.rightHom α * z i g * z j h) ↔ _
    rw [h₃, h₄, h₅, mul_right_inj]
    exact and_iff_right ⟨hz i g hg, hz j h hh⟩

end Charts

/-- **Groups with a compact semisimple quotient.** Let `Q` be a definably connected tame group with
a semisimple quotient by a central subgroup whose Killing form is negative definite. If all tame
groups of smaller dimension are `Nice`, then `Q` is `Nice`: all central extensions of `Q` by finite
groups have a definable cocycle, and all subgroups of finite index of definable finite extensions of
`Q` are definable. -/
theorem nice_of_hasCompactQuotient (hD : IsTame D) (hc : IsDefinablyConnected D)
    (h : HasCompactQuotient D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D') : Nice D := by
  obtain ⟨F, _, _, C, 𝔰, _, _, φ, hφ, hcent, hneg⟩ := h
  have := hφ.isStrictOrderedRing
  have := hφ.isRealClosed
  have := hφ.finite
  have := hφ.nontrivial
  have hker : D.IsDefinable (φ.ker : Set Q) := hφ.isDefinableRep.isDefinableHom.ker
  have hnice : Nice (D.subgroup φ.ker hker) :=
    (isSmall_of_ne_top hD hc ih hker (ker_ne_top hneg hφ.finiteIndex)).2 φ.ker hker le_rfl
  have hU := finiteIndexDefinable_of_killBall hneg hφ.finiteIndex hnice.finiteIndexDefinable
  refine ⟨fun Γ E _ _ _ S hS => ?_, hU⟩
  obtain ⟨s, hs⟩ := exists_isStructureOn hS hnice
  exact isDefinableExt_of_killBall hφ.isDefinableRep hneg hcent hφ.finiteIndex hc hU hS hs

end P0109.General
