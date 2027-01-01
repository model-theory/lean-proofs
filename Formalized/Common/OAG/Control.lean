module

public import Formalized.Common.OAG.Limit
import Mathlib.Tactic

/-!
# Fixing one more element

Let `G` be an ordered abelian group that is an `ℵ₁`-monster model, and `D` its divisible hull. Let
`α₀` be an automorphism that is the identity on a subspace `A₀` of a countable subspace `A` of `D`,
and let `γ` be an element of `G`. We look for an automorphism `β` that agrees with `α₀` on `A` and
fixes `γ`. This is not always possible. It is possible if the elements of `A` can be moved into `A₀`
by automorphisms that fix `γ`, and if `α₀` does not change the divisibility of the elements
`γ + a`, `a ∈ A`, modulo the classes of a given height. This is the condition `OAG.IsControlled`.

* `OAG.IsControlled.exists_rel`: an element of `A` can be replaced by a smaller element of `A₀`,
  where "smaller" refers to a total preorder that is invariant under automorphisms.
* `OAG.IsControlled.exists_spaces`: two convex subspaces `C₁ ≤ C ≤ C₂` that are preserved by a given
  automorphism, such that `A` has no elements in `C₂ \ C₁`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OAG

universe u

variable {D : Type u} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D] {G : AddSubgroup D}

/-! ### Heights and divisibility under automorphisms -/

namespace autGroup

variable (α : autGroup G)

theorem height_quot_le_iff {w w' : D ⧸ G} :
    height G (quot α w) ≤ height G (quot α w') ↔ height G w ≤ height G w' := by
  refine ⟨fun h c hc => (mem_height_iff α).1 (h ((mem_height_iff α).2 hc)), fun h c hc => ?_⟩
  have h₁ : α (α⁻¹ c) ∈ height G (quot α w) := by rwa [apply_inv_apply]
  have h₂ := (mem_height_iff α).2 (h ((mem_height_iff α).1 h₁))
  rwa [apply_inv_apply] at h₂

variable {α} {C : Submodule ℚ D}

theorem le_height_quot_iff (hα : α ∈ stabilizer G C) {w : D ⧸ G} :
    C ≤ height G (quot α w) ↔ C ≤ height G w := by
  refine ⟨fun h c hc => (mem_height_iff α).1 (h (((mem_stabilizer α).1 hα c).2 hc)),
    fun h c hc => ?_⟩
  have h₁ : α⁻¹ c ∈ C := ((mem_stabilizer α).1 hα _).1 (by rwa [apply_inv_apply])
  have h₂ := (mem_height_iff α).2 (h h₁)
  rwa [apply_inv_apply] at h₂

theorem height_quot_le_iff_of_mem (hα : α ∈ stabilizer G C) {w : D ⧸ G} :
    height G (quot α w) ≤ C ↔ height G w ≤ C := by
  refine ⟨fun h c hc => ((mem_stabilizer α).1 hα c).1 (h ((mem_height_iff α).2 hc)),
    fun h c hc => ?_⟩
  have h₁ : α (α⁻¹ c) ∈ height G (quot α w) := by rwa [apply_inv_apply]
  have h₂ := ((mem_stabilizer α).1 hα _).2 (h ((mem_height_iff α).1 h₁))
  rwa [apply_inv_apply] at h₂

theorem isMultiple_quot_iff {hC : IsConvex C} (hα : α ∈ stabilizer G C) {n : ℕ} {w : D ⧸ G} :
    IsMultiple (heightLE G C hC) (modG G C) n (quot α w) ↔
      IsMultiple (heightLE G C hC) (modG G C) n w := by
  have key {α : autGroup G} (hα : α ∈ stabilizer G C) {w : D ⧸ G}
      (h : IsMultiple (heightLE G C hC) (modG G C) n w) :
      IsMultiple (heightLE G C hC) (modG G C) n (quot α w) := by
    obtain ⟨y, hy, hwy⟩ := h
    refine ⟨quot α y, (height_quot_le_iff_of_mem hα).2 hy, ?_⟩
    rw [← map_nsmul, ← map_sub]
    exact (quot_mem_modG_iff_of_mem α hα).2 hwy
  refine ⟨fun h => ?_, key hα⟩
  have := key (inv_mem hα) h
  rwa [← quot_mul, inv_mul_cancel, quot_one] at this

theorem inv_apply_eq {v : D} (h : α v = v) : α⁻¹ v = v := by
  conv_lhs => rw [← h]
  exact inv_apply_apply α v

theorem zpow_apply_eq {v : D} (h : α v = v) (m : ℤ) : (α ^ m) v = v := by
  let K : Subgroup (autGroup G) :=
    { carrier := {β | β v = v}
      one_mem' := one_apply v
      mul_mem' := fun {β β'} hβ hβ' => by
        change (β * β') v = v
        rw [mul_apply, hβ', hβ]
      inv_mem' := fun {β} hβ => inv_apply_eq hβ }
  exact K.zpow_mem (x := α) h m

theorem quot_zpow_eq {w : D ⧸ G} (h : quot α w = w) (m : ℤ) : quot (α ^ m) w = w := by
  let K : Subgroup (autGroup G) :=
    { carrier := {β | quot β w = w}
      one_mem' := quot_one w
      mul_mem' := fun {β β'} hβ hβ' => by
        change quot (β * β') w = w
        rw [quot_mul, hβ', hβ]
      inv_mem' := fun {β} hβ => by
        change quot β⁻¹ w = w
        conv_lhs => rw [← hβ]
        rw [← quot_mul, inv_mul_cancel, quot_one] }
  exact K.zpow_mem (x := α) h m

theorem quot_eq_of_mem {γ : D} (h : α γ = γ) {w : D ⧸ G} (hw : w ∈ modG G (ℚ ∙ γ)) :
    quot α w = w := by
  obtain ⟨c, hc, rfl⟩ := mem_modG.1 hw
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hc
  rw [quot_mk, map_smul, h]

end autGroup

/-! ### Countable subgroups -/

theorem countable_modG (A : Submodule ℚ D) [Countable A] : Countable (modG G A) :=
  ((Set.to_countable (A : Set D)).image (QuotientAddGroup.mk' G)).to_subtype

theorem countable_modG_span_singleton (γ : D) : Countable (modG G (ℚ ∙ γ)) := by
  have : Countable (ℚ ∙ γ) := by
    refine Function.Surjective.countable (α := ℚ)
      (f := fun q => ⟨q • γ, Submodule.smul_mem _ q (Submodule.mem_span_singleton_self γ)⟩) ?_
    rintro ⟨v, hv⟩
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact ⟨q, rfl⟩
  exact countable_modG _

theorem countable_modG_sup (A : Submodule ℚ D) [Countable A] {γ : D} {Z : AddSubgroup (D ⧸ G)}
    (hZ : Z ≤ modG G (ℚ ∙ γ)) : Countable ↥(modG G A ⊔ Z) := by
  have := countable_modG (G := G) A
  have := countable_modG_span_singleton (G := G) γ
  have : Countable Z := Function.Injective.countable (AddSubgroup.inclusion_injective hZ)
  exact countable_sup _ _

/-! ### Controlled automorphisms -/

/-- The automorphism `α₀` is the identity on the subspace `A₀` of the countable subspace `A`, and it
is **controlled** over the element `γ` of `G`:
* the elements `a` of `A` can be moved into `A₀` by automorphisms that fix `γ` and a given element
  `e` of `A₀`, and at the same time `α₀ a` is moved into `A₀`;
* the classes of `v + a` and `v + α₀ a`, where `a` is in `A` and `v` is in `A₀ + ℚ γ`, have the same
  divisibility modulo the classes of the height of an element of `A₀ + ℚ γ`. -/
structure IsControlled (G : AddSubgroup D) (A₀ A : Submodule ℚ D) (γ : D) (α₀ : autGroup G) :
    Prop where
  countable : Countable A
  le : A₀ ≤ A
  mem : γ ∈ G
  apply_eq : ∀ a ∈ A₀, α₀ a = a
  exists_move : ∀ e ∈ A₀, ∀ a ∈ A, ∃ σ : autGroup G, σ e = e ∧ σ γ = γ ∧ σ a ∈ A₀ ∧
    σ⁻¹ a ∈ A₀ ∧ σ (α₀ a) ∈ A₀
  isMultiple_iff : ∀ v ∈ A₀ ⊔ ℚ ∙ γ, ∀ z ∈ A₀ ⊔ ℚ ∙ γ, ∀ a ∈ A, ∀ n : ℕ, n ≠ 0 →
    (IsMultiple (heightLE G _ (isConvex_height (z : D ⧸ G))) (modG G (height G (z : D ⧸ G))) n
        ((v + a : D) : D ⧸ G) ↔
      IsMultiple (heightLE G _ (isConvex_height (z : D ⧸ G))) (modG G (height G (z : D ⧸ G))) n
        ((v + α₀ a : D) : D ⧸ G))

namespace IsControlled

variable {A₀ A : Submodule ℚ D} {γ : D} {α₀ : autGroup G}

/-- An element `a` of `A` can be replaced by a conjugate in `A₀` that is not larger than `a` in a
given total preorder, if the preorder is invariant under the automorphisms that fix `γ` and `e`. -/
theorem exists_rel (h : IsControlled G A₀ A γ α₀) {e a : D} (he : e ∈ A₀) (ha : a ∈ A)
    {r : D → D → Prop} (hr : ∀ v v', r v v' ∨ r v' v)
    (hrσ : ∀ σ : autGroup G, σ e = e → σ γ = γ → ∀ v v', r v v' → r (σ v) (σ v')) :
    ∃ σ : autGroup G, σ e = e ∧ σ γ = γ ∧ σ a ∈ A₀ ∧ r (σ a) a := by
  obtain ⟨σ, h₁, h₂, h₃, h₄, -⟩ := h.exists_move e he a ha
  rcases hr (σ a) a with h₅ | h₅
  · exact ⟨σ, h₁, h₂, h₃, h₅⟩
  · refine ⟨σ⁻¹, autGroup.inv_apply_eq h₁, autGroup.inv_apply_eq h₂, h₄, ?_⟩
    have := hrσ σ⁻¹ (autGroup.inv_apply_eq h₁) (autGroup.inv_apply_eq h₂) _ _ h₅
    rwa [autGroup.inv_apply_apply] at this

/-- The same for classes in `(A + G) / G + Z`, where `Z` consists of classes of elements of
`ℚ γ`. -/
theorem exists_rel_mk (h : IsControlled G A₀ A γ α₀) {Z : AddSubgroup (D ⧸ G)}
    (hZ : Z ≤ modG G (ℚ ∙ γ)) {e : D} (he : e ∈ A₀) {y : D ⧸ G} (hy : y ∈ modG G A ⊔ Z)
    {r : D ⧸ G → D ⧸ G → Prop} (hr : ∀ v v', r v v' ∨ r v' v)
    (hrσ : ∀ σ : autGroup G, σ e = e → σ γ = γ → ∀ v v', r v v' →
      r (autGroup.quot σ v) (autGroup.quot σ v')) :
    ∃ σ : autGroup G, σ e = e ∧ σ γ = γ ∧ autGroup.quot σ y ∈ modG G A₀ ⊔ Z ∧
      r (autGroup.quot σ y) y := by
  obtain ⟨_, hy₁, ζ, hζ, rfl⟩ := AddSubgroup.mem_sup.1 hy
  obtain ⟨a, ha, rfl⟩ := mem_modG.1 hy₁
  have hσζ (σ : autGroup G) (hσ : σ γ = γ) (v : D) :
      autGroup.quot σ ((v : D ⧸ G) + ζ) = ((σ v : D) : D ⧸ G) + ζ := by
    rw [map_add, autGroup.quot_mk, autGroup.quot_eq_of_mem hσ (hZ hζ)]
  obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := h.exists_rel he ha
    (r := fun v v' => r ((v : D ⧸ G) + ζ) ((v' : D ⧸ G) + ζ)) (fun _ _ => hr _ _)
    fun σ h₁ h₂ v v' hv => by
      have := hrσ σ h₁ h₂ _ _ hv
      rwa [hσζ σ h₂, hσζ σ h₂] at this
  refine ⟨σ, h₁, h₂, ?_, ?_⟩
  · rw [hσζ σ h₂]
    exact add_mem (AddSubgroup.mem_sup_left (mk_mem_modG h₃)) (AddSubgroup.mem_sup_right hζ)
  · rwa [hσζ σ h₂]

theorem countable_left (h : IsControlled G A₀ A γ α₀) : Countable A₀ :=
  have := h.countable
  Function.Injective.countable (Submodule.inclusion_injective h.le)

/-- An automorphism that is the identity on `A₀` and on `Z` is the identity on the subgroup that is
generated by `Z` and the classes of the elements of `A₀`. -/
theorem quot_eq_of_mem_sup {Z : AddSubgroup (D ⧸ G)} {α : autGroup G} (hα : ∀ a ∈ A₀, α a = a)
    (hαZ : ∀ w ∈ Z, autGroup.quot α w = w) {y : D ⧸ G} (hy : y ∈ modG G A₀ ⊔ Z) :
    autGroup.quot α y = y := by
  obtain ⟨_, hy₁, ζ, hζ, rfl⟩ := AddSubgroup.mem_sup.1 hy
  obtain ⟨a, ha, rfl⟩ := mem_modG.1 hy₁
  rw [map_add, autGroup.quot_mk, hα a ha, hαZ ζ hζ]

/-- Let `α` be an automorphism that is the identity on `A₀` and on a group `Z` of classes of
elements of `ℚ γ`. Let `C` be a convex subspace that is preserved by all automorphisms that fix `γ`
and `e`. Then there are convex subspaces `C₁ ≤ C ≤ C₂` that are preserved by `α`, such that all
elements of `A` in `C₂` are in `C₁`, and the same is true for the classes in `(A + G) / G + Z`. The
space `C₂` is an intersection of heights and cores that are given by `A₀` and `Z`. -/
theorem exists_spaces (h : IsControlled G A₀ A γ α₀) (hG : IsMonster G) {Z : AddSubgroup (D ⧸ G)}
    (hZ : Z ≤ modG G (ℚ ∙ γ)) {α : autGroup G} (hα : ∀ a ∈ A₀, α a = a)
    (hαZ : ∀ w ∈ Z, autGroup.quot α w = w) {e : D} (he : e ∈ A₀) {C : Submodule ℚ D}
    (hC : IsConvex C) (hCσ : ∀ σ : autGroup G, σ e = e → σ γ = γ → σ ∈ autGroup.stabilizer G C)
    {C' : ℤ → Submodule ℚ D} (hC' : ∀ m, IsBasic G (C' m))
    (hCC' : ∀ m v, (α ^ m) v ∈ C' m ↔ v ∈ C) :
    ∃ C₁ C₂ : Submodule ℚ D, IsBasic G C₁ ∧ IsBasic G C₂ ∧ C₁ ≤ C ∧ C ≤ C₂ ∧
      α ∈ autGroup.stabilizer G C₁ ∧ α ∈ autGroup.stabilizer G C₂ ∧
      (∀ a ∈ A, a ∈ C₂ → a ∈ C₁) ∧
      (∀ y ∈ modG G A ⊔ Z, y ∈ modG G C₂ → y ∈ modG G C₁) ∧
      ∀ v, v ∉ C₂ → (∃ y ∈ modG G A₀ ⊔ Z, y ≠ 0 ∧ C ≤ height G y ∧ v ∉ height G y) ∨
        ∃ a ∈ A₀, a ∉ C ∧ v ∉ core a := by
  have := h.countable_left
  have := countable_modG_sup (G := G) A₀ hZ
  have hαY {y : D ⧸ G} (hy : y ∈ modG G A₀ ⊔ Z) : autGroup.quot α y = y :=
    quot_eq_of_mem_sup hα hαZ hy
  -- the space `C₁`
  have hC₁ (v : D) : v ∈ ⨅ m, C' m ↔ ∀ m : ℤ, (α ^ m) v ∈ C := by
    rw [Submodule.mem_iInf]
    refine ⟨fun hv m => (hCC' (-m) _).1 ?_, fun hv m => ?_⟩
    · rw [← autGroup.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, autGroup.one_apply]
      exact hv (-m)
    · have := (hCC' m _).2 (hv (-m))
      rwa [← autGroup.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, autGroup.one_apply] at this
  -- the space `C₂`
  let Y₀ := {y : D ⧸ G // y ∈ modG G A₀ ⊔ Z ∧ y ≠ 0 ∧ C ≤ height G y}
  let B₀ := {a : D // a ∈ A₀ ∧ a ∉ C}
  have : Countable Y₀ := Function.Injective.countable
    (f := fun y : Y₀ => (⟨y.1, y.2.1⟩ : ↥(modG G A₀ ⊔ Z))) fun y y' hy =>
      Subtype.ext (Subtype.mk.inj hy)
  have : Countable B₀ := Function.Injective.countable
    (f := fun a : B₀ => (⟨a.1, a.2.1⟩ : A₀)) fun a a' ha => Subtype.ext (Subtype.mk.inj ha)
  have hB₀ {a : D} (ha : a ∉ C) : a ≠ 0 := fun h => ha (h ▸ zero_mem C)
  let C₂ : Submodule ℚ D := (⨅ y : Y₀, height G y.1) ⊓ ⨅ a : B₀, core a.1
  have hC₂ : IsBasic G C₂ := (isBasic_iInf fun y : Y₀ => hG.isBasic_height y.1).inf
    (isBasic_iInf fun a : B₀ => hG.isBasic_core a.1)
  have hC₂Y {y : D ⧸ G} (hy : y ∈ modG G A₀ ⊔ Z) (hy₀ : y ≠ 0) (hCy : C ≤ height G y) :
      C₂ ≤ height G y := inf_le_left.trans (iInf_le _ (⟨y, hy, hy₀, hCy⟩ : Y₀))
  have hC₂A {a : D} (ha : a ∈ A₀) (haC : a ∉ C) : C₂ ≤ core a :=
    inf_le_right.trans (iInf_le _ (⟨a, ha, haC⟩ : B₀))
  refine ⟨⨅ m, C' m, C₂, isBasic_iInf hC', hC₂, fun v hv => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (hC₁ v).1 hv 0
    rwa [zpow_zero, autGroup.one_apply] at this
  · exact le_inf (le_iInf fun y => y.2.2.2) (le_iInf fun a => le_core (hB₀ a.2.2) hC a.2.2)
  · rw [autGroup.mem_stabilizer]
    intro v
    rw [hC₁, hC₁]
    refine ⟨fun hv m => ?_, fun hv m => ?_⟩
    · have := hv (m - 1)
      rwa [← autGroup.mul_apply, ← zpow_add_one, sub_add_cancel] at this
    · rw [← autGroup.mul_apply, ← zpow_add_one]
      exact hv (m + 1)
  · rw [autGroup.mem_stabilizer]
    intro v
    exact and_congr ((autGroup.mem_stabilizer α).1 (autGroup.mem_stabilizer_iInf α fun y : Y₀ =>
        autGroup.mem_stabilizer_height α (hαY y.2.1)) v)
      ((autGroup.mem_stabilizer α).1 (autGroup.mem_stabilizer_iInf α fun a : B₀ =>
        autGroup.mem_stabilizer_core α (hα _ a.2.1)) v)
  · intro a ha haC₂
    have haC : a ∈ C := by
      by_contra haC
      obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := h.exists_rel he ha (r := fun v v' => |v| ≤ |v'|)
        (fun _ _ => le_total _ _) fun σ _ _ v v' hv => (autGroup.abs_le_abs_iff σ).2 hv
      have h₅ : σ a ∉ C := fun h => haC (((autGroup.mem_stabilizer σ).1 (hCσ σ h₁ h₂) a).1 h)
      exact self_notMem_core (hB₀ h₅) (hC₂A h₃ h₅ (hC₂.isConvex h₄ haC₂))
    obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := h.exists_rel he ha (r := fun v v' => |v'| ≤ |v|)
      (fun _ _ => le_total _ _) fun σ _ _ v v' hv => (autGroup.abs_le_abs_iff σ).2 hv
    refine (isBasic_iInf hC').isConvex h₄ ((hC₁ _).2 fun m => ?_)
    rw [autGroup.zpow_apply_eq (hα _ h₃)]
    exact ((autGroup.mem_stabilizer σ).1 (hCσ σ h₁ h₂) a).2 haC
  · intro y hy hyC₂
    rcases eq_or_ne y 0 with rfl | hy₀
    · exact zero_mem _
    have hyC₂' := (mem_modG_iff hy₀ hC₂.isConvex).1 hyC₂
    have hyC : ¬ C ≤ height G y := by
      intro hCy
      obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := h.exists_rel_mk hZ he hy
        (r := fun v v' => height G v ≤ height G v')
        (fun v v' => (isConvex_height v).total (isConvex_height v'))
        fun σ _ _ v v' hv => (autGroup.height_quot_le_iff σ).2 hv
      refine ((hC₂Y h₃ ?_ ((autGroup.le_height_quot_iff (hCσ σ h₁ h₂)).2 hCy)).trans h₄).not_gt
        hyC₂'
      exact fun h => hy₀ ((autGroup.quot σ).map_eq_zero_iff.1 h)
    obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := h.exists_rel_mk hZ he hy
      (r := fun v v' => height G v' ≤ height G v)
      (fun v v' => (isConvex_height v').total (isConvex_height v))
      fun σ _ _ v v' hv => (autGroup.height_quot_le_iff σ).2 hv
    have h₅ : ¬ C ≤ height G (autGroup.quot σ y) :=
      fun h => hyC ((autGroup.le_height_quot_iff (hCσ σ h₁ h₂)).1 h)
    refine mem_modG_of_height_lt (isBasic_iInf hC').isConvex (h₄.trans_lt ?_)
    refine hG.height_lt_iInf hC' (fun m => ?_) ?_
    · refine (isConvex_height _).lt_of_not_le (hC' m).isConvex fun hle => h₅ fun v hv => ?_
      have := hle ((hCC' m v).2 hv)
      rwa [← autGroup.quot_zpow_eq (hαY h₃) m, autGroup.mem_height_iff] at this
    · exact ((isConvex_height _).lt_of_not_le hC h₅).trans_le le_top
  · intro v hv
    by_contra hcon
    push Not at hcon
    refine hv ⟨?_, ?_⟩
    · exact (Submodule.mem_iInf _).2 fun y => hcon.1 y.1 y.2.1 y.2.2.1 y.2.2.2
    · exact (Submodule.mem_iInf _).2 fun a => hcon.2 a.1 a.2.1 a.2.2

end IsControlled

end OAG
