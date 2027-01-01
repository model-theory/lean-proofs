module

public import Formalized.Common.OAG.Control
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Fixing the classes of the multiples of one element

Let `G` be an ordered abelian group that is an `ℵ₁`-monster model, and `D` its divisible hull. Let
`α₀` be an automorphism that is controlled over the element `γ` of `G`, for the countable subspaces
`A₀ ≤ A` of `D` (`OAG.IsControlled`). We prove that there is an automorphism that agrees with `α₀`
on `A` and fixes the classes of all rational multiples `q γ` in `D ⧸ G`
(`OAG.IsControlled.exists_fix_classes`).

First we fix the class of `γ / n` for one natural number `n`, by induction on the number of prime
factors of `n` (`OAG.IsControlled.exists_fix_class_of_prime`). Then we use saturation.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Cardinal TauCeti

namespace OAG

universe u

variable {D : Type u} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D] {G : AddSubgroup D}

/-! ### Automorphisms and formulas -/

attribute [local instance] addStructure

/-- The automorphism of the ordered group `G` that is given by an element of `autGroup G`. -/
def autGroup.restrict (α : autGroup G) : G ≃[orderedGroup] G where
  toFun g := ⟨α g, (mem_iff α).2 g.2⟩
  invFun g := ⟨α⁻¹ g, (mem_iff α⁻¹).2 g.2⟩
  left_inv g := Subtype.ext (inv_apply_apply α g)
  right_inv g := Subtype.ext (apply_inv_apply α g)
  map_fun' := by
    intro n f x
    rcases f with f | f
    · cases f
      · rw [funMap_zero, funMap_zero]
        exact Subtype.ext (map_zero α)
      · rw [funMap_neg, funMap_neg]
        exact Subtype.ext (map_neg α _)
      · rw [funMap_add, funMap_add]
        exact Subtype.ext (map_add α _ _)
    · exact isEmptyElim f
  map_rel' := by
    intro n r x
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      refine (relMap_leSymb _).trans (Iff.trans ?_ (relMap_leSymb x).symm)
      exact (strictMono α).le_iff_le

theorem autGroup.restrict_apply (α : autGroup G) (g : G) : ((restrict α g : G) : D) = α g := rfl

/-- Automorphisms preserve all formulas. -/
theorem autGroup.realize_iff (α : autGroup G) {ι : Type*} (φ : orderedGroup.Formula ι)
    (v : ι → G) : φ.Realize (fun i => restrict α (v i)) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (restrict α) φ

/-- The language of ordered groups is countable. -/
instance countable_symbols : Countable orderedGroup.Symbols := by
  have h₁ (n : ℕ) : Countable (orderedGroup.Functions n) := by
    have : Subsingleton (Language.group.Functions n) :=
      ⟨fun f f' => by cases f <;> cases f' <;> rfl⟩
    exact inferInstanceAs (Countable (Language.group.Functions n ⊕ Language.order.Functions n))
  have h₂ (n : ℕ) : Countable (orderedGroup.Relations n) := by
    have : Subsingleton (Language.order.Relations n) := ⟨fun r r' => by cases r; cases r'; rfl⟩
    exact inferInstanceAs (Countable (Language.group.Relations n ⊕ Language.order.Relations n))
  exact inferInstanceAs
    (Countable ((Σ n, orderedGroup.Functions n) ⊕ Σ n, orderedGroup.Relations n))

/-- A formula with parameters defines a definable set. -/
theorem isTypeDef_realize {ι : Type*} (φ : orderedGroup.Formula (ι ⊕ Unit)) (b : ι → G) :
    IsTypeDef {x : G | φ.Realize (Sum.elim b fun _ => x)} := by
  refine IsTypeDef.of_isDefinableSet (isDefinableSet_iff_definable₁.2 ?_)
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (Sum.map (fun i => ⟨b i, trivial⟩) fun _ => 0), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (funext fun x => by cases x <;> rfl))

namespace IsControlled

variable {A₀ A : Submodule ℚ D} {γ : D} {α₀ : autGroup G}

/-- **One prime factor.** Let `α` be an automorphism that agrees with `α₀` on `A`, and let `x` be
the class of an element of `ℚ γ`. If `α` fixes `l • x` for a prime number `l`, then there is an
automorphism that agrees with `α₀` on `A` and fixes `x`. -/
theorem exists_fix_class_of_prime (h : IsControlled G A₀ A γ α₀) (hG : IsMonster G)
    {α : autGroup G} (hα : ∀ a ∈ A, α a = α₀ a) {x : D ⧸ G} (hx : x ∈ modG G (ℚ ∙ γ)) {l : ℕ}
    (hl : l.Prime) (hαx : autGroup.quot α (l • x) = l • x) :
    ∃ β : autGroup G, (∀ a ∈ A, β a = α₀ a) ∧ autGroup.quot β x = x := by
  have := h.countable
  have := h.countable_left
  have hα₀ (a : D) (ha : a ∈ A₀) : α a = a := (hα a (h.le ha)).trans (h.apply_eq a ha)
  -- the group `Z` of the multiples of `l • x`, and the groups `Y₀ ≤ Y`
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = AddSubgroup.zmultiples (l • x) := ⟨_, rfl⟩
  have hlx : l • x ∈ Z := hZdef ▸ AddSubgroup.mem_zmultiples _
  have hZ : Z ≤ modG G (ℚ ∙ γ) := by
    rw [hZdef, AddSubgroup.zmultiples_le]
    exact nsmul_mem hx l
  have hαZ : ∀ w ∈ Z, autGroup.quot α w = w := by
    rw [hZdef]
    rintro _ ⟨k, rfl⟩
    change autGroup.quot α (k • l • x) = k • l • x
    rw [map_zsmul, hαx]
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, Y₀ = modG G A₀ ⊔ Z := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = modG G A ⊔ Z := ⟨_, rfl⟩
  have hle : Y₀ ≤ Y := by
    rw [hY₀, hY]
    exact sup_le_sup_right (modG_mono h.le) _
  have hZY₀ : Z ≤ Y₀ := hY₀ ▸ le_sup_right
  have hAY (a : D) (ha : a ∈ A) : (a : D ⧸ G) ∈ Y :=
    hY ▸ AddSubgroup.mem_sup_left (mk_mem_modG ha)
  have hαY {y : D ⧸ G} (hy : y ∈ Y₀) : autGroup.quot α y = y :=
    quot_eq_of_mem_sup hα₀ hαZ (hY₀ ▸ hy)
  -- the case that `x` is in `Y`
  by_cases hxY : x ∈ Y
  · obtain ⟨σ, -, h₂, h₃, -⟩ := h.exists_rel_mk hZ (zero_mem A₀) (hY ▸ hxY)
      (r := fun _ _ => True) (fun _ _ => .inl trivial) fun _ _ _ _ _ _ => trivial
    rw [autGroup.quot_eq_of_mem h₂ hx, ← hY₀] at h₃
    exact ⟨α, hα, hαY h₃⟩
  -- the largest convex subspace `C` such that `x` is not in `Y + (G + C) / G`
  have hloc := isLocal_mem_sup_modG hxY
  obtain ⟨C, hCdef⟩ : ∃ C, C = largest fun C : Submodule ℚ D => x ∈ Y ⊔ modG G C := ⟨_, rfl⟩
  have hC : IsConvex C := hCdef ▸ hloc.isConvex_largest
  have hxC : x ∉ Y ⊔ modG G C := hCdef ▸ hloc.not_largest
  have hCle {y : D ⧸ G} (hy : y ∈ Y) : C ≤ height G (x - y) := by
    refine le_height hC fun hxy => hxC ?_
    rw [← add_sub_cancel y x]
    exact add_mem (AddSubgroup.mem_sup_left hy) (AddSubgroup.mem_sup_right hxy)
  have hxy {y : D ⧸ G} (hy : y ∈ Y) : x - y ≠ 0 := fun h => hxY (sub_eq_zero.1 h ▸ hy)
  have hone {y : D ⧸ G} (hy : y ∈ Y) : ∃ y' ∈ Y₀, height G (x - y') ≤ height G (x - y) := by
    obtain ⟨σ, -, -, h₃, h₄⟩ := h.exists_rel_mk hZ (zero_mem A₀) (hY ▸ hy)
      (r := fun v v' => height G (x - v) ≤ height G (x - v'))
      (fun v v' => (isConvex_height _).total (isConvex_height _)) fun σ _ h₂ v v' hv => by
        have := (autGroup.height_quot_le_iff σ).2 hv
        rwa [map_sub, map_sub, autGroup.quot_eq_of_mem h₂ hx] at this
    exact ⟨_, hY₀ ▸ h₃, h₄⟩
  by_cases hL : ∃ y ∈ Y, height G (x - y) = C
  swap
  · -- first case: `C` is not the height of any `x - y`
    push Not at hL
    have hcount : Countable Y₀ := hY₀ ▸ countable_modG_sup A₀ hZ
    have hlt {y : D ⧸ G} (hy : y ∈ Y₀) : C < height G (x - y) :=
      lt_of_le_of_ne (hCle (hle hy)) (hL y (hle hy)).symm
    have hconv : IsConvex (⨅ y : Y₀, height G (x - y)) := .iInf fun _ => isConvex_height _
    have hCeq : C = ⨅ y : Y₀, height G (x - y) := by
      refine le_antisymm (le_iInf fun y => (hlt y.2).le) ?_
      by_contra hcon
      have h₂ := hloc.of_lt hconv (hCdef ▸ hC.lt_of_not_le hconv hcon)
      obtain ⟨y, hy, w, hw, hyw⟩ := AddSubgroup.mem_sup.1 h₂
      obtain ⟨y', hy', h₃⟩ := hone hy
      have hw' : x - y = w := by rw [← hyw, add_sub_cancel_left]
      have h₄ := (mem_modG_iff (hxy hy) hconv).1 (hw' ▸ hw)
      exact (h₃.trans_lt h₄).not_ge (iInf_le _ (⟨y', hy'⟩ : Y₀))
    have hex {y : D ⧸ G} (hy : y ∈ Y₀) : ∃ y' ∈ Y₀, height G (x - y') < height G (x - y) := by
      by_contra hcon
      push Not at hcon
      refine (hlt hy).not_ge ?_
      rw [hCeq]
      refine le_iInf fun y' => ?_
      by_contra h₁
      exact hcon y' y'.2 ((isConvex_height _).lt_of_not_le (isConvex_height _) h₁)
    have hstab {y : D ⧸ G} (hy : y ∈ Y₀) : α ∈ autGroup.stabilizer G (height G (x - y)) := by
      obtain ⟨y', hy', h₁⟩ := hex hy
      have h₂ : height G (y' - y) = height G (x - y) := by
        have : y' - y = (x - y) - (x - y') := by abel
        rw [this, height_sub_eq_of_lt h₁]
      rw [← h₂]
      exact autGroup.mem_stabilizer_height α (hαY (sub_mem hy' hy))
    have hCb : IsBasic G C := by
      rw [hCeq]
      exact isBasic_iInf fun y => hG.isBasic_height _
    have hαC : α ∈ autGroup.stabilizer G C := by
      rw [hCeq]
      exact autGroup.mem_stabilizer_iInf α fun y : Y₀ => hstab y.2
    have hd : autGroup.quot α x - x ∈ modG G C := by
      rw [hCeq]
      refine hG.mem_modG_iInf (fun y => hG.isBasic_height _) fun y => ?_
      obtain ⟨y', hy', h₁⟩ := hex y.2
      have h₂ := mem_modG_of_height_lt (isConvex_height (x - (y : D ⧸ G))) h₁
      have : autGroup.quot α x - x = autGroup.quot α (x - y') - (x - y') := by
        rw [map_sub, hαY hy']
        abel
      rw [this]
      exact sub_mem ((autGroup.quot_mem_modG_iff_of_mem α (hstab y.2)).2 h₂) h₂
    obtain ⟨β, hβ, -, hβx⟩ := hG.exists_fix_class (hG.isTall hCb) (hG.isTall hCb) le_rfl hαC hαC hAY
      (fun _ _ h => h) (fun _ _ h => h) hl (hle (hZY₀ hlx)) hαx hxC hd fun h => absurd h hxC
    exact ⟨β, fun a ha => (hβ a ha).trans (hα a ha), hβx⟩
  -- second case: `C` is the height of `z = x - y₀`
  obtain ⟨y₁, hy₁, hy₁C⟩ := hL
  obtain ⟨y₀, hy₀, h₁⟩ := hone hy₁
  obtain ⟨z, hzdef⟩ : ∃ z, z = x - y₀ := ⟨_, rfl⟩
  have hxz : x = z + y₀ := by rw [hzdef, sub_add_cancel]
  have hz : z ≠ 0 := hzdef ▸ hxy (hle hy₀)
  have hzC : height G z = C := hzdef ▸ le_antisymm (h₁.trans_eq hy₁C) (hCle (hle hy₀))
  suffices ∃ β : autGroup G, (∀ a ∈ A, β a = α a) ∧
      (∀ y ∈ Y, autGroup.quot β y = autGroup.quot α y) ∧ autGroup.quot β z = z by
    obtain ⟨β, hβ, hβY, hβz⟩ := this
    refine ⟨β, fun a ha => (hβ a ha).trans (hα a ha), ?_⟩
    rw [hxz, map_add, hβz, hβY _ (hle hy₀), hαY hy₀]
  have hlz : l • z ∈ Y₀ := by
    rw [hzdef, nsmul_sub]
    exact sub_mem (hZY₀ hlx) (nsmul_mem hy₀ l)
  have hzY : z ∉ Y ⊔ modG G C := fun h => hxC <| by
    rw [hxz]
    exact add_mem h (AddSubgroup.mem_sup_left (hle hy₀))
  -- `z` is fixed by all automorphisms that fix `γ` and `e`
  obtain ⟨_, hē, ζ, hζ, hy₀e⟩ := AddSubgroup.mem_sup.1 (hY₀ ▸ hy₀)
  obtain ⟨e, he, rfl⟩ := mem_modG.1 hē
  have hσz (σ : autGroup G) (hσe : σ e = e) (hσγ : σ γ = γ) : autGroup.quot σ z = z := by
    rw [hzdef, map_sub, autGroup.quot_eq_of_mem hσγ hx, ← hy₀e, map_add, autGroup.quot_mk, hσe,
      autGroup.quot_eq_of_mem hσγ (hZ hζ)]
  have hσC (σ : autGroup G) (hσe : σ e = e) (hσγ : σ γ = γ) : σ ∈ autGroup.stabilizer G C :=
    hzC ▸ autGroup.mem_stabilizer_height σ (hσz σ hσe hσγ)
  obtain ⟨C₁, C₂, hC₁, hC₂, hC₁C, hCC₂, hαC₁, hαC₂, hAC, hYC, -⟩ :=
    h.exists_spaces hG hZ hα₀ hαZ he hC hσC
      (C' := fun m => height G (autGroup.quot (α ^ m) z)) (fun m => hG.isBasic_height _)
      fun m v => by rw [autGroup.mem_height_iff, hzC]
  rw [← hY] at hYC
  by_cases hC₂C : C₂ = C
  swap
  · have hzC₂ : z ∈ modG G C₂ := mem_modG_of_height_lt hC₂.isConvex
      (hzC.trans_lt (lt_of_le_of_ne hCC₂ (Ne.symm hC₂C)))
    exact hG.exists_fix_class (hG.isTall hC₁) (hG.isTall hC₂) (hC₁C.trans hCC₂) hαC₁ hαC₂ hAY hAC
      hYC hl (hle hlz) (hαY hlz) (fun h => hzY (sup_le_sup_left (modG_mono hC₁C) _ h))
      (sub_mem ((autGroup.quot_mem_modG_iff_of_mem α hαC₂).2 hzC₂) hzC₂) fun _ => hzC₂
  rw [hC₂C] at hC₂ hαC₂
  by_cases hd : autGroup.quot α z - z ∈ modG G C
  · exact hG.exists_fix_class (hG.isTall hC₂) (hG.isTall hC₂) le_rfl hαC₂ hαC₂ hAY (fun _ _ h => h)
      (fun _ _ h => h) hl (hle hlz) (hαY hlz) hzY hd fun h => absurd h hzY
  -- now there is no convex subspace of the form `core v` that is equal to `C`
  have hlim : ∀ v : D, v ≠ 0 → core v ≠ height G z := by
    intro v hv hcore
    obtain ⟨u, hu, huz⟩ := mem_modG.1
      (mem_modG_of_height_lt (w := z) (isConvex_hull v) (hcore ▸ core_lt_hull hv))
    have h₂ := hG.sub_mem_height hv hcore (hzC.symm ▸ hαC₂) hu
    refine hd ?_
    rw [← huz, autGroup.quot_mk, ← hzC]
    exact mk_mem_modG h₂
  have hαz : α ∈ autGroup.stabilizer G (height G z) := hzC.symm ▸ hαC₂
  let F : Submodule ℚ D := A.map (α.1 : D →ₗ[ℚ] D)
  let Y' : AddSubgroup (D ⧸ G) := Y.map (autGroup.quot α).toAddMonoidHom
  have : Countable F := ((Set.to_countable (A : Set D)).image _).to_subtype
  have : Countable Y := hY ▸ countable_modG_sup A hZ
  have : Countable Y' := ((Set.to_countable (Y : Set (D ⧸ G))).image _).to_subtype
  have hαlz : l • autGroup.quot α z = l • z := by rw [← map_nsmul, hαY hlz]
  have hαA (a : D) (ha : a ∈ A) (ζ' : D ⧸ G) (hζ' : ζ' ∈ Z) :
      autGroup.quot α ((a : D ⧸ G) + ζ') = ((α₀ a : D) : D ⧸ G) + ζ' := by
    rw [map_add, autGroup.quot_mk, hα a ha, hαZ ζ' hζ']
  have hmove := hG.exists_move_class hz hlim (F := F) (Y := Y')
    (x₁ := autGroup.quot α z) (x₂ := z) (l := l) ?_ hl ?_ hαlz
    ((autGroup.height_quot_le_iff_of_mem hαz).2 le_rfl) le_rfl ?_ ?_ ?_
  · obtain ⟨η, hη, hηY, hηz⟩ := hmove
    refine ⟨η * α, fun a ha => ?_, fun y hy => ?_, ?_⟩
    · rw [autGroup.mul_apply]
      exact hη _ ⟨a, ha, rfl⟩
    · rw [autGroup.quot_mul]
      exact hηY _ ⟨y, hy, rfl⟩
    · rw [autGroup.quot_mul, hηz]
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, hAY a ha, rfl⟩
  · exact ⟨l • z, hle hlz, map_nsmul _ l z⟩
  · -- `α z` is not in `α Y + (G + C) / G`
    intro hmem
    obtain ⟨_, ⟨y, hy, rfl⟩, w, hw, hyw⟩ := AddSubgroup.mem_sup.1 hmem
    have h₂ : autGroup.quot α (z - y) ∈ modG G (height G z) := by
      rw [map_sub, ← hyw]
      simpa using hw
    have h₃ := (autGroup.quot_mem_modG_iff_of_mem α hαz).1 h₂
    refine hzY ?_
    rw [← add_sub_cancel y z, ← hzC]
    exact add_mem (AddSubgroup.mem_sup_left hy) (AddSubgroup.mem_sup_right h₃)
  · -- `z` is not in `α Y + (G + C) / G`
    intro hmem
    obtain ⟨_, ⟨y, hy, rfl⟩, w, hw, hyw⟩ := AddSubgroup.mem_sup.1 hmem
    obtain ⟨_, hā, ζ', hζ', rfl⟩ := AddSubgroup.mem_sup.1 (hY ▸ hy)
    obtain ⟨a, ha, rfl⟩ := mem_modG.1 hā
    obtain ⟨σ, h₂, h₃, -, -, h₄⟩ := h.exists_move e he a ha
    change autGroup.quot α ((a : D ⧸ G) + ζ') + w = z at hyw
    have h₅ := congrArg (autGroup.quot σ) hyw
    rw [hσz σ h₂ h₃, hαA a ha ζ' hζ', map_add, map_add, autGroup.quot_mk,
      autGroup.quot_eq_of_mem h₃ (hZ hζ')] at h₅
    refine hzY ?_
    rw [← h₅]
    refine add_mem (AddSubgroup.mem_sup_left (hle ?_)) (AddSubgroup.mem_sup_right ?_)
    · rw [hY₀]
      exact add_mem (AddSubgroup.mem_sup_left (mk_mem_modG h₄)) (AddSubgroup.mem_sup_right hζ')
    · exact (autGroup.quot_mem_modG_iff_of_mem σ (hσC σ h₂ h₃)).2 (hzC ▸ hw)
  · -- the classes `α y + k (α z)` and `α y + k z` have the same divisibility
    rintro _ ⟨y, hy, rfl⟩ - k n hn
    obtain ⟨_, hā, ζ', hζ', rfl⟩ := AddSubgroup.mem_sup.1 (hY ▸ hy)
    obtain ⟨a, ha, rfl⟩ := mem_modG.1 hā
    obtain ⟨c, hc, rfl⟩ := mem_modG.1 (hZ hζ')
    obtain ⟨c₁, hc₁, hc₁x⟩ := mem_modG.1 hx
    obtain ⟨c₂, hc₂, hc₂ζ⟩ := mem_modG.1 (hZ hζ)
    have hz' : ((c₁ - (e + c₂) : D) : D ⧸ G) = z := by
      rw [hzdef, ← hy₀e, ← hc₁x, ← hc₂ζ]
      rfl
    have hz₁ : c₁ - (e + c₂) ∈ A₀ ⊔ ℚ ∙ γ :=
      sub_mem (Submodule.mem_sup_right hc₁)
        (add_mem (Submodule.mem_sup_left he) (Submodule.mem_sup_right hc₂))
    have key := h.isMultiple_iff (c + k • (c₁ - (e + c₂)))
      (add_mem (Submodule.mem_sup_right hc) (zsmul_mem hz₁ k)) _ hz₁ a ha n hn
    have h₂ (b : D) : ((c + k • (c₁ - (e + c₂)) + b : D) : D ⧸ G) =
        ((b : D ⧸ G) + (c : D ⧸ G)) + k • z := by
      rw [← hz']
      change _ = ((b + c + k • (c₁ - (e + c₂)) : D) : D ⧸ G)
      congr 1
      abel
    rw [h₂, h₂] at key
    simp only [hz'] at key
    change IsMultiple _ _ n (autGroup.quot α ((a : D ⧸ G) + (c : D ⧸ G)) + k • autGroup.quot α z) ↔
      IsMultiple _ _ n (autGroup.quot α ((a : D ⧸ G) + (c : D ⧸ G)) + k • z)
    rw [hαA a ha _ hζ', ← key, ← map_zsmul, ← hαA a ha _ hζ', ← map_add]
    exact autGroup.isMultiple_quot_iff hαz

/-- For every natural number `n ≠ 0` there is an automorphism that agrees with `α₀` on `A` and fixes
the class of `γ / n`. -/
theorem exists_fix_class_nat (h : IsControlled G A₀ A γ α₀) (hG : IsMonster G) {n : ℕ}
    (hn : n ≠ 0) : ∃ α : autGroup G, (∀ a ∈ A, α a = α₀ a) ∧
      autGroup.quot α (((n : ℚ)⁻¹ • γ : D) : D ⧸ G) = (((n : ℚ)⁻¹ • γ : D) : D ⧸ G) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one =>
    have : (((1 : ℕ) : ℚ)⁻¹ • γ : D) = γ := by simp
    rw [this, (QuotientAddGroup.eq_zero_iff γ).2 h.mem]
    exact ⟨α₀, fun _ _ => rfl, map_zero _⟩
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := right_ne_zero_of_mul hn
    obtain ⟨α, hα, hαx⟩ := ih ha
    have h₁ : p • ((((p * a : ℕ) : ℚ)⁻¹ • γ : D) : D ⧸ G) = (((a : ℚ)⁻¹ • γ : D) : D ⧸ G) := by
      rw [← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      congr 2
      have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      have : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ha
      push_cast
      field_simp
    refine h.exists_fix_class_of_prime hG hα
      (mk_mem_modG (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self γ))) hp ?_
    rw [h₁, hαx]

/-- **All classes of multiples of `γ`.** There is an automorphism that agrees with `α₀` on `A` and
fixes the classes of all elements of `ℚ γ`. -/
theorem exists_fix_classes (h : IsControlled G A₀ A γ α₀) (hG : IsMonster G) :
    ∃ α : autGroup G, (∀ a ∈ A, α a = α₀ a) ∧ ∀ w ∈ modG G (ℚ ∙ γ), autGroup.quot α w = w := by
  classical
  have := h.countable
  let ι := {a : G // (a : D) ∈ A}
  have : Countable ι := Function.Injective.countable (f := fun a : ι => (⟨a.1, a.2⟩ : A))
    fun a a' haa' => Subtype.ext (Subtype.ext (Subtype.mk.inj haa'))
  let γ' : G := ⟨γ, h.mem⟩
  let a₁ : ι ⊕ Unit → G := Sum.elim (fun a => a.1) fun _ => γ'
  let b : ι → G := fun a => autGroup.restrict α₀ a.1
  -- we look for the image `x` of `γ`
  let P : orderedGroup.Formula (ι ⊕ Unit) ⊕ ℕ → Set G := Sum.elim
    (fun φ => {x | φ.Realize a₁ → φ.Realize (Sum.elim b fun _ => x)})
    fun n => {x | ∃ t : G, x - γ' = (n + 1) • t}
  obtain ⟨x, hx⟩ : ∃ x, ∀ i, x ∈ P i := by
    refine exists_forall_mem_of_isTypeDef hG.isMonster ?_ fun t => ?_
    · rintro (φ | n)
      · by_cases hφ : φ.Realize a₁
        · have : P (.inl φ) = {x : G | φ.Realize (Sum.elim b fun _ => x)} := by
            ext x
            exact ⟨fun h => h hφ, fun h _ => h⟩
          rw [this]
          exact isTypeDef_realize φ b
        · have : P (.inl φ) = {x : G | True} := by
            ext x
            exact ⟨fun _ => trivial, fun _ h => absurd h hφ⟩
          rw [this]
          exact IsTypeDef.of_definableMap (P := fun _ : G => True) (by fun_prop)
      · exact IsTypeDef.of_definableMap (P := fun x : G => ∃ t : G, x - γ' = (n + 1) • t)
          (by fun_prop)
    · -- finitely many conditions are satisfied by the image of `γ` under an automorphism
      let N : ℕ := ∏ i ∈ t, Sum.elim (fun _ => 1) (fun n => n + 1) i
      have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
        rcases i with φ | n
        · exact one_ne_zero
        · exact Nat.succ_ne_zero n
      obtain ⟨α, hα, hαγ⟩ := h.exists_fix_class_nat hG hN
      refine ⟨autGroup.restrict α γ', fun i hi => ?_⟩
      rcases i with φ | n
      · intro hφ
        refine (iff_of_eq (congrArg φ.Realize (funext fun i => ?_))).1
          ((autGroup.realize_iff α φ a₁).2 hφ)
        rcases i with a | u
        · exact Subtype.ext (hα _ a.2)
        · rfl
      · obtain ⟨m, hm⟩ : n + 1 ∣ N := Finset.dvd_prod_of_mem
          (Sum.elim (fun _ => 1) fun n => n + 1 : orderedGroup.Formula (ι ⊕ Unit) ⊕ ℕ → ℕ) hi
        rw [autGroup.quot_mk, QuotientAddGroup.eq_iff_sub_mem] at hαγ
        refine ⟨m • ⟨_, hαγ⟩, Subtype.ext ?_⟩
        change α γ - γ = (n + 1) • m • (α ((N : ℚ)⁻¹ • γ) - (N : ℚ)⁻¹ • γ)
        have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
        rw [smul_smul, ← hm, map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          mul_inv_cancel₀ hN', one_smul]
  -- the map `γ ↦ x` preserves the type over `A`
  obtain ⟨α, hα⟩ := hG.exists_aut (a := a₁) (b := Sum.elim b fun _ => x) fun φ => by
    refine ⟨hx (.inl φ), fun h₁ => ?_⟩
    by_contra h₂
    exact hx (.inl φ.not) h₂ h₁
  have hαγ : α γ = x := hα (.inr ())
  refine ⟨α, fun a ha => ?_, fun w hw => ?_⟩
  · obtain ⟨m, hm, hma⟩ := hG.exists_nsmul_mem a
    have h₁ : α (m • a) = α₀ (m • a) := hα (.inl ⟨⟨m • a, hma⟩, nsmul_mem ha m⟩)
    rw [map_nsmul, map_nsmul] at h₁
    exact nsmul_right_injective hm h₁
  · obtain ⟨c, hc, rfl⟩ := mem_modG.1 hw
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨t, ht⟩ := hx (.inr (q.den - 1))
    rw [Nat.sub_add_cancel q.den_pos] at ht
    have ht' : α γ - γ = q.den • (t : D) := by
      rw [hαγ]
      exact congrArg Subtype.val ht
    rw [autGroup.quot_mk, QuotientAddGroup.eq_iff_sub_mem, map_smul, ← smul_sub, ht',
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.mul_den_eq_num, Int.cast_smul_eq_zsmul]
    exact zsmul_mem t.2 _

end IsControlled

end OAG
