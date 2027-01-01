module

public import Formalized.Common.OAG.Extension
public import Formalized.Common.OAG.Heights
public import Formalized.Common.OAG.Saturation
import Mathlib.Tactic

/-!
# The classes of a given height

Let `G` be a saturated ordered abelian group with divisible hull `D`, and let `C` be the height of
some class `z` in `D ⧸ G`. The classes of height at most `C` form a subgroup `OAG.heightLE G C` of
`D ⧸ G`, which contains the subgroup `OAG.modG G C = (G + C) / G` of all classes that are `0` or
have a smaller height. The quotient of these two groups is the analogue of a residue field.

* `OAG.IsMonster.divisibilitySaturated`: this quotient has the weak saturation property that is
  needed for the extension of isomorphisms that preserve divisibility.
* `OAG.exists_extension_subquotient`: the extension theorem, formulated for homomorphisms of the
  whole group instead of the quotient.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language TauCeti

namespace OAG

/-! ### Divisibility in a subquotient -/

section Subquotient

variable {W : Type*} [AddCommGroup W] {P E : AddSubgroup W}

variable (P E) in
/-- The element `w` is congruent modulo `E` to the multiple `n • y` of some element `y` of `P`. -/
def IsMultiple (n : ℕ) (w : W) : Prop := ∃ y ∈ P, w - n • y ∈ E

theorem mk_mem_multiples_iff {w : P} {n : ℕ} :
    (w : P ⧸ E.addSubgroupOf P) ∈ multiples _ n ↔ IsMultiple P E n w := by
  have key (y : P) : n • (y : P ⧸ E.addSubgroupOf P) = w ↔ (w : W) - n • (y : W) ∈ E := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf,
      neg_add_eq_sub]
    simp
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨y, y.2, (key y).1 hy⟩
  · rintro ⟨y, hyP, hy⟩
    exact ⟨((⟨y, hyP⟩ : P) : P ⧸ E.addSubgroupOf P), (key ⟨y, hyP⟩).2 hy⟩

/-- Let `P / E` be a torsion group with the property `DivisibilitySaturated`, where `E` is
divisible. Let `g` be a homomorphism that is the identity on `Y ∩ E` and that induces an injective
map from `Y ∩ P` to `P / E` that preserves divisibility. If `Y` and `Y'` are countable, then there
is a homomorphism `h` that agrees with `g` on `Y ∩ P`, is the identity on `E`, and has the same
property for `Y'`. -/
theorem exists_extension_subquotient (hW : IsDivisible (⊤ : AddSubgroup W)) (hE : IsDivisible E)
    (hEP : E ≤ P) (hsat : DivisibilitySaturated (P ⧸ E.addSubgroupOf P))
    (htor : ∀ w : W, ∃ n : ℕ, n ≠ 0 ∧ n • w = 0) {Y Y' : AddSubgroup W} [Countable Y] [Countable Y']
    (g : W →+ W) (hgE : ∀ w ∈ Y, w ∈ E → g w = w) (hgP : ∀ w ∈ Y, w ∈ P → g w ∈ P)
    (hg : ∀ w ∈ Y, w ∈ P → ∀ n, IsMultiple P E n w ↔ IsMultiple P E n (g w)) :
    ∃ h : W →+ W, (∀ w ∈ Y, w ∈ P → h w = g w) ∧ (∀ w ∈ E, h w = w) ∧
      (∀ w ∈ Y', w ∈ P → h w ∈ P) ∧
      ∀ w ∈ Y', w ∈ P → ∀ n, IsMultiple P E n w ↔ IsMultiple P E n (h w) := by
  let mk : P →+ P ⧸ E.addSubgroupOf P := QuotientAddGroup.mk' _
  have hmk (w : P) : mk w = 0 ↔ (w : W) ∈ E :=
    (QuotientAddGroup.eq_zero_iff w).trans AddSubgroup.mem_addSubgroupOf
  -- the graph of the map that is induced by `g`, and its extension
  let γ : ↥(Y ⊓ P) →+ (P ⧸ E.addSubgroupOf P) × (P ⧸ E.addSubgroupOf P) :=
    (mk.comp (AddSubgroup.inclusion inf_le_right)).prod
      (mk.comp ((g.comp (Y ⊓ P).subtype).codRestrict P fun w => hgP w w.2.1 w.2.2))
  have : Countable ↥(Y ⊓ P) := (AddSubgroup.inclusion_injective inf_le_left).countable
  have : Countable ↥(Y' ⊓ P) := (AddSubgroup.inclusion_injective inf_le_left).countable
  have : Countable γ.range := (Set.countable_range γ).to_subtype
  have hγ : PreservesDivisibility γ.range := by
    rintro _ ⟨w, rfl⟩ n
    have h₁ := mk_mem_multiples_iff (E := E) (w := ⟨w, w.2.2⟩) (n := n)
    have h₂ := mk_mem_multiples_iff (E := E) (w := ⟨g w, hgP w w.2.1 w.2.2⟩) (n := n)
    exact h₁.trans ((hg w w.2.1 w.2.2 n).trans h₂.symm)
  obtain ⟨Γ, hγΓ, -, hΓ, hX⟩ := hγ.exists_extension hsat (fun x => by
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨n, hn, hnw⟩ := htor w
      refine ⟨n, hn, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, show n • w = 0 from Subtype.ext hnw,
        QuotientAddGroup.mk_zero])
    (Set.countable_range fun w : ↥(Y' ⊓ P) => mk ⟨w, w.2.2⟩)
  -- a projection to `E`
  obtain ⟨π, hπE, hπ⟩ := exists_extension hE E.subtype E.subtype (fun a => a.2) fun _ ha => ha
  replace hπ (e : W) (he : e ∈ E) : π e = e := hπ ⟨e, he⟩
  -- the component of `h` in `E`
  obtain ⟨k, hkE, hk₁, hk₂⟩ := exists_common_extension hE (X₁ := Y ⊓ P) (X₂ := E) (π.comp g)
    (AddMonoidHom.id W) (fun w hw hwE => by
      change π (g w) = w
      rw [hgE w hw.1 hwE, hπ w hwE]) (fun w _ => hπE _) fun w hw => hw
  -- the component of `h` in the kernel of the projection
  let B : AddSubgroup (P × P) := Γ.comap (mk.prodMap mk) ⊓
    (π.comp (P.subtype.comp (AddMonoidHom.snd P P))).ker
  obtain ⟨s, -, hs⟩ := exists_extension hW
    (P.subtype.comp ((AddMonoidHom.fst P P).comp B.subtype))
    (P.subtype.comp ((AddMonoidHom.snd P P).comp B.subtype)) (fun _ => trivial) (by
      rintro ⟨⟨w, w'⟩, hw, hw'⟩ h0
      have h0' : w = 0 := Subtype.ext h0
      have h₁ : mk w' = 0 := (hΓ.fst_eq_zero_iff hw).1 (by simp [h0'])
      have h₂ : π w' = 0 := hw'
      change (w' : W) = 0
      rw [← hπ w' ((hmk w').1 h₁), h₂])
  replace hs (w w' : P) (h : (mk w, mk w') ∈ Γ) : s w = w' - π w' := by
    have hπP : π w' ∈ P := hEP (hπE _)
    refine hs ⟨(w, w' - ⟨π w', hπP⟩), ?_, ?_⟩
    · have h₀ : mk ⟨π w', hπP⟩ = 0 := (hmk _).2 (hπE _)
      have : mk (w' - ⟨π w', hπP⟩) = mk w' := by rw [map_sub, h₀, sub_zero]
      change (mk w, mk (w' - ⟨π w', hπP⟩)) ∈ Γ
      rwa [this]
    · change π (w' - π w') = 0
      rw [map_sub, hπ _ (hπE _), sub_self]
  have hsP (w : W) (hw : w ∈ Y') (hwP : w ∈ P) :
      ∃ w' : P, (mk ⟨w, hwP⟩, mk w') ∈ Γ ∧ (s + k) w = w' - π w' + k w := by
    obtain ⟨x', hx'⟩ := hX _ ⟨⟨w, hw, hwP⟩, rfl⟩
    obtain ⟨w', rfl⟩ := QuotientAddGroup.mk_surjective x'
    exact ⟨w', hx', by rw [AddMonoidHom.add_apply, hs ⟨w, hwP⟩ w' hx']⟩
  refine ⟨s + k, fun w hw hwP => ?_, fun w hw => ?_, fun w hw hwP => ?_, fun w hw hwP n => ?_⟩
  · have := hs ⟨w, hwP⟩ ⟨g w, hgP w hw hwP⟩ (hγΓ ⟨⟨w, hw, hwP⟩, rfl⟩)
    have h' : k w = π (g w) := hk₁ w ⟨hw, hwP⟩
    rw [AddMonoidHom.add_apply, this, h', sub_add_cancel]
  · have := hs ⟨w, hEP hw⟩ 0 (by
      rw [(hmk _).2 hw, map_zero]
      exact zero_mem Γ)
    have h' : k w = w := hk₂ w hw
    rw [AddMonoidHom.add_apply, this, h']
    simp
  · obtain ⟨w', -, h⟩ := hsP w hw hwP
    rw [h]
    exact add_mem (sub_mem w'.2 (hEP (hπE _))) (hEP (hkE _))
  · obtain ⟨w', hw', h⟩ := hsP w hw hwP
    have hcong (y : W) : (s + k) w - n • y ∈ E ↔ (w' : W) - n • y ∈ E := by
      have : (s + k) w - n • y = (w' - n • y) + (k w - π w') := by
        rw [h]
        abel
      rw [this, add_mem_cancel_right (sub_mem (hkE _) (hπE _))]
    rw [show IsMultiple P E n w ↔ IsMultiple P E n w' from
      mk_mem_multiples_iff.symm.trans ((hΓ _ hw' n).trans mk_mem_multiples_iff)]
    simp only [IsMultiple, hcong]

end Subquotient

universe u

variable {D : Type u} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D] {G : AddSubgroup D}

/-! ### The classes of height at most `C` -/

variable (G) in
/-- The group of all classes of height at most `C`. -/
def heightLE (C : Submodule ℚ D) (hC : IsConvex C) : AddSubgroup (D ⧸ G) where
  carrier := {w | height G w ≤ C}
  zero_mem' := by simp
  add_mem' := height_add_le hC
  neg_mem' {w} h := by simpa [height_neg] using h

section heightLE

variable {C : Submodule ℚ D} {hC : IsConvex C}

theorem mem_heightLE {w : D ⧸ G} : w ∈ heightLE G C hC ↔ height G w ≤ C := Iff.rfl

theorem modG_le_heightLE : modG G C ≤ heightLE G C hC := fun w hw => by
  by_cases h0 : w = 0
  · rw [h0]
    exact zero_mem _
  · exact ((mem_modG_iff h0 hC).1 hw).le

theorem heightLE_le_modG {C' : Submodule ℚ D} (hC' : IsConvex C') (h : C < C') :
    heightLE G C hC ≤ modG G C' := fun _ hw => mem_modG_of_height_lt hC' (hw.trans_lt h)

end heightLE

namespace IsMonster

variable (hG : IsMonster G)
include hG

theorem exists_nsmul_eq_zero (w : D ⧸ G) : ∃ n : ℕ, n ≠ 0 ∧ n • w = 0 := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨n, hn, hnv⟩ := hG.exists_nsmul_mem v
  exact ⟨n, hn, by rw [← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hnv]⟩

attribute [local instance] addStructure

section definable

variable {X : Type*} [DefinableSpace orderedGroup G X] {f c : X → G}

theorem definableMap_mk_mem_modG_hull (hf : orderedGroup.DefinableMap G f)
    (hc : orderedGroup.DefinableMap G c) (v : D) {m : ℕ} (hm : m ≠ 0) :
    orderedGroup.DefinableMap G fun x =>
      (((m : ℚ)⁻¹ • (v + (f x : D)) : D) : D ⧸ G) ∈ modG G (hull (c x : D)) := by
  obtain ⟨n, hn, hnv⟩ := hG.exists_nsmul_mem v
  have key (x : X) : (((m : ℚ)⁻¹ • (v + (f x : D)) : D) : D ⧸ G) ∈ modG G (hull (c x : D)) ↔
      ∃ t : G, |⟨n • v, hnv⟩ + n • f x + (m * n) • t| ≤ (m * n) • |c x| := by
    have h₁ : (m : ℚ)⁻¹ • (v + (f x : D)) =
        ((m * n : ℕ) : ℚ)⁻¹ • ((⟨n • v, hnv⟩ + n • f x : G) : D) := by
      have : ((⟨n • v, hnv⟩ + n • f x : G) : D) = (n : ℚ) • (v + (f x : D)) := by
        rw [Nat.cast_smul_eq_nsmul, smul_add]
        rfl
      rw [this, smul_smul, Nat.cast_mul, mul_inv, mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), mul_one]
    rw [h₁, mk_mem_modG_hull_iff (c x).2 (mul_ne_zero hm hn)]
    constructor
    · rintro ⟨t, ht, h⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      rw [← Subtype.coe_le_coe, coe_abs]
      simpa [coe_abs] using h
    · rintro ⟨t, h⟩
      refine ⟨t, t.2, ?_⟩
      rw [← Subtype.coe_le_coe, coe_abs] at h
      simpa [coe_abs] using h
  simp only [key]
  fun_prop

/-- For a fixed class `z` it is a definable condition that a class belongs to `(G + C) / G`, where
`C` is the height of `z`. -/
theorem definableMap_mk_mem_modG_height (hf : orderedGroup.DefinableMap G f) (z : D ⧸ G) (v : D)
    {m : ℕ} (hm : m ≠ 0) :
    orderedGroup.DefinableMap G fun x =>
      (((m : ℚ)⁻¹ • (v + (f x : D)) : D) : D ⧸ G) ∈ modG G (height G z) := by
  have key (w : D ⧸ G) : w ∈ modG G (height G z) ↔
      ∃ c : G, (c : D) ∈ height G z ∧ w ∈ modG G (hull (c : D)) := by
    constructor
    · intro hw
      obtain ⟨u, hu, rfl⟩ := mem_modG.1 hw
      obtain ⟨n, hn, hnu⟩ := hG.exists_nsmul_mem u
      refine ⟨⟨n • u, hnu⟩, nsmul_mem hu n, mk_mem_modG ⟨1, ?_⟩⟩
      rw [one_smul, abs_nsmul]
      exact le_self_nsmul (abs_nonneg u) hn
    · rintro ⟨c, hc, hw⟩
      exact modG_mono ((isConvex_height z).hull_le_iff.2 hc) hw
  simp only [key]
  have h₁ := hG.definableMap_mem_height z
  have h₂ := hG.definableMap_mk_mem_modG_hull (X := X × G) (f := fun p => f p.1)
    (c := fun p => p.2) (by fun_prop) (by fun_prop) v hm
  exact .exists_elem (.and (h₁.comp .snd) h₂)

/-- For a fixed class `z` it is a definable condition that the height of a class is not larger than
the height of `z`. -/
theorem definableMap_height_mk_le (hf : orderedGroup.DefinableMap G f) (z : D ⧸ G) (v : D)
    {m : ℕ} (hm : m ≠ 0) :
    orderedGroup.DefinableMap G fun x =>
      height G (((m : ℚ)⁻¹ • (v + (f x : D)) : D) : D ⧸ G) ≤ height G z := by
  have key (w : D ⧸ G) : height G w ≤ height G z ↔
      ∀ c : G, (c : D) ∉ height G z → w ∈ modG G (hull (c : D)) := by
    constructor
    · intro hw c hc
      refine mem_modG_of_height_lt (isConvex_hull _) (hw.trans_lt ?_)
      exact (isConvex_height z).lt_of_not_le (isConvex_hull _) fun h => hc (h (self_mem_hull _))
    · intro h
      by_contra hn
      have hlt := (isConvex_height z).lt_of_not_le (isConvex_height w) hn
      obtain ⟨c, hcG, hcw, hcz⟩ := exists_mem_of_lt hG.exists_nsmul_mem hlt
      have hw : w ≠ 0 := by
        rintro rfl
        exact hn (by simp)
      exact (mem_height hw).1 hcw (h ⟨c, hcG⟩ hcz)
  simp only [key]
  have h₁ := hG.definableMap_mem_height z
  have h₂ := hG.definableMap_mk_mem_modG_hull (X := X × G) (f := fun p => f p.1)
    (c := fun p => p.2) (by fun_prop) (by fun_prop) v hm
  exact .forall_elem (.imp (h₁.comp .snd).not h₂)

/-- Divisibility in the quotient of the classes of height at most `C` is definable, if `C` is the
height of some class. -/
theorem definableMap_isMultiple (hf : orderedGroup.DefinableMap G f) (z : D ⧸ G) (v : D) {m : ℕ}
    (hm : m ≠ 0) (n : ℕ) :
    orderedGroup.DefinableMap G fun x =>
      IsMultiple (heightLE G _ (isConvex_height z)) (modG G (height G z)) n
        (((m : ℚ)⁻¹ • (v + (f x : D)) : D) : D ⧸ G) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have key (w : D ⧸ G) : IsMultiple (heightLE G _ (isConvex_height z)) (modG G (height G z)) 0 w ↔
        w ∈ modG G (height G z) := by
      simp only [IsMultiple, zero_smul, sub_zero]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, zero_mem _, h⟩⟩
    simp only [key]
    exact hG.definableMap_mk_mem_modG_height hf z v hm
  · have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have key (x : X) : IsMultiple (heightLE G _ (isConvex_height z)) (modG G (height G z)) n
        (((m : ℚ)⁻¹ • (v + (f x : D)) : D) : D ⧸ G) ↔
        ∃ t : G, height G ((((m * n : ℕ) : ℚ)⁻¹ • (v + ((f x + m • t : G) : D)) : D) : D ⧸ G) ≤
          height G z := by
      have h₁ (t : G) : ((m * n : ℕ) : ℚ)⁻¹ • (v + ((f x + m • t : G) : D)) =
          (n : ℚ)⁻¹ • ((m : ℚ)⁻¹ • (v + (f x : D)) + t) := by
        have h₂ : ((f x + m • t : G) : D) = f x + (m : ℚ) • (t : D) := by
          rw [Nat.cast_smul_eq_nsmul]
          rfl
        rw [h₂, ← add_assoc, smul_add _ (v + (f x : D)), smul_add (n : ℚ)⁻¹, smul_smul, smul_smul,
          Nat.cast_mul, mul_inv, mul_comm (m : ℚ)⁻¹, mul_assoc, inv_mul_cancel₀ hm', mul_one]
      constructor
      · rintro ⟨y, hy, hyC⟩
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
        obtain ⟨c, hc, hcu⟩ := mem_modG.1 hyC
        have hmem : (m : ℚ)⁻¹ • (v + (f x : D)) - n • u - c ∈ G := by
          rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hcu,
            QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, sub_self]
        refine ⟨-⟨_, hmem⟩, ?_⟩
        have h₃ : (n : ℚ)⁻¹ • ((m : ℚ)⁻¹ • (v + (f x : D)) + ((-⟨_, hmem⟩ : G) : D)) =
            u + (n : ℚ)⁻¹ • c := by
          have : (m : ℚ)⁻¹ • (v + (f x : D)) + ((-⟨_, hmem⟩ : G) : D) = (n : ℚ) • u + c := by
            rw [Nat.cast_smul_eq_nsmul]
            change _ + -((m : ℚ)⁻¹ • (v + (f x : D)) - n • u - c) = _
            abel
          rw [this, smul_add, smul_smul, inv_mul_cancel₀ hn', one_smul]
        have h₄ : (((n : ℚ)⁻¹ • c : D) : D ⧸ G) ∈ heightLE G _ (isConvex_height z) :=
          modG_le_heightLE (mk_mem_modG (Submodule.smul_mem _ _ hc))
        rw [h₁, h₃, QuotientAddGroup.mk_add]
        exact (heightLE G _ (isConvex_height z)).add_mem hy h₄
      · rintro ⟨t, ht⟩
        rw [h₁] at ht
        refine ⟨_, ht, ?_⟩
        rw [← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          mul_inv_cancel₀ hn', one_smul, QuotientAddGroup.mk_add,
          (QuotientAddGroup.eq_zero_iff _).2 t.2, add_zero, sub_self]
        exact zero_mem _
    simp only [key]
    exact .exists_elem (hG.definableMap_height_mk_le (X := X × G) (f := fun p => f p.1 + m • p.2)
      (by fun_prop) z v (mul_ne_zero hm hn))

end definable

/-- The group of the classes of height at most `C`, modulo the classes of smaller height, has the
property `DivisibilitySaturated`, if `C` is the height of some class. -/
theorem divisibilitySaturated (z : D ⧸ G) :
    DivisibilitySaturated (heightLE G _ (isConvex_height z) ⧸
      (modG G (height G z)).addSubgroupOf (heightLE G _ (isConvex_height z))) := by
  set P := heightLE G _ (isConvex_height z) with hP
  set E := modG G (height G z) with hE
  intro m hm r S hS hbasic hfin
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨⟨r, hr⟩, rfl⟩ := QuotientAddGroup.mk_surjective r
  obtain ⟨v₀, rfl⟩ := QuotientAddGroup.mk_surjective r
  -- the solutions of `m • x = r` are the classes of `m⁻¹ • (v₀ + g)`, `g ∈ G`
  let cl (g : G) : D ⧸ G := ((m : ℚ)⁻¹ • (v₀ + (g : D)) : D)
  have hcl (g : G) : m • cl g = (v₀ : D ⧸ G) := by
    rw [← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hm',
      one_smul, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 g.2, add_zero]
  have hsol (x : P) (hx : m • (x : P ⧸ E.addSubgroupOf P) =
      ((⟨(v₀ : D ⧸ G), hr⟩ : P) : P ⧸ E.addSubgroupOf P)) :
      ∃ (g : G) (h : cl g ∈ P), ((⟨cl g, h⟩ : P) : P ⧸ E.addSubgroupOf P) = x := by
    obtain ⟨x, hxP⟩ := x
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨c, hc, hcu⟩ := mem_modG.1 hx
    have hcu' : (c : D ⧸ G) = -(m • (u : D ⧸ G)) + v₀ := hcu
    have hmem : m • u + c - v₀ ∈ G := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, hcu',
        QuotientAddGroup.mk_nsmul]
      abel
    have h₁ : cl ⟨_, hmem⟩ = (u : D ⧸ G) + (((m : ℚ)⁻¹ • c : D) : D ⧸ G) := by
      change (((m : ℚ)⁻¹ • (v₀ + (m • u + c - v₀)) : D) : D ⧸ G) = _
      rw [add_sub_cancel, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hm',
        one_smul, QuotientAddGroup.mk_add]
    have h₂ : (((m : ℚ)⁻¹ • c : D) : D ⧸ G) ∈ E := mk_mem_modG (Submodule.smul_mem _ _ hc)
    have h₃ : cl ⟨_, hmem⟩ ∈ P := by
      rw [h₁]
      exact add_mem hxP (modG_le_heightLE h₂)
    refine ⟨_, h₃, ?_⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    change -cl ⟨_, hmem⟩ + (u : D ⧸ G) ∈ E
    rw [h₁]
    simpa using neg_mem h₂
  -- the conditions are definable
  let T (s : Set (P ⧸ E.addSubgroupOf P)) : Set G :=
    {g | ∃ h : cl g ∈ P, ((⟨cl g, h⟩ : P) : P ⧸ E.addSubgroupOf P) ∈ s}
  have hTP : orderedGroup.DefinableMap G fun g : G => cl g ∈ P :=
    hG.definableMap_height_mk_le (f := fun g : G => g) (by fun_prop) z v₀ hm.ne'
  have hT (s) (hs : IsBasicCondition s) : orderedGroup.DefinableMap G fun g : G => g ∈ T s := by
    have hmul (n : ℕ) (s : P ⧸ E.addSubgroupOf P) : ∃ Q : G → Prop, orderedGroup.DefinableMap G Q ∧
        ∀ (g : G) (h : cl g ∈ P),
          ((⟨cl g, h⟩ : P) : P ⧸ E.addSubgroupOf P) - s ∈ multiples _ n ↔ Q g := by
      obtain ⟨⟨s, hsP⟩, rfl⟩ := QuotientAddGroup.mk_surjective s
      obtain ⟨v', rfl⟩ := QuotientAddGroup.mk_surjective s
      refine ⟨_, hG.definableMap_isMultiple (f := fun g : G => g) (by fun_prop) z
        (v₀ - (m : ℚ) • v') hm.ne' n, fun g h => ?_⟩
      rw [← QuotientAddGroup.mk_sub, mk_mem_multiples_iff]
      have : (((⟨cl g, h⟩ - ⟨(v' : D ⧸ G), hsP⟩ : P)) : D ⧸ G) =
          (((m : ℚ)⁻¹ • (v₀ - (m : ℚ) • v' + (g : D)) : D) : D ⧸ G) := by
        have h₁ : (m : ℚ)⁻¹ • (v₀ - (m : ℚ) • v' + (g : D)) = (m : ℚ)⁻¹ • (v₀ + (g : D)) - v' := by
          rw [sub_add_eq_add_sub, smul_sub, smul_smul, inv_mul_cancel₀ hm', one_smul]
        rw [h₁, QuotientAddGroup.mk_sub]
        rfl
      rw [this]
    cases hs with
    | ne s =>
      obtain ⟨Q, hQ, hQ'⟩ := hmul 0 s
      have (g : G) : g ∈ T {x | x ≠ s} ↔ cl g ∈ P ∧ ¬ Q g := by
        change (∃ h : cl g ∈ P, _) ↔ _
        rw [exists_prop_congr (q' := fun _ => ¬ Q g) (p' := cl g ∈ P) (fun h => by
          rw [← hQ' g h, mem_multiples_zero, sub_eq_zero]; rfl) Iff.rfl]
        simp
      simp only [this]
      exact hTP.and hQ.not
    | mem n s =>
      obtain ⟨Q, hQ, hQ'⟩ := hmul n s
      have (g : G) : g ∈ T {x | x - s ∈ multiples _ n} ↔ cl g ∈ P ∧ Q g := by
        change (∃ h : cl g ∈ P, _) ↔ _
        rw [exists_prop_congr (q' := fun _ => Q g) (p' := cl g ∈ P) (fun h => by
          rw [← hQ' g h]; rfl) Iff.rfl]
        simp
      simp only [this]
      exact hTP.and hQ
    | notMem n s =>
      obtain ⟨Q, hQ, hQ'⟩ := hmul n s
      have (g : G) : g ∈ T {x | x - s ∉ multiples _ n} ↔ cl g ∈ P ∧ ¬ Q g := by
        change (∃ h : cl g ∈ P, _) ↔ _
        rw [exists_prop_congr (q' := fun _ => ¬ Q g) (p' := cl g ∈ P) (fun h => by
          rw [← hQ' g h]; rfl) Iff.rfl]
        simp
      simp only [this]
      exact hTP.and hQ.not
  -- saturation
  have := hS.to_subtype
  obtain ⟨g, hg⟩ := exists_forall_mem_of_isTypeDef hG.isMonster (I := Option S)
    (P := fun o => o.elim {g | cl g ∈ P} fun s => T s) (fun o => by
      cases o with
      | none => exact .of_definableMap hTP
      | some s => exact .of_definableMap (hT s (hbasic s s.2))) fun t => by
      classical
      obtain ⟨x, hx, hxt⟩ := hfin (Subtype.val '' {s : S | some s ∈ t})
        (by rintro _ ⟨s, -, rfl⟩; exact s.2)
        (((t.finite_toSet.preimage (Option.some_injective S).injOn)).image _)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨g, h, hgx⟩ := hsol x hx
      refine ⟨g, fun o ho => ?_⟩
      cases o with
      | none => exact h
      | some s => exact ⟨h, by rw [hgx]; exact hxt s ⟨s, ho, rfl⟩⟩
  refine ⟨((⟨cl g, hg none⟩ : P) : P ⧸ E.addSubgroupOf P), ?_, fun s hs => (hg (some ⟨s, hs⟩)).2⟩
  rw [← QuotientAddGroup.mk_nsmul]
  exact congrArg _ (Subtype.ext (hcl g))

end IsMonster

end OAG
