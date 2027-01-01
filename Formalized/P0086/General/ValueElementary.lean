module

public import Formalized.Common.Monster.Saturated
public import Formalized.Common.ValuedFieldEmbedding
public import Formalized.P0086.General.ValueMap
public import Formalized.Vendor.TauCeti.ModelTheory.Algebra.ValuedField.ValueGroup
import Formalized.Vendor.TauCeti.ModelTheory.Saturation.Supplement

/-!
# P0086: families with the same type in the value group

Let `U` be a field with a valuation ring `W`, and let `Γ` be its value group. It is a structure for
the language `TauCeti.orderedGroup` of ordered groups. Two families `a` and `b` of elements of `U`
have *the same value type* (`P0086.SameValueType`) if they vanish at the same places and if the
values of their nonzero members have the same type in `Γ`. If `a` enumerates a set `Y`, then we also
say that the map `a i ↦ b i` from `Y` to `U` is *value-elementary*.

## Main results

* `P0086.isSaturated_valueGroup`: the value group of a `κ`-saturated valued field is `κ`-saturated.
* `P0086.SameValueType.exists_sumElim`: in a `κ`-saturated valued field, value-elementary maps
  between sets with fewer than `κ` elements can be extended to larger sets of this kind.
* `P0086.SameValueType.isValueMap`: a value-elementary map on a subfield is a value map.
* `P0086.sameValueType_iff_forall_realize`: the definition in terms of formulas that speak about the
  values of nonzero elements.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language TauCeti

universe u v w u₁ u₂

namespace P0086

attribute [local instance] orderedGroupStructure

/-! ### Values as elements of the value group -/

section ValueUnit

variable {U : Type*} [Field U] (W : ValuationSubring U) {x y z : U}

open Classical in
/-- The value of an element of the valued field `(U, W)` as an element of the value group. The value
of zero does not lie in the value group; we replace it by `1`. -/
noncomputable def valueUnit (x : U) : W.ValueGroupˣ :=
  if h : x = 0 then 1 else Units.mk0 (W.valuation x) (W.valuation.ne_zero_iff.2 h)

theorem coe_valueUnit (h : x ≠ 0) : (valueUnit W x : W.ValueGroup) = W.valuation x := by
  rw [valueUnit, dite_eq_right h, Units.val_mk0]

theorem valueUnit_zero : valueUnit W 0 = 1 :=
  dite_eq_left rfl

theorem valueUnit_units (x : Uˣ) :
    valueUnit W x = Units.map (W.valuation : U →* W.ValueGroup) x :=
  Units.ext (coe_valueUnit W x.ne_zero)

variable {W}

theorem valueUnit_congr (h : W.valuation x = W.valuation y) : valueUnit W x = valueUnit W y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, eq_comm, W.valuation.zero_iff] at h
    rw [h]
  · have hy : y ≠ 0 := by
      rintro rfl
      exact hx (W.valuation.zero_iff.1 (h.trans (map_zero _)))
    exact Units.ext (by rw [coe_valueUnit W hx, coe_valueUnit W hy, h])

theorem valueUnit_le_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    valueUnit W x ≤ valueUnit W y ↔ W.valuation x ≤ W.valuation y := by
  rw [← Units.val_le_val, coe_valueUnit W hx, coe_valueUnit W hy]

theorem valueUnit_eq_mul_iff (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    valueUnit W x = valueUnit W y * valueUnit W z ↔
      W.valuation x = W.valuation y * W.valuation z := by
  rw [← Units.val_inj, Units.val_mul, coe_valueUnit W hx, coe_valueUnit W hy, coe_valueUnit W hz]

theorem exists_valueUnit_eq (γ : W.ValueGroupˣ) : ∃ x : U, x ≠ 0 ∧ valueUnit W x = γ := by
  obtain ⟨x, rfl⟩ := W.unitsMap_valuation_surjective γ
  exact ⟨x, x.ne_zero, valueUnit_units W x⟩

/-- A formula of the language of ordered groups about the values of nonzero elements is a formula of
the language of valued fields about these elements. -/
theorem realize_toValueGroup_iff {α : Type*} (χ : orderedGroup.Formula α) {x : α → U}
    (hx : ∀ i, x i ≠ 0) :
    W.Realize χ.toValueGroup x ↔ χ.Realize fun i => valueUnit W (x i) := by
  obtain ⟨x, rfl⟩ : ∃ x' : α → Uˣ, x = Units.val ∘ x' :=
    ⟨fun i => Units.mk0 (x i) (hx i), rfl⟩
  refine (Formula.realize_toValueGroup W χ x).trans (iff_of_eq (congrArg χ.Realize ?_))
  exact funext fun i => (valueUnit_units W (x i)).symm

end ValueUnit

/-! ### Families with the same value type -/

section SameValueType

variable {U : Type*} [Field U] {W : ValuationSubring U} {ι ι' : Type*} {a b c : ι → U}

/-- Two families `a` and `b` of elements of the valued field `(U, W)` have *the same value type* if
they vanish at the same places, and if the values of their nonzero members have the same type in the
value group, as a structure for the language of ordered groups. The other members do not matter,
because the function `P0086.valueUnit` has the value `1` at zero, and `1` is a constant of the
language; see `P0086.sameValueType_iff_forall_realize`. -/
structure SameValueType (W : ValuationSubring U) (a b : ι → U) : Prop where
  /-- The families vanish at the same places. -/
  eq_zero_iff (i : ι) : a i = 0 ↔ b i = 0
  /-- The values have the same type. -/
  sameType : orderedGroup.SameType (fun i => valueUnit W (a i)) fun i => valueUnit W (b i)

namespace SameValueType

theorem refl (W : ValuationSubring U) (a : ι → U) : SameValueType W a a :=
  ⟨fun _ => Iff.rfl, .refl _⟩

theorem symm (h : SameValueType W a b) : SameValueType W b a :=
  ⟨fun i => (h.eq_zero_iff i).symm, h.sameType.symm⟩

theorem trans (h : SameValueType W a b) (h' : SameValueType W b c) : SameValueType W a c :=
  ⟨fun i => (h.eq_zero_iff i).trans (h'.eq_zero_iff i), h.sameType.trans h'.sameType⟩

/-- Both families can be reindexed. -/
theorem comp (h : SameValueType W a b) (s : ι' → ι) : SameValueType W (a ∘ s) (b ∘ s) :=
  ⟨fun i => h.eq_zero_iff (s i), h.sameType.comp s⟩

/-- Families with the same values have the same value type. -/
theorem of_valuation_eq (h : ∀ i, W.valuation (a i) = W.valuation (b i)) : SameValueType W a b where
  eq_zero_iff i := by rw [← W.valuation.zero_iff, h, W.valuation.zero_iff]
  sameType := by
    rw [show (fun i => valueUnit W (a i)) = fun i => valueUnit W (b i) from
      funext fun i => valueUnit_congr (h i)]
    exact .refl _

/-- Maps that preserve the value type preserve the comparison of values. -/
theorem valuation_le_iff (h : SameValueType W a b) (i j : ι) :
    W.valuation (b i) ≤ W.valuation (b j) ↔ W.valuation (a i) ≤ W.valuation (a j) := by
  by_cases hi : a i = 0
  · simp [hi, (h.eq_zero_iff i).1 hi]
  by_cases hj : a j = 0
  · simp [hj, (h.eq_zero_iff j).1 hj, hi, (h.eq_zero_iff i).not.1 hi]
  have h' := h.sameType ((Term.var (Sum.inl i)).le (Term.var (Sum.inl j)))
  rw [Formula.Realize, Formula.Realize, Term.realize_le, Term.realize_le] at h'
  simp only [Term.realize_var, Sum.elim_inl] at h'
  rw [valueUnit_le_iff hi hj,
    valueUnit_le_iff ((h.eq_zero_iff i).not.1 hi) ((h.eq_zero_iff j).not.1 hj)] at h'
  exact h'.symm

theorem valuation_eq_iff (h : SameValueType W a b) (i j : ι) :
    W.valuation (b i) = W.valuation (b j) ↔ W.valuation (a i) = W.valuation (a j) := by
  rw [le_antisymm_iff, le_antisymm_iff, h.valuation_le_iff, h.valuation_le_iff]

/-- Maps that preserve the value type preserve the products of values. -/
theorem valuation_eq_mul_iff (h : SameValueType W a b) (i j k : ι) :
    W.valuation (b i) = W.valuation (b j) * W.valuation (b k) ↔
      W.valuation (a i) = W.valuation (a j) * W.valuation (a k) := by
  have h0 (l : ι) : b l = 0 ↔ a l = 0 := (h.eq_zero_iff l).symm
  by_cases hi : a i = 0
  · simp [hi, (h0 i).2 hi, h0, eq_comm (a := (0 : W.ValueGroup))]
  by_cases hj : a j = 0
  · simp [hi, hj, (h0 i).not.2 hi, (h0 j).2 hj]
  by_cases hk : a k = 0
  · simp [hi, hk, (h0 i).not.2 hi, (h0 k).2 hk]
  let := Group.structureOfGroup W.ValueGroupˣ
  have := orderedGroupStructure_isExpansionOn (Γ := W.ValueGroupˣ)
  have h' := h.sameType (Term.equal (Term.var i) (LHom.sumInl.onTerm
    (Term.var j * Term.var k : Language.group.Term ι)))
  rw [Formula.realize_equal, Formula.realize_equal, LHom.realize_onTerm, LHom.realize_onTerm,
    Group.realize_mul, Group.realize_mul] at h'
  simp only [Term.realize_var] at h'
  rw [valueUnit_eq_mul_iff hi hj hk, valueUnit_eq_mul_iff ((h0 i).not.2 hi) ((h0 j).not.2 hj)
    ((h0 k).not.2 hk)] at h'
  exact h'.symm

/-- **Value-elementary maps on fields are value maps.** Let `C` be a field that is embedded into the
valued field `(U, W)`. -/
theorem isValueMap {C : Type*} [Field C] {i : C →+* U} {r : C → U} (h : SameValueType W i r) :
    IsValueMap (W.comap i) W ⊤ ⊤ r where
  mem _ := trivial
  le_iff {x y} _ _ := by rw [h.valuation_le_iff, W.valuation_comap_le_iff]
  map_mul {x y} _ _ := (h.valuation_eq_mul_iff (x * y) x y).2 (by rw [map_mul, map_mul])

end SameValueType

/-- The constant `1` of the language of ordered groups, as a term. -/
theorem realize_onTerm_one {Γ : Type*} [Group Γ] [LE Γ] {α : Type*} (v : α → Γ) :
    ((LHom.sumInl : Language.group →ᴸ orderedGroup).onTerm 1).realize v = 1 := by
  let := Group.structureOfGroup Γ
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  rw [LHom.realize_onTerm, Group.realize_one]

/-- Let `a` and `b` be families of elements of a group whose members outside of the set `S` are
equal to `1`. If the families of the members in `S` have the same type, then the whole families have
the same type. -/
theorem sameType_of_eq_one {Γ : Type*} [Group Γ] [LE Γ] {a b : ι → Γ} {S : Set ι}
    (ha : ∀ i ∉ S, a i = 1) (hb : ∀ i ∉ S, b i = 1)
    (h : orderedGroup.SameType (fun i : S => a i) fun i : S => b i) :
    orderedGroup.SameType a b := by
  classical
  intro χ
  let t (i : ι) : orderedGroup.Term S :=
    if h : i ∈ S then Term.var ⟨i, h⟩ else (LHom.sumInl : Language.group →ᴸ orderedGroup).onTerm 1
  have key {c : ι → Γ} (hc : ∀ i ∉ S, c i = 1) :
      Formula.Realize (χ.subst t) (fun i : S => c i) ↔ χ.Realize c := by
    rw [Formula.Realize, BoundedFormula.realize_subst, Formula.Realize]
    refine iff_of_eq (congrArg (fun v => BoundedFormula.Realize χ v default) (funext fun i => ?_))
    by_cases hi : i ∈ S
    · simp only [t, dite_eq_left hi, Term.realize_var]
    · simp only [t, dite_eq_right hi, realize_onTerm_one, hc i hi]
  exact (key ha).symm.trans ((h _).trans (key hb))

/-- The condition that two families have the same value type, in terms of formulas about finitely
many nonzero elements. -/
theorem sameValueType_iff_forall_realize :
    SameValueType W a b ↔ (∀ i, a i = 0 ↔ b i = 0) ∧
      ∀ (n : ℕ) (χ : orderedGroup.Formula (Fin n)) (s : Fin n → ι), (∀ k, a (s k) ≠ 0) →
        (W.Realize χ.toValueGroup (a ∘ s) ↔ W.Realize χ.toValueGroup (b ∘ s)) := by
  have key (h0 : ∀ i, a i = 0 ↔ b i = 0) (n : ℕ) (χ : orderedGroup.Formula (Fin n))
      (s : Fin n → ι) (hs : ∀ k, a (s k) ≠ 0) :
      (W.Realize χ.toValueGroup (a ∘ s) ↔ W.Realize χ.toValueGroup (b ∘ s)) ↔
        (χ.Realize (fun k => valueUnit W (a (s k))) ↔
          χ.Realize fun k => valueUnit W (b (s k))) := by
    rw [realize_toValueGroup_iff χ (x := a ∘ s) hs,
      realize_toValueGroup_iff χ (x := b ∘ s) fun k => (h0 (s k)).not.1 (hs k)]
    rfl
  refine ⟨fun h => ⟨h.eq_zero_iff, fun n χ s hs => (key h.eq_zero_iff n χ s hs).2
    (h.sameType.comp s χ)⟩, fun ⟨h0, h⟩ => ⟨h0, ?_⟩⟩
  refine sameType_of_eq_one (S := {i | a i ≠ 0}) (fun i hi => ?_) (fun i hi => ?_) ?_
  · rw [not_not.1 hi, valueUnit_zero]
  · rw [(h0 i).1 (not_not.1 hi), valueUnit_zero]
  · refine .of_finset fun s => ?_
    have h' : orderedGroup.SameType (fun k => valueUnit W (a (s.equivFin.symm k : s).1))
        fun k => valueUnit W (b (s.equivFin.symm k : s).1) := fun χ =>
      (key h0 _ χ _ fun k => (s.equivFin.symm k : s).1.2).1
        (h _ χ _ fun k => (s.equivFin.symm k : s).1.2)
    have h'' := h'.comp s.equivFin
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using h''

end SameValueType

/-! ### Saturation -/

section Saturation

/-- **Saturation for conditions.** Let `M` be `κ`-saturated, and let `T k`, for `k ∈ Λ`, be
conditions on families `x : J → M`, such that every `T k` is expressed by a formula with parameters
from the family `a`. If the families `a` and `x` have fewer than `κ` members and any finitely many
of the conditions are satisfied by some `x`, then all of them are satisfied by some `x`. -/
theorem _root_.FirstOrder.Language.IsSaturated.exists_forall_of_finset {L : Language.{u, v}}
    {κ : Cardinal.{w}} {M : Type w} [L.Structure M] (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ)
    {ι : Type u₁} {J : Type u₂} (hι : lift.{w} #ι < lift.{u₁} κ) (hJ : lift.{w} #J < lift.{u₂} κ)
    (a : ι → M) {Λ : Type*} {T : Λ → (J → M) → Prop}
    (hT : ∀ k, ∃ θ : L.Formula (ι ⊕ J), ∀ x, θ.Realize (Sum.elim a x) ↔ T k x)
    (hfin : ∀ s : Finset Λ, ∃ x, ∀ k ∈ s, T k x) : ∃ x, ∀ k, T k x := by
  classical
  choose θ hθ using hT
  obtain ⟨x, hx⟩ := h.exists_realize_of_small hκ hι hJ a (Set.range θ) fun s hs => by
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
    obtain ⟨x, hx⟩ := hfin t
    refine ⟨x, fun ψ hψ => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hψ
    exact (hθ k x).2 (hx k hk)
  exact ⟨x, fun k => (hθ k x).1 (hx _ ⟨k, rfl⟩)⟩

variable {U : Type w} [Field U] {W : ValuationSubring U} {κ : Cardinal.{w}}

/-- **The value group of a saturated valued field is saturated.** -/
theorem isSaturated_valueGroup (h : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) : orderedGroup.IsSaturated κ W.ValueGroupˣ := by
  refine .of_forall_exists_realize fun {ι} γ hι Φ hΦ => ?_
  choose a ha hγ using fun i => exists_valueUnit_eq (γ i)
  have key (χ : orderedGroup.Formula (ι ⊕ Unit)) {x : Unit → U} (hx : x () ≠ 0) :
      W.Realize χ.toValueGroup (Sum.elim a x) ↔
        χ.Realize (Sum.elim γ fun _ => valueUnit W (x ())) := by
    rw [realize_toValueGroup_iff χ (by rintro (i | i); exacts [ha i, hx])]
    refine iff_of_eq (congrArg χ.Realize (funext ?_))
    rintro (i | i)
    exacts [hγ i, rfl]
  let := W.valStructure
  -- a formula that says that the new element is not zero
  obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, w}
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) ℤ) 0
  have hθ' (x : Unit → U) : W.Realize θ (Sum.elim a x) ↔ x () = 0 := by
    rw [hθ U W, map_zero, map_zero, MvPolynomial.aeval_X, Sum.elim_inr, nonpos_iff_eq_zero,
      W.valuation.zero_iff]
  obtain ⟨x, hx⟩ := h.exists_forall_of_finset hκ (lift_lt.2 hι)
    (lift_mk_lt_of_finite (ι := Unit) hκ) a (Λ := Φ)
    (T := fun χ x => x () ≠ 0 ∧ W.Realize χ.1.toValueGroup (Sum.elim a x))
    (fun χ => ⟨∼θ ⊓ χ.1.toValueGroup, fun x => by
      rw [Formula.realize_inf, Formula.realize_not]
      exact and_congr_left' (hθ' x).not⟩) fun s => by
    classical
    obtain ⟨δ, hδ⟩ := hΦ (s.map ⟨Subtype.val, Subtype.val_injective⟩) fun χ hχ => by
      obtain ⟨χ, -, rfl⟩ := Finset.mem_map.1 hχ
      exact χ.2
    obtain ⟨x, hx, rfl⟩ := exists_valueUnit_eq δ
    exact ⟨fun _ => x, fun χ hχ => ⟨hx, (key _ hx).2 (hδ _ (Finset.mem_map_of_mem _ hχ))⟩⟩
  exact ⟨valueUnit W (x ()), fun χ hχ => (key χ (hx ⟨χ, hχ⟩).1).1 (hx ⟨χ, hχ⟩).2⟩

/-- **Extension of value-elementary maps.** Let the valued field `(U, W)` be `κ`-saturated. If the
families `a` and `b` with fewer than `κ` members have the same value type, and `c` is a further
family with fewer than `κ` members, then there is a family `d` such that `a, c` and `b, d` have the
same value type. -/
theorem SameValueType.exists_sumElim (h : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) {ι : Type u₁} {J : Type u₂} (hι : lift.{w} #ι < lift.{u₁} κ)
    (hJ : lift.{w} #J < lift.{u₂} κ) {a b : ι → U} (hab : SameValueType W a b) (c : J → U) :
    ∃ d : J → U, SameValueType W (Sum.elim a c) (Sum.elim b d) := by
  classical
  obtain ⟨δ, hδ⟩ := (isSaturated_valueGroup h hκ).exists_sameType_sumElim hκ hι hJ hab.sameType
    fun j => valueUnit W (c j)
  choose d hd hdδ using fun j => exists_valueUnit_eq (δ j)
  refine ⟨fun j => if c j = 0 then 0 else d j, ?_, ?_⟩
  · rintro (i | j)
    · exact hab.eq_zero_iff i
    · by_cases hj : c j = 0 <;> simp [hj, hd]
  · convert hδ using 1
    · funext i
      rcases i with i | j <;> rfl
    · funext i
      rcases i with i | j
      · rfl
      · by_cases hj : c j = 0
        · have h1 := hδ (Term.equal (Term.var (Sum.inr j))
            ((LHom.sumInl : Language.group →ᴸ orderedGroup).onTerm 1))
          rw [Formula.realize_equal, Formula.realize_equal, realize_onTerm_one,
            realize_onTerm_one] at h1
          simpa [hj, valueUnit_zero, eq_comm] using h1
        · simp [hj, hdδ]

/-- A subfamily of a family with fewer than `κ` members has fewer than `κ` members. The index types
may lie in different universes. -/
theorem lift_mk_lt_of_injective {κ : Cardinal.{w}} {ι : Type u₁} {J : Type u₂} {k : ι → J}
    (hk : Function.Injective k) (hJ : lift.{w} #J < lift.{u₂} κ) :
    lift.{w} #ι < lift.{u₁} κ := by
  have h₁ := lift_le.{w}.2 (lift_mk_le_lift_mk_of_injective hk)
  have h₂ := lift_lt.{_, u₁}.2 hJ
  rw [lift_lift, lift_lift] at h₁ h₂
  have h₃ : lift.{max w u₂} #ι < lift.{max u₁ u₂} κ := by
    refine lt_of_le_of_lt ?_ (h₂.trans_eq ?_)
    · simpa [lift_umax] using h₁
    · simp
  exact lift_lt.{_, u₂}.1 (by simpa [lift_lift] using h₃)

/-- **Extension of value-elementary maps to a larger set.** Let the valued field `(U, W)` be
`κ`-saturated, and let `c` be a family with fewer than `κ` members that extends the family `a` along
an injective map `k` of the index types. If `a` and `b` have the same value type, then `b` can be
extended to a family `d` such that `c` and `d` have the same value type. -/
theorem SameValueType.exists_extension (h : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) {ι : Type u₁} {J : Type u₂} (hJ : lift.{w} #J < lift.{u₂} κ) {a b : ι → U}
    (hab : SameValueType W a b) {k : ι → J} (hk : Function.Injective k) {c : J → U}
    (hc : ∀ i, c (k i) = a i) :
    ∃ d : J → U, (∀ i, d (k i) = b i) ∧ SameValueType W c d := by
  obtain ⟨d, hd⟩ := hab.exists_sumElim h hκ (lift_mk_lt_of_injective hk hJ) hJ c
  refine ⟨Function.extend k b d, hk.extend_apply b d, (hd.comp Sum.inr).trans
    (.of_valuation_eq fun j => ?_)⟩
  by_cases hj : ∃ i, k i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [hk.extend_apply]
    exact (hd.valuation_eq_iff (Sum.inr (k i)) (Sum.inl i)).2 (congrArg W.valuation (hc i))
  · rw [Function.extend_apply' _ _ _ hj]
    rfl

end Saturation

end P0086
