module

public import Formalized.P0086.Tame.ArtinSchreierFinite
public import Formalized.P0086.Tame.ElementarySubfield
public import Formalized.P0086.Tame.Embedding
public import Formalized.P0086.Tame.SortType

/-!
# P0086: elementary maps between tame fields

Let `(A, V)` and `(B, W)` be tame fields that are sufficiently saturated as structures for the
language of valued fields. Let `C` be a small tame field with homomorphisms `i` to `A` and `g` to
`B`, such that the values of `C` are closed under division in the value group of `A`. We show that
the map `i c ↦ g c` is elementary, if it is elementary for the value groups and for the residue
fields (`P0086.Tame.SameSortType.realize_iff`).

We also show that a map of this kind extends to any small set of elements of `A`, and that the
values and the residues of finitely many or infinitely many new elements can be prescribed
(`P0086.Tame.SameSortType.exists_sameType`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing TauCeti ValuationSubring

universe w

namespace P0086.Tame

attribute [local instance] orderedGroupStructure Ring.compatibleRingOfRing

/-- All fields that are elementarily equivalent to `k` are Artin–Schreier finite. -/
def HasArtinSchreierFiniteModels (k : Type w) [Field k] : Prop :=
  ∀ (l : Type w) [Field l], Language.ring.ElementarilyEquivalent k l → IsArtinSchreierFinite l

theorem hasArtinSchreierFiniteModels_of_isNTP2 {k : Type w} [Field k]
    (h : (Language.ring.completeTheory k).IsNTP2) : HasArtinSchreierFiniteModels k :=
  fun l _ hkl => isArtinSchreierFinite_of_isNTP2 (by
    rwa [← show Language.ring.completeTheory k = Language.ring.completeTheory l from hkl])

section

variable {A B : Type w} [Field A] [Field B] {V : ValuationSubring A} {W : ValuationSubring B}
  {κ : Cardinal.{w}}

/-- **Extension with prescribed values and residues.** -/
theorem SameSortType.exists_ringHom (hB : letI := W.valStructure; valLang.IsSaturated κ B)
    (hκ : ℵ₀ < κ) (hV : V.IsTame) (hW : W.IsTame)
    (hAF : HasArtinSchreierFiniteModels (ResidueField V)) {C : Type w} [Field C] (hC : #C < κ)
    {i : C →+* A} {g : C →+* B} (hCT : (V.comap i).IsTame)
    (hpure : ∀ (y : A) (n : ℕ) (c : C), n ≠ 0 → V.valuation (y ^ n) = V.valuation (i c) →
      ∃ c' : C, V.valuation y = V.valuation (i c'))
    {A₁ : Subfield A} (hA₁ : #A₁ < κ) (hAA₁ : IsElementarySubfield V A₁) (hi : ∀ c, i c ∈ A₁)
    {J J' : Type w} (hJ : #J < κ) (hJ' : #J' < κ) {x : J → A₁} {x' : J' → A₁} {y : J → B}
    {y' : J' → B} (h0 : ∀ c, i c = 0 ↔ g c = 0)
    (hv : orderedGroup.SameType
      (fun k : C ⊕ J => valueUnit V (Sum.elim i (fun k => (x k : A)) k))
      fun k => valueUnit W (Sum.elim g y k))
    (hr : Language.ring.SameType
      (fun k : C ⊕ J' => residueOr V (Sum.elim i (fun k => (x' k : A)) k))
      fun k => residueOr W (Sum.elim g y' k)) :
    ∃ f : A₁ →+* B, (∀ c, f ⟨i c, hi c⟩ = g c) ∧ SameSortType V W A₁.subtype f ∧
      (∀ k, valueUnit W (f (x k)) = valueUnit W (y k)) ∧
        ∀ k, residueOr W (f (x' k)) = residueOr W (y' k) := by
  let V₁ := V.comap A₁.subtype
  let i₁ : C →+* A₁ := i.codRestrict A₁ hi
  -- the values and the residues of the elements of `A₁` in `B`
  obtain ⟨δ, hδ⟩ := (isSaturated_valueGroup hB hκ.le).exists_sameType_sumElim hκ.le
    (lift_mk_sum_lt hκ.le (lift_lt.2 hC) (lift_lt.2 hJ)) (lift_lt.2 hA₁) hv
      fun z : A₁ => valueUnit V z
  obtain ⟨ρ, hρ⟩ := (isSaturated_residueField hB hκ.le).exists_sameType_sumElim hκ.le
    (lift_mk_sum_lt hκ.le (lift_lt.2 hC) (lift_lt.2 hJ')) (lift_lt.2 hA₁) hr
      fun z : A₁ => residueOr V z
  obtain ⟨r, hr₁, hr0, hrv, hrr⟩ := exists_isSortMap (δ := δ) (ρ := ρ) A₁.subtype
    (hδ.comp Sum.inr) (hρ.comp Sum.inr)
  have hδC (c : C) : δ (i₁ c) = valueUnit W (g c) :=
    ((hδ.eq_iff (i := Sum.inl (Sum.inl c)) (j := Sum.inr (i₁ c))).1 rfl).symm
  have hδx (k : J) : δ (x k) = valueUnit W (y k) :=
    ((hδ.eq_iff (i := Sum.inl (Sum.inr k)) (j := Sum.inr (x k))).1 rfl).symm
  have hρC (c : C) : ρ (i₁ c) = residueOr W (g c) :=
    ((hρ.eq_iff (i := Sum.inl (Sum.inl c)) (j := Sum.inr (i₁ c))).1 rfl).symm
  have hρx (k : J') : ρ (x' k) = residueOr W (y' k) :=
    ((hρ.eq_iff (i := Sum.inl (Sum.inr k)) (j := Sum.inr (x' k))).1 rfl).symm
  -- the homomorphism `g` follows the sort map `r`
  have hval (c : C) : W.valuation (g c) = W.valuation (r (i₁ c)) := by
    by_cases hc : g c = 0
    · have h1 : i₁ c = 0 := Subtype.ext ((h0 c).2 hc)
      rw [hc, h1, (hr0 0).2 rfl]
    · have h1 : r (i₁ c) ≠ 0 := fun h => hc ((h0 c).1 (congrArg Subtype.val ((hr0 _).1 h)))
      rw [← coe_valueUnit W hc, ← coe_valueUnit W h1, hrv, hδC]
  have hg : Follows V₁ W r i₁ g := by
    refine ⟨hval, fun c hc => ?_⟩
    have h1 : r (i₁ c) ∈ W := (hr₁.mem_iff _).2 hc
    have h2 : g c ∈ W := by rwa [← W.valuation_le_one_iff, hval, W.valuation_le_one_iff]
    rw [← residueOr_eq_iff W h2 h1, hrr, hρC]
  obtain ⟨f, hf, hff⟩ := exists_ringHom_follows_of_isTame hB hκ.le (lift_lt.2 hA₁)
    (hAA₁.isTame hV) hW hr₁ (hAF _ (elementarilyEquivalent_residueField
      (@ElementarilyEquivalent.symm valLang A₁ A V₁.valStructure V.valStructure
        hAA₁.elementarilyEquivalent))) (i := i₁) hCT (fun z n c hn hz => by
      have h1 : V.valuation ((z : A) ^ n) = V.valuation (i c) :=
        (V.valuation_comap_eq_iff A₁.subtype).1 hz
      obtain ⟨c', hc'⟩ := hpure z n c hn h1
      exact ⟨c', (V.valuation_comap_eq_iff A₁.subtype).2 hc'⟩) hg
  have hr₂ : SameSortType V W A₁.subtype r := by
    refine ⟨fun z => ?_, ?_, ?_⟩
    · rw [hr0]
      exact ZeroMemClass.coe_eq_zero
    · rw [funext hrv]
      exact hδ.comp Sum.inr
    · rw [funext hrr]
      exact hρ.comp Sum.inr
  refine ⟨f, fun c => RingHom.congr_fun hf c, hr₂.of_sub_lt hff.valuation_eq hff.sub_lt,
    fun k => ?_, fun k => ?_⟩
  · rw [← hδx, ← hrv]
    exact valueUnit_congr (hff.valuation_eq _)
  · rw [← hρx, ← hrr]
    have h1 : f (x' k) ∈ W ↔ r (x' k) ∈ W := by
      rw [← W.valuation_le_one_iff, hff.valuation_eq, W.valuation_le_one_iff]
      rfl
    by_cases hk : r (x' k) ∈ W
    · exact (residueOr_eq_iff W (h1.2 hk) hk).2 (hff.sub_lt _ ((hr₁.mem_iff _).1 hk))
    · rw [residueOr_of_notMem W hk, residueOr_of_notMem W (h1.not.2 hk)]

/-- **The extension step.** -/
theorem SameSortType.exists_subfield_ringHom
    (hA : letI := V.valStructure; valLang.IsSaturated κ A)
    (hB : letI := W.valStructure; valLang.IsSaturated κ B) (hκ : ℵ₀ < κ) (hV : V.IsTame)
    (hW : W.IsTame) (hAF : HasArtinSchreierFiniteModels (ResidueField V)) {C : Type w} [Field C]
    (hC : #C < κ) {i : C →+* A} {g : C →+* B} (hCT : (V.comap i).IsTame)
    (hpure : ∀ (y : A) (n : ℕ) (c : C), n ≠ 0 → V.valuation (y ^ n) = V.valuation (i c) →
      ∃ c' : C, V.valuation y = V.valuation (i c'))
    (h : SameSortType V W i g) (x : A) :
    ∃ (A₁ : Subfield A) (hi : ∀ c, i c ∈ A₁) (f : A₁ →+* B), x ∈ A₁ ∧ #A₁ < κ ∧
      IsElementarySubfield V A₁ ∧ (∀ c, f ⟨i c, hi c⟩ = g c) ∧ SameSortType V W A₁.subtype f := by
  obtain ⟨A₁, hS, hA₁, hAA₁⟩ := exists_isElementarySubfield hA hκ (S := insert x (Set.range i))
    (mk_insert_le.trans_lt (add_lt_of_lt hκ.le (mk_range_le.trans_lt hC)
      (one_lt_aleph0.trans hκ)))
  have hi (c : C) : i c ∈ A₁ := hS (Or.inr ⟨c, rfl⟩)
  have h0 : #PEmpty.{w + 1} < κ := by
    rw [mk_eq_zero]
    exact aleph0_pos.trans hκ
  obtain ⟨f, hf, hfs, -, -⟩ := SameSortType.exists_ringHom hB hκ hV hW hAF hC (g := g) hCT hpure hA₁
    hAA₁ hi h0 h0 (x := PEmpty.elim) (x' := PEmpty.elim) (y := PEmpty.elim) (y' := PEmpty.elim)
    h.eq_zero_iff
    (by
      convert h.value.comp (Sum.elim id PEmpty.elim) using 1 <;>
        exact funext fun k => by rcases k with k | k; exacts [rfl, k.elim])
    (by
      convert h.residue.comp (Sum.elim id PEmpty.elim) using 1 <;>
        exact funext fun k => by rcases k with k | k; exacts [rfl, k.elim])
  exact ⟨A₁, hi, f, hS (Or.inl rfl), hA₁, hAA₁, hf, hfs⟩

/-- **Elementary maps between tame fields**, for formulas with free variables of two kinds. -/
theorem SameSortType.realize_boundedFormula_iff
    (hA : letI := V.valStructure; valLang.IsSaturated κ A)
    (hB : letI := W.valStructure; valLang.IsSaturated κ B) (hκ : ℵ₀ < κ) (hV : V.IsTame)
    (hW : W.IsTame) (hAF : HasArtinSchreierFiniteModels (ResidueField V))
    (hAF' : HasArtinSchreierFiniteModels (ResidueField W)) {α : Type*} {n : ℕ}
    (φ : valLang.BoundedFormula α n) {C : Type w} [Field C] (hC : #C < κ) {i : C →+* A}
    {g : C →+* B} (hCT : (V.comap i).IsTame)
    (hpure : ∀ (y : A) (n : ℕ) (c : C), n ≠ 0 → V.valuation (y ^ n) = V.valuation (i c) →
      ∃ c' : C, V.valuation y = V.valuation (i c'))
    (h : SameSortType V W i g) (z : α → C) (zs : Fin n → C) :
    (letI := V.valStructure; φ.Realize (i ∘ z) (i ∘ zs)) ↔
      letI := W.valStructure; φ.Realize (g ∘ z) (g ∘ zs) := by
  let := V.valStructure
  let := W.valStructure
  -- formulas without quantifiers only depend on the valuation ring that is induced on `C`
  have hqf {n : ℕ} {φ : valLang.BoundedFormula α n} (hφ : φ.IsQF) {C : Type w} [Field C]
      {i : C →+* A} {g : C →+* B} (h : SameSortType V W i g) (z : α → C) (zs : Fin n → C) :
      φ.Realize (i ∘ z) (i ∘ zs) ↔ φ.Realize (g ∘ z) (g ∘ zs) := by
    let := (V.comap i).valStructure
    refine (hφ.realize_embedding (V.comapEmbedding i)).trans ?_
    have key (V₀ : ValuationSubring C) (hV₀ : W.comap g = V₀) :
        (letI := V₀.valStructure; φ.Realize z zs) ↔ φ.Realize (g ∘ z) (g ∘ zs) := by
      subst hV₀
      let := (W.comap g).valStructure
      exact (hφ.realize_embedding (W.comapEmbedding g)).symm
    exact key _ h.comap_eq
  induction φ generalizing C with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ => exact hqf (BoundedFormula.IsAtomic.equal t₁ t₂).isQF h z zs
  | rel R ts => exact hqf (BoundedFormula.IsAtomic.rel R ts).isQF h z zs
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (ih₁ hC hCT hpure h z zs) (ih₂ hC hCT hpure h z zs)
  | @all n φ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    refine ⟨fun hall y => ?_, fun hall x => ?_⟩
    · -- a small elementary subfield of `B` that contains `y`
      obtain ⟨B₁, hi, f, hy, hB₁, hBB₁, hf, hfs⟩ := h.symm.exists_subfield_ringHom hB hA hκ hW hV
        hAF' hC (h.comap_eq ▸ hCT) (h.exists_valuation_eq hpure) y
      have h2 := ih hB₁ (i := f) (g := B₁.subtype) (hfs.comap_eq ▸ hBB₁.isTame hW)
        (hfs.exists_valuation_eq hBB₁.exists_valuation_eq) hfs.symm
        ((fun c => ⟨g c, hi c⟩) ∘ z) (Fin.snoc ((fun c => ⟨g c, hi c⟩) ∘ zs) ⟨y, hy⟩)
      rw [Fin.comp_snoc, Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc,
        ← Function.comp_assoc, ← Function.comp_assoc,
        show f ∘ (fun c => ⟨g c, hi c⟩) = i from funext hf] at h2
      exact h2.1 (hall _)
    · obtain ⟨A₁, hi, f, hx, hA₁, hAA₁, hf, hfs⟩ := h.exists_subfield_ringHom hA hB hκ hV hW
        hAF hC hCT hpure x
      have h2 := ih hA₁ (hAA₁.isTame hV) hAA₁.exists_valuation_eq hfs
        ((fun c => ⟨i c, hi c⟩) ∘ z) (Fin.snoc ((fun c => ⟨i c, hi c⟩) ∘ zs) ⟨x, hx⟩)
      rw [Fin.comp_snoc, Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc,
        ← Function.comp_assoc, ← Function.comp_assoc,
        show f ∘ (fun c => ⟨i c, hi c⟩) = g from funext hf] at h2
      exact h2.2 (hall _)

/-- **Elementary maps between tame fields.** Let `C` be a small tame field with homomorphisms `i`
and `g` to the saturated tame fields `A` and `B`, such that the values of `C` are closed under
division in the value group of `A`. If the values of the elements `i c` and `g c` have the same type
in the value groups, and the residues have the same type in the residue fields, then the elements
`i c` and `g c` have the same type in the valued fields `A` and `B`. -/
theorem SameSortType.realize_iff
    (hA : letI := V.valStructure; valLang.IsSaturated κ A)
    (hB : letI := W.valStructure; valLang.IsSaturated κ B) (hκ : ℵ₀ < κ) (hV : V.IsTame)
    (hW : W.IsTame) (hAF : HasArtinSchreierFiniteModels (ResidueField V))
    (hAF' : HasArtinSchreierFiniteModels (ResidueField W)) {C : Type w} [Field C] (hC : #C < κ)
    {i : C →+* A} {g : C →+* B} (hCT : (V.comap i).IsTame)
    (hpure : ∀ (y : A) (n : ℕ) (c : C), n ≠ 0 → V.valuation (y ^ n) = V.valuation (i c) →
      ∃ c' : C, V.valuation y = V.valuation (i c'))
    (h : SameSortType V W i g) {α : Type*} (φ : valLang.Formula α) (z : α → C) :
    V.Realize φ (i ∘ z) ↔ W.Realize φ (g ∘ z) := by
  have h1 := h.realize_boundedFormula_iff hA hB hκ hV hW hAF hAF' φ hC hCT hpure z default
  rwa [Subsingleton.elim (i ∘ default) default, Subsingleton.elim (g ∘ default) default] at h1

/-- **Prescribed values and residues.** In the situation of `P0086.Tame.SameSortType.realize_iff`,
let `a` be a small family of elements of `A`. Let `y` be a family of elements of `B` such that the
values of `y` and `g` have the same type as the values of the members `a (x k)` and `i`, and let
`y'` be a family such that the residues of `y'` and `g` have the same type as the residues of the
members `a (x' k)` and `i`. Then there is a family `b` in `B` such that `b` and `g` have the same
type as `a` and `i`, and such that `b (x k)` has the value of `y k` and `b (x' k)` has the residue
of `y' k`. -/
theorem SameSortType.exists_sameType
    (hA : letI := V.valStructure; valLang.IsSaturated κ A)
    (hB : letI := W.valStructure; valLang.IsSaturated κ B) (hκ : ℵ₀ < κ) (hV : V.IsTame)
    (hW : W.IsTame) (hAF : HasArtinSchreierFiniteModels (ResidueField V))
    (hAF' : HasArtinSchreierFiniteModels (ResidueField W)) {C : Type w} [Field C] (hC : #C < κ)
    {i : C →+* A} {g : C →+* B} (hCT : (V.comap i).IsTame)
    (hpure : ∀ (y : A) (n : ℕ) (c : C), n ≠ 0 → V.valuation (y ^ n) = V.valuation (i c) →
      ∃ c' : C, V.valuation y = V.valuation (i c'))
    (h0 : ∀ c, i c = 0 ↔ g c = 0) {J J' ι : Type w} (hJ : #J < κ) (hJ' : #J' < κ) (hι : #ι < κ)
    (a : ι → A) {x : J → ι} {x' : J' → ι} {y : J → B} {y' : J' → B}
    (hv : orderedGroup.SameType (fun k : C ⊕ J => valueUnit V (Sum.elim i (a ∘ x) k))
      fun k => valueUnit W (Sum.elim g y k))
    (hr : Language.ring.SameType (fun k : C ⊕ J' => residueOr V (Sum.elim i (a ∘ x') k))
      fun k => residueOr W (Sum.elim g y' k)) :
    ∃ b : ι → B, (∀ {α : Type w} (φ : valLang.Formula α) (z : α → C ⊕ ι),
        V.Realize φ (Sum.elim i a ∘ z) ↔ W.Realize φ (Sum.elim g b ∘ z)) ∧
      (∀ k, valueUnit W (b (x k)) = valueUnit W (y k)) ∧
        ∀ k, residueOr W (b (x' k)) = residueOr W (y' k) := by
  obtain ⟨A₁, hS, hA₁, hAA₁⟩ := exists_isElementarySubfield hA hκ
    (S := Set.range i ∪ Set.range a) ((mk_union_le _ _).trans_lt
      (add_lt_of_lt hκ.le (mk_range_le.trans_lt hC) (mk_range_le.trans_lt hι)))
  have hi (c : C) : i c ∈ A₁ := hS (Or.inl ⟨c, rfl⟩)
  have ha (k : ι) : a k ∈ A₁ := hS (Or.inr ⟨k, rfl⟩)
  obtain ⟨f, hf, hfs, hfx, hfx'⟩ := SameSortType.exists_ringHom hB hκ hV hW hAF hC (g := g) hCT
    hpure hA₁ hAA₁ hi hJ hJ' (x := fun k => ⟨a (x k), ha _⟩) (x' := fun k => ⟨a (x' k), ha _⟩) h0 hv
      hr
  refine ⟨fun k => f ⟨a k, ha k⟩, fun φ z => ?_, hfx, hfx'⟩
  have h1 := hfs.realize_iff hA hB hκ hV hW hAF hAF' hA₁ (hAA₁.isTame hV) hAA₁.exists_valuation_eq φ
    (Sum.elim (fun c => ⟨i c, hi c⟩) (fun k => ⟨a k, ha k⟩) ∘ z)
  rw [← Function.comp_assoc, ← Function.comp_assoc, Sum.comp_elim, Sum.comp_elim,
    show f ∘ (fun c => ⟨i c, hi c⟩) = g from funext hf] at h1
  exact h1

end

end P0086.Tame
