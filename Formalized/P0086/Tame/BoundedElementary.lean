module

public import Formalized.P0086.Tame.ClosedSubfields
public import Formalized.P0086.Tame.ElementarySubfield
import Formalized.Common.ValuedExtension
import Formalized.Common.ValuedFieldQE
import Formalized.P0086.Tame.EmbeddingBounded
import Formalized.P0086.Tame.RelativeClosure

/-!
# P0086: elementary maps between subfields of bounded fields

Let `(U, W)` be a saturated perfect henselian field of characteristic `p` with a finite residue
field and a divisible value group, and let `A₁` be an elementary subfield with an archimedean value
group such that `U` is bounded over `A₁`. Let `i` and `g` be embeddings of a small valued field `C`
with a nontrivial valuation into `U` such that the images are relatively algebraically closed and
full. We show that the elements `i c` and `g c` satisfy the same formulas
(`P0086.Tame.IsBoundedField.realize_iff`).

The proof is a back-and-forth argument. For `x ∈ U` we choose a small elementary subfield `N` that
contains `x` and the image of `i`. By the embedding theorem, `g` extends to an embedding of `N`. Its
image is relatively algebraically closed by `P0086.Tame.IsClosedIn.of_ringEquiv`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing TauCeti ValuationSubring

universe w

namespace P0086.Tame

/-- Fields that are isomorphic to perfect fields are perfect. -/
theorem perfectField_of_ringEquiv {K L : Type*} [Field K] [Field L] [PerfectField K] (e : K ≃+* L) :
    PerfectField L := by
  let _ : Algebra K L := (e : K →+* L).toAlgebra
  have : Algebra.IsAlgebraic K L := ⟨fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact isAlgebraic_algebraMap y⟩
  exact Algebra.IsAlgebraic.perfectField (K := K)

/-- The properties of the saturated valued fields `(U, W)` in this part of the proof: they are
perfect and henselian of characteristic `p` with a finite residue field and a divisible value group,
and they are bounded over an elementary subfield with an archimedean value group. -/
structure IsBoundedField {U : Type w} [Field U] (W : ValuationSubring U) (p : ℕ) : Prop where
  charP : CharP U p
  perfectField : PerfectField U
  henselianLocalRing : HenselianLocalRing W
  finite_residueField : Finite (ResidueField W)
  exists_valuation_pow_eq (x : U) (n : ℕ) (hn : n ≠ 0) :
    ∃ y : U, W.valuation (y ^ n) = W.valuation x
  exists_archimedean : ∃ A₁ : Subfield U, IsElementarySubfield W A₁ ∧
    MulArchimedean (W.comap A₁.subtype).ValueGroup ∧ IsBoundedOver A₁ A₁

namespace IsBoundedField

variable {U : Type w} [Field U] {W : ValuationSubring U} {p : ℕ} [Fact p.Prime]
  (h : IsBoundedField W p) {κ : Cardinal.{w}}
  (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ < κ)

include h hU hκ

/-- **The embedding theorem for closed subfields.** Let `C` be a small valued field with a
nontrivial valuation, and let `i` be an embedding into `U` whose image is relatively algebraically
closed in `U` and is contained in a small relatively algebraically closed subfield `F`. Then every
embedding `g` of `C` into `U` extends to an embedding of `F`. -/
theorem exists_ringHom {C F : Type w} [Field C] [Field F] {V : ValuationSubring F}
    [HenselianLocalRing V] [PerfectField F] (hF : #F < κ) {j : C →+* F} {i g : C →+* U}
    (hig : W.comap g = W.comap i) (hij : V.comap j = W.comap i) (hne : W.comap i ≠ ⊤)
    (hi : IsClosedIn i.fieldRange)
    (hj : ∀ y : F, IsAlgebraic j.fieldRange y → y ∈ j.fieldRange)
    (hres : ∀ x ∈ V, ∃ c : C, V.valuation (x - j c) < 1) :
    ∃ f : F →+* U, f.comp j = g ∧ W.comap f = V := by
  have := h.charP
  have := h.perfectField
  have := h.henselianLocalRing
  have := h.finite_residueField
  obtain ⟨A₁, hA₁, hA₁m, hA₁b⟩ := h.exists_archimedean
  let _ : Algebra C F := j.toAlgebra
  have : PerfectField C := by
    have := hi.perfectField
    exact perfectField_of_ringEquiv (RingEquiv.ofBijective i.rangeRestrictField
      ⟨i.rangeRestrictField.injective, by rintro ⟨_, z, rfl⟩; exact ⟨z, rfl⟩⟩).symm
  have hij' (x y : C) : V.valuation (j x) = V.valuation (j y) ↔
      W.valuation (i x) = W.valuation (i y) := by
    rw [← V.valuation_comap_eq_iff, hij, W.valuation_comap_eq_iff]
  obtain ⟨f, hf, hfV⟩ := exists_ringHom_of_isBoundedOver (E := C) (F := F) p (V := V) hU hκ hA₁
    (hA₁.isBoundedOver hA₁b) hF (h := g) (hig.trans hij.symm) (by
      rw [show V.comap (algebraMap C F) = W.comap i from hij]
      exact hne) (fun c n hn => by
        obtain ⟨⟨_, c', rfl⟩, hc'⟩ := hi.exists_valuation_pow_eq p h.exists_valuation_pow_eq
          ⟨i c, c, rfl⟩ hn
        refine ⟨c', ?_⟩
        rw [← map_pow]
        refine (hij' _ _).2 ?_
        rw [map_pow]
        exact hc') (fun y hy => by
          obtain ⟨c, hc⟩ := hj y (hy.ringHom_of_comp_eq j.rangeRestrictField (RingHom.id F)
            (RingHom.injective _) rfl)
          exact ⟨c, hc⟩) hres
  exact ⟨f, RingHom.ext hf, hfV⟩

/-- **Going back and forth.** Let `i` and `g` be embeddings of a small valued field `C` into `U`
with relatively algebraically closed and full images. For every `x ∈ U` there is a small elementary
subfield `N` that contains `x` and the image of `i` such that `g` extends to an embedding of `N`
with a relatively algebraically closed image. -/
theorem exists_subfield_ringHom {C : Type w} [Field C] (hC : #C < κ) {i g : C →+* U}
    (hig : W.comap g = W.comap i) (hne : W.comap i ≠ ⊤) (hi : IsClosedIn i.fieldRange)
    (hg : IsClosedIn g.fieldRange) (hif : IsFullIn i.fieldRange) (x : U) :
    ∃ (N : Subfield U) (hiN : ∀ c, i c ∈ N) (f : N →+* U), x ∈ N ∧ #N < κ ∧
      IsElementarySubfield W N ∧ (∀ c, f ⟨i c, hiN c⟩ = g c) ∧
        W.comap f = W.comap N.subtype ∧ IsClosedIn f.fieldRange := by
  have := h.perfectField
  have := h.henselianLocalRing
  have := h.finite_residueField
  have hS : #(insert x (Set.range i) : Set U) < κ := by
    refine (mk_insert_le).trans_lt (add_lt_of_lt hκ.le ?_ (one_lt_aleph0.trans hκ))
    exact mk_range_le.trans_lt hC
  obtain ⟨N, hSN, hNκ, hN⟩ := exists_isElementarySubfield hU hκ hS
  have hiN (c : C) : i c ∈ N := hSN (Set.mem_insert_of_mem _ ⟨c, rfl⟩)
  have hNc : IsClosedIn N := fun y hy => by
    obtain ⟨c, rfl⟩ := hN.exists_eq_of_isAlgebraic hy
    exact c.2
  have : HenselianLocalRing (W.comap N.subtype) := hNc.henselianLocalRing
  have : PerfectField N := hNc.perfectField
  let j : C →+* N := i.codRestrict N hiN
  obtain ⟨f, hf, hfW⟩ := h.exists_ringHom hU hκ hNκ (V := W.comap N.subtype) (j := j) hig rfl hne hi
    (fun y hy => by
      let ν : j.fieldRange →+* i.fieldRange := (N.subtype.comp j.fieldRange.subtype).codRestrict
        i.fieldRange (by rintro ⟨_, c, rfl⟩; exact ⟨c, rfl⟩)
      obtain ⟨c, hc⟩ := hi y (hy.ringHom_of_comp_eq ν N.subtype (RingHom.injective _) rfl)
      exact ⟨c, Subtype.ext hc⟩) fun y hy => by
      obtain ⟨⟨_, c, rfl⟩, hc⟩ := hi.exists_valuation_sub_lt_one (W := W) hy
      refine ⟨c, ?_⟩
      have h1 := W.valuation_comap_lt_iff N.subtype (x := y - j c) (y := 1)
      rw [map_one, map_one, map_one] at h1
      exact h1.2 hc
  have hf' (c : C) : f ⟨i c, hiN c⟩ = g c := DFunLike.congr_fun hf c
  refine ⟨N, hiN, f, hSN (Set.mem_insert _ _), hNκ, hN, hf', hfW, ?_⟩
  refine hNc.of_ringEquiv (RingEquiv.ofBijective f.rangeRestrictField
    ⟨f.rangeRestrictField.injective, by rintro ⟨_, z, rfl⟩; exact ⟨z, rfl⟩⟩) (C := i.fieldRange)
    (C' := g.fieldRange) ?_ ?_ (fun y => ⟨?_, ?_⟩) hif hg
  · rintro _ ⟨c, rfl⟩
    exact hiN c
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, hf' c⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hf']
    exact congrArg f (Subtype.ext hc)
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hf'] at hc
    exact congrArg Subtype.val (f.injective hc)

/-- **Elementary maps for formulas with bound variables.** -/
theorem realize_boundedFormula_iff {α : Type*} {n : ℕ} (φ : valLang.BoundedFormula α n)
    {C : Type w} [Field C] (hC : #C < κ) {i g : C →+* U} (hig : W.comap g = W.comap i)
    (hne : W.comap i ≠ ⊤) (hi : IsClosedIn i.fieldRange) (hg : IsClosedIn g.fieldRange)
    (hif : IsFullIn i.fieldRange) (hgf : IsFullIn g.fieldRange) (z : α → C) (zs : Fin n → C) :
    (letI := W.valStructure; φ.Realize (i ∘ z) (i ∘ zs)) ↔
      letI := W.valStructure; φ.Realize (g ∘ z) (g ∘ zs) := by
  let := W.valStructure
  -- formulas without quantifiers only depend on the valuation ring that is induced on `C`
  have hqf {n : ℕ} {φ : valLang.BoundedFormula α n} (hφ : φ.IsQF) {C : Type w} [Field C]
      {i g : C →+* U} (hig : W.comap g = W.comap i) (z : α → C) (zs : Fin n → C) :
      φ.Realize (i ∘ z) (i ∘ zs) ↔ φ.Realize (g ∘ z) (g ∘ zs) := by
    let := (W.comap i).valStructure
    refine (hφ.realize_embedding (W.comapEmbedding i)).trans ?_
    have key (V₀ : ValuationSubring C) (hV₀ : W.comap g = V₀) :
        (letI := V₀.valStructure; φ.Realize z zs) ↔ φ.Realize (g ∘ z) (g ∘ zs) := by
      subst hV₀
      let := (W.comap g).valStructure
      exact (hφ.realize_embedding (W.comapEmbedding g)).symm
    exact key _ hig
  have hclosed {N : Subfield U} (hN : IsElementarySubfield W N) : IsClosedIn N := fun y hy => by
    obtain ⟨c, rfl⟩ := hN.exists_eq_of_isAlgebraic hy
    exact c.2
  have hrange (N : Subfield U) : N.subtype.fieldRange = N := N.fieldRange_subtype
  induction φ generalizing C with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ => exact hqf (BoundedFormula.IsAtomic.equal t₁ t₂).isQF hig z zs
  | rel R ts => exact hqf (BoundedFormula.IsAtomic.rel R ts).isQF hig z zs
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (ih₁ hC hig hne hi hg hif hgf z zs) (ih₂ hC hig hne hi hg hif hgf z zs)
  | @all n φ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    refine ⟨fun hall y => ?_, fun hall x => ?_⟩
    · obtain ⟨N, hgN, f, hy, hNκ, hN, hf, hfW, hfc⟩ := h.exists_subfield_ringHom hU hκ hC hig.symm
        (hig ▸ hne) hg hi hgf y
      have hgr : g.fieldRange ≤ N := by
        rintro _ ⟨c, rfl⟩
        exact hgN c
      have hir : i.fieldRange ≤ f.fieldRange := by
        rintro _ ⟨c, rfl⟩
        exact ⟨_, hf c⟩
      have h2 := ih hNκ (i := f) (g := N.subtype) hfW.symm (by
          rw [hfW]
          intro h3
          refine hne (ValuationSubring.ext _ _ fun c => iff_of_true ?_ trivial)
          have h4 : (⟨g c, hgN c⟩ : N) ∈ W.comap N.subtype := h3 ▸ trivial
          rw [← hig]
          exact h4) hfc (by rw [hrange]; exact hclosed hN) (hif.mono hir)
        (by rw [hrange]; exact hgf.mono hgr) ((fun c => ⟨g c, hgN c⟩) ∘ z)
          (Fin.snoc ((fun c => ⟨g c, hgN c⟩) ∘ zs) ⟨y, hy⟩)
      rw [Fin.comp_snoc, Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc,
        ← Function.comp_assoc, ← Function.comp_assoc,
        show f ∘ (fun c => ⟨g c, hgN c⟩) = i from funext hf] at h2
      exact h2.1 (hall _)
    · obtain ⟨N, hiN, f, hx, hNκ, hN, hf, hfW, hfc⟩ := h.exists_subfield_ringHom hU hκ hC hig
        hne hi hg hif x
      have hir : i.fieldRange ≤ N := by
        rintro _ ⟨c, rfl⟩
        exact hiN c
      have hgr : g.fieldRange ≤ f.fieldRange := by
        rintro _ ⟨c, rfl⟩
        exact ⟨_, hf c⟩
      have h2 := ih hNκ (i := N.subtype) (g := f) hfW (by
          intro h3
          refine hne (ValuationSubring.ext _ _ fun c => iff_of_true ?_ trivial)
          have h4 : (⟨i c, hiN c⟩ : N) ∈ W.comap N.subtype := h3 ▸ trivial
          exact h4) (by rw [hrange]; exact hclosed hN) hfc (by rw [hrange]; exact hif.mono hir)
        (hgf.mono hgr) ((fun c => ⟨i c, hiN c⟩) ∘ z)
          (Fin.snoc ((fun c => ⟨i c, hiN c⟩) ∘ zs) ⟨x, hx⟩)
      rw [Fin.comp_snoc, Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc,
        ← Function.comp_assoc, ← Function.comp_assoc,
        show f ∘ (fun c => ⟨i c, hiN c⟩) = g from funext hf] at h2
      exact h2.2 (hall _)

/-- **Elementary maps between subfields of bounded fields.** Let `i` and `g` be embeddings of a
small valued field `C` with a nontrivial valuation into `U` whose images are relatively
algebraically closed and full. Then the elements `i c` and `g c` satisfy the same formulas. -/
theorem realize_iff {C : Type w} [Field C] (hC : #C < κ) {i g : C →+* U}
    (hig : W.comap g = W.comap i) (hne : W.comap i ≠ ⊤) (hi : IsClosedIn i.fieldRange)
    (hg : IsClosedIn g.fieldRange) (hif : IsFullIn i.fieldRange) (hgf : IsFullIn g.fieldRange)
    {α : Type*} (φ : valLang.Formula α) (z : α → C) :
    W.Realize φ (i ∘ z) ↔ W.Realize φ (g ∘ z) := by
  have h1 := h.realize_boundedFormula_iff hU hκ φ hC hig hne hi hg hif hgf z default
  rwa [Subsingleton.elim (i ∘ default) default, Subsingleton.elim (g ∘ default) default] at h1

end IsBoundedField

end P0086.Tame
