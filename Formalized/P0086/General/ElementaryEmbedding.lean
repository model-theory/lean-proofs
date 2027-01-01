module

public import Formalized.P0086.General.SaturatedEmbedding
public import Formalized.P0086.General.ValueRoots

/-!
# P0086: elementary maps between subfields of saturated fixed fields of tame lifts

Let `U` be a field with a valuation ring `W`, and suppose that `(U, W)` is `κ`-saturated for an
uncountable cardinal `κ` and that it is isomorphic, as a valued field, to the fixed field of a tame
lift, as in `Formalized.P0086.General.SaturatedEmbedding`. A set is called *small* if it has fewer
than `κ` elements.

A map `r` from a subset `Y` of `U` to `U` is called *value-elementary* if the families of all `y`
and of all `r y`, for `y` in `Y`, have the same value type: `r y` is zero if and only if `y` is
zero, and for all nonzero elements `y₁, …, yₙ` of `Y`, the values of `r y₁, …, r yₙ` satisfy the
same formulas in the ordered value group as the values of `y₁, …, yₙ`. This is the relation
`P0086.SameValueType`.

## Main results

* `P0086.mem_fieldRange_of_sameValueType`: the image of a relatively algebraically closed subfield
  of `U` under a value-elementary homomorphism is relatively algebraically closed.
* `P0086.SameValueType.sameType_ringHom`: a value-elementary homomorphism from a small relatively
  algebraically closed subfield of `U` to `U` is an elementary map: it preserves all formulas of the
  language of valued fields.
* `P0086.exists_finset_forall_realize`: let `D` be a small relatively algebraically closed subfield
  of `U`, and let `φ` be a formula that is true for a family `e` of elements of `D`. Then there are
  finitely many polynomials `P` with integer coefficients, whose variables are the elements of `D`,
  such that for all value-elementary maps `r` from `D` to `U` and all maps `u` from `D` to `U` with
  `v(P(u)) = v(r(P(D)))` for these `P`, the formula `φ` is true for the image of `e` under `u`.

The elementary maps are found by a back-and-forth argument. The extension of a value-elementary
homomorphism to a further element of `U` has two steps. First the map is extended as a
value-elementary map, by the saturation of the value group, and then the embedding theorem of
`Formalized.P0086.General.SaturatedEmbedding` provides a homomorphism with the same values.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language TauCeti
open MvPolynomial (aeval X rename)

universe v w

namespace P0086

variable {U : Type w} [Field U] {W : ValuationSubring U} {κ : Cardinal.{w}} {A' : Type*} [Field A']
  [IsAlgClosed A'] {p f : ℕ} [Fact p.Prime] [CharP A' p] {V' : ValuationSubring A'} {e' : U →+* A'}

/-! ### Images of relatively algebraically closed fields -/

/-- **Images of relatively algebraically closed fields.** Let `C` be a field with two embeddings `i`
and `g` into `U` such that `i c ↦ g c` is a value-elementary map. If the image of `i` is relatively
algebraically closed in `U`, then the image of `g` is relatively algebraically closed in `U`. -/
theorem mem_fieldRange_of_sameValueType (hW : V'.comap e' = W)
    (hU' : IsTameFixed p f V' e'.fieldRange) (hf : 0 < f) {C : Type*} [Field C] {i g : C →+* U}
    (hi : ∀ y, IsAlgebraic i.fieldRange y → y ∈ i.fieldRange) (h : SameValueType W i g) {y : U}
    (hy : IsAlgebraic g.fieldRange y) : y ∈ g.fieldRange := by
  subst hW
  -- the algebraic closure `B` of the image of `i` in `A'`
  let N := (e'.comp i).fieldRange
  let B := algebraicClosure N A'
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed N
  let e : B →+* A' := algebraMap B A'
  have he (y : A') : y ∈ e.fieldRange ↔ IsAlgebraic N y := by
    rw [← mem_algebraicClosure_iff]
    exact ⟨by rintro ⟨a, rfl⟩; exact a.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have : CharP B p := e.charP e.injective p
  let iB : C →+* B := (e'.comp i).codRestrict B fun c =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, c, rfl⟩ : N))
  have halg (b : B) : IsAlgebraic iB.fieldRange b :=
    (isAlgebraic_fieldRange_comp_iff iB e).1 ((he _).1 ⟨b, rfl⟩)
  have : Algebra.IsAlgebraic iB.fieldRange B := ⟨halg⟩
  -- the extension `ψ` of `g` to `B`
  obtain ⟨ψ, hψ, hψV⟩ := ValuationSubring.exists_ringHom_comap_eq (V'.comap e) V' iB (e'.comp g)
    (fun r s => by
      rw [ValuationSubring.valuation_comap_le_iff]
      refine ((V'.valuation_comap_le_iff e').symm.trans (h.valuation_le_iff r s).symm).trans ?_
      exact V'.valuation_comap_le_iff e')
    iB.fieldRange (by rintro _ ⟨c, rfl⟩; exact ⟨c, 1, by simp⟩)
  have hψc : ψ.comp iB = e'.comp g := RingHom.ext hψ
  have hψalg (y : A') : y ∈ ψ.fieldRange ↔ IsAlgebraic (e'.comp g).fieldRange y := by
    rw [← hψc]
    refine ⟨by rintro ⟨b, rfl⟩; exact (isAlgebraic_fieldRange_comp_iff iB ψ).2 (halg b),
      fun hy => ?_⟩
    obtain ⟨P, hP, hPy⟩ := (isAlgebraic_fieldRange_iff_exists (ψ.comp iB)).1 hy
    exact (IsAlgClosed.splits (P.map iB)).mem_range_of_isRoot
      ((Polynomial.map_ne_zero_iff iB.injective).2 hP) (x := y) (i := ψ) (by
        rwa [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map])
  -- two fixed fields of tame lifts in `B`
  have hK₁ : IsTameFixed p f (V'.comap e) (e'.fieldRange.comap e) :=
    hU'.comap e he (by rintro _ ⟨c, rfl⟩; exact ⟨i c, rfl⟩)
  have hK₂ : IsTameFixed p f (V'.comap e) (e'.fieldRange.comap ψ) :=
    hψV ▸ hU'.comap ψ hψalg (by rintro _ ⟨c, rfl⟩; exact ⟨g c, rfl⟩)
  have hiK : N ≤ e'.fieldRange := by rintro _ ⟨c, rfl⟩; exact ⟨i c, rfl⟩
  have hiN : ∀ x ∈ e'.fieldRange, IsAlgebraic N x → x ∈ N := by
    rintro _ ⟨u, rfl⟩ hu
    obtain ⟨c, rfl⟩ := hi u ((isAlgebraic_fieldRange_comp_iff i e').1 hu)
    exact ⟨c, rfl⟩
  -- the values of the second field are values of elements of `C`
  have hv : ∀ x ∈ e'.fieldRange.comap ψ, IsAlgebraic iB.fieldRange x →
      ∃ c ∈ iB.fieldRange, (V'.comap e).valuation c = (V'.comap e).valuation x := by
    rintro x ⟨u, hu⟩ hx
    obtain ⟨n, ⟨_, c, rfl⟩, hn, -, hc⟩ :=
      (V'.comap e).valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
    change (V'.comap e).valuation x ^ n = (V'.comap e).valuation (iB c) at hc
    rw [← map_pow] at hc
    have h1 : (V'.comap e').valuation (u ^ n) = (V'.comap e').valuation (g c) := by
      rw [← hψV, ValuationSubring.valuation_comap_eq_iff, map_pow, hψ] at hc
      rw [ValuationSubring.valuation_comap_eq_iff, map_pow, hu]
      exact hc
    obtain ⟨u₁, hu₁⟩ := h.symm.exists_valuation_pow_eq hn.ne' ((map_pow _ _ _).symm.trans h1)
    rw [← map_pow] at hu₁
    rw [ValuationSubring.valuation_comap_eq_iff, map_pow, map_pow] at hu₁
    obtain ⟨_, ⟨c', rfl⟩, hc'⟩ := hU'.exists_valuation_eq_of_pow_eq hf hiK hiN (x := e' u₁)
      (c := e' (i c)) ⟨u₁, rfl⟩ ⟨c, rfl⟩ hn.ne' hu₁
    have h2 : (V'.comap e).valuation (iB c') ^ n = (V'.comap e).valuation (iB c) := by
      rw [← map_pow (V'.comap e).valuation, ValuationSubring.valuation_comap_eq_iff, map_pow e,
        map_pow V'.valuation]
      exact (congrArg (· ^ n) hc').trans hu₁
    exact ⟨iB c', ⟨c', rfl⟩, (pow_left_inj₀ zero_le zero_le hn.ne').1
      (h2.trans (hc.symm.trans (map_pow _ _ _)))⟩
  -- so an element of `U` that is algebraic over the image of `g` lies in this image
  obtain ⟨b, hb⟩ := (hψalg (e' y)).2 ((isAlgebraic_fieldRange_comp_iff g e').2 hy)
  obtain ⟨c, rfl⟩ := hK₁.mem_of_isAlgebraic hf (C := iB.fieldRange)
    (by rintro _ ⟨c, rfl⟩; exact ⟨i c, rfl⟩)
    (by
      rintro x ⟨u, hu⟩ hx
      obtain ⟨c, hc⟩ := hiN (e x) ⟨u, hu⟩ ((he _).1 ⟨x, rfl⟩)
      exact ⟨c, e.injective hc⟩)
    hK₂ (by rintro _ ⟨c, rfl⟩; exact ⟨g c, (hψ c).symm⟩) hv (y := b) ⟨y, hb.symm⟩ (halg b)
  exact ⟨c, e'.injective ((hψ c).symm.trans hb)⟩

/-! ### Elementary maps -/

/-- **The extension step.** A value-elementary homomorphism from a small relatively algebraically
closed subfield of `U` to `U` extends to a homomorphism of this kind that is defined at a given
element `x` of `U`. -/
theorem SameValueType.exists_subfield_ringHom
    (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ < κ) (hW : V'.comap e' = W)
    (hU' : IsTameFixed p f V' e'.fieldRange) (hf : 0 < f) {C : Type w} [Field C] (hC : #C < κ)
    {i g : C →+* U} (hi : ∀ y, IsAlgebraic i.fieldRange y → y ∈ i.fieldRange)
    (h : SameValueType W i g) (x : U) :
    ∃ (C₁ : Subfield U) (k : C →+* C₁) (g₁ : C₁ →+* U), x ∈ C₁ ∧ C₁.subtype.comp k = i ∧
      g₁.comp k = g ∧ #C₁ < κ ∧
      (∀ y, IsAlgebraic C₁.subtype.fieldRange y → y ∈ C₁.subtype.fieldRange) ∧
      SameValueType W C₁.subtype g₁ := by
  let N := Subfield.closure (insert x (i.fieldRange : Set U))
  let C₁ := relAlgClosure N ⊤
  have hNC₁ : N ≤ C₁ := le_relAlgClosure le_top
  have hiC₁ (c : C) : i c ∈ C₁ := hNC₁ (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have hxC₁ : x ∈ C₁ := hNC₁ (Subfield.subset_closure (.inl rfl))
  have hC₁ : #C₁ < κ := by
    have h1 : lift.{w} #(i.fieldRange : Set U) < lift.{w} κ :=
      lift_lt.2 (mk_range_le.trans_lt hC)
    have h2 : lift.{w} #(insert x (i.fieldRange : Set U) : Set U) < lift.{w} κ := by
      refine (lift_le.2 mk_insert_le).trans_lt ?_
      rw [lift_add, lift_one]
      exact add_lt_of_lt (aleph0_le_lift.2 hκ.le) h1 (one_lt_aleph0.trans (aleph0_lt_lift.2 hκ))
    exact lift_lt.1 (lift_mk_relAlgClosure_closure_lt hκ h2 ⊤)
  -- the extension of the value-elementary map
  let k : C →+* C₁ := i.codRestrict C₁ hiC₁
  obtain ⟨d, hdk, hd⟩ := h.exists_extension hU hκ.le (lift_lt.2 hC₁) (k := k) k.injective
    (c := C₁.subtype) fun _ => rfl
  -- the homomorphism with the same values
  have hC₁' (u : U) : IsAlgebraic (Subfield.closure (insert (e' x)
      ((e'.comp i).fieldRange : Set A'))) (e' u) ↔ u ∈ C₁ :=
    (isAlgebraic_closure_insert_iff e' i x).trans
      (mem_relAlgClosure.trans (and_iff_left trivial)).symm
  obtain ⟨g₁, hg₁, hg₁v⟩ := exists_ringHom_of_isAlgebraic_closure_insert hU hκ.le hW hU' hf hU'
    (lift_lt.2 hC₁) (i := k) (j := e'.comp C₁.subtype) (x := ⟨x, hxC₁⟩) (r := d) (h₀ := g)
    (fun y => ⟨by rintro ⟨u, rfl⟩; exact ⟨(hC₁' u).2 u.2, u, rfl⟩,
      by rintro ⟨hy, u, rfl⟩; exact ⟨⟨u, (hC₁' u).1 hy⟩, rfl⟩⟩)
    (fun y hy => by
      obtain ⟨c, hc⟩ := hi y ((isAlgebraic_fieldRange_comp_iff k C₁.subtype).2 hy)
      exact ⟨c, Subtype.ext hc⟩)
    (by rw [← ValuationSubring.comap_comap, hW]; exact hd.isValueMap) (fun c => by rw [hdk])
  exact ⟨C₁, k, g₁, hxC₁, rfl, RingHom.ext hg₁, hC₁, fun y hy => by
    rw [Subfield.fieldRange_subtype] at hy ⊢
    exact mem_relAlgClosure_of_isAlgebraic trivial hy,
    hd.trans (.of_valuation_eq fun y => (hg₁v y).symm)⟩

/-- Homomorphisms with the same value type induce the same valuation ring. -/
theorem SameValueType.comap_eq {U : Type*} [Field U] {W : ValuationSubring U} {C : Type*} [Field C]
    {i g : C →+* U} (h : SameValueType W i g) : W.comap g = W.comap i := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← W.valuation_le_one_iff,
    ← W.valuation_le_one_iff]
  simpa using h.valuation_le_iff x 1

/-- **Value-elementary homomorphisms are elementary**, for formulas with free variables of two
kinds. -/
theorem SameValueType.realize_iff (hU : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hW : V'.comap e' = W) (hU' : IsTameFixed p f V' e'.fieldRange) (hf : 0 < f)
    {α : Type*} {n : ℕ} (φ : valLang.BoundedFormula α n) {C : Type w} [Field C] (hC : #C < κ)
    {i g : C →+* U} (hi : ∀ y, IsAlgebraic i.fieldRange y → y ∈ i.fieldRange)
    (h : SameValueType W i g) (z : α → C) (zs : Fin n → C) :
    letI := W.valStructure
    φ.Realize (i ∘ z) (i ∘ zs) ↔ φ.Realize (g ∘ z) (g ∘ zs) := by
  let := W.valStructure
  -- formulas without quantifiers only depend on the valuation ring that is induced on `C`
  have hqf {n : ℕ} {φ : valLang.BoundedFormula α n} (hφ : φ.IsQF) {C : Type w} [Field C]
      {i g : C →+* U} (h : SameValueType W i g) (z : α → C) (zs : Fin n → C) :
      φ.Realize (i ∘ z) (i ∘ zs) ↔ φ.Realize (g ∘ z) (g ∘ zs) := by
    have key (j : C →+* U) (V₀ : ValuationSubring C) (hV₀ : W.comap j = V₀) :
        φ.Realize (j ∘ z) (j ∘ zs) ↔ letI := V₀.valStructure; φ.Realize z zs := by
      subst hV₀
      let := (W.comap j).valStructure
      exact hφ.realize_embedding (W.comapEmbedding j)
    exact (key i _ rfl).trans (key g _ h.comap_eq).symm
  induction φ generalizing C with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ => exact hqf (BoundedFormula.IsAtomic.equal t₁ t₂).isQF h z zs
  | rel R ts => exact hqf (BoundedFormula.IsAtomic.rel R ts).isQF h z zs
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (ih₁ hC hi h z zs) (ih₂ hC hi h z zs)
  | @all n φ ih =>
    -- one direction, for all pairs of homomorphisms
    have key {C : Type w} [Field C] (hC : #C < κ) {i g : C →+* U}
        (hi : ∀ y, IsAlgebraic i.fieldRange y → y ∈ i.fieldRange) (h : SameValueType W i g)
        (z : α → C) (zs : Fin n → C)
        (hall : ∀ y, φ.Realize (g ∘ z) (Fin.snoc (g ∘ zs) y : Fin (n + 1) → U)) (x : U) :
        φ.Realize (i ∘ z) (Fin.snoc (i ∘ zs) x : Fin (n + 1) → U) := by
      obtain ⟨C₁, k, g₁, hx, rfl, rfl, hC₁, hC₁', h₁⟩ :=
        h.exists_subfield_ringHom hU hκ hW hU' hf hC hi x
      have h2 := ih hC₁ hC₁' h₁ (k ∘ z) (Fin.snoc (k ∘ zs) ⟨x, hx⟩)
      rw [Fin.comp_snoc, Fin.comp_snoc] at h2
      exact h2.2 (hall _)
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    exact ⟨key hC (fun y => mem_fieldRange_of_sameValueType hW hU' hf hi h) h.symm z zs,
      key hC hi h z zs⟩

/-- **Value-elementary homomorphisms are elementary.** Let `C` be a small field with two embeddings
`i` and `g` into `U`, such that the image of `i` is relatively algebraically closed in `U`. If the
values of the elements `i c` satisfy the same formulas in the value group as the values of the
elements `g c`, then the elements `i c` satisfy the same formulas in the valued field `U` as the
elements `g c`. -/
theorem SameValueType.sameType_ringHom (hU : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hW : V'.comap e' = W) (hU' : IsTameFixed p f V' e'.fieldRange) (hf : 0 < f)
    {C : Type w} [Field C] (hC : #C < κ) {i g : C →+* U}
    (hi : ∀ y, IsAlgebraic i.fieldRange y → y ∈ i.fieldRange) (h : SameValueType W i g) :
    letI := W.valStructure
    valLang.SameType i g := by
  let := W.valStructure
  intro φ
  have h1 := h.realize_iff hU hκ hW hU' hf φ hC hi id default
  rwa [Function.comp_id, Function.comp_id, Subsingleton.elim (i ∘ default) default,
    Subsingleton.elim (g ∘ default) default] at h1

/-! ### Finitely many polynomials -/

/-- The relation that two families have the same value type is expressed by a set of formulas. -/
theorem exists_forall_sameValueType_iff {U : Type*} [Field U] (W : ValuationSubring U)
    (ι : Type*) : ∃ Φ : Set (valLang.Formula (ι ⊕ ι)), ∀ a b : ι → U,
      SameValueType W a b ↔ ∀ θ ∈ Φ, W.Realize θ (Sum.elim a b) := by
  -- a formula that says that the member with index `j` is zero
  have hzero (j : ι ⊕ ι) : ∃ θ : valLang.Formula (ι ⊕ ι), ∀ z, W.Realize θ z ↔ z j = 0 := by
    obtain ⟨θ, hθ⟩ := exists_realize_iff_valuation_eq W (X j) (0 : MvPolynomial (ι ⊕ ι) ℤ)
    exact ⟨θ, fun z => (hθ z).trans (by
      rw [map_zero, map_zero, W.valuation.zero_iff, MvPolynomial.aeval_X])⟩
  choose θ₀ hθ₀ using hzero
  -- a formula that says that `χ` is true for the values of `a ∘ s` if and only if it is true for
  -- the values of `b ∘ s`, provided that the members of `a ∘ s` are not zero
  let θ₁ (k : Σ n, orderedGroup.Formula (Fin n) × (Fin n → ι)) : valLang.Formula (ι ⊕ ι) :=
    (Formula.iInf fun l => ∼(θ₀ (.inl (k.2.2 l)))).imp
      ((Formula.relabel (Sum.inl ∘ k.2.2) k.2.1.toValueGroup).iff
        (Formula.relabel (Sum.inr ∘ k.2.2) k.2.1.toValueGroup))
  refine ⟨Set.range (fun i => (θ₀ (.inl i)).iff (θ₀ (.inr i))) ∪ Set.range θ₁, fun a b => ?_⟩
  let := W.valStructure
  have h0 (i : ι) : W.Realize ((θ₀ (.inl i)).iff (θ₀ (.inr i))) (Sum.elim a b) ↔
      (a i = 0 ↔ b i = 0) :=
    Formula.realize_iff.trans (iff_congr (hθ₀ _ _) (hθ₀ _ _))
  have h1 (n : ℕ) (χ : orderedGroup.Formula (Fin n)) (s : Fin n → ι) :
      W.Realize (θ₁ ⟨n, χ, s⟩) (Sum.elim a b) ↔ ((∀ k, a (s k) ≠ 0) →
        (W.Realize χ.toValueGroup (a ∘ s) ↔ W.Realize χ.toValueGroup (b ∘ s))) := by
    refine Formula.realize_imp.trans (imp_congr ?_ (Formula.realize_iff.trans (iff_congr ?_ ?_)))
    · exact Formula.realize_iInf.trans
        (forall_congr' fun k => Formula.realize_not.trans (hθ₀ _ _).not)
    · exact Formula.realize_relabel
    · exact Formula.realize_relabel
  rw [sameValueType_iff_forall_realize]
  constructor
  · rintro ⟨h, h'⟩ _ (⟨i, rfl⟩ | ⟨⟨n, χ, s⟩, rfl⟩)
    exacts [(h0 i).2 (h i), (h1 n χ s).2 (h' n χ s)]
  · intro h
    exact ⟨fun i => (h0 i).1 (h _ (.inl ⟨i, rfl⟩)),
      fun n χ s => (h1 n χ s).1 (h _ (.inr ⟨⟨n, χ, s⟩, rfl⟩))⟩

/-- **A formula follows from finitely many conditions on values.** Let `D` be a small relatively
algebraically closed subfield of `U`, and let `φ` be a formula of the language of valued fields that
is true for a family `e` of elements of `D`. Then there is a finite set `S` of polynomials with
integer coefficients, whose variables are the elements of `D`, with the following property. Let `r`
be a value-elementary map from `D` to `U`, and let `u` be a map from `D` to `U` such that, for every
`P` in `S`, the value of `P(u)` is the value of the image under `r` of the element `P` of `D`. Then
`φ` is true for the family `u ∘ e`. -/
theorem exists_finset_forall_realize (hU : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hW : V'.comap e' = W) (hU' : IsTameFixed p f V' e'.fieldRange) (hf : 0 < f)
    {D : Subfield U} (hD : #D < κ) (hD' : ∀ y, IsAlgebraic D y → y ∈ D) {α : Type*}
    {φ : valLang.Formula α} {e : α → D} (he : W.Realize φ fun a => (e a : U)) :
    ∃ S : Finset (MvPolynomial D ℤ), ∀ r : D → U, SameValueType W (fun y : D => (y : U)) r →
      ∀ u : D → U, (∀ P ∈ S, W.valuation (aeval u P) = W.valuation (r (aeval id P))) →
        W.Realize φ (u ∘ e) := by
  by_contra! hS
  let := W.valStructure
  obtain ⟨Φ, hΦ⟩ := exists_forall_sameValueType_iff W D
  -- otherwise all conditions on `r` and `u` can be satisfied such that `φ` is false for `u ∘ e`
  let T (k : Φ ⊕ Option (MvPolynomial D ℤ)) (x : D ⊕ D → U) : Prop :=
    k.elim (fun θ => W.Realize θ.1 (Sum.elim (fun y : D => (y : U)) (x ∘ Sum.inl))) fun P =>
      P.elim (¬W.Realize φ (x ∘ Sum.inr ∘ e)) fun P =>
        W.valuation (aeval (x ∘ Sum.inr) P) = W.valuation (x (Sum.inl (aeval id P)))
  have hT (k : Φ ⊕ Option (MvPolynomial D ℤ)) : ∃ θ : valLang.Formula (D ⊕ (D ⊕ D)),
      ∀ x : D ⊕ D → U, θ.Realize (Sum.elim (fun y : D => (y : U)) x) ↔ T k x := by
    rcases k with θ | _ | P
    · refine ⟨θ.1.relabel (Sum.map id Sum.inl), fun x => ?_⟩
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    · refine ⟨∼(φ.relabel (Sum.inr ∘ Sum.inr ∘ e)), fun x => ?_⟩
      rw [Formula.realize_not, Formula.realize_relabel]
      rfl
    · obtain ⟨θ, hθ⟩ := exists_realize_iff_valuation_eq W (rename (Sum.inr ∘ Sum.inr) P)
        (X (Sum.inr (Sum.inl (aeval id P))) : MvPolynomial (D ⊕ (D ⊕ D)) ℤ)
      refine ⟨θ, fun x => (hθ _).trans ?_⟩
      rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
      rfl
  have hD₁ : lift.{w} #D < lift.{w} κ := lift_lt.2 hD
  obtain ⟨x, hx⟩ := hU.exists_forall_of_finset hκ.le hD₁ (lift_mk_sum_lt hκ.le hD₁ hD₁) _ hT
    fun s => by
      obtain ⟨r, hr, u, hu, hφ⟩ := hS s.toRight.eraseNone
      refine ⟨Sum.elim r u, ?_⟩
      rintro (θ | _ | P) hs
      · exact (hΦ _ _).1 hr θ θ.2
      · exact hφ
      · exact hu P (Finset.mem_eraseNone.2 (Finset.mem_toRight.2 hs))
  -- then `u` is a value-elementary homomorphism, so it is elementary
  have hr : SameValueType W (fun y : D => (y : U)) (x ∘ Sum.inl) :=
    (hΦ _ _).2 fun θ hθ => hx (.inl ⟨θ, hθ⟩)
  have hP (P : MvPolynomial D ℤ) : W.valuation (aeval (x ∘ Sum.inr) P) =
      W.valuation (x (Sum.inl (aeval id P))) := hx (.inr (some P))
  obtain ⟨u, hu⟩ := exists_ringHom_eq_of_forall_aeval (u := x ∘ Sum.inr) fun P h0 => by
    rw [← W.valuation.zero_iff, hP, h0, W.valuation.zero_iff]
    exact (hr.eq_zero_iff 0).1 rfl
  have hu' : SameValueType W D.subtype u := hr.trans (.of_valuation_eq fun y => by
    have h1 := hP (X y)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h1
    rw [hu, h1]
    rfl)
  refine hx (.inr none) (?_ : W.Realize φ (x ∘ Sum.inr ∘ e))
  have h1 := ((hu'.sameType_ringHom hU hκ hW hU' hf hD fun y hy => by
    rw [Subfield.fieldRange_subtype] at hy ⊢
    exact hD' y hy).comp e φ).1 he
  rwa [show u ∘ e = x ∘ Sum.inr ∘ e from funext fun a => hu (e a)] at h1

end P0086
