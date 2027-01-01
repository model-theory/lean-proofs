module

public import Formalized.P0086.General.Embedding
import Formalized.Common.HahnField.OneElement

/-!
# P0086: the embedding theorem for one element

Let `K` and `K'` be fixed fields of tame lifts, and let `r`, `i : C →+* K`, `g : C →+* K'` be an
extension problem (`P0086.IsBase`). Let `x` be an element of `K`, and let `w` be a tuple of elements
of `K` that are algebraic over `C(x)`. We prove that some tuple `u` of elements of `K'` behaves like
`w` with respect to finitely many given polynomials with integer coefficients, and that `u` extends
`g` (`P0086.IsBase.exists_forall_valuation_aeval_eq`).

## The proof

If the value of `x - c`, for some element `c` of `C`, is not the value of an algebraic element, then
this follows from `P0086.IsBase.hasExtension_of_valuation_ne`. Otherwise `x` is a limit of elements
of `C`: there is no best approximation of `x` in `C`
(`P0086.IsBase.exists_valuation_sub_lt`). So some ultrapower of `C` contains an element `c'` that is
closer to `x` than all algebraic elements over `C`. Let `C'` be the relative algebraic closure of
`C(c')` in the ultrapower of `C`. The value of `x - c'` is not the value of an element that is
algebraic over `C'`, so the first case applies to the ultrapowers of `K` and `K'` and to the base
`C'`. This gives a tuple in the ultrapower of `K'`, and almost all of its representatives have the
required properties.
-/

@[expose] public section

open Filter HahnField IntermediateField

universe u

namespace P0086

/-- A homomorphism maps algebraic elements to algebraic elements. -/
theorem isAlgebraic_apply_of_le {A B : Type*} [Field A] [Field B] (e : B →+* A) {N : Subfield B}
    {F : Subfield A} (h : N ≤ F.comap e) {y : B} (hy : IsAlgebraic N y) : IsAlgebraic F (e y) := by
  refine isAlgebraic_of_le (C := (e.comp N.subtype).fieldRange) ?_
    ((isAlgebraic_fieldRange_comp_iff N.subtype e).2 (isAlgebraic_of_le (fun c hc => ?_) hy))
  · rintro _ ⟨c, rfl⟩
    exact h c.2
  · exact ⟨⟨c, hc⟩, rfl⟩

/-- Elements that are algebraic over the relative algebraic closure of `N` are algebraic over
`N`. -/
theorem isAlgebraic_of_le_algebraicClosure {A : Type*} [Field A] {N F : Subfield A}
    (h : ∀ y ∈ F, IsAlgebraic N y) {y : A} (hy : IsAlgebraic F y) : IsAlgebraic N y := by
  have h1 : IsAlgebraic (algebraicClosure N A).toSubfield y :=
    isAlgebraic_of_le (fun y hy => mem_algebraicClosure_iff.2 (h y hy)) hy
  have : Algebra.IsAlgebraic N (algebraicClosure N A) := inferInstance
  exact IsAlgebraic.restrictScalars _ (S := algebraicClosure N A) h1

/-! ### Solutions of extension problems and polynomials -/

section HasExtension

variable {A : Type u} {A' : Type*} [Field A] [Field A'] {V : ValuationSubring A}
  {V' : ValuationSubring A'} {K : Subfield A} {K' : Subfield A'} {r : A → A'} {C : Type*} [Field C]
  {i : C →+* A} {g : C →+* A'}

/-- A solution of an extension problem maps every tuple of elements of `T` to a tuple of elements of
`K'` with the same behaviour. -/
theorem IsBase.HasExtension.exists_forall {h : IsBase V V' K K' r i g} {T : Set A}
    (hT : h.HasExtension T) {ι : Type*} {w : ι → A} (hw : ∀ j, w j ∈ T) :
    ∃ u : ι → A', (∀ j, u j ∈ K') ∧ (∀ j c, i c = w j → u j = g c) ∧
      ∀ P : MvPolynomial ι ℤ, V'.valuation (MvPolynomial.aeval u P) =
        V'.valuation (r (MvPolynomial.aeval w P)) := by
  obtain ⟨L, _, j, h', -, hK', hC, hjT, hv⟩ := hT
  choose y hy using fun k => hjT (w k) (hw k)
  refine ⟨h' ∘ y, fun k => hK' _, fun k c hc => ?_, fun P => ?_⟩
  · obtain ⟨y', hy', hy''⟩ := hC c
    have h1 : y k = y' := j.injective (by rw [hy, hy', hc])
    rw [Function.comp_apply, h1, hy'']
  · rw [← map_aeval_int h' y P, hv, map_aeval_int j y P]
    have h1 : j ∘ y = w := _root_.funext hy
    rw [h1]

end HasExtension

/-! ### Elements without a best approximation -/

section Limit

variable {A : Type u} {A' : Type*} [Field A] [Field A'] [IsAlgClosed A] {p f : ℕ}
  [Fact p.Prime] [CharP A p] {V : ValuationSubring A} {V' : ValuationSubring A'} {K : Subfield A}
  {K' : Subfield A'} {r : A → A'} {C : Type*} [Field C] {i : C →+* A} {g : C →+* A'}

/-- If `x` is an element of `K` outside of `C` and all differences `x - c` have values of algebraic
elements, then `x` has no best approximation in `C`. -/
theorem IsBase.exists_valuation_sub_lt (h : IsBase V V' K K' r i g) (hK : IsTameFixed p f V K)
    (hf : 0 < f) {x : A} (hx : x ∈ K) (hxC : x ∉ i.fieldRange)
    (hxv : ∀ c ∈ i.fieldRange, ∃ a, IsAlgebraic i.fieldRange a ∧
      V.valuation (x - c) = V.valuation a) {c : A} (hc : c ∈ i.fieldRange) :
    ∃ c' ∈ i.fieldRange, V.valuation (x - c') < V.valuation (x - c) := by
  obtain ⟨a, ha, hav⟩ := hxv c hc
  have hxc : x - c ∈ K := K.sub_mem hx (h.fieldRange_le hc)
  have hxc0 : x - c ≠ 0 := fun h0 => hxC (by rwa [sub_eq_zero.1 h0])
  obtain ⟨b, hbK, hbC, hb⟩ := hK.exists_valuation_eq hf h.fieldRange_le ha hxc hav
  have hb' := h.mem_range hbK hbC
  have hvb : V.valuation b ≠ 0 := by
    rw [hb]
    exact V.valuation.ne_zero_iff.2 hxc0
  have hb0 : b ≠ 0 := V.valuation.ne_zero_iff.1 hvb
  obtain ⟨ζ, hζ, hlt⟩ := hK.exists_valuation_sub_lt_one hf (K.div_mem hxc hbK)
    (by rw [map_div₀, hb, div_self (by rwa [← hb])])
  have hζ' : ζ ∈ i.fieldRange := h.mem_range (hK.mem_of_pow_eq hf hζ) (isAlgebraic_of_pow_eq hf hζ)
  refine ⟨c + ζ * b, i.fieldRange.add_mem hc (i.fieldRange.mul_mem hζ' hb'), ?_⟩
  have h1 : x - (c + ζ * b) = ((x - c) / b - ζ) * b := by
    field_simp
    ring
  rw [h1, map_mul, ← hb]
  exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hvb) hlt

/-- In the situation of the last theorem some ultrafilter on `C` converges to `x`, and the limit is
closer to `x` than all algebraic elements over `C`. -/
theorem IsBase.exists_ultrafilter (h : IsBase V V' K K' r i g) (hK : IsTameFixed p f V K)
    (hf : 0 < f) {x : A} (hx : x ∈ K) (hxC : x ∉ i.fieldRange)
    (hxv : ∀ c ∈ i.fieldRange, ∃ a, IsAlgebraic i.fieldRange a ∧
      V.valuation (x - c) = V.valuation a) :
    ∃ D : Ultrafilter i.fieldRange, ∀ a : A, IsAlgebraic i.fieldRange a →
      ∀ᶠ n : i.fieldRange in D, V.valuation (x - n) < V.valuation (x - a) := by
  obtain ⟨D, hD⟩ := exists_ultrafilter_valuation_sub_lt
    fun c hc => h.exists_valuation_sub_lt hK hf hx hxC hxv hc
  refine ⟨D, fun a ha => ?_⟩
  obtain ⟨c, hcK, hcC, hc⟩ := hK.exists_forall_valuation_sub_le hf h.fieldRange_le ha
  exact (hD ⟨c, h.mem_range hcK hcC⟩).mono fun n hn => hn.trans_le (hc x hx)

end Limit

/-! ### Ultrapowers of extension problems -/

section Germ

variable {A : Type u} {A' : Type*} [Field A] [Field A'] {V : ValuationSubring A}
  {V' : ValuationSubring A'} {K : Subfield A} {K' : Subfield A'} {r : A → A'} {ι : Type*}

/-- The evaluation of a polynomial with integer coefficients at a tuple of germs. -/
theorem aeval_int_germ_eq {κ : Type*} (D : Ultrafilter ι) (v : κ → ι → A)
    (P : MvPolynomial κ ℤ) :
    MvPolynomial.aeval (Germ.coeRingHom (D : Filter ι) ∘ v) P =
      ((fun n => MvPolynomial.aeval (fun j => v j n) P : ι → A) : (D : Filter ι).Germ A) := by
  have h1 := map_aeval_int (Germ.coeRingHom (D : Filter ι) : (ι → A) →+* (D : Filter ι).Germ A) v P
  have h2 := _root_.funext fun n => map_aeval_int (Pi.evalRingHom (fun _ => A) n) v P
  exact h1.symm.trans (congrArg (Germ.coeRingHom (D : Filter ι)) h2)

theorem valuation_germ_eq_iff {D : Ultrafilter ι} {u v : ι → A} :
    (V.germ D).valuation (u : (D : Filter ι).Germ A) = (V.germ D).valuation v ↔
      ∀ᶠ n in D, V.valuation (u n) = V.valuation (v n) := by
  rw [le_antisymm_iff, ValuationSubring.valuation_germ_le_iff,
    ValuationSubring.valuation_germ_le_iff, ← eventually_and]
  simp only [← le_antisymm_iff]

/-- The ultrapower of a value map is a value map. -/
theorem IsValueMap.germ (hr : IsValueMap V V' K K' r) (D : Ultrafilter ι) :
    IsValueMap (V.germ D) (V'.germ D) (germSubfield K D) (germSubfield K' D)
      (Germ.map (l := (D : Filter ι)) r) where
  mem {x} := x.inductionOn fun u hu => by
    rw [coe_mem_germSubfield_iff] at hu
    exact coe_mem_germSubfield_iff.2 (hu.mono fun n hn => hr.mem hn)
  le_iff {x y} := x.inductionOn₂ y fun u v hu hv => by
    rw [coe_mem_germSubfield_iff] at hu hv
    rw [Germ.map_coe, Germ.map_coe, ValuationSubring.valuation_germ_le_iff,
      ValuationSubring.valuation_germ_le_iff]
    refine eventually_congr ?_
    filter_upwards [hu, hv] with n hn hn' using hr.le_iff hn hn'
  map_mul {x y} := x.inductionOn₂ y fun u v hu hv => by
    rw [coe_mem_germSubfield_iff] at hu hv
    rw [← _root_.map_mul, ← Germ.coe_mul, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul,
      valuation_germ_eq_iff]
    filter_upwards [hu, hv] with n hn hn'
    simp only [Function.comp_apply, Pi.mul_apply, _root_.map_mul]
    exact hr.map_mul hn hn'

variable {C : Type*} [Field C] {i : C →+* A} {g : C →+* A'}

/-- The ultrapower of an extension problem, for a relatively algebraically closed subfield `E` of
the ultrapower of `C`. -/
theorem IsBase.germ (h : IsBase V V' K K' r i g) (D : Ultrafilter ι)
    {E : Subfield ((D : Filter ι).Germ C)} (hE : ∀ y, IsAlgebraic E y → y ∈ E) :
    IsBase (V.germ D) (V'.germ D) (germSubfield K D) (germSubfield K' D)
      (Germ.map (l := (D : Filter ι)) r) ((i.mapGerm (D : Filter ι)).comp E.subtype)
      ((g.mapGerm (D : Filter ι)).comp E.subtype) where
  isValueMap := h.isValueMap.germ D
  left_mem := by
    rintro ⟨c, hc⟩
    induction c using Germ.inductionOn with | _ u
    change i.mapGerm (D : Filter ι) (u : (D : Filter ι).Germ C) ∈ _
    rw [RingHom.mapGerm_coe]
    exact coe_mem_germSubfield_iff.2 (.of_forall fun n => h.left_mem (u n))
  right_mem := by
    rintro ⟨c, hc⟩
    induction c using Germ.inductionOn with | _ u
    change g.mapGerm (D : Filter ι) (u : (D : Filter ι).Germ C) ∈ _
    rw [RingHom.mapGerm_coe]
    exact coe_mem_germSubfield_iff.2 (.of_forall fun n => h.right_mem (u n))
  valuation_eq := by
    rintro ⟨c, hc⟩
    induction c using Germ.inductionOn with | _ u
    change (V'.germ D).valuation (g.mapGerm (D : Filter ι) (u : (D : Filter ι).Germ C)) =
      (V'.germ D).valuation (Germ.map r (i.mapGerm (D : Filter ι) (u : (D : Filter ι).Germ C)))
    rw [RingHom.mapGerm_coe, RingHom.mapGerm_coe, Germ.map_coe]
    exact valuation_germ_eq_iff.2 (.of_forall fun n => h.valuation_eq (u n))
  mem_range {y} := y.inductionOn fun u hu hu' => by
    rw [coe_mem_germSubfield_iff] at hu
    let := i.toAlgebra
    have h1 : IsAlgebraic ((algebraMap C A).mapGerm (D : Filter ι)).fieldRange
        (u : (D : Filter ι).Germ A) := by
      refine isAlgebraic_of_le ?_ hu'
      rintro _ ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    have h2 : ∀ᶠ n in D, ∃ c, i c = u n := by
      filter_upwards [hu, eventually_isAlgebraic_of_isAlgebraic_germ h1] with n hn hn'
      exact h.mem_range hn (isAlgebraic_fieldRange_iff.2 hn')
    obtain ⟨c, hc⟩ := h2.choice
    have h3 : (u : (D : Filter ι).Germ A) = i.mapGerm (D : Filter ι)
        ((c : ι → C) : (D : Filter ι).Germ C) := by
      rw [RingHom.mapGerm_coe]
      exact Germ.coe_eq.2 (hc.mono fun n hn => hn.symm)
    rw [h3] at hu' ⊢
    rw [isAlgebraic_fieldRange_comp_iff] at hu'
    refine ⟨⟨_, hE _ (isAlgebraic_of_le ?_ hu')⟩, rfl⟩
    rintro _ ⟨c, rfl⟩
    exact c.2

end Germ

/-! ### One element -/

section OneElement

variable {A : Type u} {A' : Type*} [Field A] [Field A'] [IsAlgClosed A] [IsAlgClosed A'] {p f : ℕ}
  [Fact p.Prime] [CharP A p] {V : ValuationSubring A} {V' : ValuationSubring A'} {K : Subfield A}
  {K' : Subfield A'} {r : A → A'} {C : Type*} [Field C] {i : C →+* A} {g : C →+* A'}

/-- The embedding theorem for an element `x` that is a limit of elements of `C`. -/
theorem IsBase.exists_forall_of_ultrafilter (h : IsBase V V' K K' r i g)
    (hK : IsTameFixed p f V K) (hK' : IsTameFixed p f V' K') (hf : 0 < f) {x : A} (hx : x ∈ K)
    {D : Ultrafilter i.fieldRange} (hD : ∀ a : A, IsAlgebraic i.fieldRange a →
      ∀ᶠ n : i.fieldRange in D, V.valuation (x - n) < V.valuation (x - a)) {ι : Type*} [Finite ι]
    {w : ι → A} (hw : ∀ j, w j ∈ K)
    (hwx : ∀ j, IsAlgebraic (Subfield.closure (insert x (i.fieldRange : Set A))) (w j))
    (S : Finset (MvPolynomial ι ℤ)) :
    ∃ u : ι → A', (∀ j, u j ∈ K') ∧ (∀ j c, i c = w j → u j = g c) ∧
      ∀ P ∈ S, V'.valuation (MvPolynomial.aeval u P) =
        V'.valuation (r (MvPolynomial.aeval w P)) := by
  classical
  let l : Filter i.fieldRange := D
  let const : A →+* l.Germ A := Germ.constRingHom A l
  let iD : l.Germ C →+* l.Germ A := i.mapGerm l
  -- the element of the ultrapower of `C` that is closest to `x`
  choose γ hγ using fun n : i.fieldRange => n.2
  let c₀ : l.Germ C := (γ : i.fieldRange → C)
  let c : l.Germ A := ((fun n : i.fieldRange => (n : A) : i.fieldRange → A) : l.Germ A)
  have hc₀ : iD c₀ = c := by
    change i.mapGerm l (γ : l.Germ C) = _
    rw [RingHom.mapGerm_coe]
    exact congrArg _ (_root_.funext hγ)
  -- the relative algebraic closure `E` of `C(c₀)`
  let E₀ : Subfield (l.Germ C) :=
    Subfield.closure (insert c₀ ((Germ.constRingHom C l).fieldRange : Set (l.Germ C)))
  let E : Subfield (l.Germ C) := (algebraicClosure E₀ (l.Germ C)).toSubfield
  have hE₀E : E₀ ≤ E := fun y hy =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨y, hy⟩ : E₀))
  have hE (y : l.Germ C) (hy : IsAlgebraic E y) : y ∈ E := mem_algebraicClosure_iff.2
    (isAlgebraic_of_le_algebraicClosure (fun y hy => mem_algebraicClosure_iff.1 hy) hy)
  have hB := h.germ D hE
  have hconstE (c' : C) : (Germ.constRingHom C l c') ∈ E :=
    hE₀E (Subfield.subset_closure (.inr ⟨c', rfl⟩))
  have hc₀E : c₀ ∈ E := hE₀E (Subfield.subset_closure (.inl rfl))
  have hconstK {a : A} (ha : a ∈ K) : const a ∈ germSubfield K D :=
    coe_mem_germSubfield_iff.2 (.of_forall fun _ => ha)
  have hiD (c' : C) : iD (Germ.constRingHom C l c') = const (i c') := RingHom.mapGerm_coe _ _ _
  -- the elements that are algebraic over `E` are algebraic over `C(c)`
  have halg {a : l.Germ A} (ha : IsAlgebraic (iD.comp E.subtype).fieldRange a) :
      IsAlgebraic i.fieldRange⟮c⟯ a := by
    refine isAlgebraic_of_le_algebraicClosure (N := i.fieldRange⟮c⟯.toSubfield) ?_ ha
    rintro _ ⟨y, rfl⟩
    refine isAlgebraic_apply_of_le iD (Subfield.closure_le.2 (Set.insert_subset ?_ ?_))
      (mem_algebraicClosure_iff.1 y.2)
    · change iD c₀ ∈ i.fieldRange⟮c⟯
      rw [hc₀]
      exact mem_adjoin_simple_self i.fieldRange c
    · rintro _ ⟨c', rfl⟩
      change iD _ ∈ i.fieldRange⟮c⟯
      rw [hiD]
      exact i.fieldRange⟮c⟯.algebraMap_mem ⟨i c', c', rfl⟩
  have hnew (a : l.Germ A) (ha : IsAlgebraic (iD.comp E.subtype).fieldRange a) :
      (V.germ D).valuation (const x - c) ≠ (V.germ D).valuation a :=
    valuation_sub_germ_ne hD rfl (halg ha)
  have hxE : const x - c ∈ germSubfield K D := by
    refine sub_mem (hconstK hx) ?_
    exact coe_mem_germSubfield_iff.2 (.of_forall fun n => h.fieldRange_le n.2)
  obtain ⟨u, huK, huC, huP⟩ := (hB.hasExtension_of_valuation_ne (hK.germ D) (hK'.germ D) hf hxE hnew
    (Set.finite_range fun j => const (w j)) (by
      rintro _ ⟨j, rfl⟩
      exact hconstK (hw j)) (by
      rintro _ ⟨j, rfl⟩
      refine isAlgebraic_apply_of_le const
        (Subfield.closure_le.2 (Set.insert_subset ?_ ?_)) (hwx j)
      · have h1 := add_mem (Subfield.subset_closure (.inl rfl) : const x - c ∈ Subfield.closure
          (insert (const x - c) ((iD.comp E.subtype).fieldRange : Set (l.Germ A))))
          (Subfield.subset_closure (.inr ⟨⟨c₀, hc₀E⟩, hc₀⟩))
        rwa [sub_add_cancel] at h1
      · rintro _ ⟨c', rfl⟩
        exact Subfield.subset_closure (.inr ⟨⟨_, hconstE c'⟩, hiD c'⟩))).exists_forall
      (w := fun j => const (w j)) fun j => Set.mem_insert_of_mem _ ⟨j, rfl⟩
  -- functions that represent the elements of the tuple `u`
  choose v hv using fun j => (u j).inductionOn (p := fun y => ∃ g : i.fieldRange → A',
    ((g : i.fieldRange → A') : l.Germ A') = y) fun g => ⟨g, rfl⟩
  obtain rfl : (fun j => ((v j : i.fieldRange → A') : l.Germ A')) = u := _root_.funext hv
  have hv₁ : ∀ᶠ n in D, ∀ j, v j n ∈ K' :=
    eventually_all.2 fun j => coe_mem_germSubfield_iff.1 (huK j)
  have hv₂ : ∀ᶠ n in D, ∀ j c', i c' = w j → v j n = g c' := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : ∃ c', i c' = w j
    · obtain ⟨c', hc'⟩ := hj
      have h1 := huC j ⟨_, hconstE c'⟩ ((hiD c').trans (congrArg const hc'))
      have h2 : g.mapGerm l (Germ.constRingHom C l c') = ((fun _ => g c' : i.fieldRange → A') :
        l.Germ A') := RingHom.mapGerm_coe _ _ _
      filter_upwards [Germ.coe_eq.1 (h1.trans h2)] with n hn c'' hc''
      rw [hn, i.injective (hc''.trans hc'.symm)]
    · exact .of_forall fun n c' hc' => (hj ⟨c', hc'⟩).elim
  have hv₃ : ∀ᶠ n in D, ∀ P ∈ S, V'.valuation (MvPolynomial.aeval (fun j => v j n) P) =
      V'.valuation (r (MvPolynomial.aeval w P)) := by
    refine (eventually_all_finset S).2 fun P _ => ?_
    exact valuation_germ_eq_iff.1 (((congrArg _ (aeval_int_germ_eq D v P)).symm.trans
      (huP P)).trans (congrArg (fun y => (V'.germ D).valuation (Germ.map r y))
        (aeval_int_germ_eq D (fun j _ => w j) P)))
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := (hv₁.and (hv₂.and hv₃)).exists
  exact ⟨fun j => v j n, hn₁, hn₂, hn₃⟩

/-- The embedding theorem for one element `x` and finitely many elements that are algebraic over
`C(x)`. -/
theorem IsBase.exists_forall_valuation_aeval_eq_of_finite (h : IsBase V V' K K' r i g)
    (hK : IsTameFixed p f V K) (hK' : IsTameFixed p f V' K') (hf : 0 < f) {x : A} (hx : x ∈ K)
    {ι : Type*} [Finite ι] {w : ι → A} (hw : ∀ j, w j ∈ K)
    (hwx : ∀ j, IsAlgebraic (Subfield.closure (insert x (i.fieldRange : Set A))) (w j))
    (S : Finset (MvPolynomial ι ℤ)) :
    ∃ u : ι → A', (∀ j, u j ∈ K') ∧ (∀ j c, i c = w j → u j = g c) ∧
      ∀ P ∈ S, V'.valuation (MvPolynomial.aeval u P) =
        V'.valuation (r (MvPolynomial.aeval w P)) := by
  by_cases hxC : x ∈ i.fieldRange
  · -- the elements of the tuple belong to `C`
    have h1 : Subfield.closure (insert x (i.fieldRange : Set A)) ≤ i.fieldRange :=
      Subfield.closure_le.2 (Set.insert_subset hxC subset_rfl)
    choose c hc using fun j => h.mem_range (hw j) (isAlgebraic_of_le h1 (hwx j))
    obtain rfl : i ∘ c = w := _root_.funext hc
    refine ⟨g ∘ c, fun j => h.right_mem _, fun j c' hc' => ?_, fun P _ => ?_⟩
    · rw [i.injective hc']
      rfl
    · rw [← map_aeval_int, ← map_aeval_int, h.valuation_eq]
  by_cases hxv : ∀ c ∈ i.fieldRange, ∃ a, IsAlgebraic i.fieldRange a ∧
      V.valuation (x - c) = V.valuation a
  · obtain ⟨D, hD⟩ := h.exists_ultrafilter hK hf hx hxC hxv
    exact h.exists_forall_of_ultrafilter hK hK' hf hx hD hw hwx S
  · -- the value of `x - c` is new
    push Not at hxv
    obtain ⟨c, hc, hxc⟩ := hxv
    have h1 : Subfield.closure (insert x (i.fieldRange : Set A)) ≤
        Subfield.closure (insert (x - c) (i.fieldRange : Set A)) := by
      refine Subfield.closure_le.2 (Set.insert_subset ?_ fun y hy =>
        Subfield.subset_closure (.inr hy))
      have h2 := add_mem (Subfield.subset_closure (.inl rfl) : x - c ∈ Subfield.closure
        (insert (x - c) (i.fieldRange : Set A))) (Subfield.subset_closure (.inr hc))
      rwa [sub_add_cancel] at h2
    obtain ⟨u, hu, huC, huP⟩ := (h.hasExtension_of_valuation_ne hK hK' hf
      (K.sub_mem hx (h.fieldRange_le hc)) hxc (Set.finite_range w) (by
        rintro _ ⟨j, rfl⟩
        exact hw j) (by
        rintro _ ⟨j, rfl⟩
        exact isAlgebraic_of_le h1 (hwx j))).exists_forall (w := w) fun j =>
          Set.mem_insert_of_mem _ ⟨j, rfl⟩
    exact ⟨u, hu, huC, fun P _ => huP P⟩

/-- **The embedding theorem for one element.** Let `K` and `K'` be fixed fields of tame lifts, and
let `r`, `i : C →+* K`, `g : C →+* K'` be an extension problem. Let `x` be an element of `K`, and
let `w` be a family of elements of `K` that are algebraic over `C(x)`. Then there is a family `u` of
elements of `K'` such that the elements `P u` and `r (P w)` have the same value for finitely many
given polynomials `P` with integer coefficients, and such that `u` agrees with `g` at finitely many
given places at which `w` has values in `C`. -/
theorem IsBase.exists_forall_valuation_aeval_eq (h : IsBase V V' K K' r i g)
    (hK : IsTameFixed p f V K) (hK' : IsTameFixed p f V' K') (hf : 0 < f) {x : A} (hx : x ∈ K)
    {ι : Type*} {w : ι → A} (hw : ∀ j, w j ∈ K)
    (hwx : ∀ j, IsAlgebraic (Subfield.closure (insert x (i.fieldRange : Set A))) (w j))
    (J : Finset ι) (S : Finset (MvPolynomial ι ℤ)) :
    ∃ u : ι → A', (∀ j, u j ∈ K') ∧ (∀ j ∈ J, ∀ c, i c = w j → u j = g c) ∧
      ∀ P ∈ S, V'.valuation (MvPolynomial.aeval u P) =
        V'.valuation (r (MvPolynomial.aeval w P)) := by
  classical
  let J' : Finset ι := J ∪ S.biUnion MvPolynomial.vars
  have hS (P : MvPolynomial ι ℤ) (hP : P ∈ S) :
      ∃ Q : MvPolynomial J' ℤ, MvPolynomial.rename Subtype.val Q = P := by
    refine MvPolynomial.exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective ?_
    rintro j hj
    exact ⟨⟨j, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨P, hP, hj⟩)⟩, rfl⟩
  choose! Q hQ using hS
  obtain ⟨u, hu, huC, huP⟩ := h.exists_forall_valuation_aeval_eq_of_finite hK hK' hf hx
    (w := fun j : J' => w j) (fun j => hw j) (fun j => hwx j) (S.image Q)
  let u' (j : ι) : A' := if hj : j ∈ J' then u ⟨j, hj⟩ else 0
  have hu' : u' ∘ Subtype.val = u := _root_.funext fun j => dite_eq_left j.2
  refine ⟨u', fun j => ?_, fun j hj c hc => ?_, fun P hP => ?_⟩
  · by_cases hj : j ∈ J'
    · simp only [u', dite_eq_left hj]
      exact hu _
    · simp only [u', dite_eq_right hj]
      exact K'.zero_mem
  · have hj' : j ∈ J' := Finset.mem_union_left _ hj
    simp only [u', dite_eq_left hj']
    exact huC ⟨j, hj'⟩ c hc
  · have h1 := huP _ (Finset.mem_image_of_mem Q hP)
    rw [← hu', ← MvPolynomial.aeval_rename, hQ P hP] at h1
    rw [h1, ← hQ P hP, MvPolynomial.aeval_rename, hQ P hP]
    rfl

end OneElement

end P0086
