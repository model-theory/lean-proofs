module

public import Formalized.Common.ValueTranscendental.Cut
public import Formalized.Common.ValuedExtension
public import Formalized.Common.ValuedFieldAut
public import Formalized.P0086.General.Density
public import Formalized.P0086.General.ValueMap

/-!
# P0086: the embedding theorem for an element with a new value

Let `K` and `K'` be fixed fields of tame lifts in the valued fields `(A, V)` and `(A', V')`, and
let `r`, `i : C →+* K`, `g : C →+* K'` be an extension problem (`P0086.IsBase`). Let `x` be an
element of `K` whose value is not the value of an element that is algebraic over `C`. We prove that
`g` extends to every finite set of elements of `K` that are algebraic over `C(x)`
(`P0086.IsBase.hasExtension_of_valuation_ne`).

## The proof

Let `M` be the algebraic closure of `C` in `A`, and let `z` be a generator of the values of
`M(x, T)` that lies in `K`. The map `g` extends to `M`, and then to an embedding `ψ` of the valued
field `A` with `ψ z = r z`; here we may assume that `A` is algebraic over `C(x)`. Let `κ'` be an
automorphism of `(A', V')` that fixes the elements of `K'`. The embeddings `κ' ∘ ψ` and `ψ` agree on
`C(z)`, so they differ by an automorphism `θ` of `(A, V)` over `C(z)`. By density `θ` agrees on `M`
with a limit of the group that defines `K`. So the stability theorem shows that `θ` fixes the
elements of `T` (`P0086.IsTameFixed.apply_eq_of_forall_valuation_eq`). Hence `κ'` fixes `ψ w` for
`w` in `T`.
-/

@[expose] public section

open HahnField IntermediateField MulAction Polynomial

universe u

namespace P0086

/-! ### Automorphisms over the generator -/

section Fix

variable {A : Type*} [Field A] {p f : ℕ} {V : ValuationSubring A} {K C : Subfield A}

/-- The fixed field of a tame lift is the fixed field of a group of automorphisms of the valued
field. -/
theorem IsTameFixed.exists_subgroup (hK : IsTameFixed p f V K) :
    ∃ G : Subgroup (RingAut A), G ≤ V.valuedAut ∧ ∀ x, x ∈ K ↔ ∀ g ∈ G, g x = x := by
  obtain ⟨σ, I, h, hKI⟩ := hK
  refine ⟨Subgroup.closure (insert σ I), ?_, fun x => ⟨fun hx g hg => ?_, fun hx => ?_⟩⟩
  · rw [Subgroup.closure_le, Set.insert_subset_iff]
    exact ⟨h.isFrobeniusLift.mem_iff, fun ι hι => (h.isTame.isFrobeniusLift ι hι).mem_iff⟩
  · have h1 : insert σ (I : Set (RingAut A)) ⊆ (stabilizer (RingAut A) x : Set (RingAut A)) := by
      rw [Set.insert_subset_iff]
      exact ⟨((hKI x).1 hx).1, fun ι hι => ((hKI x).1 hx).2 ι hι⟩
    exact (Subgroup.closure_le _).2 h1 hg
  · exact (hKI x).2 ⟨hx σ (Subgroup.subset_closure (Set.mem_insert _ _)), fun ι hι =>
      hx ι (Subgroup.subset_closure (Set.mem_insert_of_mem _ hι))⟩

variable [IsAlgClosed A] [Fact p.Prime] [CharP A p] {M : Type*} [Field M] [IsAlgClosed M]
  [Algebra M A]

/-- Let `C` be relatively algebraically closed in the fixed field `K` of a tame lift, and let `M` be
the algebraic closure of `C`. Let `z` and `w` be elements of `K`, where `z` has a new value, `w` is
algebraic over `M(z)`, and `M(z, w)` has no other values than `M(z)`. Then `w` is fixed by every
automorphism of the valued field that fixes `C` and `z`. -/
theorem IsTameFixed.apply_eq_of_forall_valuation_eq (hK : IsTameFixed p f V K) (hC : C ≤ K)
    (hC' : ∀ y ∈ K, IsAlgebraic C y → y ∈ C)
    (hM : ∀ y : A, IsAlgebraic C y ↔ y ∈ (algebraMap M A).fieldRange)
    (hKA : ∀ y : A, IsAlgebraic K y) {z w : A} (hz : z ∈ K) (hw : w ∈ K)
    (hzM : ∀ a : M, V.valuation z ≠ V.valuation (algebraMap M A a)) (hwz : IsAlgebraic M⟮z⟯ w)
    (hv : ∀ y ∈ M⟮z, w⟯, y ≠ 0 →
      ∃ (a : M) (n : ℤ), V.valuation y = V.valuation (algebraMap M A a) * V.valuation z ^ n)
    {θ : RingAut A} (hθ : θ ∈ V.valuedAut) (hθC : ∀ c ∈ C, θ c = c) (hθz : θ z = z) : θ w = w := by
  obtain ⟨G, hGV, hGK⟩ := hK.exists_subgroup
  have hfin (y : A) : (orbit G y).Finite :=
    finite_orbit_of_isAlgebraic (fun g hg x hx => (hGK x).1 hx g hg) (hKA y)
  have hGM : ∀ g ∈ G, ∀ y ∈ (algebraMap M A).fieldRange, g y ∈ (algebraMap M A).fieldRange :=
    fun g hg y hy => (hM _).1 (isAlgebraic_apply (g : A →+* A)
      (fun c : C => ⟨c, (hGK c).1 (hC c.2) g hg⟩) ((hM _).2 hy))
  -- a limit of the group that agrees with `θ` on `M`
  obtain ⟨κ, hκ, hκθ⟩ := exists_isLimitOf hfin (S := (algebraMap M A).fieldRange) (θ := θ) <| by
    intro X hX hXM
    have := hX.to_subtype
    obtain ⟨g, hg, hgX⟩ := exists_mem_forall_apply_eq hGM (θ := (θ : A →+* A))
      (fun y hy hyG => hθC y (hC' y ((hGK y).2 hyG) ((hM y).2 hy))) (κ := X) (x := Subtype.val)
      (fun y => hXM y.2) (finite_orbit_pi_of_isAlgebraic (C := K)
        (fun g hg x hx => (hGK x).1 hx g hg) fun y => hKA y)
    exact ⟨g, hg, fun y hy => hgX ⟨y, hy⟩⟩
  have hκK {y : A} (hy : y ∈ K) : κ y = y := hκ.apply_eq_self ((hGK y).1 hy)
  have hκV : κ ∈ V.valuedAut := fun y => by
    obtain ⟨g, hg, hgy⟩ := hκ.exists_apply_eq y
    rw [← hgy]
    exact hGV hg y
  -- the quotient of `θ` and the limit fixes `M` and `z`
  have hτ (a : M) : (κ⁻¹ * θ) (algebraMap M A a) = algebraMap M A a := by
    rw [RingAut.mul_apply, ← hκθ _ ⟨a, rfl⟩]
    exact κ.symm_apply_apply _
  have hτz : (κ⁻¹ * θ) z = z := by
    rw [RingAut.mul_apply, hθz]
    exact κ.injective ((κ.apply_symm_apply z).trans (hκK hz).symm)
  have h := V.apply_eq_of_forall_valuation_eq p hzM hwz hv
    (AlgEquiv.ofCommutes (κ⁻¹ * θ : RingAut A) hτ) hτz
    ((V.valuedAut.mul_mem (V.valuedAut.inv_mem hκV) hθ :))
  have h1 : (κ⁻¹ * θ) w = w := h
  rw [RingAut.mul_apply] at h1
  have h2 := congrArg κ h1
  rw [hκK hw] at h2
  exact (κ.apply_symm_apply (θ w)).symm.trans h2

end Fix

/-! ### The extension -/

section Extension

variable {A : Type u} {A' : Type*} [Field A] [Field A'] [IsAlgClosed A] [IsAlgClosed A'] {p f : ℕ}
  [Fact p.Prime] [CharP A p] {V : ValuationSubring A} {V' : ValuationSubring A'} {K : Subfield A}
  {K' : Subfield A'} {r : A → A'} {C : Type*} [Field C] {i : C →+* A} {g : C →+* A'}

omit [IsAlgClosed A] [IsAlgClosed A'] in
/-- Let `ψ` be an embedding of the valued field `M` that extends `g`, where the elements of `M` are
algebraic over `C`. Then the value of an element `z` of `K` is compared with the values of `M` in
the same way as the value of `r z` is compared with the values of the image of `ψ`. -/
theorem IsBase.valuation_lt_iff_of_isAlgebraic (h : IsBase V V' K K' r i g) {M : Type*} [Field M]
    [Algebra M A] {ψ : M →+* A'} (hψV : V'.comap ψ = V.comap (algebraMap M A)) {i' : C →+* M}
    (hi : ∀ c, algebraMap M A (i' c) = i c) (hψ : ∀ c, ψ (i' c) = g c) {a : M}
    (ha : IsAlgebraic i.fieldRange (algebraMap M A a)) {z : A} (hz : z ∈ K) :
    (V'.valuation (r z) < V'.valuation (ψ a) ↔ V.valuation z < V.valuation (algebraMap M A a)) ∧
      (V'.valuation (r z) = V'.valuation (ψ a) ↔
        V.valuation z = V.valuation (algebraMap M A a)) := by
  have hr := h.isValueMap
  obtain ⟨n, ⟨_, c, rfl⟩, hn, -, hc⟩ :=
    V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic ha
  change V.valuation (algebraMap M A a) ^ n = V.valuation (i c) at hc
  have h1 : V'.valuation (ψ a) ^ n = V'.valuation (r (i c)) := by
    rw [← map_pow, ← map_pow, ← h.valuation_eq, ← hψ, ← ValuationSubring.valuation_comap_eq_iff,
      hψV, ValuationSubring.valuation_comap_eq_iff, map_pow, map_pow, hi, hc]
  constructor
  · rw [← pow_lt_pow_iff_left₀ zero_le zero_le hn.ne', h1, ← hr.map_pow hz,
      hr.lt_iff (K.pow_mem hz n) (h.left_mem c), map_pow, ← hc,
      pow_lt_pow_iff_left₀ zero_le zero_le hn.ne']
  · rw [← pow_left_inj₀ zero_le zero_le hn.ne', h1, ← hr.map_pow hz,
      hr.eq_iff (K.pow_mem hz n) (h.left_mem c), map_pow, ← hc,
      pow_left_inj₀ zero_le zero_le hn.ne']

/-- **The embedding theorem for a new value**, first version. Let `K` and `K'` be fixed fields of
tame lifts, and let `x` be an element of `K` whose value is not the value of an element that is
algebraic over the base `C`. If all elements of `A` are algebraic over `C(x)`, then `g` extends to
every finite set of elements of `K`. -/
theorem IsBase.hasExtension_of_valuation_ne_of_isAlgebraic (h : IsBase V V' K K' r i g)
    (hK : IsTameFixed p f V K) (hK' : IsTameFixed p f V' K') (hf : 0 < f) {x : A} (hx : x ∈ K)
    (hxC : ∀ a, IsAlgebraic i.fieldRange a → V.valuation x ≠ V.valuation a)
    (halg : ∀ y : A, IsAlgebraic (Subfield.closure (insert x (i.fieldRange : Set A))) y) {T : Set A}
    (hTfin : T.Finite) (hT : T ⊆ K) : h.HasExtension (insert x T) := by
  have hr := h.isValueMap
  let M := algebraicClosure i.fieldRange A
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed i.fieldRange
  have hM (y : A) : IsAlgebraic i.fieldRange y ↔ y ∈ (algebraMap M A).fieldRange := by
    rw [← mem_algebraicClosure_iff]
    exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  have hMalg (a : M) : IsAlgebraic i.fieldRange (algebraMap M A a) := (hM _).2 ⟨a, rfl⟩
  have hxM (a : M) : V.valuation x ≠ V.valuation (algebraMap M A a) := hxC _ (hMalg a)
  let i' : C →+* M := (algebraMap i.fieldRange M).comp i.rangeRestrictField
  have hi (c : C) : algebraMap M A (i' c) = i c := rfl
  have hCM {E : Subfield A} (hE : ∀ c, i c ∈ E) (hxE : x ∈ E) (y : A) : IsAlgebraic E y := by
    refine isAlgebraic_of_le (Subfield.closure_le.2 (Set.insert_subset hxE ?_)) (halg y)
    rintro _ ⟨c, rfl⟩
    exact hE c
  have hMx (y : A) : IsAlgebraic M⟮x⟯ y :=
    hCM (E := M⟮x⟯.toSubfield) (fun c => M⟮x⟯.algebraMap_mem (i' c)) (mem_adjoin_simple_self M x) y
  -- a generator of the values
  obtain ⟨z, hzL, hzK, hzM, hzalg, hgen⟩ := hK.exists_generator hf h.fieldRange_le hM hx hxM
    hTfin hT fun w _ => hMx w
  -- the extension of `g` to `M`
  have : Algebra.IsAlgebraic (algebraMap i.fieldRange M).fieldRange M :=
    ⟨fun a => isAlgebraic_fieldRange_iff.2 (Algebra.IsAlgebraic.isAlgebraic a)⟩
  obtain ⟨ψ₀, hψ₀, hψ₀V⟩ := (V.comap (algebraMap M A)).exists_ringHom_comap_eq V' i' g
    (fun c d => by
      rw [ValuationSubring.valuation_comap_le_iff, hi, hi]
      exact h.le_iff c d) (algebraMap i.fieldRange M).fieldRange (by
      rintro _ ⟨⟨_, c, rfl⟩, rfl⟩
      exact ⟨c, 1, by rw [map_one, div_one]; rfl⟩)
  let := ψ₀.toAlgebra
  have hz' (a : M) := h.valuation_lt_iff_of_isAlgebraic hψ₀V hi hψ₀ (hMalg a) hzK
  -- the elements of `A` are algebraic over `C(z)`
  have hzA (y : A) : IsAlgebraic (Subfield.closure (insert z (i.fieldRange : Set A))) y := by
    let E := algebraicClosure (Subfield.closure (insert z (i.fieldRange : Set A))) A
    have hE (y : A) (hy : IsAlgebraic E.toSubfield y) : y ∈ E := by
      have : Algebra.IsAlgebraic (Subfield.closure (insert z (i.fieldRange : Set A))) E := by
        infer_instance
      exact mem_algebraicClosure_iff.2 (IsAlgebraic.restrictScalars _ (S := E) hy)
    have hCE : i.fieldRange ≤ E.toSubfield := fun c hc => mem_algebraicClosure_iff.2
      (isAlgebraic_algebraMap (⟨c, Subfield.subset_closure (.inr hc)⟩ :
        Subfield.closure (insert z (i.fieldRange : Set A))))
    have hME (a : M) : algebraMap M A a ∈ E := hE _ (isAlgebraic_of_le hCE (hMalg a))
    have hzE : z ∈ E := mem_algebraicClosure_iff.2
      (isAlgebraic_algebraMap (⟨z, Subfield.subset_closure (.inl rfl)⟩ :
        Subfield.closure (insert z (i.fieldRange : Set A))))
    have hMzE : M⟮z⟯.toSubfield ≤ E.toSubfield := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | hy)
      exacts [hME a, (Set.mem_singleton_iff.1 hy) ▸ hzE]
    have hxE : x ∈ E := hE x (isAlgebraic_of_le hMzE (hzalg x (Set.mem_insert _ _)))
    exact mem_algebraicClosure_iff.1 (hE y (hCM (fun c => hCE ⟨c, rfl⟩) hxE y))
  -- the extension of `g` to `A`
  have : Algebra.IsAlgebraic M⟮z⟯.toSubfield A := ⟨fun y => by
    refine isAlgebraic_of_le (Subfield.closure_le.2 (Set.insert_subset ?_ ?_)) (hzA y)
    · exact mem_adjoin_simple_self M z
    · rintro _ ⟨c, rfl⟩
      exact M⟮z⟯.algebraMap_mem (i' c)⟩
  obtain ⟨ψ, hψ, hψV⟩ := V.exists_ringHom_comap_eq V' (aeval z : M[X] →ₐ[M] A).toRingHom
    (aeval (r z) : M[X] →ₐ[M] A').toRingHom
    (ValuationSubring.valuation_aeval_le_iff_of_lt_iff
      (fun a => by
        have h1 := SetLike.ext_iff.1 hψ₀V a
        exact h1.symm) hzM (fun a => (hz' a).2.not.2 (hzM a)) fun a => (hz' a).1.symm)
    M⟮z⟯.toSubfield (fun y hy => (mem_adjoin_simple_iff M y).1 hy)
  have hψM (a : M) : ψ (algebraMap M A a) = ψ₀ a := by
    have h1 := hψ (Polynomial.C a)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C] at h1
    exact h1
  have hψz : ψ z = r z := by simpa using hψ X
  have hψC (c : C) : ψ (i c) = g c := by rw [← hi, hψM, hψ₀]
  have hψle (y y' : A) : V'.valuation (ψ y) ≤ V'.valuation (ψ y') ↔
      V.valuation y ≤ V.valuation y' := by
    rw [← ValuationSubring.valuation_comap_le_iff, hψV]
  -- the embedding maps the elements of `insert x T` to elements of `K'`
  have hψK {w : A} (hw : w ∈ insert x T) : ψ w ∈ K' := by
    obtain ⟨G', hG'V, hG'K⟩ := hK'.exists_subgroup
    refine (hG'K _).2 fun κ hκ => ?_
    have hwL : w ∈ adjoin M (insert x T) := subset_adjoin _ _ hw
    have hwK : w ∈ K := (Set.insert_subset hx hT) hw
    let E := Subfield.closure (insert z (i.fieldRange : Set A))
    have hEalg : Algebra.IsAlgebraic E A := ⟨hzA⟩
    have : IsAlgClosure E A := ⟨inferInstance, inferInstance⟩
    obtain ⟨θ, hθ⟩ := exists_algEquiv_apply_eq (E := E) ((κ : A' →+* A').comp ψ) ψ fun y => by
      have h1 : E ≤ ((κ : A' →+* A').comp ψ).eqLocusField ψ := by
        refine Subfield.closure_le.2 (Set.insert_subset ?_ ?_)
        · change κ (ψ z) = ψ z
          rw [hψz]
          exact (hG'K _).1 (hr.mem hzK) κ hκ
        · rintro _ ⟨c, rfl⟩
          change κ (ψ (i c)) = ψ (i c)
          rw [hψC]
          exact (hG'K _).1 (h.right_mem c) κ hκ
      exact h1 y.2
    have hθV : (θ : RingAut A) ∈ V.valuedAut := fun y => by
      have h1 (y : A) : ψ y ∈ V' ↔ y ∈ V := by rw [← ValuationSubring.mem_comap, hψV]
      change θ y ∈ V ↔ y ∈ V
      rw [← h1, ← h1, ← hθ]
      exact hG'V hκ (ψ y)
    have hθw : θ w = w := hK.apply_eq_of_forall_valuation_eq h.fieldRange_le
      (fun y hy hy' => h.mem_range hy hy') hM (hCM (fun c => h.left_mem c) hx) hzK hwK hzM
      (hzalg w hw) (fun y hy hy0 => hgen y (adjoin_le_iff.2 (by
        rintro _ (rfl | rfl)
        exacts [hzL, hwL]) hy) hy0) hθV
      (fun c hc => θ.commutes ⟨c, Subfield.subset_closure (.inr hc)⟩)
      (θ.commutes ⟨z, Subfield.subset_closure (.inl rfl)⟩)
    have h2 := hθ w
    rw [hθw] at h2
    exact h2
  -- the solution
  let L := Subfield.closure ((i.fieldRange : Set A) ∪ insert x T)
  have hLK : L ≤ K := Subfield.closure_le.2
    (Set.union_subset h.fieldRange_le (Set.insert_subset hx hT))
  have hLM {y : A} (hy : y ∈ L) : y ∈ adjoin M (insert x T) := by
    refine (Subfield.closure_le (t := (adjoin M (insert x T)).toSubfield)).2
      (Set.union_subset ?_ (subset_adjoin _ _)) hy
    rintro _ ⟨c, rfl⟩
    exact (adjoin M (insert x T)).algebraMap_mem (i' c)
  have hLK' {y : A} (hy : y ∈ L) : ψ y ∈ K' := by
    refine (Subfield.closure_le (t := K'.comap ψ)).2 (Set.union_subset ?_ fun w hw => hψK hw) hy
    rintro _ ⟨c, rfl⟩
    change ψ (i c) ∈ K'
    rw [hψC]
    exact h.right_mem c
  refine ⟨L, inferInstance, L.subtype, ψ.comp L.subtype, fun y => hLK y.2, fun y => hLK' y.2,
    fun c => ⟨⟨i c, Subfield.subset_closure (.inl ⟨c, rfl⟩)⟩, rfl, hψC c⟩,
    fun w hw => ⟨⟨w, Subfield.subset_closure (.inr hw)⟩, rfl⟩, fun y => ?_⟩
  -- the values
  change V'.valuation (ψ y) = V'.valuation (r y)
  rcases eq_or_ne (y : A) 0 with h0 | h0
  · rw [h0, map_zero, map_zero, hr.map_zero]
  obtain ⟨a, n, han⟩ := hgen y (hLM y.2) h0
  have hz0 : z ≠ 0 := V.ne_zero_of_forall_valuation_ne hzM
  have hvz : V.valuation z ^ n ≠ 0 := zpow_ne_zero n (V.valuation.ne_zero_iff.2 hz0)
  have hyz : (y : A) / z ^ n ∈ K := K.div_mem (hLK y.2) (K.zpow_mem hzK n)
  obtain ⟨c, hcK, hcC, hc⟩ := hK.exists_valuation_eq hf h.fieldRange_le (hMalg a) hyz
    (by rw [map_div₀, map_zpow₀, han, mul_div_cancel_right₀ _ hvz])
  obtain ⟨c, rfl⟩ := h.mem_range hcK hcC
  have h1 : V.valuation (y : A) = V.valuation (i c * z ^ n) := by
    rw [map_mul, hc, map_div₀, map_zpow₀, div_mul_cancel₀ _ hvz]
  have h2 : V'.valuation (ψ y) = V'.valuation (ψ (i c * z ^ n)) :=
    le_antisymm ((hψle _ _).2 h1.le) ((hψle _ _).2 h1.ge)
  rw [h2, map_mul, map_zpow₀, hψC, hψz, map_mul, map_zpow₀, h.valuation_eq,
    ← hr.map_zpow hzK, ← hr.map_mul (h.left_mem c) (K.zpow_mem hzK n)]
  exact (hr.eq_iff (K.mul_mem (h.left_mem c) (K.zpow_mem hzK n)) (hLK y.2)).2 h1.symm

/-- **The embedding theorem for a new value.** Let `K` and `K'` be fixed fields of tame lifts, and
let `x` be an element of `K` whose value is not the value of an element that is algebraic over the
base `C`. Then `g` extends to every finite set of elements of `K` that are algebraic over `C(x)`. -/
theorem IsBase.hasExtension_of_valuation_ne (h : IsBase V V' K K' r i g)
    (hK : IsTameFixed p f V K) (hK' : IsTameFixed p f V' K') (hf : 0 < f) {x : A} (hx : x ∈ K)
    (hxC : ∀ a, IsAlgebraic i.fieldRange a → V.valuation x ≠ V.valuation a) {T : Set A}
    (hTfin : T.Finite) (hT : T ⊆ K)
    (hTx : ∀ w ∈ T, IsAlgebraic (Subfield.closure (insert x (i.fieldRange : Set A))) w) :
    h.HasExtension (insert x T) := by
  -- the algebraic closure `B` of `C(x)` in `A`
  let N := Subfield.closure (insert x (i.fieldRange : Set A))
  let B := algebraicClosure N A
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed N
  let e : B →+* A := algebraMap B A
  have he (y : A) : y ∈ e.fieldRange ↔ IsAlgebraic N y := by
    rw [← mem_algebraicClosure_iff]
    exact ⟨by rintro ⟨a, rfl⟩; exact a.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have hNK : N ≤ K := Subfield.closure_le.2 (Set.insert_subset hx h.fieldRange_le)
  have hiN (c : C) : i c ∈ N := Subfield.subset_closure (.inr ⟨c, rfl⟩)
  let iB : C →+* B := (algebraMap N B).comp (i.codRestrict N hiN)
  have hiB : e.comp iB = i := rfl
  have halgB {y : B} : IsAlgebraic iB.fieldRange y ↔ IsAlgebraic i.fieldRange (e y) := by
    rw [← isAlgebraic_fieldRange_comp_iff iB e, hiB]
  have hB : IsBase (V.comap e) V' (K.comap e) K' (r ∘ e) iB g :=
    { isValueMap := h.isValueMap.comp e
      left_mem := h.left_mem
      right_mem := h.right_mem
      mem_range := fun {y} hy hy' => by
        obtain ⟨c, hc⟩ := h.mem_range hy (halgB.1 hy')
        exact ⟨c, e.injective hc⟩
      valuation_eq := h.valuation_eq }
  have hxN : x ∈ N := Subfield.subset_closure (.inl rfl)
  let xB : B := algebraMap N B ⟨x, hxN⟩
  have : CharP B p := e.charP e.injective p
  obtain ⟨L, _, j, h', hj, hh', hjC, hjT, hv⟩ := hB.hasExtension_of_valuation_ne_of_isAlgebraic
    (hK.comap e he hNK) hK' hf (x := xB) hx
    (fun a ha => (ValuationSubring.valuation_comap_eq_iff _ _).not.2 (hxC _ (halgB.1 ha)))
    (fun y => by
      let NB := Subfield.closure (insert xB (iB.fieldRange : Set B))
      have h1 : N ≤ (e.comp NB.subtype).fieldRange := by
        refine Subfield.closure_le.2 (Set.insert_subset ?_ ?_)
        · exact ⟨⟨xB, Subfield.subset_closure (.inl rfl)⟩, rfl⟩
        · rintro _ ⟨c, rfl⟩
          exact ⟨⟨iB c, Subfield.subset_closure (.inr ⟨c, rfl⟩)⟩, rfl⟩
      have h2 := (isAlgebraic_fieldRange_comp_iff NB.subtype e).1
        (isAlgebraic_of_le h1 ((he (e y)).1 ⟨y, rfl⟩))
      refine isAlgebraic_of_le ?_ h2
      rintro _ ⟨c, rfl⟩
      exact c.2) (hTfin.preimage e.injective.injOn) (T := e ⁻¹' T) fun w hw => hT hw
  refine ⟨L, inferInstance, e.comp j, h', hj, hh', fun c => ?_, fun w hw => ?_, hv⟩
  · obtain ⟨y, hy, hy'⟩ := hjC c
    exact ⟨y, congrArg e hy, hy'⟩
  · rcases hw with rfl | hw
    · obtain ⟨y, hy⟩ := hjT xB (Set.mem_insert _ _)
      exact ⟨y, congrArg e hy⟩
    · obtain ⟨b, rfl⟩ := (he w).2 (hTx w hw)
      obtain ⟨y, hy⟩ := hjT b (Set.mem_insert_of_mem _ hw)
      exact ⟨y, congrArg e hy⟩

end Extension

end P0086
