module

public import Formalized.P0086.General.ValueRoots
public import Formalized.P0086.Tame.ResidueSort
public import Formalized.P0086.Tame.SortMap
import Formalized.Common.ACFStable

/-!
# P0086: types in the value group and in the residue field

Let `a` and `b` be families of elements of two valued fields. They have *the same sort type*
(`P0086.Tame.SameSortType`) if they vanish at the same places, their values have the same type in
the value groups, and their residues have the same type in the residue fields. Here the value of `0`
is replaced by `1`, and the residue of an element outside of the valuation ring is replaced by `0`.

The main result of this file says that types in the two sorts are given by sort maps
(`P0086.Tame.exists_isSortMap`): if families of values and of residues have the types of the
families of all values and all residues of a field `A₁`, then they are given by a map `r` that is a
sort map.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing TauCeti ValuationSubring

universe w

namespace P0086.Tame

attribute [local instance] orderedGroupStructure Ring.compatibleRingOfRing

/-! ### Types in ordered groups and in fields -/

section Group

variable {Γ Δ : Type w} [Group Γ] [LE Γ] [Group Δ] [LE Δ] {ι : Type*} {a : ι → Γ} {b : ι → Δ}

theorem lift_eq_iff_of_sameType (h : orderedGroup.SameType a b) (x y : FreeGroup ι) :
    FreeGroup.lift a x = FreeGroup.lift a y ↔ FreeGroup.lift b x = FreeGroup.lift b y := by
  obtain ⟨s, hs⟩ := exists_term_forall_realize_eq_lift.{_, w} x
  obtain ⟨t, ht⟩ := exists_term_forall_realize_eq_lift.{_, w} y
  have := h (s.equal t)
  rwa [Formula.realize_equal, Formula.realize_equal, hs, hs, ht, ht] at this

theorem lift_le_iff_of_sameType (h : orderedGroup.SameType a b) (x y : FreeGroup ι) :
    FreeGroup.lift a x ≤ FreeGroup.lift a y ↔ FreeGroup.lift b x ≤ FreeGroup.lift b y := by
  obtain ⟨s, hs⟩ := exists_term_forall_realize_eq_lift.{_, w} x
  obtain ⟨t, ht⟩ := exists_term_forall_realize_eq_lift.{_, w} y
  have := h ((s.relabel Sum.inl).le (t.relabel Sum.inl))
  rw [Formula.Realize, Formula.Realize, Term.realize_le, Term.realize_le] at this
  simpa only [Term.realize_relabel, Sum.elim_comp_inl, hs, ht] using this

/-- Roots of members of the generated group. -/
theorem exists_pow_eq_lift_of_sameType (h : orderedGroup.SameType a b) {n : ℕ} {x : FreeGroup ι}
    {c : Γ} (hc : c ^ n = FreeGroup.lift a x) : ∃ d : Δ, d ^ n = FreeGroup.lift b x := by
  obtain ⟨s, hs⟩ := exists_term_forall_realize_eq_lift.{_, w}
    (FreeGroup.of (Sum.inr ()) ^ n : FreeGroup (ι ⊕ Unit))
  obtain ⟨t, ht⟩ := exists_term_forall_realize_eq_lift.{_, w} x
  have key {Θ : Type w} [Group Θ] [LE Θ] (e : ι → Θ) (d : Unit → Θ) :
      (s.equal (t.relabel Sum.inl) : orderedGroup.Formula (ι ⊕ Unit)).Realize (Sum.elim e d) ↔
        d () ^ n = FreeGroup.lift e x := by
    rw [Formula.realize_equal, hs, Term.realize_relabel, Sum.elim_comp_inl, ht, map_pow,
      FreeGroup.lift_apply_of, Sum.elim_inr]
  obtain ⟨d, hd⟩ := h.exists_forall_realize_sumElim (α := Unit) {s.equal (t.relabel Sum.inl)}
    (x := fun _ => c) fun φ hφ => by
      rw [Finset.mem_singleton.1 hφ, key]
      exact hc
  exact ⟨d (), (key b d).1 (hd _ (Finset.mem_singleton_self _))⟩

end Group

/-- Families with the same type in fields satisfy the same polynomial equations. -/
theorem aeval_eq_iff_of_sameType {k l : Type w} [Field k] [Field l] {ι : Type*} {a : ι → k}
    {b : ι → l} (h : Language.ring.SameType a b) (P Q : MvPolynomial ι ℤ) :
    MvPolynomial.aeval a P = MvPolynomial.aeval a Q ↔
      MvPolynomial.aeval b P = MvPolynomial.aeval b Q := by
  have := h (Field.aevalEqZero (P - Q))
  rwa [Field.realize_aevalEqZero, Field.realize_aevalEqZero, map_sub, map_sub, sub_eq_zero,
    sub_eq_zero] at this

/-! ### Sort maps from types -/

section SortMap

variable {A B : Type w} {A₁ : Type*} [Field A] [Field B] [Field A₁] {V : ValuationSubring A}
  {W : ValuationSubring B}

/-- **Sort maps from types.** Let `δ` and `ρ` be families of values and of residues of `(B, W)` that
have the same types as the families of the values and of the residues of the elements of a field
`A₁` that is embedded in `(A, V)`. Then `δ` and `ρ` are the values and the residues of `r y`, for a
sort map `r`. -/
theorem exists_isSortMap (j : A₁ →+* A) {δ : A₁ → W.ValueGroupˣ} {ρ : A₁ → ResidueField W}
    (hδ : orderedGroup.SameType (fun y => valueUnit V (j y)) δ)
    (hρ : Language.ring.SameType (fun y => residueOr V (j y)) ρ) :
    ∃ r : A₁ → B, IsSortMap (V.comap j) W r ∧ (∀ y, r y = 0 ↔ y = 0) ∧
      (∀ y, valueUnit W (r y) = δ y) ∧ ∀ y, residueOr W (r y) = ρ y := by
  -- the relations between the values
  have hmul {x y : A₁} (hx : x ≠ 0) (hy : y ≠ 0) : δ (x * y) = δ x * δ y := by
    have h1 := lift_eq_iff_of_sameType hδ (.of (x * y)) (.of x * .of y)
    simp only [map_mul, FreeGroup.lift_apply_of] at h1
    exact h1.1 (valueUnit_mul ((_root_.map_ne_zero j).2 hx) ((_root_.map_ne_zero j).2 hy))
  have hle {x y : A₁} (hx : x ≠ 0) (hy : y ≠ 0) :
      δ x ≤ δ y ↔ V.valuation (j x) ≤ V.valuation (j y) := by
    have h1 := lift_le_iff_of_sameType hδ (.of x) (.of y)
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of] at h1
    rw [← h1, valueUnit_le_iff ((_root_.map_ne_zero j).2 hx) ((_root_.map_ne_zero j).2 hy)]
  have hone : δ 1 = 1 := by
    have h1 := hmul one_ne_zero (one_ne_zero (α := A₁))
    rw [mul_one] at h1
    exact left_eq_mul.1 h1
  have hzero : δ 0 = 1 := by
    have h1 := lift_eq_iff_of_sameType hδ (.of 0) 1
    simp only [map_one, FreeGroup.lift_apply_of, map_zero, valueUnit_zero] at h1
    exact h1.1 trivial
  have hunit {y : A₁} (hy : y ≠ 0) : δ y = 1 ↔ V.valuation (j y) = 1 := by
    rw [← hone, le_antisymm_iff, hle hy one_ne_zero, hle one_ne_zero hy, map_one, map_one,
      ← le_antisymm_iff]
  -- the relations between the residues
  have hρ0 (y : A₁) : ρ y = 0 ↔ residueOr V (j y) = 0 := by
    have h1 := aeval_eq_iff_of_sameType hρ (MvPolynomial.X y) 0
    simp only [MvPolynomial.aeval_X, map_zero] at h1
    exact h1.symm
  have hρadd {x y : A₁} (hx : j x ∈ V) (hy : j y ∈ V) : ρ (x + y) = ρ x + ρ y := by
    have h1 := aeval_eq_iff_of_sameType hρ (MvPolynomial.X (x + y))
      (MvPolynomial.X x + MvPolynomial.X y)
    simp only [MvPolynomial.aeval_X, map_add] at h1
    exact h1.1 (residueOr_add hx hy)
  have hρmul {x y : A₁} (hx : j x ∈ V) (hy : j y ∈ V) : ρ (x * y) = ρ x * ρ y := by
    have h1 := aeval_eq_iff_of_sameType hρ (MvPolynomial.X (x * y))
      (MvPolynomial.X x * MvPolynomial.X y)
    simp only [MvPolynomial.aeval_X, map_mul] at h1
    exact h1.1 (residueOr_mul hx hy)
  have hρone : ρ 1 = 1 := by
    have h1 := aeval_eq_iff_of_sameType hρ (MvPolynomial.X 1) 1
    simp only [MvPolynomial.aeval_X, map_one, residueOr_one] at h1
    exact h1.1 trivial
  have hres {K : Type w} [Field K] {O : ValuationSubring K} {z : K} (hz : residueOr O z ≠ 0) :
      O.valuation z = 1 := by
    have h1 : z ∈ O := by
      by_contra h
      exact hz (residueOr_of_notMem O h)
    exact le_antisymm ((O.valuation_le_one_iff _).2 h1)
      (not_lt.1 fun h => hz ((residueOr_eq_zero_iff O h1).2 h))
  -- the choice of the map
  classical
  choose b hb0 hb using fun y => exists_valueUnit_eq (W := W) (δ y)
  choose c hcW hc using fun y => exists_residueOr_eq W (ρ y)
  let r (y : A₁) : B := if y = 0 then 0 else if residueOr V (j y) = 0 then b y else c y
  have hr0 : r 0 = 0 := ite_eq_left rfl
  have hrb {y : A₁} (hy : y ≠ 0) (h : residueOr V (j y) = 0) : r y = b y :=
    (ite_eq_right hy).trans (ite_eq_left h)
  have hrc {y : A₁} (hy : y ≠ 0) (h : residueOr V (j y) ≠ 0) : r y = c y :=
    (ite_eq_right hy).trans (ite_eq_right h)
  have hcv {y : A₁} (h : residueOr V (j y) ≠ 0) : W.valuation (c y) = 1 :=
    hres (by rwa [hc, ne_eq, hρ0])
  have hr (y : A₁) : r y = 0 ↔ y = 0 := by
    refine ⟨fun h => ?_, fun h => h ▸ hr0⟩
    by_contra hy
    by_cases h1 : residueOr V (j y) = 0
    · exact hb0 y ((hrb hy h1).symm.trans h)
    · have h2 := hcv h1
      rw [← hrc hy h1, h, map_zero] at h2
      exact zero_ne_one h2
  have hrv (y : A₁) : valueUnit W (r y) = δ y := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hr0, valueUnit_zero, hzero]
    by_cases h1 : residueOr V (j y) = 0
    · rw [hrb hy h1, hb]
    · have h2 : c y ≠ 0 := fun h => hy ((hr y).1 ((hrc hy h1).trans h))
      rw [hrc hy h1, (hunit hy).2 (hres h1)]
      exact Units.ext (by rw [coe_valueUnit W h2, hcv h1, Units.val_one])
  have hrr (y : A₁) : residueOr W (r y) = ρ y := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hr0, residueOr_zero, eq_comm, hρ0, map_zero, residueOr_zero]
    by_cases h1 : residueOr V (j y) = 0
    · rw [hrb hy h1, (hρ0 y).2 h1]
      by_contra h2
      have h3 : δ y = 1 := by
        rw [← hb]
        exact Units.ext (by rw [coe_valueUnit W (hb0 y), hres h2, Units.val_one])
      have h4 := (hunit hy).1 h3
      exact h4.not_lt ((residueOr_eq_zero_iff V ((V.valuation_le_one_iff _).1 h4.le)).1 h1)
    · rw [hrc hy h1, hc]
  refine ⟨r, ?_, hr, hrv, hrr⟩
  -- the values of `r`
  have hle' (x y : A₁) : W.valuation (r x) ≤ W.valuation (r y) ↔
      V.valuation (j x) ≤ V.valuation (j y) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hr0]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hr0, hr, hx]
    rw [← valueUnit_le_iff ((hr x).not.2 hx) ((hr y).not.2 hy), hrv, hrv, hle hx hy]
  have hr1 : W.valuation (r 1) = 1 := by
    rw [← coe_valueUnit W ((hr 1).not.2 one_ne_zero), hrv, hone, Units.val_one]
  have hmem {x : A₁} (hx : j x ∈ V) : r x ∈ W := by
    rw [← valuation_le_one_iff, ← hr1, hle', map_one, map_one, valuation_le_one_iff]
    exact hx
  refine ⟨hr0, fun x y => (hle' x y).trans (V.valuation_comap_le_iff j).symm, fun x y => ?_,
    fun x y hx hy => ?_, fun x y hx hy => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_mul, hr0, zero_mul]
    rcases eq_or_ne y 0 with rfl | hy
    · rw [mul_zero, hr0, mul_zero]
    rw [map_mul, ← coe_valueUnit W ((hr x).not.2 hx), ← coe_valueUnit W ((hr y).not.2 hy),
      ← coe_valueUnit W ((hr _).not.2 (mul_ne_zero hx hy)), hrv, hrv, hrv, hmul hx hy,
      Units.val_mul]
  · have hx' : j x ∈ V := hx
    have hy' : j y ∈ V := hy
    have hxy : j (x + y) ∈ V := (V.comap j).add_mem _ _ hx hy
    rw [← residueOr_eq_iff W (hmem hxy) (W.add_mem _ _ (hmem hx') (hmem hy')),
      residueOr_add (hmem hx') (hmem hy'), hrr, hrr, hrr, hρadd hx' hy']
  · have hx' : j x ∈ V := hx
    have hy' : j y ∈ V := hy
    have hxy : j (x * y) ∈ V := (V.comap j).mul_mem _ _ hx hy
    rw [← residueOr_eq_iff W (hmem hxy) (W.mul_mem _ _ (hmem hx') (hmem hy')),
      residueOr_mul (hmem hx') (hmem hy'), hrr, hrr, hrr, hρmul hx' hy']
  · have h1 : j 1 ∈ V := (V.comap j).one_mem
    rw [← residueOr_eq_iff W (hmem h1) W.one_mem, hrr, hρone, residueOr_one]

end SortMap

/-! ### Families with the same sort type -/

/-- Two families `a` and `b` of elements of the valued fields `(A, V)` and `(B, W)` have *the same
sort type* if they vanish at the same places, their values have the same type in the value groups,
and their residues have the same type in the residue fields. -/
structure SameSortType {A B : Type w} [Field A] [Field B] {ι : Type*} (V : ValuationSubring A)
    (W : ValuationSubring B) (a : ι → A) (b : ι → B) : Prop where
  /-- The families vanish at the same places. -/
  eq_zero_iff (i : ι) : a i = 0 ↔ b i = 0
  /-- The values have the same type. -/
  value : orderedGroup.SameType (fun i => valueUnit V (a i)) fun i => valueUnit W (b i)
  /-- The residues have the same type. -/
  residue : Language.ring.SameType (fun i => residueOr V (a i)) fun i => residueOr W (b i)

section SameSortType

variable {A B : Type w} [Field A] [Field B] {ι ι' : Type*} {V : ValuationSubring A}
  {W : ValuationSubring B} {a : ι → A} {b : ι → B}

namespace SameSortType

theorem symm (h : SameSortType V W a b) : SameSortType W V b a :=
  ⟨fun i => (h.eq_zero_iff i).symm, h.value.symm, h.residue.symm⟩

theorem comp (h : SameSortType V W a b) (s : ι' → ι) : SameSortType V W (a ∘ s) (b ∘ s) :=
  ⟨fun i => h.eq_zero_iff (s i), h.value.comp s, h.residue.comp s⟩

/-- Families with the same sort type have the same comparison of values. -/
theorem valuation_le_iff (h : SameSortType V W a b) (i j : ι) :
    W.valuation (b i) ≤ W.valuation (b j) ↔ V.valuation (a i) ≤ V.valuation (a j) := by
  by_cases hi : a i = 0
  · simp [hi, (h.eq_zero_iff i).1 hi]
  by_cases hj : a j = 0
  · simp [hj, (h.eq_zero_iff j).1 hj, hi, (h.eq_zero_iff i).not.1 hi]
  have h1 := lift_le_iff_of_sameType h.value (.of i) (.of j)
  rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, valueUnit_le_iff hi hj,
    valueUnit_le_iff ((h.eq_zero_iff i).not.1 hi) ((h.eq_zero_iff j).not.1 hj)] at h1
  exact h1.symm

/-- Homomorphisms with the same sort type induce the same valuation ring. -/
theorem comap_eq {C : Type*} [Field C] {i : C →+* A} {g : C →+* B} (h : SameSortType V W i g) :
    W.comap g = V.comap i := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← W.valuation_le_one_iff,
    ← V.valuation_le_one_iff]
  simpa using h.valuation_le_iff x 1

/-- If the values of `C` are closed under division in the value group of `A`, then this is also true
in the value group of `B`. -/
theorem exists_valuation_eq {C : Type*} [Field C] {i : C →+* A} {g : C →+* B}
    (h : SameSortType V W i g)
    (hpure : ∀ (y : A) (n : ℕ) (c : C), n ≠ 0 → V.valuation (y ^ n) = V.valuation (i c) →
      ∃ c' : C, V.valuation y = V.valuation (i c'))
    (y : B) (n : ℕ) (c : C) (hn : n ≠ 0) (hy : W.valuation (y ^ n) = W.valuation (g c)) :
    ∃ c' : C, W.valuation y = W.valuation (g c') := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero, W.valuation.zero_iff] at hy
    exact ⟨0, by rw [eq_zero_of_pow_eq_zero hy, map_zero g]⟩
  have hic : i c ≠ 0 := (_root_.map_ne_zero i).2 hc
  -- the value of `c` is an `n`-th power in the value group of `A`
  obtain ⟨d, hd⟩ := exists_pow_eq_lift_of_sameType h.symm.value (n := n) (x := .of c)
    (c := valueUnit W y) (by
      rw [FreeGroup.lift_apply_of]
      exact valueUnit_pow_eq_of_valuation_pow_eq hn (by rw [← map_pow, hy]))
  obtain ⟨z, hz, rfl⟩ := exists_valueUnit_eq d
  rw [FreeGroup.lift_apply_of] at hd
  have h1 : V.valuation (z ^ n) = V.valuation (i c) := by
    have h2 := congrArg Units.val hd
    rwa [Units.val_pow_eq_pow_val, coe_valueUnit V hz, coe_valueUnit V hic, ← map_pow] at h2
  obtain ⟨c', hc'⟩ := hpure z n c hn h1
  -- so it is the value of `c' ^ n`
  have h2 : W.valuation (g (c' ^ n)) = W.valuation (g c) := by
    have h3 : V.valuation (i (c' ^ n)) = V.valuation (i c) := by
      rw [← h1, map_pow, map_pow, map_pow, hc']
    exact le_antisymm ((h.valuation_le_iff _ _).2 h3.le) ((h.valuation_le_iff _ _).2 h3.ge)
  refine ⟨c', (pow_left_inj₀ zero_le zero_le hn).1 ?_⟩
  rw [← map_pow, ← map_pow, hy, ← h2, map_pow g]

end SameSortType

/-- A homomorphism whose values and residues are given by a map with the same sort type has this
sort type. -/
theorem SameSortType.of_sub_lt {C : Type*} [Field C] {i : C →+* A} {r : C → B}
    (hr : SameSortType V W i r) {h : C →+* B} (hv : ∀ y, W.valuation (h y) = W.valuation (r y))
    (hs : ∀ y, i y ∈ V → W.valuation (h y - r y) < 1) : SameSortType V W i h := by
  have h1 (y : C) : valueUnit W (h y) = valueUnit W (r y) := valueUnit_congr (hv y)
  have hr1 : W.valuation (r 1) = 1 := by
    have h2 := lift_eq_iff_of_sameType hr.value (.of 1) 1
    simp only [map_one, FreeGroup.lift_apply_of] at h2
    have h3 : valueUnit W (r 1) = 1 :=
      h2.1 (Units.ext (by rw [coe_valueUnit V one_ne_zero, map_one, Units.val_one]))
    have h4 : r 1 ≠ 0 := (hr.eq_zero_iff 1).not.1 (by rw [map_one]; exact one_ne_zero)
    rw [← coe_valueUnit W h4, h3, Units.val_one]
  have hmem (y : C) : r y ∈ W ↔ i y ∈ V := by
    rw [← W.valuation_le_one_iff, ← hr1, ← V.valuation_le_one_iff]
    refine (hr.valuation_le_iff y 1).trans ?_
    rw [map_one, map_one]
  have hmem' (y : C) : h y ∈ W ↔ r y ∈ W := by
    rw [← W.valuation_le_one_iff, hv, W.valuation_le_one_iff]
  have h2 (y : C) : residueOr W (h y) = residueOr W (r y) := by
    by_cases hy : i y ∈ V
    · have h3 := (hmem y).2 hy
      exact (residueOr_eq_iff W ((hmem' y).2 h3) h3).2 (hs y hy)
    · have h3 := (hmem y).not.2 hy
      rw [residueOr_of_notMem W h3, residueOr_of_notMem W ((hmem' y).not.2 h3)]
  refine ⟨fun y => ?_, ?_, ?_⟩
  · rw [hr.eq_zero_iff, ← W.valuation.zero_iff, ← W.valuation.zero_iff, hv]
  · rw [funext h1]
    exact hr.value
  · rw [funext h2]
    exact hr.residue

end SameSortType

end P0086.Tame
