module

public import Formalized.Common.ValueTranscendental.Stability
public import Formalized.P0086.General.TameLift
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# P0086: the retraction to the fixed field of a tame lift

Let `I` be a tame group of automorphisms of the field `A` of characteristic `p`. The number of
elements of a finite orbit of `I` is prime to `p`, so we can take the mean of the orbit
(`P0086.mean`). It is fixed by `I`, and it is at least as close to all fixed points of `I` as the
elements of the orbit. Together with the traces for Frobenius lifts we obtain approximations of
algebraic elements by elements of the fixed field `K` of a tame lift.

## Main results

Let `K` be the fixed field of a tame lift, and let `C` be a subfield of `K`.

* `P0086.IsTameFixed.exists_forall_valuation_sub_le`: for every element `a` that is algebraic over
  `C` there is an element of `K` that is algebraic over `C` and at least as close to all elements of
  `K` as `a`.
* `P0086.IsTameFixed.exists_valuation_eq`: every value of `K` that is the value of an algebraic
  element over `C` is the value of an algebraic element over `C` in `K`.
* `P0086.IsTameFixed.exists_valuation_sub_lt_one`: the residue field of `K` has `p ^ f` elements.
* `P0086.IsTameFixed.mem_of_isAlgebraic`: a subfield that is relatively algebraically closed in `K`
  is relatively algebraically closed in every fixed field of a tame lift that contains it and has
  the same values of algebraic elements.
-/

@[expose] public section

open HahnField MulAction Polynomial

namespace P0086

/-! ### Residues -/

/-- Let `V` be a valuation ring of an algebraically closed field. If `x ^ q - x` has the residue
`0`, then `x` has the same residue as a root of `X ^ q - X`. -/
theorem exists_pow_eq_and_valuation_sub_lt_one {A : Type*} [Field A] [IsAlgClosed A]
    (V : ValuationSubring A) {q : ℕ} (hq : 1 < q) {x : A} (h : V.valuation (x ^ q - x) < 1) :
    ∃ ζ : A, ζ ^ q = ζ ∧ V.valuation (x - ζ) < 1 := by
  have hmonic : (X ^ q - X : A[X]).Monic := by
    refine monic_X_pow_sub ?_
    rw [degree_X]
    exact_mod_cast hq
  have hsplit := (IsAlgClosed.splits (X ^ q - X : A[X])).eq_prod_roots_of_monic hmonic
  have h2 := congrArg (eval x) hsplit
  rw [eval_multiset_prod, Multiset.map_map] at h2
  by_contra! hc
  refine h.not_ge ?_
  have h4 : V.valuation (x ^ q - x) =
      ((X ^ q - X : A[X]).roots.map fun ζ => V.valuation (x - ζ)).prod := by
    have h5 := congrArg V.valuation h2
    simpa [map_multiset_prod, Multiset.map_map, Function.comp_def] using h5
  rw [h4]
  refine Multiset.one_le_prod_of_one_le ?_
  intro γ hγ
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 hγ
  refine hc ζ ?_
  have h6 := (mem_roots'.1 hζ).2
  rw [IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero] at h6
  exact h6

/-! ### Orbits of tame groups -/

/-- Let `G` be a group acting on `X` such that every `g` fixes all points that are fixed by `g ^ p`.
Then the number of elements of a finite orbit is not divisible by `p`. -/
theorem not_dvd_ncard_orbit {G X : Type*} [Group G] [MulAction G X] {p : ℕ} [Fact p.Prime]
    (h : ∀ (g : G) (x : X), g ^ p • x = x → g • x = x) {x : X} (hx : (orbit G x).Finite) :
    ¬ p ∣ (orbit G x).ncard := by
  intro hp
  have := hx.to_subtype
  have hker : (toPermHom G (orbit G x)).ker ≤ stabilizer G x := fun g hg => by
    have h1 := congrArg (fun π => ((π ⟨x, mem_orbit_self x⟩ : orbit G x) : X))
      (MonoidHom.mem_ker.1 hg)
    exact h1
  rw [← index_stabilizer] at hp
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := exists_prime_orderOf_dvd_card' p
    ((hp.trans (Subgroup.index_dvd_of_le hker)).trans (Subgroup.index_ker _).dvd)
  have hg' : toPermHom G (orbit G x) g ^ p = 1 := by
    have := pow_orderOf_eq_one (⟨_, g, rfl⟩ : (toPermHom G (orbit G x)).range)
    rw [hg] at this
    exact congrArg Subtype.val this
  have hg1 : toPermHom G (orbit G x) g = 1 := by
    ext y
    refine h g y ?_
    have h1 := congrArg (fun π => ((π y : orbit G x) : X)) hg'
    rw [← map_pow] at h1
    exact h1
  have h2 : orderOf (⟨_, g, rfl⟩ : (toPermHom G (orbit G x)).range) = 1 :=
    orderOf_eq_one_iff.2 (Subtype.ext hg1)
  exact (Fact.out : p.Prime).ne_one (hg.symm.trans h2)

section Finite

variable {A : Type*} [Field A] {C : Subfield A} {G : Subgroup (RingAut A)}

/-- The orbits of algebraic elements over a field of fixed points are finite. -/
theorem finite_orbit_of_isAlgebraic (hG : ∀ g ∈ G, ∀ x ∈ C, g x = x) {b : A}
    (hb : IsAlgebraic C b) : (orbit G b).Finite := by
  refine ((minpoly C b).rootSet_finite A).subset ?_
  rintro _ ⟨g, rfl⟩
  have h := Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id C)
    (ψ := ((g : RingAut A) : A →+* A)) (by ext x; exact (hG g g.2 x x.2).symm) (minpoly C b) b
  rw [minpoly.aeval, map_zero, Polynomial.map_id] at h
  exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hb.isIntegral, h.symm⟩

/-- The orbits of tuples of algebraic elements over a field of fixed points are finite. -/
theorem finite_orbit_pi_of_isAlgebraic (hG : ∀ g ∈ G, ∀ x ∈ C, g x = x) {κ : Type*} [Finite κ]
    {b : κ → A} (hb : ∀ i, IsAlgebraic C (b i)) : (orbit G b).Finite := by
  refine (Set.Finite.pi' fun i => finite_orbit_of_isAlgebraic hG (hb i)).subset ?_
  rintro _ ⟨g, rfl⟩ i
  exact ⟨g, rfl⟩

end Finite

/-! ### The mean of an orbit -/

section Mean

variable {A : Type*} [Field A] {p : ℕ} {V : ValuationSubring A} {I : Subgroup (RingAut A)} {b : A}

/-- The *mean* of the orbit of `b` under the group `I`. -/
noncomputable def mean (I : Subgroup (RingAut A)) (b : A) : A :=
  (∑ᶠ y ∈ orbit I b, y) / (orbit I b).ncard

theorem apply_mean {ι : RingAut A} (hι : ι ∈ I) (hb : (orbit I b).Finite) :
    ι (mean I b) = mean I b := by
  have h : ι (∑ᶠ y ∈ orbit I b, y) = ∑ᶠ y ∈ orbit I b, y := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hb, map_sum]
    refine Finset.sum_nbij ι (fun y hy => ?_) ι.injective.injOn (fun y hy => ?_) fun _ _ => rfl
    · rw [Set.Finite.mem_toFinset] at hy ⊢
      exact mem_orbit_of_mem_orbit (⟨ι, hι⟩ : I) hy
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hy
      refine ⟨ι⁻¹ y, ?_, ι.apply_symm_apply y⟩
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact mem_orbit_of_mem_orbit (⟨ι, hι⟩ : I)⁻¹ hy
  rw [mean, map_div₀, h, map_natCast]

theorem mean_mem {S : Subfield A} (hS : ∀ ι ∈ I, ∀ y ∈ S, ι y ∈ S) (hb : b ∈ S) :
    mean I b ∈ S := by
  refine S.div_mem (finsum_mem_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) ?_)
    (natCast_mem S _)
  rintro _ ⟨ι, rfl⟩
  exact hS ι ι.2 b hb

variable [Fact p.Prime] [CharP A p]

theorem IsTame.natCast_ncard_orbit_ne_zero (h : IsTame p V I) (hb : (orbit I b).Finite) :
    ((orbit I b).ncard : A) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff A p]
  exact not_dvd_ncard_orbit (fun (ι : I) a => h.apply_eq ι ι.2 a) hb

theorem IsTame.mean_sub (h : IsTame p V I) (hb : (orbit I b).Finite) (c : A) :
    mean I b - c = (∑ y ∈ hb.toFinset, (y - c)) / (orbit I b).ncard := by
  have h0 := h.natCast_ncard_orbit_ne_zero hb
  rw [mean, finsum_mem_eq_finite_toFinset_sum _ hb, Finset.sum_sub_distrib, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hb, nsmul_eq_mul]
  field_simp

theorem IsTame.valuation_mean_sub_le (h : IsTame p V I) (hb : (orbit I b).Finite) {c : A}
    {γ : V.ValueGroup} (hc : ∀ y ∈ orbit I b, V.valuation (y - c) ≤ γ) :
    V.valuation (mean I b - c) ≤ γ := by
  rw [h.mean_sub hb, map_div₀, V.valuation_natCast_eq_one p
    (h.natCast_ncard_orbit_ne_zero hb), div_one]
  exact V.valuation.map_sum_le fun y hy => hc y (hb.mem_toFinset.1 hy)

theorem IsTame.valuation_mean_sub_lt (h : IsTame p V I) (hb : (orbit I b).Finite) {c : A}
    {γ : V.ValueGroup} (hc : ∀ y ∈ orbit I b, V.valuation (y - c) < γ) :
    V.valuation (mean I b - c) < γ := by
  rw [h.mean_sub hb, map_div₀, V.valuation_natCast_eq_one p
    (h.natCast_ncard_orbit_ne_zero hb), div_one]
  exact V.valuation.map_sum_lt ((zero_le.trans_lt (hc b (mem_orbit_self b))).ne')
    fun y hy => hc y (hb.mem_toFinset.1 hy)

/-- Some power of `ι` fixes a given element with a finite orbit. -/
theorem exists_iterate_eq_of_finite_orbit {G : Subgroup (RingAut A)} {g : RingAut A} (hg : g ∈ G)
    (hb : (orbit G b).Finite) : ∃ r, 0 < r ∧ g^[r] b = b := by
  have h : (stabilizer G b).index ≠ 0 := by
    rw [index_stabilizer]
    exact (Set.ncard_pos hb).2 (nonempty_orbit b) |>.ne'
  obtain ⟨r, hr, -, hr'⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h ⟨g, hg⟩
  refine ⟨r, hr, ?_⟩
  rw [← RingAut.coe_pow]
  exact hr'

omit [Fact p.Prime] [CharP A p] in
/-- The elements of a tame group preserve the values of all elements with finite orbits. -/
theorem IsTame.valuation_apply (h : IsTame p V I) {ι : RingAut A} (hι : ι ∈ I)
    (hb : (orbit I b).Finite) : V.valuation (ι b) = V.valuation b := by
  obtain ⟨r, hr, hr'⟩ := exists_iterate_eq_of_finite_orbit hι hb
  exact (h.isFrobeniusLift ι hι).valuation_apply hr hr'

/-- The mean of an orbit is at least as close to a fixed point as the elements of the orbit. -/
theorem IsTame.valuation_mean_sub_le_of_forall_apply_eq (h : IsTame p V I)
    (hb : (orbit I b).Finite) {x : A} (hx : ∀ ι ∈ I, ι x = x) :
    V.valuation (mean I b - x) ≤ V.valuation (b - x) := by
  have hfin : (orbit I (b - x)).Finite := by
    refine (hb.image (· - x)).subset ?_
    rintro _ ⟨κ, rfl⟩
    refine ⟨_, ⟨κ, rfl⟩, ?_⟩
    change (κ : RingAut A) b - x = (κ : RingAut A) (b - x)
    rw [map_sub, hx κ κ.2]
  refine h.valuation_mean_sub_le hb ?_
  rintro _ ⟨ι, rfl⟩
  change V.valuation ((ι : RingAut A) b - x) ≤ _
  rw [← h.valuation_apply ι.2 hfin, map_sub (ι : RingAut A), hx ι ι.2]

/-- The mean commutes with the subtraction of fixed points. -/
theorem IsTame.mean_sub_of_forall_apply_eq (hb : (orbit I b).Finite) {x : A}
    (hx : ∀ ι ∈ I, ι x = x) (h0 : ((orbit I b).ncard : A) ≠ 0) :
    mean I (b - x) = mean I b - x := by
  have horb : orbit I (b - x) = (· - x) '' orbit I b := by
    ext y
    constructor
    · rintro ⟨κ, rfl⟩
      refine ⟨_, ⟨κ, rfl⟩, ?_⟩
      change (κ : RingAut A) b - x = (κ : RingAut A) (b - x)
      rw [map_sub, hx κ κ.2]
    · rintro ⟨_, ⟨κ, rfl⟩, rfl⟩
      refine ⟨κ, ?_⟩
      change (κ : RingAut A) (b - x) = (κ : RingAut A) b - x
      rw [map_sub, hx κ κ.2]
  have hinj : Function.Injective fun y : A => y - x := sub_left_injective
  rw [mean, mean, horb, Set.ncard_image_of_injective _ hinj, finsum_mem_image hinj.injOn,
    finsum_mem_sub_distrib _ _ hb, finsum_mem_eq_finite_toFinset_sum (fun _ => x) hb,
    Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hb, nsmul_eq_mul]
  field_simp

end Mean

/-! ### Approximation in the fixed field -/

section Approximation

variable {A : Type*} [Field A] [IsAlgClosed A] {p f : ℕ} [Fact p.Prime] [CharP A p]
  {V : ValuationSubring A} {σ : RingAut A} {I : Subgroup (RingAut A)}

omit [IsAlgClosed A] in
/-- The elements of a tame group fix the elements of finite fields. -/
theorem IsTame.apply_eq_of_pow_eq (h : IsTame p V I) {ι : RingAut A} (hι : ι ∈ I) {n : ℕ}
    (hn : 0 < n) {ζ : A} (hζ : ζ ^ p ^ n = ζ) : ι ζ = ζ := by
  have h1 : IsFrobeniusLift (p ^ 0) V ι := by simpa using h.isFrobeniusLift ι hι
  simpa using h1.apply_eq_pow hn hζ

omit [IsAlgClosed A] [Fact p.Prime] [CharP A p] in
/-- The automorphism `σ` maps the fixed points of `I` to fixed points of `I`. -/
theorem IsTameLift.apply_apply (h : IsTameLift p f V σ I) {y : A} (hy : ∀ ι ∈ I, ι y = y)
    {ι : RingAut A} (hι : ι ∈ I) : ι (σ y) = σ y := by
  have h1 := congrArg σ (hy _ (h.conj_mem ι hι))
  rwa [RingAut.mul_apply, RingAut.mul_apply, ← RingAut.mul_apply σ, mul_inv_cancel,
    RingAut.one_apply] at h1

/-- The subfield of the fixed points of the group `I`. -/
def fixedSubfield (I : Subgroup (RingAut A)) : Subfield A :=
  FixedPoints.subfield I A

omit [IsAlgClosed A] in
theorem mem_fixedSubfield_iff {x : A} : x ∈ fixedSubfield I ↔ ∀ ι ∈ I, ι x = x :=
  ⟨fun h ι hι => h ⟨ι, hι⟩, fun h ι => h ι ι.2⟩

/-- Let `(σ, I)` be a tame lift, and let `a` be an element with finite orbits. Then there is a
common fixed point `c` of `σ` and `I` that is at least as close to every common fixed point as `a`.
It lies in every subfield `S` with finite orbits that is mapped to itself by `σ` and `I` and
contains `a` and the finite fields. -/
theorem IsTameLift.exists_forall_valuation_sub_le (h : IsTameLift p f V σ I) (hf : 0 < f)
    {S : Subfield A} (hσS : ∀ y ∈ S, σ y ∈ S) (hIS : ∀ ι ∈ I, ∀ y ∈ S, ι y ∈ S)
    (hζS : ∀ (n : ℕ) (ζ : A), 0 < n → ζ ^ p ^ n = ζ → ζ ∈ S)
    (hσ : ∀ y ∈ S, ∃ r, 0 < r ∧ σ^[r] y = y) (hI : ∀ y ∈ S, (orbit I y).Finite) {a : A}
    (ha : a ∈ S) :
    ∃ c ∈ S, σ c = c ∧ (∀ ι ∈ I, ι c = c) ∧
      ∀ x, σ x = x → (∀ ι ∈ I, ι x = x) → V.valuation (x - c) ≤ V.valuation (x - a) := by
  have hm : mean I a ∈ S := mean_mem hIS ha
  obtain ⟨r, hr, hr'⟩ := hσ _ hm
  obtain ⟨c, hc, hle, hcS⟩ := h.isFrobeniusLift.exists_forall_valuation_sub_le hf hr hr'
  have hc' : c ∈ S ⊓ fixedSubfield I := by
    refine hcS _ (fun y hy => ⟨hσS y hy.1, ?_⟩)
      ⟨hm, mem_fixedSubfield_iff.2 fun ι hι => apply_mean hι (hI a ha)⟩ fun ζ hζ => ?_
    · exact mem_fixedSubfield_iff.2 fun ι hι => h.apply_apply (mem_fixedSubfield_iff.1 hy.2) hι
    · have hfr : 0 < f * r := Nat.mul_pos hf hr
      exact ⟨hζS _ _ hfr hζ, mem_fixedSubfield_iff.2 fun ι hι =>
        h.isTame.apply_eq_of_pow_eq hι hfr hζ⟩
  refine ⟨c, hc'.1, hc, mem_fixedSubfield_iff.1 hc'.2, fun x hx hx' => (hle x hx).trans ?_⟩
  rw [V.valuation.map_sub_swap x, V.valuation.map_sub_swap x]
  exact h.isTame.valuation_mean_sub_le_of_forall_apply_eq (hI a ha) hx'

/-- Let `(σ, I)` be a tame lift, and let `y` be an element with finite orbits such that `ι y / y`
has the residue `1` for all `ι` in `I`. Then there is a common fixed point `u` of `σ` and `I` with
the same value as `y`. It lies in every subfield `S` with finite orbits that is mapped to itself by
`σ` and `I` and contains `y` and the finite fields. -/
theorem IsTameLift.exists_valuation_eq (h : IsTameLift p f V σ I) (hf : 0 < f)
    {S : Subfield A} (hσS : ∀ y ∈ S, σ y ∈ S) (hIS : ∀ ι ∈ I, ∀ y ∈ S, ι y ∈ S)
    (hζS : ∀ (n : ℕ) (ζ : A), 0 < n → ζ ^ p ^ n = ζ → ζ ∈ S)
    (hσ : ∀ y ∈ S, ∃ r, 0 < r ∧ σ^[r] y = y) (hI : ∀ y ∈ S, (orbit I y).Finite) {y : A}
    (hy : y ∈ S) (hy' : ∀ ι ∈ I, V.valuation (ι y - y) < V.valuation y) :
    ∃ u ∈ S, σ u = u ∧ (∀ ι ∈ I, ι u = u) ∧ V.valuation u = V.valuation y := by
  have hm : mean I y ∈ S := mean_mem hIS hy
  have hmI : ∀ ι ∈ I, ι (mean I y) = mean I y := fun ι hι => apply_mean hι (hI y hy)
  have hmv : V.valuation (mean I y) = V.valuation y := by
    have h1 : V.valuation (mean I y - y) < V.valuation y := by
      refine h.isTame.valuation_mean_sub_lt (hI y hy) ?_
      rintro _ ⟨ι, rfl⟩
      exact hy' ι ι.2
    have h2 := V.valuation.map_add_eq_of_lt_left h1
    rwa [add_sub_cancel] at h2
  obtain ⟨r, hr, hr'⟩ := hσ _ hm
  obtain ⟨ζ, hζ, hζ', hv⟩ := h.isFrobeniusLift.exists_valuation_orbitSum_eq hf hr hr'
  have hfr : 0 < f * r := Nat.mul_pos hf hr
  have hu : orbitSum σ r (ζ * mean I y) ∈ S ⊓ fixedSubfield I := by
    refine orbitSum_mem (S := S ⊓ fixedSubfield I) (fun y hy => ⟨hσS y hy.1, ?_⟩) r
      ⟨S.mul_mem (hζS _ _ hfr hζ) hm, mem_fixedSubfield_iff.2 fun ι hι => ?_⟩
    · exact mem_fixedSubfield_iff.2 fun ι hι => h.apply_apply (mem_fixedSubfield_iff.1 hy.2) hι
    · rw [map_mul, hmI ι hι, h.isTame.apply_eq_of_pow_eq hι hfr hζ]
  exact ⟨_, hu.1, apply_orbitSum hζ', mem_fixedSubfield_iff.1 hu.2, hv.trans hmv⟩

end Approximation

/-! ### Algebraic elements over a subfield of the fixed field -/

section Algebraic

variable {A : Type*} [Field A] [IsAlgClosed A] {p f : ℕ} [Fact p.Prime] [CharP A p]
  {V : ValuationSubring A} {K C : Subfield A}

omit [IsAlgClosed A] [CharP A p] in
/-- The elements of finite fields are algebraic over every subfield. -/
theorem isAlgebraic_of_pow_eq {n : ℕ} (hn : 0 < n) {ζ : A} (hζ : ζ ^ p ^ n = ζ) :
    IsAlgebraic C ζ :=
  ⟨X ^ p ^ n - X, X_pow_sub_X_ne_zero (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt),
    by simp [hζ]⟩

/-- Let `K` be the fixed field of a tame lift, and let `C` be a subfield of `K`. For every element
`a` that is algebraic over `C` there is an element `c` of `K` that is algebraic over `C` and at
least as close to all elements of `K` as `a`. -/
theorem IsTameFixed.exists_forall_valuation_sub_le (hK : IsTameFixed p f V K) (hf : 0 < f)
    (hC : C ≤ K) {a : A} (ha : IsAlgebraic C a) :
    ∃ c ∈ K, IsAlgebraic C c ∧ ∀ x ∈ K, V.valuation (x - c) ≤ V.valuation (x - a) := by
  obtain ⟨σ, I, h, hKI⟩ := hK
  have hσC (c : C) : σ c = c := ((hKI c).1 (hC c.2)).1
  have hIC : ∀ ι ∈ I, ∀ c ∈ C, ι c = c := fun ι hι c hc => ((hKI c).1 (hC hc)).2 ι hι
  obtain ⟨c, hcS, hσc, hIc, hc⟩ := h.exists_forall_valuation_sub_le hf
    (S := (algebraicClosure C A).toSubfield)
    (fun y hy => mem_algebraicClosure_iff.2 (isAlgebraic_apply (σ : A →+* A)
      (fun c : C => ⟨c, hσC c⟩) (mem_algebraicClosure_iff.1 hy)))
    (fun ι hι y hy => mem_algebraicClosure_iff.2 (isAlgebraic_apply (ι : A →+* A)
      (fun c : C => ⟨c, hIC ι hι c c.2⟩) (mem_algebraicClosure_iff.1 hy)))
    (fun n ζ hn hζ => mem_algebraicClosure_iff.2 (isAlgebraic_of_pow_eq hn hζ))
    (fun y hy => exists_iterate_eq_of_isAlgebraic σ hσC (mem_algebraicClosure_iff.1 hy))
    (fun y hy => finite_orbit_of_isAlgebraic hIC (mem_algebraicClosure_iff.1 hy))
    (mem_algebraicClosure_iff.2 ha)
  exact ⟨c, (hKI c).2 ⟨hσc, hIc⟩, mem_algebraicClosure_iff.1 hcS, fun x hx =>
    hc x ((hKI x).1 hx).1 ((hKI x).1 hx).2⟩

/-- Let `K` be the fixed field of a tame lift, and let `C` be a subfield of `K`. If the value of an
element `a` that is algebraic over `C` is a value of `K`, then it is the value of an element of `K`
that is algebraic over `C`. -/
theorem IsTameFixed.exists_valuation_eq (hK : IsTameFixed p f V K) (hf : 0 < f) (hC : C ≤ K)
    {a x : A} (ha : IsAlgebraic C a) (hx : x ∈ K) (h : V.valuation x = V.valuation a) :
    ∃ c ∈ K, IsAlgebraic C c ∧ V.valuation c = V.valuation x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, K.zero_mem, isAlgebraic_zero, rfl⟩
  obtain ⟨σ, I, hσI, hKI⟩ := hK
  have hσC (c : C) : σ c = c := ((hKI c).1 (hC c.2)).1
  have hIC : ∀ ι ∈ I, ∀ c ∈ C, ι c = c := fun ι hι c hc => ((hKI c).1 (hC hc)).2 ι hι
  have hvx : V.valuation x ≠ 0 := V.valuation.ne_zero_iff.2 hx0
  obtain ⟨c, hcS, hσc, hIc, hc⟩ := hσI.exists_valuation_eq hf
    (S := (algebraicClosure C A).toSubfield)
    (fun y hy => mem_algebraicClosure_iff.2 (isAlgebraic_apply (σ : A →+* A)
      (fun c : C => ⟨c, hσC c⟩) (mem_algebraicClosure_iff.1 hy)))
    (fun ι hι y hy => mem_algebraicClosure_iff.2 (isAlgebraic_apply (ι : A →+* A)
      (fun c : C => ⟨c, hIC ι hι c c.2⟩) (mem_algebraicClosure_iff.1 hy)))
    (fun n ζ hn hζ => mem_algebraicClosure_iff.2 (isAlgebraic_of_pow_eq hn hζ))
    (fun y hy => exists_iterate_eq_of_isAlgebraic σ hσC (mem_algebraicClosure_iff.1 hy))
    (fun y hy => finite_orbit_of_isAlgebraic hIC (mem_algebraicClosure_iff.1 hy))
    (mem_algebraicClosure_iff.2 ha) fun ι hι => by
      have hax : a / x ∈ V := by
        rw [← V.valuation_le_one_iff, map_div₀, h, div_self (h ▸ hvx)]
      have h1 := (hσI.isTame.isFrobeniusLift ι hι).lt_one _ hax
      rw [pow_one, map_div₀ ι, ((hKI x).1 hx).2 ι hι, ← sub_div, map_div₀,
        div_lt_one₀ (pos_iff_ne_zero.2 hvx)] at h1
      rwa [← h]
  exact ⟨c, (hKI c).2 ⟨hσc, hIc⟩, mem_algebraicClosure_iff.1 hcS, hc.trans h.symm⟩

/-- Let `C` be relatively algebraically closed in the fixed field `K` of a tame lift. If a power of
a value of `K` is a value of `C`, then the value itself is a value of `C`. -/
theorem IsTameFixed.exists_valuation_eq_of_pow_eq (hK : IsTameFixed p f V K) (hf : 0 < f)
    (hC : C ≤ K) (hC' : ∀ x ∈ K, IsAlgebraic C x → x ∈ C) {x c : A} (hx : x ∈ K) (hc : c ∈ C)
    {n : ℕ} (hn : n ≠ 0) (h : V.valuation x ^ n = V.valuation c) :
    ∃ c' ∈ C, V.valuation c' = V.valuation x := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
  have haC : IsAlgebraic C a := by
    refine ⟨X ^ n - Polynomial.C ⟨c, hc⟩, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C, ha]
    exact sub_self c
  have hv : V.valuation x = V.valuation a := by
    rw [← ha, map_pow] at h
    exact (pow_left_inj₀ zero_le zero_le hn).1 h
  obtain ⟨c', hc', hc'C, hvc'⟩ := hK.exists_valuation_eq hf hC haC hx hv
  exact ⟨c', hC' c' hc' hc'C, hvc'⟩

omit [IsAlgClosed A] in
/-- The roots of `X ^ q - X` lie in the fixed field of a tame lift, `q = p ^ f`. -/
theorem IsTameFixed.mem_of_pow_eq (hK : IsTameFixed p f V K) (hf : 0 < f) {ζ : A}
    (hζ : ζ ^ p ^ f = ζ) : ζ ∈ K := by
  obtain ⟨σ, I, h, hKI⟩ := hK
  exact (hKI ζ).2 ⟨(h.isFrobeniusLift.apply_eq_pow hf hζ).trans hζ, fun ι hι =>
    h.isTame.apply_eq_of_pow_eq hι hf hζ⟩

omit [CharP A p] in
/-- The residue field of the fixed field of a tame lift has `q = p ^ f` elements: every element of
the valuation ring has the same residue as a root of `X ^ q - X`. -/
theorem IsTameFixed.exists_valuation_sub_lt_one (hK : IsTameFixed p f V K) (hf : 0 < f) {x : A}
    (hx : x ∈ K) (hxV : V.valuation x ≤ 1) : ∃ ζ : A, ζ ^ p ^ f = ζ ∧ V.valuation (x - ζ) < 1 := by
  obtain ⟨σ, I, h, hKI⟩ := hK
  have h1 := h.isFrobeniusLift.lt_one x ((V.valuation_le_one_iff x).1 hxV)
  rw [((hKI x).1 hx).1, V.valuation.map_sub_swap] at h1
  exact exists_pow_eq_and_valuation_sub_lt_one V
    (Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt) h1

/-- Let `C` be relatively algebraically closed in the fixed field `K` of a tame lift. If an element
`y` that is algebraic over `C` has no best approximation in `C`, except possibly itself, then it
lies in `C`. -/
theorem IsTameFixed.mem_of_forall_exists_lt (hK : IsTameFixed p f V K) (hf : 0 < f) (hC : C ≤ K)
    (hC' : ∀ x ∈ K, IsAlgebraic C x → x ∈ C) {y : A} (hy : IsAlgebraic C y)
    (h : ∀ c ∈ C, y ≠ c → ∃ c' ∈ C, V.valuation (y - c') < V.valuation (y - c)) : y ∈ C := by
  obtain ⟨c, hcK, hcC, hc⟩ := hK.exists_forall_valuation_sub_le hf hC hy
  have hcC' := hC' c hcK hcC
  by_contra hyC
  obtain ⟨c', hc', hlt⟩ := h c hcC' fun h => hyC (h ▸ hcC')
  have h1 := hc c' (hC hc')
  rw [V.valuation.map_sub_swap c' y] at h1
  have h2 := V.valuation.map_add_lt hlt (h1.trans_lt hlt)
  rw [sub_add_sub_cancel] at h2
  exact h2.false

/-- Let `K` and `K₂` be fixed fields of tame lifts, and let `C` be a subfield of both fields that is
relatively algebraically closed in `K`. If the values of the elements of `K₂` that are algebraic
over `C` are values of `C`, then `C` is relatively algebraically closed in `K₂`. -/
theorem IsTameFixed.mem_of_isAlgebraic (hK : IsTameFixed p f V K) (hf : 0 < f) (hC : C ≤ K)
    (hC' : ∀ x ∈ K, IsAlgebraic C x → x ∈ C) {K₂ : Subfield A} (hK₂ : IsTameFixed p f V K₂)
    (hC₂ : C ≤ K₂)
    (hv : ∀ x ∈ K₂, IsAlgebraic C x → ∃ c ∈ C, V.valuation c = V.valuation x) {y : A}
    (hy : y ∈ K₂) (hyC : IsAlgebraic C y) : y ∈ C := by
  refine hK.mem_of_forall_exists_lt hf hC hC' hyC fun c hc hne => ?_
  have hcA : IsAlgebraic C c := isAlgebraic_algebraMap (⟨c, hc⟩ : C)
  obtain ⟨c₁, hc₁, hv₁⟩ := hv (y - c) (K₂.sub_mem hy (hC₂ hc)) (hyC.sub hcA)
  have h0 : V.valuation c₁ ≠ 0 := by
    rw [hv₁, V.valuation.ne_zero_iff, sub_ne_zero]
    exact hne
  have hc₁0 : c₁ ≠ 0 := V.valuation.ne_zero_iff.1 h0
  obtain ⟨ζ, hζ, hlt⟩ := hK₂.exists_valuation_sub_lt_one hf
    (K₂.div_mem (K₂.sub_mem hy (hC₂ hc)) (hC₂ hc₁))
    (by rw [map_div₀, ← hv₁, div_self h0])
  have hζC : ζ ∈ C := hC' ζ (hK.mem_of_pow_eq hf hζ) (isAlgebraic_of_pow_eq hf hζ)
  refine ⟨c + ζ * c₁, C.add_mem hc (C.mul_mem hζC hc₁), ?_⟩
  have h1 : y - (c + ζ * c₁) = ((y - c) / c₁ - ζ) * c₁ := by field_simp; ring
  rw [h1, map_mul, ← hv₁]
  exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hlt

end Algebraic

end P0086
