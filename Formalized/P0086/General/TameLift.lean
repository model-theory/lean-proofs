module

public import Formalized.Common.HahnField.NewValue

/-!
# P0086: tame lifts

This file starts the part of the answer to P0086 that treats value groups that are not divisible.

Let `A` be a field of characteristic `p` with a valuation ring `V`. A group `I` of automorphisms of
`A` is *tame* (`P0086.IsTame`) if its elements preserve `V` and act trivially on the residue field,
and if every `ι` in `I` fixes all elements that are fixed by `ι ^ p`. A *tame lift*
(`P0086.IsTameLift`) consists of a `p ^ f`-Frobenius lift `σ` and a tame group `I` that is
normalized by `σ`. We study the fields `K` that consist of all elements of `A` that are fixed by `σ`
and by `I` (`P0086.IsTameFixed`).

Let `F` be a finite field with `q = p ^ f` elements, and let `Γ` be an ordered abelian group with
`p Γ = Γ`. Then `F⟦Γ⟧` is such a field `K`: the field `A` consists of the Hahn series with exponents
in the divisible hull `D` of `Γ` over an algebraic closure `k` of `F`, and `I` consists of the
automorphisms that multiply the coefficients by the values of a character `D / Γ → kˣ`. For
divisible `Γ` the group `I` is trivial, and we are back in the situation of the files on Frobenius
lifts.

## Main results

* `P0086.IsTameFixed.comap`: the restriction of a tame lift to the algebraic closure of a subfield
  of `K`.
* `P0086.IsTameFixed.germ`: the ultrapowers of `K` are again fixed fields of tame lifts.
-/

@[expose] public section

open Filter HahnField

namespace P0086

variable {A : Type*} [Field A] {p f : ℕ} {V : ValuationSubring A} {σ : RingAut A}
  {I : Subgroup (RingAut A)} {K : Subfield A}

/-! ### Definitions -/

/-- Let `V` be a valuation ring of the field `A`. A group `I` of automorphisms of `A` is *tame* if
its elements preserve `V` and act trivially on the residue field, and if every `ι` in `I` fixes all
elements that are fixed by `ι ^ p`. -/
structure IsTame (p : ℕ) (V : ValuationSubring A) (I : Subgroup (RingAut A)) : Prop where
  /-- The elements of `I` preserve `V` and act trivially on the residue field. -/
  isFrobeniusLift (ι : RingAut A) : ι ∈ I → IsFrobeniusLift 1 V ι
  /-- The elements of `I` have no orbits with `p` elements. -/
  apply_eq (ι : RingAut A) : ι ∈ I → ∀ a : A, (ι ^ p) a = a → ι a = a

/-- A *tame lift* is a pair of a `p ^ f`-Frobenius lift `σ` and a tame group `I` that is normalized
by `σ`. -/
structure IsTameLift (p f : ℕ) (V : ValuationSubring A) (σ : RingAut A)
    (I : Subgroup (RingAut A)) : Prop where
  /-- The automorphism `σ` is a Frobenius lift. -/
  isFrobeniusLift : IsFrobeniusLift (p ^ f) V σ
  /-- The group `I` is tame. -/
  isTame : IsTame p V I
  /-- The automorphism `σ` normalizes `I`. -/
  conj_mem (ι : RingAut A) : ι ∈ I → σ⁻¹ * ι * σ ∈ I

/-- The subfield `K` of `A` consists of the elements that are fixed by a tame lift. -/
def IsTameFixed (p f : ℕ) (V : ValuationSubring A) (K : Subfield A) : Prop :=
  ∃ (σ : RingAut A) (I : Subgroup (RingAut A)), IsTameLift p f V σ I ∧
    ∀ x, x ∈ K ↔ σ x = x ∧ ∀ ι ∈ I, ι x = x

/-! ### Restriction to an algebraically closed subfield -/

section Comap

variable {B : Type*} [Field B] {N : Subfield A} (e : B →+* A)

variable (he : ∀ x, x ∈ e.fieldRange ↔ IsAlgebraic N x)

include he

/-- Let `e` be the embedding of an algebraic closure of `N` into `A`. An automorphism of `A` that
fixes the elements of `N` induces an automorphism of this algebraic closure. -/
theorem exists_ringAut_comap (g : RingAut A) (hg : ∀ x ∈ N, g x = x) :
    ∃ g' : RingAut B, ∀ y, e (g' y) = g (e y) := by
  have hg' : ∀ x ∈ N, g⁻¹ x = x := fun x hx =>
    g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)
  have key (h : RingAut A) (hh : ∀ x ∈ N, h x = x) (y : B) : ∃ y', e y' = h (e y) :=
    (he _).2 (isAlgebraic_apply (h : A →+* A) (fun c : N => ⟨c, hh c c.2⟩) ((he _).1 ⟨y, rfl⟩))
  choose φ hφ using key g hg
  choose ψ hψ using key g⁻¹ hg'
  refine ⟨{ toFun := φ, invFun := ψ, left_inv := fun y => e.injective ?_,
            right_inv := fun y => e.injective ?_, map_mul' := fun x y => e.injective ?_,
            map_add' := fun x y => e.injective ?_ }, hφ⟩
  · rw [hψ, hφ]; exact g.symm_apply_apply _
  · rw [hφ, hψ]; exact g.apply_symm_apply _
  · simp only [hφ, map_mul]
  · simp only [hφ, map_add]

/-- **Restriction of a tame lift.** Let `K` be the fixed field of a tame lift, let `N` be a subfield
of `K`, and let `e` be the embedding of the algebraic closure of `N` in `A`. Then the inverse image
of `K` under `e` is the fixed field of a tame lift. -/
theorem IsTameFixed.comap (hK : IsTameFixed p f V K) (hN : N ≤ K) :
    IsTameFixed p f (V.comap e) (K.comap e) := by
  obtain ⟨σ, I, h, hKI⟩ := hK
  obtain ⟨σ', hσ'⟩ := exists_ringAut_comap e he σ fun x hx => ((hKI x).1 (hN hx)).1
  have hI (ι : RingAut A) (hι : ι ∈ I) : ∃ ι' : RingAut B, ∀ y, e (ι' y) = ι (e y) :=
    exists_ringAut_comap e he ι fun x hx => ((hKI x).1 (hN hx)).2 ι hι
  have hinv {g : RingAut A} {g' : RingAut B} (hg : ∀ y, e (g' y) = g (e y)) (y : B) :
      e (g'⁻¹ y) = g⁻¹ (e y) := g.injective <| by
    rw [← hg]
    exact (congrArg e (g'.apply_symm_apply y)).trans (g.apply_symm_apply _).symm
  let I' : Subgroup (RingAut B) :=
    { carrier := {ι' | ∃ ι ∈ I, ∀ y, e (ι' y) = ι (e y)}
      one_mem' := ⟨1, I.one_mem, fun y => rfl⟩
      mul_mem' := by
        rintro a b ⟨ι, hι, ha⟩ ⟨κ, hκ, hb⟩
        exact ⟨ι * κ, I.mul_mem hι hκ, fun y => by
          rw [RingAut.mul_apply, ha, hb, RingAut.mul_apply]⟩
      inv_mem' := by
        rintro a ⟨ι, hι, ha⟩
        exact ⟨ι⁻¹, I.inv_mem hι, hinv ha⟩ }
  refine ⟨σ', I', ⟨h.isFrobeniusLift.comap e σ' hσ', ⟨?_, ?_⟩, ?_⟩, fun x => ?_⟩
  · rintro ι' ⟨ι, hι, hι'⟩
    exact (h.isTame.isFrobeniusLift ι hι).comap e ι' hι'
  · rintro ι' ⟨ι, hι, hι'⟩ a ha
    have hpow (n : ℕ) (y : B) : e ((ι' ^ n) y) = (ι ^ n) (e y) := by
      induction n generalizing y with
      | zero => rfl
      | succ n ih => rw [pow_succ, RingAut.mul_apply, ih, hι', pow_succ, RingAut.mul_apply]
    exact e.injective ((hι' a).trans (h.isTame.apply_eq ι hι _ (by rw [← hpow, ha])))
  · rintro ι' ⟨ι, hι, hι'⟩
    exact ⟨σ⁻¹ * ι * σ, h.conj_mem ι hι, fun y => by
      simp only [RingAut.mul_apply, hinv hσ', hι', hσ']⟩
  · rw [Subfield.mem_comap, hKI, ← hσ', e.injective.eq_iff]
    refine and_congr_right fun _ => ⟨?_, fun hx ι hι => ?_⟩
    · rintro hx ι' ⟨ι, hι, hι'⟩
      exact e.injective ((hι' x).trans (hx ι hι))
    · obtain ⟨ι', hι'⟩ := hI ι hι
      rw [← hι', hx ι' ⟨ι, hι, hι'⟩]

end Comap

/-! ### Ultrapowers -/

section Germ

variable {ι : Type*}

/-- A family of automorphisms of `A` induces an automorphism of the ring of germs. -/
def germAut (l : Filter ι) : (ι → RingAut A) →* RingAut (l.Germ A) where
  toFun κ :=
    { toFun := Germ.map' (fun g i => κ i (g i)) fun _ _ h => h.mono fun i => congrArg (κ i)
      invFun := Germ.map' (fun g i => (κ i)⁻¹ (g i)) fun _ _ h =>
        h.mono fun i hi => congrArg (fun a => (κ i)⁻¹ a) hi
      left_inv := fun x => x.inductionOn fun g => congrArg _ (funext fun i =>
        (κ i).symm_apply_apply (g i))
      right_inv := fun x => x.inductionOn fun g => congrArg _ (funext fun i =>
        (κ i).apply_symm_apply (g i))
      map_mul' := fun x y => x.inductionOn₂ y fun g h => congrArg _ (funext fun i =>
        map_mul (κ i) (g i) (h i))
      map_add' := fun x y => x.inductionOn₂ y fun g h => congrArg _ (funext fun i =>
        map_add (κ i) (g i) (h i)) }
  map_one' := RingEquiv.ext fun x => x.inductionOn fun _ => rfl
  map_mul' _ _ := RingEquiv.ext fun x => x.inductionOn fun _ => rfl

theorem germAut_coe (l : Filter ι) (κ : ι → RingAut A) (g : ι → A) :
    germAut l κ (g : l.Germ A) = ((fun i => κ i (g i) : ι → A) : l.Germ A) :=
  rfl

/-- The subfield of an ultrapower of `A` that is given by a subfield `K` of `A`: the germs of the
functions `g` with `g i ∈ K` for almost all `i`. -/
def germSubfield (K : Subfield A) (D : Ultrafilter ι) : Subfield ((D : Filter ι).Germ A) where
  carrier := {x | x.LiftPred (· ∈ K)}
  mul_mem' {x y} := x.inductionOn₂ y fun g h hg hh => by
    filter_upwards [hg, hh] with i hg hh using K.mul_mem hg hh
  one_mem' := Eventually.of_forall fun _ => K.one_mem
  add_mem' {x y} := x.inductionOn₂ y fun g h hg hh => by
    filter_upwards [hg, hh] with i hg hh using K.add_mem hg hh
  zero_mem' := Eventually.of_forall fun _ => K.zero_mem
  neg_mem' {x} := x.inductionOn fun g hg => by
    filter_upwards [hg] with i hg using K.neg_mem hg
  inv_mem' x := x.inductionOn fun g hg => by
    filter_upwards [hg] with i hg using K.inv_mem hg

@[simp]
theorem coe_mem_germSubfield_iff {D : Ultrafilter ι} {g : ι → A} :
    (g : (D : Filter ι).Germ A) ∈ germSubfield K D ↔ ∀ᶠ i in D, g i ∈ K :=
  Iff.rfl

/-- A family of Frobenius lifts induces a Frobenius lift of the ultrapower. -/
theorem isFrobeniusLift_germAut {q : ℕ} {κ : ι → RingAut A}
    (h : ∀ i, IsFrobeniusLift q V (κ i)) (D : Ultrafilter ι) :
    IsFrobeniusLift q (V.germ D) (germAut (D : Filter ι) κ) where
  mem_iff x := x.inductionOn fun g => by
    rw [germAut_coe, V.coe_mem_germ_iff, V.coe_mem_germ_iff]
    simp only [(h _).mem_iff]
  lt_one x := x.inductionOn fun g hg => by
    rw [germAut_coe, ← Germ.coe_pow, ← Germ.coe_sub, ← map_one (V.germ D).valuation,
      ← Germ.coe_one, V.valuation_germ_lt_iff]
    filter_upwards [V.coe_mem_germ_iff.1 hg] with i hi
    simpa using (h i).lt_one _ hi

/-- **Ultrapowers of tame lifts.** The ultrapowers of the fixed field of a tame lift are again fixed
fields of tame lifts. -/
theorem IsTameFixed.germ (hK : IsTameFixed p f V K) (D : Ultrafilter ι) :
    IsTameFixed p f (V.germ D) (germSubfield K D) := by
  obtain ⟨σ, I, h, hKI⟩ := hK
  refine ⟨germAut (D : Filter ι) fun _ => σ,
    (Subgroup.pi Set.univ fun _ => I).map (germAut (D : Filter ι)),
    ⟨isFrobeniusLift_germAut (fun _ => h.isFrobeniusLift) D, ⟨?_, ?_⟩, ?_⟩, fun x => ?_⟩
  · rintro _ ⟨κ, hκ, rfl⟩
    exact isFrobeniusLift_germAut (fun i => h.isTame.isFrobeniusLift _ (hκ i trivial)) D
  · rintro _ ⟨κ, hκ, rfl⟩ a
    refine a.inductionOn fun g hg => ?_
    rw [← map_pow, germAut_coe, Germ.coe_eq] at hg
    exact Germ.coe_eq.2 (hg.mono fun i hi => h.isTame.apply_eq _ (hκ i trivial) _ hi)
  · rintro _ ⟨κ, hκ, rfl⟩
    exact ⟨(fun _ => σ)⁻¹ * κ * fun _ => σ, fun i hi => h.conj_mem _ (hκ i hi), by simp⟩
  · refine x.inductionOn fun g => ?_
    rw [coe_mem_germSubfield_iff]
    constructor
    · intro hg
      refine ⟨Germ.coe_eq.2 (hg.mono fun i hi => ((hKI _).1 hi).1), ?_⟩
      rintro _ ⟨κ, hκ, rfl⟩
      exact Germ.coe_eq.2 (hg.mono fun i hi => ((hKI _).1 hi).2 _ (hκ i trivial))
    · rintro ⟨h1, h2⟩
      by_contra hg
      have hg' : ∀ᶠ i in D, ∃ κ ∈ I, κ (g i) ≠ g i := by
        filter_upwards [Ultrafilter.eventually_not.2 hg, Germ.coe_eq.1 h1] with i hi hi'
        by_contra! hc
        exact hi ((hKI _).2 ⟨hi', hc⟩)
      classical
      let κ (i : ι) : RingAut A := if hi : ∃ κ ∈ I, κ (g i) ≠ g i then hi.choose else 1
      have hκ (i : ι) : κ i ∈ I := by
        dsimp only [κ]
        split_ifs with hi
        · exact hi.choose_spec.1
        · exact I.one_mem
      have h3 := Germ.coe_eq.1 (h2 _ ⟨κ, fun i _ => hκ i, rfl⟩)
      obtain ⟨i, hi, hi'⟩ := (hg'.and h3).exists
      refine hi.choose_spec.2 ?_
      have : κ i = hi.choose := dite_eq_left hi
      rw [← this]
      exact hi'

end Germ

end P0086
