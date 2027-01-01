module

public import Formalized.Common.HahnField.FrobeniusLift
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Formalized.Common.ValueTranscendental.Basic
import Formalized.Common.HahnField.NewValue
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Valuation.Algebraic

/-!
# Approximation of the elements that are algebraic over one fixed point

Let `A` be an algebraically closed field of characteristic `p` with a valuation ring `V`, and let
`σ` be a `q`-Frobenius lift of `A`, where `q` is a power of `p`. Let `N` be a nontrivially valued
field of fixed points of `σ` that is relatively algebraically closed in the field of all fixed
points. Let `x` be a fixed point, and let `w` be a tuple of fixed points that are algebraic over
`N(x)`. Then the values of finitely many polynomials over `N` are compared at `w` in the same way as
at some tuple of elements of `N` (`HahnField.exists_approx_of_isAlgebraic`).

## Idea of the proof

If the value of some difference `x - c`, `c ∈ N`, is not the value of an element of `N`, then it is
not the value of an element of the algebraic closure of `N` either, and the theorem follows from
the case of a new value (`HahnField.exists_approx_of_valuation_ne`).

Otherwise, for `x ∉ N`, the values of the differences `x - c`, `c ∈ N`, have no minimum, because the
residue field of the field of all fixed points is finite and is contained in the residue field of
`N`. This is the immediate case (`HahnField.exists_approx_of_forall_exists_lt`). Here we pass to an
ultrapower. It contains an element `c` of the ultrapower of `N` that is closer to `x` than all
elements of `N`. A polynomial over `N` has the same value at `c` and at `x`. It follows that the
value of `x - c` is not the value of an element that is algebraic over `N(c)`. So the case of a new
value applies to `x - c` and the algebraic closure of `N(c)` in the ultrapower of `A`. The fixed
points in this field belong to the ultrapower of `N`.
-/

@[expose] public section

open Polynomial IntermediateField Filter

namespace HahnField

/-! ### Ultrapowers and algebraic elements -/

/-- If the germ of a function `y` is algebraic over the ultrapower of `N`, then almost all values of
`y` are algebraic over `N`. -/
theorem eventually_isAlgebraic_of_isAlgebraic_germ {N A ι : Type*} [Field N] [Field A] [Algebra N A]
    {D : Ultrafilter ι} {y : ι → A}
    (hy : IsAlgebraic ((algebraMap N A).mapGerm (D : Filter ι)).fieldRange
      (y : (D : Filter ι).Germ A)) : ∀ᶠ n in D, IsAlgebraic N (y n) := by
  obtain ⟨P, hP, hPy⟩ := hy
  -- functions that represent the coefficients
  have h (i : ℕ) : ∃ q : ι → N, ((fun n => algebraMap N A (q n) : ι → A) : (D : Filter ι).Germ A) =
      (P.coeff i : (D : Filter ι).Germ A) := by
    obtain ⟨g, hg⟩ := (P.coeff i).2
    revert hg
    exact g.inductionOn fun q hq => ⟨q, by rw [← hq, RingHom.mapGerm_coe]; rfl⟩
  choose q hq using h
  have h₁ : ∀ᶠ n in D, q P.natDegree n ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun h0 => ?_
    refine leadingCoeff_ne_zero.2 hP (Subtype.ext ?_)
    rw [leadingCoeff, ← hq]
    exact Germ.coe_eq.2 (h0.mono fun n hn => by simp [hn])
  have h₂ : ∀ᶠ n in D,
      ∑ i ∈ Finset.range (P.natDegree + 1), algebraMap N A (q i n) * y n ^ i = 0 := by
    rw [aeval_eq_sum_range] at hPy
    refine Germ.coe_eq.1 (Eq.trans ?_ hPy)
    have h := map_sum (Germ.coeRingHom (D : Filter ι))
      (fun i => (fun n => algebraMap N A (q i n)) * y ^ i) (Finset.range (P.natDegree + 1))
    refine Eq.trans (congrArg _ ?_) (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    · ext n
      simp
    · rw [map_mul, map_pow, Germ.coe_coeRingHom, hq]
      rfl
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), C (q i n) * X ^ i, fun h0 => hn₁ ?_, ?_⟩
  · have := congrArg (fun R : N[X] => R.coeff P.natDegree) h0
    simpa [coeff_C_mul, coeff_X_pow] using this
  · simpa [map_sum] using hn₂

/-- The value of a polynomial at a germ is the germ of the values. -/
theorem aeval_germ_eq {R A ι : Type*} [CommRing R] [Field A] [Algebra R A] (l : Filter ι)
    (y : ι → A) (P : R[X]) :
    aeval (y : l.Germ A) P = ((fun n => aeval (y n) P : ι → A) : l.Germ A) := by
  have h₁ : aeval (y : l.Germ A) P = Germ.coeAlgHom (R := R) l (aeval y P) := by
    rw [← aeval_algHom_apply, Germ.coeAlgHom_apply]
  have h₂ (n : ι) : aeval y P n = aeval (y n) P :=
    (aeval_algHom_apply (Pi.evalAlgHom R (fun _ : ι => A) n) y P).symm
  rw [h₁, Germ.coeAlgHom_apply, funext h₂]

/-- The values of polynomials at tuples of germs are compared almost everywhere. -/
theorem valuation_aeval_germ_le_iff {R A ι : Type*} [CommRing R] [Field A] [Algebra R A]
    {V : ValuationSubring A} {D : Ultrafilter ι} {m : ℕ} (u : Fin m → ι → A)
    (P Q : MvPolynomial (Fin m) R) :
    (V.germ D).valuation (MvPolynomial.aeval (fun i => (u i : (D : Filter ι).Germ A)) P) ≤
        (V.germ D).valuation (MvPolynomial.aeval (fun i => (u i : (D : Filter ι).Germ A)) Q) ↔
      ∀ᶠ n in D, V.valuation (MvPolynomial.aeval (fun i => u i n) P) ≤
        V.valuation (MvPolynomial.aeval (fun i => u i n) Q) := by
  rw [Germ.aeval_coe_eq, Germ.aeval_coe_eq, V.valuation_germ_le_iff]

/-! ### Fixed points that are close to a given one -/

section Fixed

variable {A : Type*} [Field A] [IsAlgClosed A] {p f : ℕ} [Fact p.Prime] [CharP A p]
  {V : ValuationSubring A} {σ : A ≃+* A} {N : Subfield A}

/-- Let `N` be a field of fixed points of a Frobenius lift that is relatively algebraically closed
in the field of all fixed points. Then the values of the elements that are algebraic over `N` are
the values of the elements of `N`. -/
theorem exists_mem_valuation_eq (hf : 0 < f) (hσ : IsFrobeniusLift (p ^ f) V σ)
    (hN : ∀ x ∈ N, σ x = x) (hN' : ∀ x, IsAlgebraic N x → σ x = x → x ∈ N) {a : A}
    (ha : IsAlgebraic N a) : ∃ n ∈ N, V.valuation n = V.valuation a := by
  have : IsAlgClosed (algebraicClosure N A) := IsAlgClosure.isAlgClosed N
  obtain ⟨b, hb, hba⟩ := exists_valuation_eq_of_isAlgClosed (M := algebraicClosure N A) hf hσ
    (fun y => ⟨⟨σ y, mem_algebraicClosure_iff.2 (isAlgebraic_apply (σ : A →+* A)
      (fun c : N => ⟨c, hN c c.2⟩) (mem_algebraicClosure_iff.1 y.2))⟩, rfl⟩)
    (fun y => exists_iterate_eq_of_isAlgebraic σ (fun c : N => hN c c.2)
      (mem_algebraicClosure_iff.1 y.2)) ⟨a, mem_algebraicClosure_iff.2 ha⟩
  exact ⟨b, hN' b (mem_algebraicClosure_iff.1 b.2) hb, hba⟩

/-- Let `N` be a field of fixed points of a Frobenius lift that is relatively algebraically closed
in the field of all fixed points. Then fixed points can be approximated by elements of `N` as well
as by elements that are algebraic over `N`. -/
theorem exists_mem_valuation_sub_le (hf : 0 < f) (hσ : IsFrobeniusLift (p ^ f) V σ)
    (hN : ∀ x ∈ N, σ x = x) (hN' : ∀ x, IsAlgebraic N x → σ x = x → x ∈ N) {x a : A} (hx : σ x = x)
    (ha : IsAlgebraic N a) : ∃ n ∈ N, V.valuation (x - n) ≤ V.valuation (x - a) := by
  obtain ⟨r, hr, har⟩ := exists_iterate_eq_of_isAlgebraic σ (fun c : N => hN c c.2) ha
  obtain ⟨n, hn, hle, hS⟩ := hσ.exists_forall_valuation_sub_le hf hr har
  refine ⟨n, hN' n ?_ hn, hle x hx⟩
  refine mem_algebraicClosure_iff.1 (hS (algebraicClosure N A).toSubfield (fun y hy => ?_)
    (mem_algebraicClosure_iff.2 ha) fun ζ hζ => ?_)
  · exact mem_algebraicClosure_iff.2 (isAlgebraic_apply (σ : A →+* A)
      (fun c : N => ⟨c, hN c c.2⟩)
      (mem_algebraicClosure_iff.1 hy))
  · refine mem_algebraicClosure_iff.2 ⟨X ^ p ^ (f * r) - X, X_pow_sub_X_ne_zero ?_, by simp [hζ]⟩
    exact Nat.one_lt_pow (Nat.mul_pos hf hr).ne' (Fact.out : p.Prime).one_lt

/-- If all differences `x - c`, `c ∈ N`, have values in `N`, then none of these values is minimal,
because the residue field of the field of fixed points is finite and contained in the residue field
of `N`. -/
theorem exists_mem_valuation_sub_lt (hf : 0 < f) (hσ : IsFrobeniusLift (p ^ f) V σ)
    (hN : ∀ x ∈ N, σ x = x) (hN' : ∀ x, IsAlgebraic N x → σ x = x → x ∈ N) {x : A} (hx : σ x = x)
    (hxN : x ∉ N) (hxN' : ∀ c ∈ N, ∃ a ∈ N, V.valuation (x - c) = V.valuation a) {c : A}
    (hc : c ∈ N) : ∃ c' ∈ N, V.valuation (x - c') < V.valuation (x - c) := by
  obtain ⟨a, ha, hca⟩ := hxN' c hc
  have hxc : x - c ≠ 0 := sub_ne_zero.2 fun h => hxN (h ▸ hc)
  have hva : 0 < V.valuation a := by
    rw [← hca]
    exact pos_iff_ne_zero.2 (V.valuation.ne_zero_iff.2 hxc)
  have ha₀ : a ≠ 0 := V.valuation.ne_zero_iff.1 hva.ne'
  -- the residue of `u = (x - c) / a` is a root of `X ^ q - X`
  have hu : V.valuation ((x - c) / a) = 1 := by rw [map_div₀, hca, div_self hva.ne']
  have hσu : σ ((x - c) / a) = (x - c) / a := by rw [map_div₀, map_sub, hx, hN c hc, hN a ha]
  have hu' := hσ.lt_one ((x - c) / a) ((V.valuation_le_one_iff _).1 hu.le)
  rw [hσu, V.valuation.map_sub_swap] at hu'
  have : IsAlgClosed (algebraicClosure N A) := IsAlgClosure.isAlgClosed N
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := V.exists_valuation_sub_lt_one_of_aeval (M := algebraicClosure N A)
    (Q := X ^ p ^ f - X) (y := (x - c) / a) (by
      have h : (X ^ p ^ f - X : (algebraicClosure N A)[X]).Monic :=
        monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
      rw [h.leadingCoeff, map_one, map_one])
    (by simpa using hu')
  obtain ⟨n, hn, hnb⟩ := exists_mem_valuation_sub_le hf hσ hN hN' hσu
    (mem_algebraicClosure_iff.1 b.2)
  refine ⟨c + a * n, N.add_mem hc (N.mul_mem ha hn), ?_⟩
  have h : x - (c + a * n) = a * ((x - c) / a - n) := by field_simp; ring
  rw [h, map_mul, hca]
  exact mul_lt_of_lt_one_right hva (hnb.trans_lt hb)

end Fixed

/-! ### The immediate case -/

section Immediate

variable {A : Type*} [Field A] {V : ValuationSubring A} {N : Subfield A}

/-- If the values of the differences `x - c`, `c ∈ N`, have no minimum, then there is an ultrafilter
on `N` whose elements are closer to `x` than every given element of `N`. -/
theorem exists_ultrafilter_valuation_sub_lt {x : A}
    (hlt : ∀ c ∈ N, ∃ c' ∈ N, V.valuation (x - c') < V.valuation (x - c)) :
    ∃ D : Ultrafilter N, ∀ c : N, ∀ᶠ n : N in D, V.valuation (x - n) < V.valuation (x - c) := by
  classical
  obtain ⟨D, hD⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    (Set.range fun c : N => {n : N | V.valuation (x - n) < V.valuation (x - c)}) (by
      intro T hT
      obtain ⟨t, rfl⟩ := Finset.subset_range_iff.1 hT
      obtain ⟨c₀, -, hmin⟩ := (insert 0 t).exists_min_image (fun c : N => V.valuation (x - c))
        ⟨0, by simp⟩
      obtain ⟨c', hc', h⟩ := hlt c₀ c₀.2
      refine ⟨⟨c', hc'⟩, ?_⟩
      rw [Finset.coe_image, Set.sInter_image, Set.mem_iInter₂]
      exact fun c hc => h.trans_le (hmin c (Finset.mem_insert_of_mem hc)))
  exact ⟨D, fun c => hD ⟨c, rfl⟩⟩

/-- If the elements of an ultrafilter `D` on `N` are closer to `x` than all elements that are
algebraic over `N`, then a polynomial over `N` has the same value at `x` and at almost all
elements of `N`. -/
theorem eventually_valuation_aeval_eq [IsAlgClosed A] {x : A} {D : Ultrafilter N}
    (hD : ∀ a : A, IsAlgebraic N a → ∀ᶠ n : N in D, V.valuation (x - n) < V.valuation (x - a))
    (P : N[X]) :
    ∀ᶠ n : N in D, V.valuation (aeval (n : A) P) = V.valuation (aeval x P) := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have h : ∀ᶠ n : N in D, ∀ a ∈ (P.aroots A).toFinset,
      V.valuation (x - n) < V.valuation (x - a) := by
    refine (eventually_all_finset _).2 fun a ha => hD a ⟨P, hP, ?_⟩
    exact (mem_aroots.1 (Multiset.mem_toFinset.1 ha)).2
  refine h.mono fun n hn => ?_
  have key (y : A) : V.valuation (aeval y P) =
      V.valuation (P.map (algebraMap N A)).leadingCoeff *
        ((P.aroots A).map fun a => V.valuation (y - a)).prod := by
    rw [← eval_map_algebraMap, (IsAlgClosed.splits (P.map (algebraMap N A))).eval_eq_prod_roots,
      map_mul, map_multiset_prod, Multiset.map_map]
    rfl
  rw [key, key]
  congr 2
  refine Multiset.map_congr rfl fun a ha => ?_
  have h := hn a (Multiset.mem_toFinset.2 ha)
  rw [show (n : A) - a = (x - a) - (x - n) by ring]
  exact V.valuation.map_sub_eq_of_lt_left h

/-- Let the elements of the ultrafilter `D` on `N` be closer to `x` than all elements that are
algebraic over `N`, and let `c` be the germ of the inclusion of `N`, an element of the ultrapower of
`A`. Then the value of `x - c` is not the value of an element that is algebraic over `N(c)`. -/
theorem valuation_sub_germ_ne [IsAlgClosed A] {x : A} {D : Ultrafilter N}
    (hD : ∀ a : A, IsAlgebraic N a → ∀ᶠ n : N in D, V.valuation (x - n) < V.valuation (x - a))
    {c : (D : Filter N).Germ A} (hc : c = ((fun n : N => (n : A) : N → A) : (D : Filter N).Germ A))
    {y : (D : Filter N).Germ A} (hy : IsAlgebraic N⟮c⟯ y) :
    (V.germ D).valuation (((fun _ => x : N → A) : (D : Filter N).Germ A) - c) ≠
      (V.germ D).valuation y := by
  -- the values of the elements of `N(c)` are values of constant functions
  have h₁ (P : N[X]) : (V.germ D).valuation (aeval c P) =
      (V.germ D).valuation ((fun _ => aeval x P : N → A) : (D : Filter N).Germ A) := by
    rw [hc, aeval_germ_eq]
    refine le_antisymm ((V.valuation_germ_le_iff).2 ?_) ((V.valuation_germ_le_iff).2 ?_)
    · exact (eventually_valuation_aeval_eq hD P).mono fun n hn => hn.le
    · exact (eventually_valuation_aeval_eq hD P).mono fun n hn => hn.ge
  have h₂ {u : (D : Filter N).Germ A} (hu : u ∈ N⟮c⟯) : ∃ b : A, (V.germ D).valuation u =
      (V.germ D).valuation ((fun _ => b : N → A) : (D : Filter N).Germ A) := by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff N u).1 hu
    refine ⟨aeval x P / aeval x Q, ?_⟩
    rw [map_div₀, h₁, h₁, ← map_div₀]
    rfl
  -- so are the values of the elements that are algebraic over `N(c)`
  obtain ⟨b, hb⟩ : ∃ b : A, (V.germ D).valuation y =
      (V.germ D).valuation ((fun _ => b : N → A) : (D : Filter N).Germ A) := by
    obtain ⟨n, r, hn, -, hr⟩ :=
      (V.germ D).valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hy
    obtain ⟨b₀, hb₀⟩ := h₂ r.2
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq b₀ hn
    refine ⟨b, (pow_left_inj₀ zero_le zero_le hn.ne').1 ?_⟩
    rw [hr, ← map_pow, ← Germ.coe_pow]
    refine hb₀.trans (congrArg _ (congrArg _ ?_))
    ext n
    simp [hb]
  -- but `x - n` does not have the same value for almost all `n`
  rw [hb]
  intro h
  subst hc
  have h' : ∀ᶠ n : N in D, V.valuation (x - n) = V.valuation b := by
    have h₃ := (V.valuation_germ_le_iff (D := D) (f := fun n : N => x - n) (g := fun _ => b)).1 h.le
    have h₄ := (V.valuation_germ_le_iff (D := D) (f := fun _ => b) (g := fun n : N => x - n)).1 h.ge
    exact (h₃.and h₄).mono fun n hn => le_antisymm hn.1 hn.2
  obtain ⟨n₀, hn₀⟩ := h'.exists
  obtain ⟨n, hn, hn'⟩ := (h'.and (hD n₀ (isAlgebraic_algebraMap n₀))).exists
  exact hn'.ne (hn.trans hn₀.symm)

/-- **The immediate case.** Let `N` be a nontrivially valued field of fixed points of a Frobenius
lift `σ` that is relatively algebraically closed in the field of all fixed points. Let `x` be a
fixed point such that the values of the differences `x - c`, `c ∈ N`, have no minimum, and let `w`
be a tuple of fixed points that are algebraic over `N(x)`. Then finitely many polynomials over `N`
are compared at `w` in the same way as at some tuple of elements of `N`. -/
theorem exists_approx_of_forall_exists_lt [IsAlgClosed A] {p f : ℕ} [Fact p.Prime] [CharP A p]
    (hf : 0 < f) {σ : A ≃+* A} (hσ : IsFrobeniusLift (p ^ f) V σ) (hN : ∀ x ∈ N, σ x = x)
    (hN' : ∀ x, IsAlgebraic N x → σ x = x → x ∈ N) (hNV : ∃ x ∈ N, x ∉ V) {x : A} (hx : σ x = x)
    (hlt : ∀ c ∈ N, ∃ c' ∈ N, V.valuation (x - c') < V.valuation (x - c)) {m : ℕ} (w : Fin m → A)
    (hw : ∀ i, σ (w i) = w i) (hwx : ∀ i, IsAlgebraic N⟮x⟯ (w i))
    (S : Finset (MvPolynomial (Fin m) N)) :
    ∃ w' : Fin m → N, ∀ P ∈ S, ∀ Q ∈ S,
      (V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
        V.valuation (MvPolynomial.aeval w' P : N) ≤
          V.valuation (MvPolynomial.aeval w' Q : N)) := by
  classical
  -- an element `c` of the ultrapower of `N` that is closer to `x` than all elements of `N`
  obtain ⟨D, hD₀⟩ := exists_ultrafilter_valuation_sub_lt hlt
  have hD (a : A) (ha : IsAlgebraic N a) :
      ∀ᶠ n : N in D, V.valuation (x - n) < V.valuation (x - a) := by
    obtain ⟨c, hc, hca⟩ := exists_mem_valuation_sub_le hf hσ hN hN' hx ha
    exact (hD₀ ⟨c, hc⟩).mono fun n hn => hn.trans_le hca
  let B := (D : Filter N).Germ A
  let const : A →+* B := Germ.constRingHom A (D : Filter N)
  obtain ⟨c, hc⟩ : ∃ c : B, c = ((fun n : N => (n : A) : N → A) : (D : Filter N).Germ A) := ⟨_, rfl⟩
  have hσ' : IsFrobeniusLift (p ^ f) (V.germ D) (σ.mapGerm (D : Filter N)) := hσ.germ D
  have hσgerm {g : N → A} (hg : ∀ n, σ (g n) = g n) : σ.mapGerm (D : Filter N)
      (g : (D : Filter N).Germ A) = (g : (D : Filter N).Germ A) := by
    rw [RingEquiv.mapGerm_coe, funext hg]
  have hσconst {a : A} (ha : σ a = a) : σ.mapGerm (D : Filter N) (const a) = const a :=
    hσgerm (g := fun _ => a) fun _ => ha
  have hK (u : N⟮c⟯) : σ.mapGerm (D : Filter N) (u : B) = u := by
    have h : N⟮c⟯.toSubfield ≤
        ((σ.mapGerm (D : Filter N) : B ≃+* B) : B →+* B).eqLocusField (RingHom.id B) := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | hy)
      · exact hσconst (hN a a.2)
      · rw [Set.mem_singleton_iff.1 hy, hc]
        exact hσgerm fun n => hN n n.2
    exact h u.2
  -- the algebraic closure `M` of `N(c)` in the ultrapower
  let M := algebraicClosure N⟮c⟯ B
  have hM (y : M) : IsAlgebraic N⟮c⟯ (y : B) := mem_algebraicClosure_iff.1 y.2
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed N⟮c⟯
  have hconstM (a : N) : const a ∈ M := M.algebraMap_mem (algebraMap N N⟮c⟯ a)
  have hcM : c ∈ M := M.algebraMap_mem (AdjoinSimple.gen N c)
  have hMV : ∃ a : M, algebraMap M B a ∉ V.germ D := by
    obtain ⟨a, ha, haV⟩ := hNV
    refine ⟨⟨const a, hconstM ⟨a, ha⟩⟩, fun h => haV ?_⟩
    exact eventually_const.1 ((V.coe_mem_germ_iff (D := D) (f := fun _ => a)).1 h)
  have hwM (i : Fin m) : IsAlgebraic M⟮const x - c⟯ (const (w i)) := by
    have h : N⟮x⟯.toSubfield ≤ (M⟮const x - c⟯.toSubfield).comap const := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | hy)
      · exact M⟮const x - c⟯.algebraMap_mem ⟨const a, hconstM a⟩
      · rw [Set.mem_singleton_iff.1 hy]
        change const x ∈ M⟮const x - c⟯
        have h := add_mem (mem_adjoin_simple_self M (const x - c))
          (M⟮const x - c⟯.algebraMap_mem ⟨c, hcM⟩)
        rwa [IntermediateField.algebraMap_apply, sub_add_cancel] at h
    exact (hwx i).ringHom_of_comp_eq
      ((const.comp (algebraMap N⟮x⟯ A)).codRestrict M⟮const x - c⟯ fun u => h u.2) const
      (RingHom.injective _) rfl
  -- the case of a new value applies to `x - c`
  obtain ⟨v, hv, hvS⟩ := exists_approx_of_valuation_ne (M := M) hf hσ'
    (fun y => ⟨⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_apply
      ((σ.mapGerm (D : Filter N) : B ≃+* B) : B →+* B) (fun u : N⟮c⟯ => ⟨u, hK u⟩) (hM y))⟩, rfl⟩)
    (fun y => exists_iterate_eq_of_isAlgebraic _ hK (hM y)) hMV (x := const x - c)
    (by rw [map_sub, hσconst hx]; exact congrArg _ (hK ⟨c, mem_adjoin_simple_self N c⟩))
    (fun y => valuation_sub_germ_ne hD hc (hM y)) (fun i => const (w i))
    (fun i => hσconst (hw i)) hwM (S.image (MvPolynomial.map (algebraMap N M)))
  -- functions that represent the elements of the tuple `v`
  choose u hu using fun i => (algebraMap M B (v i)).inductionOn (p := fun y => ∃ g : N → A,
    ((g : N → A) : (D : Filter N).Germ A) = y) fun g => ⟨g, rfl⟩
  have hu₁ : ∀ᶠ n in D, ∀ i, σ (u i n) = u i n := by
    refine eventually_all.2 fun i => ?_
    have h := hv i
    rw [← hu, RingEquiv.mapGerm_coe] at h
    exact Germ.coe_eq.1 h
  have hu₂ : ∀ᶠ n in D, ∀ i, IsAlgebraic N (u i n) := by
    refine eventually_all.2 fun i => eventually_isAlgebraic_of_isAlgebraic_germ ?_
    rw [hu]
    have h : N⟮c⟯.toSubfield ≤ ((algebraMap N A).mapGerm (D : Filter N)).fieldRange := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | hy)
      · exact ⟨((fun _ => a : N → N) : (D : Filter N).Germ N), RingHom.mapGerm_coe _ _ _⟩
      · rw [Set.mem_singleton_iff.1 hy, hc]
        exact ⟨((fun n => n : N → N) : (D : Filter N).Germ N), RingHom.mapGerm_coe _ _ _⟩
    exact (hM (v i)).ringHom_of_comp_eq ((algebraMap N⟮c⟯ B).codRestrict _ fun u => h u.2)
      (RingHom.id B) (RingHom.injective _) rfl
  have : IsScalarTower N M B := .of_algebraMap_eq fun _ => rfl
  have hw' (P : MvPolynomial (Fin m) N) :
      MvPolynomial.aeval (fun i => const (w i)) (P.map (algebraMap N M)) =
        const (MvPolynomial.aeval w P) := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact Germ.aeval_coe_eq (D : Filter N) (fun i _ => w i) P
  have hv' (P : MvPolynomial (Fin m) N) :
      algebraMap M B (MvPolynomial.aeval v (P.map (algebraMap N M))) =
        MvPolynomial.aeval (fun i => (u i : (D : Filter N).Germ A)) P := by
    rw [MvPolynomial.aeval_map_algebraMap, funext hu]
    exact MvPolynomial.comp_aeval_apply (f := v) (IsScalarTower.toAlgHom N M B) P
  have hconst (a b : A) : (V.germ D).valuation (const a) ≤ (V.germ D).valuation (const b) ↔
      V.valuation a ≤ V.valuation b :=
    (V.valuation_germ_le_iff (D := D) (f := fun _ => a) (g := fun _ => b)).trans eventually_const
  have hu₃ : ∀ᶠ n in D, ∀ P ∈ S, ∀ Q ∈ S,
      (V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
        V.valuation (MvPolynomial.aeval (fun i => u i n) P) ≤
          V.valuation (MvPolynomial.aeval (fun i => u i n) Q)) := by
    refine (eventually_all_finset S).2 fun P hP => (eventually_all_finset S).2 fun Q hQ => ?_
    have key := hvS _ (Finset.mem_image_of_mem _ hP) _ (Finset.mem_image_of_mem _ hQ)
    rw [hw', hw', hv', hv', hconst, valuation_aeval_germ_le_iff] at key
    by_cases h : V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q)
    · exact (key.1 h).mono fun n hn => iff_of_true h hn
    · exact (Ultrafilter.eventually_not.2 (mt key.2 h)).mono fun n hn => iff_of_false h hn
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := (hu₁.and (hu₂.and hu₃)).exists
  refine ⟨fun i => ⟨u i n, hN' _ (hn₂ i) (hn₁ i)⟩, fun P hP Q hQ => (hn₃ P hP Q hQ).trans ?_⟩
  have h (P : MvPolynomial (Fin m) N) : ((MvPolynomial.aeval (fun i =>
      (⟨u i n, hN' _ (hn₂ i) (hn₁ i)⟩ : N)) P : N) : A) = MvPolynomial.aeval (fun i => u i n) P :=
    MvPolynomial.comp_aeval_apply _ (Algebra.ofId N A) P
  rw [h, h]

end Immediate

/-! ### One element -/

/-- **One element.** Let `N` be a nontrivially valued field of fixed points of a Frobenius lift `σ`
that is relatively algebraically closed in the field of all fixed points. Let `x` be a fixed point,
and let `w` be a tuple of fixed points that are algebraic over `N(x)`. Then finitely many
polynomials over `N` are compared at `w` in the same way as at some tuple of elements of `N`. -/
theorem exists_approx_of_isAlgebraic {A : Type*} [Field A] [IsAlgClosed A] {p f : ℕ}
    [Fact p.Prime] [CharP A p] (hf : 0 < f) {V : ValuationSubring A} {σ : A ≃+* A}
    (hσ : IsFrobeniusLift (p ^ f) V σ) {N : Subfield A} (hN : ∀ x ∈ N, σ x = x)
    (hN' : ∀ x, IsAlgebraic N x → σ x = x → x ∈ N) (hNV : ∃ x ∈ N, x ∉ V) {x : A} (hx : σ x = x)
    {m : ℕ} (w : Fin m → A) (hw : ∀ i, σ (w i) = w i) (hwx : ∀ i, IsAlgebraic N⟮x⟯ (w i))
    (S : Finset (MvPolynomial (Fin m) N)) :
    ∃ w' : Fin m → N, ∀ P ∈ S, ∀ Q ∈ S,
      (V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
        V.valuation (MvPolynomial.aeval w' P : N) ≤
          V.valuation (MvPolynomial.aeval w' Q : N)) := by
  classical
  have hcoe (u : Fin m → N) (P : MvPolynomial (Fin m) N) :
      ((MvPolynomial.aeval u P : N) : A) = MvPolynomial.aeval (fun i => (u i : A)) P :=
    MvPolynomial.comp_aeval_apply _ (Algebra.ofId N A) P
  by_cases hxN : ∀ c ∈ N, ∃ a ∈ N, V.valuation (x - c) = V.valuation a
  · by_cases hxN' : x ∈ N
    · -- the trivial case
      have h : N⟮x⟯.toSubfield ≤ N := by
        rw [adjoin_toSubfield, Subfield.closure_le]
        rintro y (⟨a, rfl⟩ | hy)
        · exact a.2
        · rwa [Set.mem_singleton_iff.1 hy]
      have hwN (i : Fin m) : w i ∈ N := hN' _ ((hwx i).ringHom_of_comp_eq
        ((algebraMap N⟮x⟯ A).codRestrict N fun u => h u.2) (RingHom.id A)
        (RingHom.injective _) rfl) (hw i)
      exact ⟨fun i => ⟨w i, hwN i⟩, fun P _ Q _ => by rw [hcoe, hcoe]⟩
    · exact exists_approx_of_forall_exists_lt hf hσ hN hN' hNV hx
        (fun c hc => exists_mem_valuation_sub_lt hf hσ hN hN' hx hxN' hxN hc) w hw hwx S
  · -- the case of a new value
    push Not at hxN
    obtain ⟨c, hc, hcx⟩ := hxN
    let M := algebraicClosure N A
    have hM (y : M) : IsAlgebraic N (y : A) := mem_algebraicClosure_iff.1 y.2
    have : IsAlgClosed M := IsAlgClosure.isAlgClosed N
    have hwM (i : Fin m) : IsAlgebraic M⟮x - c⟯ (w i) := by
      have h : N⟮x⟯.toSubfield ≤ M⟮x - c⟯.toSubfield := by
        rw [adjoin_toSubfield, Subfield.closure_le]
        rintro y (⟨a, rfl⟩ | hy)
        · exact M⟮x - c⟯.algebraMap_mem (algebraMap N M a)
        · rw [Set.mem_singleton_iff.1 hy]
          have h := add_mem (mem_adjoin_simple_self M (x - c))
            (M⟮x - c⟯.algebraMap_mem (algebraMap N M ⟨c, hc⟩))
          change x - c + c ∈ M⟮x - c⟯ at h
          rwa [sub_add_cancel] at h
      exact (hwx i).ringHom_of_comp_eq
        ((algebraMap N⟮x⟯ A).codRestrict M⟮x - c⟯ fun u => h u.2) (RingHom.id A)
        (RingHom.injective _) rfl
    obtain ⟨v, hv, hvS⟩ := exists_approx_of_valuation_ne (M := M) hf hσ
      (fun y => ⟨⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_apply (σ : A →+* A)
        (fun a : N => ⟨a, hN a a.2⟩) (hM y))⟩, rfl⟩)
      (fun y => exists_iterate_eq_of_isAlgebraic _ (fun a : N => hN a a.2) (hM y))
      (by
        obtain ⟨a, ha, haV⟩ := hNV
        exact ⟨algebraMap N M ⟨a, ha⟩, haV⟩)
      (x := x - c) (by rw [map_sub, hx, hN c hc])
      (fun y hy => by
        obtain ⟨n, hn, hny⟩ := exists_mem_valuation_eq hf hσ hN hN' (hM y)
        exact hcx n hn (hy.trans hny.symm)) w hw hwM
      (S.image (MvPolynomial.map (algebraMap N M)))
    refine ⟨fun i => ⟨v i, hN' _ (hM (v i)) (hv i)⟩, fun P hP Q hQ => ?_⟩
    have : IsScalarTower N M A := .of_algebraMap_eq fun _ => rfl
    have hv' (P : MvPolynomial (Fin m) N) :
        algebraMap M A (MvPolynomial.aeval v (P.map (algebraMap N M))) =
          MvPolynomial.aeval (fun i => (v i : A)) P := by
      rw [MvPolynomial.aeval_map_algebraMap]
      exact MvPolynomial.comp_aeval_apply (f := v) (IsScalarTower.toAlgHom N M A) P
    have key := hvS _ (Finset.mem_image_of_mem _ hP) _ (Finset.mem_image_of_mem _ hQ)
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap, hv', hv'] at key
    rw [hcoe, hcoe]
    exact key

end HahnField
