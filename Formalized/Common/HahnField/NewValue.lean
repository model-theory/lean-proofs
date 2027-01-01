module

public import Formalized.Common.HahnField.FrobeniusLift
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Formalized.Common.ValueTranscendental.Cut
import Formalized.Common.ValueTranscendental.Stability
import Formalized.Common.HahnField.Generator

/-!
# Approximation of an element with a new value

Let `A` be an algebraically closed field of characteristic `p` with a valuation ring `V`, and let
`σ` be a `q`-Frobenius lift of `A`, where `q` is a power of `p`. Let `M` be a nontrivially valued
algebraically closed subfield of `A` that `σ` maps to itself, with finite orbits. Let `x` be a fixed
point of `σ` whose value is not the value of an element of `M`, and let `w` be a tuple of fixed
points that are algebraic over `M(x)`. Then the values of finitely many polynomials over `M` are
compared at `w` in the same way as at some tuple of fixed points in `M`
(`HahnField.exists_approx_of_valuation_ne`).

## Idea of the proof

We may assume that `A` is the algebraic closure of `M(x)`, and we may replace `x` by a fixed point
`z` whose value generates the value group of `M(x, w)` over the value group of `M`
(`HahnField.exists_generator`). An ultrafilter `D` on the set of fixed points in `M` realizes the
same cut in the values of `M` as `z`. So there is an embedding `ψ` of the valued field `A` into the
ultrapower of `M` that is the identity on `M` and maps `z` to the germ of the identity. The
Frobenius lift of the ultrapower fixes `ψ(z)`. Hence the embeddings `σ ∘ ψ` and `ψ ∘ σ` agree on
`M(z)`, and they differ by an automorphism of `A` over `M(z)` that preserves `V`. Such an
automorphism fixes `w` by the stability theorem
(`ValuationSubring.apply_eq_of_forall_valuation_eq`). So `ψ(w)` consists of fixed points, and almost
all values of a function that represents `ψ(w)` are tuples as desired.
-/

@[expose] public section

open Polynomial IntermediateField Filter

namespace HahnField

/-! ### Algebraic elements and automorphisms -/

section Algebraic

variable {K A : Type*} [Field K] [Field A] [Algebra K A]

/-- If a ring endomorphism maps `K` to itself, then it maps elements that are algebraic over `K` to
elements that are algebraic over `K`. -/
theorem isAlgebraic_apply (τ : A →+* A)
    (hτ : ∀ a : K, ∃ b : K, τ (algebraMap K A a) = algebraMap K A b) {y : A}
    (hy : IsAlgebraic K y) : IsAlgebraic K (τ y) := by
  obtain ⟨P, hP, hPy⟩ := hy
  obtain ⟨Q, hQ⟩ : ∃ Q : K[X], Q.map (algebraMap K A) = P.map (τ.comp (algebraMap K A)) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    obtain ⟨b, hb⟩ := hτ (P.coeff n)
    exact ⟨b, by rw [coeff_map, RingHom.comp_apply, hb]⟩
  refine ⟨Q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero] at hQ
    exact hP hQ
  · rw [aeval_def, ← eval_map, hQ, eval_map, ← hom_eval₂, ← aeval_def, hPy, map_zero]

/-- The orbits of an automorphism that fixes the elements of `K` are finite on the elements that are
algebraic over `K`. -/
theorem exists_iterate_eq_of_isAlgebraic (σ : A ≃+* A)
    (hσ : ∀ a : K, σ (algebraMap K A a) = algebraMap K A a) {y : A} (hy : IsAlgebraic K y) :
    ∃ r, 0 < r ∧ σ^[r] y = y := by
  obtain ⟨P, hP, hPy⟩ := hy
  have hroot (i : ℕ) : σ^[i] y ∈ P.rootSet A := by
    refine (mem_rootSet_of_ne hP).2 ?_
    induction i with
    | zero => exact hPy
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h := congrArg σ ih
      rw [map_zero, aeval_def, ← RingEquiv.coe_toRingHom, hom_eval₂] at h
      rwa [aeval_def, ← RingHom.ext (f := (σ : A →+* A).comp (algebraMap K A)) hσ]
  obtain ⟨i, j, hij, h⟩ := (P.rootSet_finite A).exists_lt_map_eq_of_forall_mem hroot
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨r + 1, r.succ_pos, (σ.injective.iterate i) ?_⟩
  rw [← Function.iterate_add_apply, h, add_assoc]

end Algebraic

/-! ### The approximation -/

variable {M A : Type*} [Field M] [IsAlgClosed M] [Field A] [Algebra M A] [IsAlgClosed A] {p f : ℕ}
  [Fact p.Prime] [CharP A p] {V : ValuationSubring A} {σ : A ≃+* A}

/-- The values of an algebraically closed subfield `M` on which a Frobenius lift `σ` has finite
orbits are the values of the fixed points of `σ` in `M`. -/
theorem exists_valuation_eq_of_isAlgClosed (hf : 0 < f) (hσ : IsFrobeniusLift (p ^ f) V σ)
    (hσM : ∀ a : M, ∃ b : M, σ (algebraMap M A a) = algebraMap M A b)
    (hfin : ∀ a : M, ∃ r, 0 < r ∧ σ^[r] (algebraMap M A a) = algebraMap M A a) (a : M) :
    ∃ b : M, σ (algebraMap M A b) = algebraMap M A b ∧
      V.valuation (algebraMap M A b) = V.valuation (algebraMap M A a) := by
  obtain ⟨r, hr, ha⟩ := hfin a
  obtain ⟨ζ, hζ, hζa, hv⟩ := hσ.exists_valuation_orbitSum_eq hf hr ha
  obtain ⟨c, rfl⟩ : ∃ c : M, algebraMap M A c = ζ := by
    have hn : 1 < p ^ (f * r) := Nat.one_lt_pow (Nat.mul_pos hf hr).ne' (Fact.out : p.Prime).one_lt
    refine exists_algebraMap_eq_of_isAlgebraic ⟨X ^ p ^ (f * r) - X, ?_, by simp [hζ]⟩
    exact X_pow_sub_X_ne_zero hn
  obtain ⟨b, hb⟩ : orbitSum σ r (algebraMap M A c * algebraMap M A a) ∈
      (algebraMap M A).fieldRange := by
    refine orbitSum_mem ?_ r ⟨c * a, map_mul _ _ _⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, hb⟩ := hσM y
    exact ⟨b, hb.symm⟩
  exact ⟨b, by rw [hb, apply_orbitSum hζa], by rw [hb, hv]⟩

/-- Two embeddings of a normal algebraic extension of `E` that agree on `E` differ by an
automorphism. -/
theorem exists_algEquiv_apply_eq {E A B : Type*} [Field E] [Field A] [Field B] [Algebra E A]
    [Normal E A] (χ₁ χ₂ : A →+* B)
    (h : ∀ x : E, χ₁ (algebraMap E A x) = χ₂ (algebraMap E A x)) :
    ∃ τ : A ≃ₐ[E] A, ∀ y, χ₁ y = χ₂ (τ y) := by
  let : Algebra E B := (χ₂.comp (algebraMap E A)).toAlgebra
  exact AlgHom.exists_algEquiv_apply_eq (E := E) { χ₁ with commutes' := h }
    { χ₂ with commutes' := fun _ => rfl }

/-- The main step of `exists_approx_of_valuation_ne`: the case that `A` is algebraic over `M(z)`,
where the value of `z` generates the value group of `M(z, w)` over the value group of `M`. -/
theorem exists_approx_aux (hf : 0 < f) (hσ : IsFrobeniusLift (p ^ f) V σ)
    (hσM : ∀ a : M, ∃ b : M, σ (algebraMap M A a) = algebraMap M A b)
    (hfin : ∀ a : M, ∃ r, 0 < r ∧ σ^[r] (algebraMap M A a) = algebraMap M A a)
    (hMV : ∃ a : M, algebraMap M A a ∉ V) {z : A} (hσz : σ z = z)
    (hz : ∀ a : M, V.valuation z ≠ V.valuation (algebraMap M A a))
    (halg : ∀ y : A, IsAlgebraic M⟮z⟯ y) {m : ℕ} (w : Fin m → A) (hw : ∀ i, σ (w i) = w i)
    (hv : ∀ i, ∀ y ∈ M⟮z, w i⟯, y ≠ 0 →
      ∃ (a : M) (n : ℤ), V.valuation y = V.valuation (algebraMap M A a) * V.valuation z ^ n)
    (S : Finset (MvPolynomial (Fin m) M)) :
    ∃ w' : Fin m → M, (∀ i, σ (algebraMap M A (w' i)) = algebraMap M A (w' i)) ∧
      ∀ P ∈ S, ∀ Q ∈ S,
        (V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
          V.valuation (algebraMap M A (MvPolynomial.aeval w' P)) ≤
            V.valuation (algebraMap M A (MvPolynomial.aeval w' Q))) := by
  -- an element `z'` of an ultrapower of `M` that realizes the same cut as `z`
  obtain ⟨D, hDσ, hD⟩ := ValuationSubring.exists_ultrafilter_lt hMV
    (V.ne_zero_of_forall_valuation_ne hz) (G := {a | σ (algebraMap M A a) = algebraMap M A a})
    (exists_valuation_eq_of_isAlgClosed hf hσ hσM hfin)
  let B := (D : Filter M).Germ M
  let W : ValuationSubring B := (V.comap (algebraMap M A)).germ D
  let z' : B := ((id : M → M) : (D : Filter M).Germ M)
  have hconst (a : M) : algebraMap M B a = ((fun _ => a : M → M) : (D : Filter M).Germ M) := rfl
  have hlt (a : M) : (V.valuation z < V.valuation (algebraMap M A a) →
      W.valuation z' < W.valuation (algebraMap M B a)) ∧
      (V.valuation (algebraMap M A a) < V.valuation z →
        W.valuation (algebraMap M B a) < W.valuation z') := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine (ValuationSubring.valuation_germ_lt_iff _).2 (((hD a).1 h).mono fun n hn => ?_)
      exact (V.valuation_comap_lt_iff _).2 hn
    · refine (ValuationSubring.valuation_germ_lt_iff _).2 (((hD a).2 h).mono fun n hn => ?_)
      exact (V.valuation_comap_lt_iff _).2 hn
  have hz' (a : M) : W.valuation z' ≠ W.valuation (algebraMap M B a) := by
    rcases (hz a).lt_or_gt with h | h
    · exact ((hlt a).1 h).ne
    · exact ((hlt a).2 h).ne'
  have hVW (a : M) : algebraMap M A a ∈ V ↔ algebraMap M B a ∈ W := by
    rw [hconst, ValuationSubring.coe_mem_germ_iff, eventually_const]
    exact Iff.rfl
  -- the embedding of `A` into the ultrapower that maps `z` to `z'`
  have : Algebra.IsAlgebraic M⟮z⟯.toSubfield A := ⟨halg⟩
  obtain ⟨ψ, hψ, hψV⟩ := V.exists_ringHom_comap_eq W (aeval z : M[X] →ₐ[M] A).toRingHom
    (aeval z' : M[X] →ₐ[M] B).toRingHom
    (ValuationSubring.valuation_aeval_le_iff_of_lt_iff hVW hz hz' fun a =>
      ⟨(hlt a).1, fun h => (hz a).lt_or_gt.resolve_right fun h' => ((hlt a).2 h').not_gt h⟩)
    M⟮z⟯.toSubfield (fun y hy => (mem_adjoin_simple_iff M y).1 hy)
  have hψM (a : M) : ψ (algebraMap M A a) = algebraMap M B a := by simpa using hψ (C a)
  have hψz : ψ z = z' := by simpa using hψ X
  have hψV' (y : A) : ψ y ∈ W ↔ y ∈ V := by rw [← ValuationSubring.mem_comap, hψV]
  -- the images of the elements of `w` are fixed by the Frobenius lift
  let j : B →+* (D : Filter M).Germ A := (algebraMap M A).mapGerm (D : Filter M)
  have hj (g : M → M) : j ((g : M → M) : (D : Filter M).Germ M) =
      ((fun n => algebraMap M A (g n) : M → A) : (D : Filter M).Germ A) :=
    RingHom.mapGerm_coe (algebraMap M A) D g
  have hjV (y : B) : j y ∈ V.germ D ↔ y ∈ W := y.inductionOn fun g => by
    rw [hj, ValuationSubring.coe_mem_germ_iff, ValuationSubring.coe_mem_germ_iff]
    exact Iff.rfl
  have hσ' := hσ.germ D
  have hfix (i : Fin m) : σ.mapGerm (D : Filter M) (j (ψ (w i))) = j (ψ (w i)) := by
    let χ₁ : A →+* (D : Filter M).Germ A :=
      ((σ.mapGerm (D : Filter M) : _ ≃+* _) : _ →+* _).comp (j.comp ψ)
    let χ₂ : A →+* (D : Filter M).Germ A := (j.comp ψ).comp (σ : A →+* A)
    have hχ : M⟮z⟯.toSubfield ≤ χ₁.eqLocusField χ₂ := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | hy)
      · obtain ⟨b, hb⟩ := hσM a
        change σ.mapGerm (D : Filter M) (j (ψ (algebraMap M A a))) = j (ψ (σ (algebraMap M A a)))
        rw [hb, hψM, hψM, hconst, hconst, hj, hj, RingEquiv.mapGerm_coe]
        simp only [hb]
      · rw [Set.mem_singleton_iff.1 hy]
        change σ.mapGerm (D : Filter M) (j (ψ z)) = j (ψ (σ z))
        rw [hσz, hψz, hj, RingEquiv.mapGerm_coe]
        exact Germ.coe_eq.2 hDσ
    have : Algebra.IsAlgebraic M⟮z⟯ A := ⟨halg⟩
    have : IsAlgClosure M⟮z⟯ A := ⟨inferInstance, inferInstance⟩
    obtain ⟨τ, hτ⟩ := exists_algEquiv_apply_eq (E := M⟮z⟯) χ₁ χ₂ fun x => hχ x.2
    have hτw : τ.restrictScalars M (w i) = w i := by
      refine V.apply_eq_of_forall_valuation_eq p hz (halg _) (hv i) _
        (τ.commutes (AdjoinSimple.gen M z)) fun y => ?_
      have h1 : χ₁ y ∈ V.germ D ↔ y ∈ V := by
        rw [← hψV', ← hjV]
        exact hσ'.mem_iff _
      have h2 : χ₂ (τ y) ∈ V.germ D ↔ τ y ∈ V := by
        rw [← hσ.mem_iff (τ y), ← hψV', ← hjV]
        exact Iff.rfl
      change τ y ∈ V ↔ y ∈ V
      rw [← h1, ← h2, hτ]
    have h := hτ (w i)
    change _ = χ₂ (τ.restrictScalars M (w i)) at h
    rw [hτw] at h
    change σ.mapGerm (D : Filter M) (j (ψ (w i))) = j (ψ (σ (w i))) at h
    rwa [hw] at h
  -- functions that represent the images of the elements of `w`
  choose u hu using fun i => (ψ (w i)).inductionOn (p := fun y => ∃ g : M → M,
    ((g : M → M) : (D : Filter M).Germ M) = y) fun g => ⟨g, rfl⟩
  have hu₁ : ∀ᶠ n in D, ∀ i, σ (algebraMap M A (u i n)) = algebraMap M A (u i n) := by
    refine eventually_all.2 fun i => ?_
    have h := hfix i
    rw [← hu, hj, RingEquiv.mapGerm_coe] at h
    exact Germ.coe_eq.1 h
  have hu₂ (P Q : MvPolynomial (Fin m) M) : ∀ᶠ n in D,
      (V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
        V.valuation (algebraMap M A (MvPolynomial.aeval (fun i => u i n) P)) ≤
          V.valuation (algebraMap M A (MvPolynomial.aeval (fun i => u i n) Q))) := by
    have hP (P : MvPolynomial (Fin m) M) : ψ (MvPolynomial.aeval w P) =
        ((fun n => MvPolynomial.aeval (fun i => u i n) P : M → M) : (D : Filter M).Germ M) := by
      rw [← Germ.aeval_coe_eq, funext hu]
      exact MvPolynomial.comp_aeval_apply (f := w) ({ ψ with commutes' := hψM } : A →ₐ[M] B) P
    have key : V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
        ∀ᶠ n in D, V.valuation (algebraMap M A (MvPolynomial.aeval (fun i => u i n) P)) ≤
          V.valuation (algebraMap M A (MvPolynomial.aeval (fun i => u i n) Q)) := by
      have h : V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
          W.valuation (ψ (MvPolynomial.aeval w P)) ≤ W.valuation (ψ (MvPolynomial.aeval w Q)) := by
        rw [← ValuationSubring.valuation_comap_le_iff, hψV]
      rw [h, hP, hP, ValuationSubring.valuation_germ_le_iff]
      simp only [ValuationSubring.valuation_comap_le_iff]
    by_cases h : V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q)
    · exact (key.1 h).mono fun n hn => iff_of_true h hn
    · exact (Ultrafilter.eventually_not.2 (mt key.2 h)).mono fun n hn => iff_of_false h hn
  obtain ⟨n, hn₁, hn₂⟩ := (hu₁.and ((eventually_all_finset S).2 fun P _ =>
    (eventually_all_finset S).2 fun Q _ => hu₂ P Q)).exists
  exact ⟨fun i => u i n, hn₁, hn₂⟩

/-- **Approximation for a new value.** Let `M` be a nontrivially valued algebraically closed
subfield of `A` that a Frobenius lift `σ` maps to itself, with finite orbits. Let `x` be a fixed
point of `σ` whose value is not the value of an element of `M`, and let `w` be a tuple of fixed
points that are algebraic over `M(x)`. Then finitely many polynomials over `M` are compared at `w`
in the same way as at some tuple of fixed points in `M`. -/
theorem exists_approx_of_valuation_ne (hf : 0 < f) (hσ : IsFrobeniusLift (p ^ f) V σ)
    (hσM : ∀ a : M, ∃ b : M, σ (algebraMap M A a) = algebraMap M A b)
    (hfin : ∀ a : M, ∃ r, 0 < r ∧ σ^[r] (algebraMap M A a) = algebraMap M A a)
    (hMV : ∃ a : M, algebraMap M A a ∉ V) {x : A} (hx : σ x = x)
    (hxM : ∀ a : M, V.valuation x ≠ V.valuation (algebraMap M A a)) {m : ℕ} (w : Fin m → A)
    (hw : ∀ i, σ (w i) = w i) (hwx : ∀ i, IsAlgebraic M⟮x⟯ (w i))
    (S : Finset (MvPolynomial (Fin m) M)) :
    ∃ w' : Fin m → M, (∀ i, σ (algebraMap M A (w' i)) = algebraMap M A (w' i)) ∧
      ∀ P ∈ S, ∀ Q ∈ S,
        (V.valuation (MvPolynomial.aeval w P) ≤ V.valuation (MvPolynomial.aeval w Q) ↔
          V.valuation (algebraMap M A (MvPolynomial.aeval w' P)) ≤
            V.valuation (algebraMap M A (MvPolynomial.aeval w' Q))) := by
  -- the algebraic closure `L` of `M(x)`
  let L := algebraicClosure M⟮x⟯ A
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed M⟮x⟯
  have : IsScalarTower M L A := .of_algebraMap_eq fun _ => rfl
  have : CharP L p := (algebraMap L A).charP (algebraMap L A).injective p
  have hσM' (a : M) : ∃ b : M, σ.symm (algebraMap M A a) = algebraMap M A b := by
    obtain ⟨r, hr, ha⟩ := hfin a
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
    have h (i : ℕ) : ∃ b : M, σ^[i] (algebraMap M A a) = algebraMap M A b := by
      induction i with
      | zero => exact ⟨a, rfl⟩
      | succ i ih =>
        obtain ⟨b, hb⟩ := ih
        rw [Function.iterate_succ_apply', hb]
        exact hσM b
    obtain ⟨b, hb⟩ := h r
    exact ⟨b, by rw [← hb, RingEquiv.symm_apply_eq, ← Function.iterate_succ_apply' σ r, ha]⟩
  have hsub (τ : A ≃+* A) (hτ : ∀ a : M, ∃ b : M, τ (algebraMap M A a) = algebraMap M A b)
      (hτx : τ x = x) (y : A) (hy : y ∈ L) : τ y ∈ L := by
    rw [mem_algebraicClosure_iff] at hy ⊢
    refine isAlgebraic_apply (τ : A →+* A) (fun a => ?_) hy
    exact ⟨⟨τ a, apply_mem_adjoin hτ (by simpa using hτx) a.2⟩, rfl⟩
  have hL (y : A) : y ∈ L ↔ σ y ∈ L := by
    refine ⟨hsub σ hσM hx y, fun h => ?_⟩
    simpa using hsub σ.symm hσM' (by rw [RingEquiv.symm_apply_eq, hx]) _ h
  let σ₁ : L ≃+* L := σ.restrict L L hL
  let V₁ : ValuationSubring L := V.comap (algebraMap L A)
  have hσ₁ : IsFrobeniusLift (p ^ f) V₁ σ₁ := hσ.comap (algebraMap L A) σ₁ fun _ => rfl
  have hiter (r : ℕ) (y : L) : algebraMap L A (σ₁^[r] y) = σ^[r] (algebraMap L A y) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have hσM₁ (a : M) : ∃ b : M, σ₁ (algebraMap M L a) = algebraMap M L b := by
    obtain ⟨b, hb⟩ := hσM a
    exact ⟨b, Subtype.ext hb⟩
  have hfin₁ (a : M) : ∃ r, 0 < r ∧ σ₁^[r] (algebraMap M L a) = algebraMap M L a := by
    obtain ⟨r, hr, ha⟩ := hfin a
    exact ⟨r, hr, (algebraMap L A).injective ((hiter r _).trans ha)⟩
  -- the elements of `L` are algebraic over `M(x)` inside `L`
  let x₁ : L := algebraMap M⟮x⟯ L (AdjoinSimple.gen M x)
  have hx₁M (a : M) : V₁.valuation x₁ ≠ V₁.valuation (algebraMap M L a) := fun h =>
    hxM a ((V.valuation_comap_eq_iff _).1 h)
  have halg₁ (y : L) : IsAlgebraic M⟮x₁⟯ y := by
    have h (u : M⟮x⟯) : algebraMap M⟮x⟯ L u ∈ M⟮x₁⟯ := by
      obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff M (u : A)).1 u.2
      refine (mem_adjoin_simple_iff M _).2 ⟨P, Q, (algebraMap L A).injective ?_⟩
      rw [map_div₀, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
      exact hPQ
    exact (Algebra.IsAlgebraic.isAlgebraic (R := M⟮x⟯) y).ringHom_of_comp_eq
      ((algebraMap M⟮x⟯ L).codRestrict M⟮x₁⟯ h) (RingHom.id L)
      (RingHom.injective _) rfl
  let w₁ (i : Fin m) : L := ⟨w i, mem_algebraicClosure_iff.2 (hwx i)⟩
  obtain ⟨z, hz, hσz, hzM, -, hval⟩ := exists_generator hf hσ₁ hσM₁ hfin₁ (x := x₁)
    (Subtype.ext hx) hx₁M (Set.finite_range w₁)
    (by rintro _ ⟨i, rfl⟩; exact Subtype.ext (hw i)) fun y _ => halg₁ y
  have halg (y : L) : IsAlgebraic M⟮z⟯ y := by
    refine isAlgebraic_adjoin_simple_of_isAlgebraic (halg₁ z) (fun h => ?_) (halg₁ y)
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_isAlgebraic h
    exact hzM a (by rw [ha])
  obtain ⟨w', hw', h⟩ := exists_approx_aux hf hσ₁ hσM₁ hfin₁
    (by obtain ⟨a, ha⟩ := hMV; exact ⟨a, ha⟩) hσz hzM halg w₁ (fun i => Subtype.ext (hw i))
    (fun i y hy hy0 => hval y (by
      refine (adjoin_le_iff.2 ?_ : M⟮z, w₁ i⟯ ≤ adjoin M (insert x₁ (Set.range w₁))) hy
      rintro _ (rfl | hy)
      · exact hz
      · rw [Set.mem_singleton_iff.1 hy]
        exact subset_adjoin M _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) hy0) S
  refine ⟨w', fun i => congrArg Subtype.val (hw' i), fun P hP Q hQ => ?_⟩
  have haeval (P : MvPolynomial (Fin m) M) :
      algebraMap L A (MvPolynomial.aeval w₁ P) = MvPolynomial.aeval w P :=
    MvPolynomial.comp_aeval_apply (f := w₁) (IsScalarTower.toAlgHom M L A) P
  have key := h P hP Q hQ
  rw [V.valuation_comap_le_iff, V.valuation_comap_le_iff, haeval, haeval] at key
  exact key

end HahnField
