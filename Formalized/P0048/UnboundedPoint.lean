module

public import Formalized.P0048.Defs
public import Formalized.P0048.UnboundedReal
import Formalized.P0048.RegularPoint

/-!
# P0048: one polynomial for finitely many extensions

Let `K` be a pseudo real closed field of characteristic zero, and let `q 0, …, q m` be separable
monic polynomials of degree `n` over `K` without zeros in the real closed fields that are algebraic
over `K`. Then there is one monic polynomial `p` of degree `n` over `K` such that the algebras
`K[X]/(p - i)` and `K[X]/(q i)` are isomorphic for `i = 0, …, m`
(`P0048.exists_relations_of_isPRC`).

For the proof let `Ω` be the algebraic closure of `K`, and let `Λ` be the algebraic closure of the
field of rational functions in `n` variables over `Ω`. The polynomial `P` with these variables as
coefficients has the properties that `Formalized.P0048.UnboundedAut` asks for. So there is a regular
extension `F` of `K` with a polynomial of this kind (`Formalized.P0048.UnboundedTwist`), and all
orders of `K` extend to `F` (`Formalized.P0048.UnboundedReal`). Since `K` is pseudo real closed, it
follows that there is also a polynomial of this kind over `K` (`Formalized.P0048.RegularPoint`).
-/

@[expose] public section

open Polynomial

universe u

namespace P0048

/-! ### Polynomials with given coefficients -/

section Coefficients

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The polynomial `a 0 + a 1 X + … + a (n - 1) X ^ (n - 1)`. -/
noncomputable def lowPoly (a : Fin n → A) : A[X] := ∑ k, C (a k) * X ^ (k : ℕ)

/-- The polynomial `a 0 + a 1 X + … + a (n - 1) X ^ (n - 1) + X ^ n`. -/
noncomputable def monicPoly (a : Fin n → A) : A[X] := X ^ n + lowPoly a

theorem degree_lowPoly_lt (a : Fin n → A) : (lowPoly a).degree < n := degree_sum_fin_lt a

theorem monic_monicPoly (a : Fin n → A) : (monicPoly a).Monic :=
  monic_X_pow_add (degree_lowPoly_lt a)

theorem natDegree_monicPoly [Nontrivial A] (a : Fin n → A) : (monicPoly a).natDegree = n :=
  natDegree_eq_of_degree_eq_some (by
    rw [monicPoly, degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact degree_lowPoly_lt a)

theorem coeff_lowPoly (a : Fin n → A) (k : Fin n) : (lowPoly a).coeff k = a k := by
  rw [lowPoly, finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [coeff_X_pow, Fin.val_ne_of_ne hl.symm]
  · simp

theorem coeff_monicPoly (a : Fin n → A) (k : Fin n) : (monicPoly a).coeff k = a k := by
  rw [monicPoly, coeff_add, coeff_X_pow, ite_eq_right k.2.ne, zero_add, coeff_lowPoly]

theorem map_lowPoly {B : Type*} [CommRing B] (f : A →+* B) (a : Fin n → A) :
    (lowPoly a).map f = lowPoly fun k => f (a k) := by
  simp [lowPoly, Polynomial.map_sum]

theorem map_monicPoly {B : Type*} [CommRing B] (f : A →+* B) (a : Fin n → A) :
    (monicPoly a).map f = monicPoly fun k => f (a k) := by
  simp [monicPoly, map_lowPoly]

/-- A polynomial of degree less than `n` is given by its first `n` coefficients. -/
theorem lowPoly_coeff {p : A[X]} (hp : p.degree < n) :
    lowPoly (fun k : Fin n => p.coeff k) = p := by
  ext k
  by_cases hk : k < n
  · exact coeff_lowPoly _ ⟨k, hk⟩
  · rw [coeff_eq_zero_of_degree_lt ((degree_lowPoly_lt _).trans_le (by exact_mod_cast not_lt.1 hk)),
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.1 hk))]

/-- A monic polynomial of degree `n` is given by its first `n` coefficients. -/
theorem monicPoly_coeff {p : A[X]} (hp : p.Monic) (hn : p.natDegree = n) :
    monicPoly (fun k : Fin n => p.coeff k) = p := by
  nontriviality A
  have hdeg : (p - X ^ n).degree < (n : WithBot ℕ) := by
    have h₁ : p.degree = n := by rw [degree_eq_natDegree hp.ne_zero, hn]
    refine (degree_sub_lt_left ?_ hp.ne_zero ?_).trans_eq h₁
    · rw [h₁, degree_X_pow]
    · rw [hp.leadingCoeff, leadingCoeff_X_pow]
  have h := lowPoly_coeff hdeg
  have h₂ : (fun k : Fin n => (p - X ^ n).coeff k) = fun k : Fin n => p.coeff k := by
    funext k
    rw [coeff_sub, coeff_X_pow, ite_eq_right k.2.ne, sub_zero]
  rw [monicPoly, ← h₂, h]
  ring

end Coefficients

/-- A monic polynomial of degree `n` over an algebraically closed field is a product of `n` linear
factors. -/
theorem exists_eq_prod_X_sub_C {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ} {p : F[X]}
    (hp : p.Monic) (hn : p.natDegree = n) : ∃ y : Fin n → F, p = ∏ j, (X - C (y j)) := by
  have hs := IsAlgClosed.splits p
  obtain ⟨l, hl⟩ := Quot.exists_rep p.roots
  have hlen : l.length = n := by
    rw [← hn, hs.natDegree_eq_card_roots, ← hl]
    rfl
  subst hlen
  refine ⟨fun j => l[j], ?_⟩
  rw [hs.eq_prod_roots_of_monic hp, ← hl]
  exact (Fin.prod_univ_fun_getElem l fun a => X - C a).symm

/-! ### Real closures as subfields of the algebraic closure -/

/-- A real closed field that is algebraic over `K` is isomorphic over `K` to a subfield of the
algebraic closure of `K`. -/
theorem exists_subfield_of_isRealClosed {K R : Type*} [Field K] [Field R] [Algebra K R]
    [IsRealClosed R] [Algebra.IsAlgebraic K R] :
    ∃ (R' : Subfield (AlgebraicClosure K)) (f : R →ₐ[K] AlgebraicClosure K), IsRealClosed R' ∧
      Algebra.IsAlgebraic R' (AlgebraicClosure K) ∧ (∀ r, f r ∈ R') ∧
      ∀ a : K, algebraMap K (AlgebraicClosure K) a ∈ R' := by
  let f : R →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have h₁ : IsRealClosed f.fieldRange := (AlgEquiv.ofInjectiveField f).toRingEquiv.isRealClosed
  have h₂ : Algebra.IsAlgebraic f.fieldRange (AlgebraicClosure K) := .tower_top (K := K) _
  exact ⟨f.fieldRange.toSubfield, f, h₁, h₂, fun r => ⟨r, rfl⟩,
    fun a => f.fieldRange.algebraMap_mem a⟩

/-! ### The polynomial over `K` -/

/-- **One polynomial for finitely many extensions.** Let `K` be a pseudo real closed field of
characteristic zero, and let `q 0, …, q m` be separable monic polynomials of degree `n` over `K`
without zeros in the real closed fields that are algebraic over `K`. Then there is a monic
polynomial `p` of degree `n` over `K` such that the algebras `K[X]/(p - i)` and `K[X]/(q i)` are
isomorphic for every `i`. The polynomials `u i` and `v i` give the isomorphisms. -/
theorem exists_relations_of_isPRC {K : Type u} [Field K] [CharZero K] (hK : IsPRC K) {m n : ℕ}
    (hn : n ≠ 0) {q : Fin (m + 1) → K[X]} (hq : ∀ i, (q i).Monic) (hqn : ∀ i, (q i).natDegree = n)
    (hqs : ∀ i, (q i).Separable)
    (hreal : ∀ (R : Subfield (AlgebraicClosure K)) [IsRealClosed R],
      (∀ a : K, algebraMap K (AlgebraicClosure K) a ∈ R) → ∀ i, ∀ y ∈ R, aeval y (q i) ≠ 0) :
    ∃ (p : K[X]) (u v : Fin (m + 1) → K[X]), p.Monic ∧ p.natDegree = n ∧
      ∀ i, (u i).degree < n ∧ (v i).degree < n ∧
        q i ∣ (p - C ((i : ℕ) : K)).comp (u i) ∧ q i ∣ (v i).comp (u i) - X := by
  let Ω := AlgebraicClosure K
  let Λ := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) Ω))
  have hcharΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hnΩ : (n : Ω) ≠ 0 := by exact_mod_cast hn
  -- the generic polynomial
  let t (k : Fin n) : Λ := algebraMap (MvPolynomial (Fin n) Ω) Λ (.X k)
  have ht : IsTranscendenceBasis Ω t := by
    let A := MvPolynomial (Fin n) Ω
    have : Algebra.IsAlgebraic A (FractionRing A) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    have : Algebra.IsAlgebraic A Λ := .trans A (FractionRing A) Λ
    have : FaithfulSMul A Λ := (faithfulSMul_iff_algebraMap_injective A Λ).2 <| by
      rw [IsScalarTower.algebraMap_eq A (FractionRing A) Λ]
      exact (algebraMap (FractionRing A) Λ).injective.comp (IsFractionRing.injective A _)
    exact (IsTranscendenceBasis.mvPolynomial (Fin n) Ω).algebraMap_comp
  let P : Λ[X] := monicPoly t
  have hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k := by
    simpa only [P, coeff_monicPoly] using ht
  let c (i : Fin (m + 1)) : K := ((i : ℕ) : K)
  have hc : Function.Injective c := fun i j h => Fin.ext (Nat.cast_injective h)
  -- its roots, and those of the given polynomials
  have hx (i : Fin (m + 1)) : ∃ y : Fin n → Λ,
      P - C (algebraMap Ω Λ (algebraMap K Ω (c i))) = ∏ j, (X - C (y j)) := by
    have hdeg : (C (algebraMap Ω Λ (algebraMap K Ω (c i)))).degree < P.degree := by
      refine degree_C_le.trans_lt ?_
      rw [degree_eq_natDegree (monic_monicPoly t).ne_zero, natDegree_monicPoly]
      exact_mod_cast hn.bot_lt
    refine exists_eq_prod_X_sub_C ((monic_monicPoly t).sub_of_left hdeg) ?_
    rw [natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_C, natDegree_monicPoly]; exact hn.bot_lt), natDegree_monicPoly]
  choose x hx using hx
  choose α hα using fun i => exists_eq_prod_X_sub_C (F := Ω) ((hq i).map (algebraMap K Ω))
    (((hq i).natDegree_map _).trans (hqn i))
  have hαi (i) : Function.Injective (α i) :=
    separable_prod_X_sub_C_iff.1 (hα i ▸ (hqs i).map)
  have hrows : IsRows P (fun i => algebraMap K Ω (c i)) x := hx
  let F := fixedBy (twistSet K P x α)
  have hreg : IsIntegrallyClosedIn K F := isIntegrallyClosedIn_twist hnΩ hrows (monic_monicPoly t)
    (natDegree_monicPoly t) hP hc hαi hα
  -- all orders of `K` extend to `F`
  have hord (R : Type u) [Field R] [Algebra K R] (_ : IsRealClosed R)
      (_ : Algebra.IsAlgebraic K R) : ∃ (V : Type u) (_ : Field V) (_ : IsRealClosed V)
        (ε : F →+* V), ∀ a : K, IsSquare (algebraMap K R a) → IsSquare (ε (algebraMap K F a)) := by
    obtain ⟨R', f, _, _, hf, hKR⟩ := exists_subfield_of_isRealClosed (K := K) (R := R)
    obtain ⟨V, hV, ε, hε⟩ := exists_real_embedding hnΩ hrows hP hc hαi hα (l := Fin.last m)
      (fun i hi => ⟨m - i, (Nat.sub_pos_of_lt (Fin.val_lt_last hi)).ne', by
        simp only [c, Fin.val_last]
        rw [Nat.cast_sub (Fin.is_le i)]⟩) R' hKR fun i j hij => by
          refine hreal R' hKR i _ hij ?_
          rw [aeval_def, ← eval_map, hα i, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    refine ⟨V, inferInstance, hV, ε, fun a ha => hε a ?_⟩
    obtain ⟨r, hr⟩ := ha
    exact ⟨f r, hf r, by rw [← map_mul, ← hr, f.commutes]⟩
  -- so `F` has points in `K`
  have hpoints (S : Finset F) : Nonempty (Algebra.adjoin K (S : Set F) →ₐ[K] K) :=
    hK.hasHypersurfacePoints.exists_algHom hreg hord S
  obtain ⟨p, u, v, hp, hrel⟩ := exists_relations hrows
    (fun i => (hrows.isTranscendenceBasis hP i).1.injective) hαi hα
  have hinj : Function.Injective (algebraMap F Λ) := (algebraMap F Λ).injective
  refine exists_relations_of_algHom hpoints hq (p := p) (u := u) (v := v)
    (hinj.monic_map_iff.2 (hp ▸ monic_monicPoly t)) ?_ hrel
  rw [← natDegree_map_eq_of_injective hinj, hp, natDegree_monicPoly]

end P0048
