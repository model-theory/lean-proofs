module

public import Formalized.P0048.Bounded
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Formalized.P0048.Transfer
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn

/-!
# P0048: elementary extensions of bounded fields

Let `K` be a perfect bounded field and let `U` be an elementary extension of `K` in the language of
rings (`P0048.IsElementaryExtension`).

* `K` is algebraically closed in `U` (`P0048.IsElementaryExtension.isIntegrallyClosedIn`).
* For every `m` there is an irreducible polynomial `q` over `K` such that all elements of degree at
  most `m` over `U` belong to `U(κ)`, for every root `κ` of `q`
  (`P0048.IsBounded.exists_mem_adjoin`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial

universe u

namespace P0048

/-- The field `U` is an elementary extension of its subfield `K` in the language of rings. -/
def IsElementaryExtension (K U : Type u) [Field K] [Field U] [Algebra K U] : Prop :=
  ∃ (_ : CompatibleRing K) (_ : CompatibleRing U) (j : K ↪ₑ[Language.ring] U),
    ∀ a, algebraMap K U a = j a

variable {K U : Type u} [Field K] [Field U] [Algebra K U]

/-- A field is algebraically closed in its elementary extensions. -/
theorem IsElementaryExtension.isIntegrallyClosedIn (h : IsElementaryExtension K U) :
    IsIntegrallyClosedIn K U := by
  obtain ⟨_, _, j, hj⟩ := h
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K U).injective, fun {x} hx => ?_⟩
  obtain ⟨a, ha⟩ := exists_solution (β := Unit) (T := Unit) j (algebraMap K U) hj
    (fun _ => (minpoly K x).toMvPolynomial ()) (y := fun _ => x) (fun _ => by
      change MvPolynomial.aeval (fun _ => x) _ = _
      rw [MvPolynomial.aeval_toMvPolynomial, minpoly.aeval])
  have hroot : (minpoly K x).IsRoot (a ()) := by
    have := ha ()
    rwa [MvPolynomial.eval_toMvPolynomial] at this
  have hdeg := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hx) hroot
  exact (minpoly.degree_eq_one_iff).1 hdeg

section FactorDiff

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The polynomial of degree less than `n` with given coefficients. -/
noncomputable def polyOf {n : ℕ} (a : Fin n → A) : A[X] := ∑ i, C (a i) * X ^ (i : ℕ)

theorem map_polyOf (f : A →+* B) {n : ℕ} (a : Fin n → A) :
    (polyOf a).map f = polyOf fun i => f (a i) := by
  simp [polyOf, Polynomial.map_sum]

theorem eq_polyOf {n : ℕ} {p : A[X]} (hp : p.degree < n) :
    p = polyOf fun i : Fin n => p.coeff i := by
  ext k
  simp only [polyOf, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
      fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl]
  · rw [coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.1 hk))]
    exact (Finset.sum_eq_zero fun (i : Fin n) _ => ite_eq_right fun h : k = i => hk (h ▸ i.2)).symm

theorem eq_X_pow_add_polyOf {n : ℕ} {p : A[X]} (hp : p.Monic) (hn : p.natDegree = n) :
    p = X ^ n + polyOf fun i : Fin n => p.coeff i := by
  subst hn
  conv_lhs => rw [hp.as_sum]
  rw [polyOf, Finset.sum_range]

/-- The difference between the monic polynomial with coefficients `a` and the product of linear
factors `Y - s j(X)`, where the polynomial `s j` has the coefficients `y (j, ·)`. -/
noncomputable def factorDiff {n e : ℕ} (a : Fin n → A) (y : Fin n × Fin e → A) : A[X][X] :=
  (X ^ n + polyOf a).map C - ∏ j, (X - C (polyOf fun k => y (j, k)))

theorem map_factorDiff (f : A →+* B) {n e : ℕ} (a : Fin n → A) (y : Fin n × Fin e → A) :
    (factorDiff a y).map (mapRingHom f) = factorDiff (fun i => f (a i)) fun i => f (y i) := by
  simp only [factorDiff, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_X,
    Polynomial.map_C, coe_mapRingHom, map_polyOf]
  congr 1
  rw [Polynomial.map_map, mapRingHom_comp_C, ← Polynomial.map_map, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, map_polyOf]

theorem degree_polyOf_lt {n : ℕ} (a : Fin n → A) : (polyOf a).degree < n := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_)
  exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 (Nat.cast_lt.2 i.2))

theorem monic_X_pow_add_polyOf [Nontrivial A] {n : ℕ} (a : Fin n → A) :
    (X ^ n + polyOf a).Monic ∧ (X ^ n + polyOf a).natDegree = n := by
  have h := degree_polyOf_lt a
  refine ⟨monic_X_pow_add h, natDegree_eq_of_degree_eq_some ?_⟩
  rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

end FactorDiff

/-- Let `K(κ)` contain all elements of degree at most `m`. Then the monic polynomials of degree at
most `m` are products of linear factors modulo the minimal polynomial of `κ`. -/
theorem exists_dvd_coeff_factorDiff {κ : AlgebraicClosure K} {m : ℕ}
    (hκ : ∀ z : AlgebraicClosure K, (minpoly K z).natDegree ≤ m →
      z ∈ IntermediateField.adjoin K {κ}) {n : ℕ} (hn : n ≤ m) (a : Fin n → K) :
    ∃ y : Fin n × Fin (minpoly K κ).natDegree → K, ∀ t,
      minpoly K κ ∣ (factorDiff a y).coeff t := by
  have hint : IsIntegral K κ := Algebra.IsIntegral.isIntegral κ
  obtain ⟨hP, hPn⟩ := monic_X_pow_add_polyOf a
  set P : K[X] := X ^ n + polyOf a with hPdef
  -- The roots of the polynomial.
  obtain ⟨z, hz⟩ : ∃ z : Fin n → AlgebraicClosure K,
      P.map (algebraMap K (AlgebraicClosure K)) = ∏ j, (X - C (z j)) := by
    have hsplit := IsAlgClosed.splits (P.map (algebraMap K (AlgebraicClosure K)))
    have hcard := hsplit.natDegree_eq_card_roots
    rw [natDegree_map, hPn] at hcard
    have h₁ := hsplit.eq_prod_roots_of_monic (hP.map _)
    obtain ⟨l, hl⟩ := Quot.exists_rep (P.map (algebraMap K (AlgebraicClosure K))).roots
    have hl' : (P.map (algebraMap K (AlgebraicClosure K))).roots = l := hl.symm
    rw [hl'] at h₁ hcard
    have hn' : n = l.length := hcard
    subst hn'
    exact ⟨fun i => l[i], h₁.trans ((Fin.prod_univ_fun_getElem l fun x => X - C x).symm)⟩
  have hzκ : ∀ j, ∃ s : K[X], s.degree < (minpoly K κ).natDegree ∧ aeval κ s = z j := by
    intro j
    have hroot : aeval (z j) P = 0 := by
      rw [← eval_map_algebraMap, hz, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hdeg : (minpoly K (z j)).natDegree ≤ m :=
      (natDegree_le_of_dvd (minpoly.dvd K _ hroot) hP.ne_zero).trans (hPn.trans_le hn)
    obtain ⟨r, hr⟩ : ∃ r : K[X], aeval κ r = z j := by
      have h := hκ _ hdeg
      rwa [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at h
    refine ⟨r %ₘ minpoly K κ, ?_, ?_⟩
    · rw [← degree_eq_natDegree (minpoly.ne_zero hint)]
      exact degree_modByMonic_lt _ (minpoly.monic hint)
    · rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval K κ), hr]
  choose s hs hsz using hzκ
  refine ⟨fun p => (s p.1).coeff p.2, fun t => minpoly.dvd K κ ?_⟩
  have h₁ : ∀ j, polyOf (fun k : Fin (minpoly K κ).natDegree => (s j).coeff k) = s j :=
    fun j => (eq_polyOf (hs j)).symm
  have h₂ : (factorDiff a fun p : Fin n × Fin (minpoly K κ).natDegree =>
      (s p.1).coeff p.2).map (aeval κ : K[X] →ₐ[K] AlgebraicClosure K).toRingHom = 0 := by
    simp only [factorDiff, h₁, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_X,
      Polynomial.map_C]
    rw [← hPdef, Polynomial.map_map, sub_eq_zero]
    refine Eq.trans ?_ (hz.trans (Finset.prod_congr rfl fun j _ => by rw [← hsz j]; rfl))
    congr 1
    ext x
    simp
  have h₃ := congrArg (fun p => p.coeff t) h₂
  simpa [coeff_map] using h₃

/-- A divisibility of coefficients that holds over `K` for all coefficients `a` and suitable
coefficients `y` holds over every elementary extension. -/
theorem IsElementaryExtension.exists_dvd_coeff_factorDiff (h : IsElementaryExtension K U) {q : K[X]}
    (hq : q.Monic) {n e : ℕ}
    (hK : ∀ a : Fin n → K, ∃ y : Fin n × Fin e → K, ∀ t, q ∣ (factorDiff a y).coeff t)
    (a : Fin n → U) :
    ∃ y : Fin n × Fin e → U, ∀ t, q.map (algebraMap K U) ∣ (factorDiff a y).coeff t := by
  obtain ⟨_, _, j, hj⟩ := h
  -- We consider the remainders of the coefficients for indeterminate coefficients `a` and `y`.
  let R := MvPolynomial (Fin n ⊕ Fin n × Fin e) K
  let G : R[X][X] := factorDiff (fun i => MvPolynomial.X (Sum.inl i))
    fun p => MvPolynomial.X (Sum.inr p)
  let c (t : ℕ) : R[X] := G.coeff t %ₘ q.map (algebraMap K R)
  have key : ∀ (M : Type u) [Field M] (i : K →+* M) (a : Fin n → M) (y : Fin n × Fin e → M),
      (∀ p : Fin (G.natDegree + 1) × Fin (q.natDegree + 1),
        MvPolynomial.eval₂ i (Sum.elim a y) ((c p.1).coeff p.2) = 0) ↔
      ∀ t, q.map i ∣ (factorDiff a y).coeff t := by
    intro M _ i a y
    let ev : R →+* M := MvPolynomial.eval₂Hom i (Sum.elim a y)
    have hG : G.map (mapRingHom ev) = factorDiff a y := by
      rw [map_factorDiff]
      exact congrArg₂ factorDiff (funext fun _ => MvPolynomial.eval₂_X _ _ _)
        (funext fun _ => MvPolynomial.eval₂_X _ _ _)
    have hc : ∀ t, (c t).map ev = (factorDiff a y).coeff t %ₘ q.map i := by
      intro t
      rw [map_modByMonic _ (hq.map _), ← hG, coeff_map, Polynomial.map_map]
      congr 2
      ext x
      simp [ev, R]
    constructor
    · intro h t
      rw [← modByMonic_eq_zero_iff_dvd (hq.map i), ← hc]
      ext u
      rw [coeff_map, coeff_zero]
      by_cases ht : t < G.natDegree + 1
      · by_cases hu : u < q.natDegree + 1
        · exact h (⟨t, ht⟩, ⟨u, hu⟩)
        · have h₁ : (c t).natDegree < u := by
            refine ((natDegree_modByMonic_le _ (hq.map _)).trans natDegree_map_le).trans_lt ?_
            omega
          rw [coeff_eq_zero_of_natDegree_lt h₁, map_zero]
      · have h₁ : c t = 0 := by
          change G.coeff t %ₘ _ = 0
          rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_modByMonic]
        rw [h₁, coeff_zero, map_zero]
    · intro h p
      change ev ((c p.1).coeff p.2) = 0
      rw [← coeff_map, hc, (modByMonic_eq_zero_iff_dvd (hq.map i)).2 (h _), coeff_zero]
  obtain ⟨y, hy⟩ := forall_exists_solution j (algebraMap K U) hj
    (fun p : Fin (G.natDegree + 1) × Fin (q.natDegree + 1) => (c p.1).coeff p.2) (fun a => by
      obtain ⟨y, hy⟩ := hK a
      exact ⟨y, (key K (RingHom.id K) a y).2 (by simpa using hy)⟩) a
  exact ⟨y, (key U (algebraMap K U) a y).1 hy⟩

/-- **The algebraic closure of an elementary extension.** Let `K` be a perfect bounded field. For
every `m` there is an irreducible polynomial `q` over `K` with the following property. Let `U` be an
elementary extension of `K`, and let `κ` be a root of `q` in an extension field `Ω` of `U`. Then all
elements of `Ω` of degree at most `m` over `U` belong to `U[κ]`. -/
theorem IsBounded.exists_eq_aeval [PerfectField K] (hK : IsBounded K) (m : ℕ) :
    ∃ q : K[X], q.Monic ∧ Irreducible q ∧
      ∀ (U : Type u) [Field U] [Algebra K U], IsElementaryExtension K U →
        ∀ (Ω : Type u) [Field Ω] [Algebra U Ω] (κ : Ω),
          eval₂ ((algebraMap U Ω).comp (algebraMap K U)) κ q = 0 →
          ∀ z : Ω, IsIntegral U z → (minpoly U z).natDegree ≤ m →
            ∃ s : U[X], s.degree < q.degree ∧ aeval κ s = z := by
  obtain ⟨κ₀, -, hκ₀⟩ := hK.exists_primitive m
  have hint : IsIntegral K κ₀ := Algebra.IsIntegral.isIntegral κ₀
  refine ⟨minpoly K κ₀, minpoly.monic hint, minpoly.irreducible hint,
    fun U _ _ hU Ω _ _ κ hκ z hz hzm => ?_⟩
  obtain ⟨y, hy⟩ := hU.exists_dvd_coeff_factorDiff (minpoly.monic hint)
    (fun a => exists_dvd_coeff_factorDiff hκ₀ hzm a) fun i => (minpoly U z).coeff i
  have h₁ : (factorDiff (fun i : Fin (minpoly U z).natDegree => (minpoly U z).coeff i) y).map
      (aeval κ : U[X] →ₐ[U] Ω).toRingHom = 0 := by
    ext t
    rw [coeff_map, coeff_zero]
    obtain ⟨r, hr⟩ := hy t
    have h₂ : aeval κ ((minpoly K κ₀).map (algebraMap K U)) = 0 := by
      rw [aeval_def, eval₂_map, hκ]
    rw [hr]
    change aeval κ (_ * r) = 0
    rw [map_mul, h₂, zero_mul]
  -- So the minimal polynomial of `z` is a product of linear factors over `U[κ]`.
  rw [factorDiff, ← eq_X_pow_add_polyOf (minpoly.monic hz) rfl, Polynomial.map_sub,
    Polynomial.map_map, sub_eq_zero, Polynomial.map_prod] at h₁
  have h₂ : ((aeval κ : U[X] →ₐ[U] Ω).toRingHom.comp C) = algebraMap U Ω := by
    ext x
    simp
  have h₃ := congrArg (eval z) h₁
  rw [h₂, eval_map_algebraMap, minpoly.aeval, eval_prod] at h₃
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h₃.symm
  refine ⟨polyOf fun k => y (j, k), ?_, ?_⟩
  · rw [degree_eq_natDegree (minpoly.ne_zero hint)]
    exact degree_polyOf_lt _
  · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hj
    exact hj.symm

/-- **Relative algebraic closure.** Let `M ⊆ M'` be elementary extensions of a perfect bounded
field. Then `M` is algebraically closed in `M'`. -/
theorem IsBounded.isIntegrallyClosedIn [PerfectField K] (hK : IsBounded K) {M M' : Type u} [Field M]
    [Field M'] [Algebra K M] [Algebra K M'] [Algebra M M'] [IsScalarTower K M M']
    (hM : IsElementaryExtension K M) (hM' : IsElementaryExtension K M') :
    IsIntegrallyClosedIn M M' := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap M M').injective, fun {x} hx => ?_⟩
  obtain ⟨q, hq, hirr, key⟩ := hK.exists_eq_aeval (minpoly M x).natDegree
  let Ω := AlgebraicClosure M'
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible hirr).ne'
  have hmin : minpoly K κ = q := (minpoly.eq_of_irreducible_of_monic hirr hκ hq).symm
  have hint : IsIntegral K κ := ⟨q, hq, hκ⟩
  have hmin' : minpoly M' κ = q.map (algebraMap K M') := by
    rw [← TauCeti.minpoly.map_algebraMap_of_isIntegrallyClosedIn hM'.isIntegrallyClosedIn hint,
      hmin]
  have hinj : Function.Injective (algebraMap M' Ω) := (algebraMap M' Ω).injective
  obtain ⟨s, hs, hsx⟩ := key M hM Ω κ
    (by rwa [← IsScalarTower.algebraMap_eq K M Ω]) (algebraMap M' Ω x) (hx.algebraMap)
    (by rw [minpoly.algebraMap_eq hinj])
  -- The polynomial `s - x` of small degree vanishes at `κ`.
  have h₁ : s.map (algebraMap M M') - C x = 0 := by
    by_contra h0
    have h₂ : aeval κ (s.map (algebraMap M M') - C x) = 0 := by
      rw [map_sub, aeval_map_algebraMap, hsx, aeval_C, sub_self]
    have h₃ := minpoly.degree_le_of_ne_zero M' κ h0 h₂
    rw [hmin', degree_map] at h₃
    refine absurd h₃ (not_le.2 ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)))
    · rwa [degree_map]
    · exact degree_C_le.trans_lt (degree_pos_of_irreducible hirr)
  refine ⟨s.coeff 0, ?_⟩
  have h₂ := congrArg (fun p => p.coeff 0) (sub_eq_zero.1 h₁)
  rwa [coeff_map, coeff_C_zero] at h₂

end P0048
