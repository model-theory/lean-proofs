module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Separable
import Formalized.P0048.Transfer
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.TranscendentalSeparable
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
import TauCeti.FieldTheory.Separable.GeometricallyReduced

/-!
# P0048: elementary extensions of bounded fields that are not perfect

Let `K` be a bounded field, and let `U` be an elementary extension of `K` in the language of rings.
In `Formalized.P0048.ElementaryExtension` the field `K` is perfect. Here we prove the corresponding
statements without this assumption, for the elements that are separable over `U`.

* For every `m` there is an irreducible separable polynomial `q` over `K` such that all separable
  elements of degree at most `m` over `U` belong to `U(κ)`, for every root `κ` of `q`
  (`P0048.IsBounded.exists_eq_aeval_of_isSeparable`).
* Elementary extensions are separable (`P0048.IsElementaryExtension.isSeparableHom`).
* Let `M ⊆ M'` be elementary extensions of `K` such that `M'` is separable over `M`. Then `M` is
  algebraically closed in `M'` (`P0048.IsBounded.isIntegrallyClosedIn_of_isSeparableHom`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial IntermediateField

universe u

namespace P0048

/-! ### Transfer of conditional statements -/

/-- Let `c` and `p` be finite families of polynomials over `K`. If over `K` every zero `x` of `c`
can be completed to a zero `(x, y)` of `p`, then this is the case over every elementary extension
of `K`. -/
theorem forall_exists_solution_of_forall {K U : Type u} [Field K] [Field U] [CompatibleRing K]
    [CompatibleRing U] (j : K ↪ₑ[Language.ring] U) (i : K →+* U) (hi : ∀ a, i a = j a)
    {γ β S T : Type*} [Finite γ] [Finite β] [Finite S] [Finite T] (c : S → MvPolynomial γ K)
    (p : T → MvPolynomial (γ ⊕ β) K)
    (h : ∀ x : γ → K, (∀ s, MvPolynomial.eval x (c s) = 0) →
      ∃ y : β → K, ∀ t, MvPolynomial.eval (Sum.elim x y) (p t) = 0)
    (x : γ → U) (hx : ∀ s, MvPolynomial.eval₂ i x (c s) = 0) :
    ∃ y : β → U, ∀ t, MvPolynomial.eval₂ i (Sum.elim x y) (p t) = 0 := by
  classical
  have := Fintype.ofFinite S
  -- We ask that `p t` is a linear combination of the values of `c` with unknown coefficients.
  let p' (t : T) : MvPolynomial (γ ⊕ (β ⊕ T × S)) K :=
    MvPolynomial.rename (Sum.map id Sum.inl) (p t) -
      ∑ s, MvPolynomial.X (Sum.inr (Sum.inr (t, s))) * MvPolynomial.rename Sum.inl (c s)
  have key : ∀ (M : Type u) [Field M] (i : K →+* M) (x : γ → M) (y : β ⊕ T × S → M) (t : T),
      MvPolynomial.eval₂ i (Sum.elim x y) (p' t) =
        MvPolynomial.eval₂ i (Sum.elim x (y ∘ Sum.inl)) (p t) -
          ∑ s, y (Sum.inr (t, s)) * MvPolynomial.eval₂ i x (c s) := by
    intro M _ i x y t
    have h₁ : (Sum.elim x y) ∘ Sum.map id Sum.inl = Sum.elim x (y ∘ Sum.inl) := by
      funext z
      rcases z with z | z <;> rfl
    change MvPolynomial.eval₂Hom i (Sum.elim x y) (p' t) = _
    rw [map_sub, map_sum]
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename, h₁,
      MvPolynomial.eval₂_X, Sum.elim_inr, Sum.elim_comp_inl]
  obtain ⟨y, hy⟩ := forall_exists_solution j i hi p' (fun x => by
    by_cases hc : ∀ s, MvPolynomial.eval x (c s) = 0
    · obtain ⟨y, hy⟩ := h x hc
      refine ⟨Sum.elim y 0, fun t => ?_⟩
      refine (key K (RingHom.id K) x _ t).trans ?_
      rw [Sum.elim_comp_inl]
      refine (congrArg₂ (· - ·) (hy t) (Finset.sum_eq_zero fun s _ => ?_)).trans (sub_zero _)
      exact (congrArg _ (hc s)).trans (mul_zero _)
    · push Not at hc
      obtain ⟨s₀, hs₀⟩ := hc
      refine ⟨Sum.elim 0 fun q => if q.2 = s₀ then
        MvPolynomial.eval (Sum.elim x 0) (p q.1) / MvPolynomial.eval x (c s₀) else 0, fun t => ?_⟩
      refine (key K (RingHom.id K) x _ t).trans ?_
      rw [Sum.elim_comp_inl, sub_eq_zero, Finset.sum_eq_single s₀]
      · rw [Sum.elim_inr, ite_eq_left rfl]
        exact (div_mul_cancel₀ _ hs₀).symm
      · intro s _ hs
        rw [Sum.elim_inr, ite_eq_right hs, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h) x
  refine ⟨y ∘ Sum.inl, fun t => ?_⟩
  have := hy t
  rw [key, Finset.sum_eq_zero fun s _ => by rw [hx s, mul_zero], sub_zero] at this
  exact this

/-! ### Separable elements over a bounded field -/

variable {K U : Type u} [Field K]

/-- The splitting field of a separable polynomial of degree at most `m` has degree at most `m!`. -/
theorem finrank_adjoin_rootSet_le_of_separable {p : K[X]} (hp : p.Separable) {m : ℕ}
    (hm : p.natDegree ≤ m) :
    Module.finrank K (adjoin K (p.rootSet (AlgebraicClosure K))) ≤ m.factorial := by
  let E := adjoin K (p.rootSet (AlgebraicClosure K))
  have : IsSplittingField K E p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  rw [(IsSplittingField.algEquiv E p).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hp]
  have : Fact ((p.map (algebraMap K p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  refine (Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p p.SplittingField)).trans ?_
  rw [Nat.card_perm, Nat.card_coe_set_eq]
  exact Nat.factorial_le ((ncard_rootSet_le p _).trans hm)

/-- **Separable elements of bounded degree.** Let `K` be a bounded field. For every `m` there is a
finite Galois extension `K(κ)` of `K` that contains all separable elements of degree at most
`m`. -/
theorem IsBounded.exists_primitive_of_isSeparable (hK : IsBounded K) (m : ℕ) :
    ∃ κ : AlgebraicClosure K, IsGalois K K⟮κ⟯ ∧
      ∀ z : AlgebraicClosure K, IsSeparable K z → (minpoly K z).natDegree ≤ m → z ∈ K⟮κ⟯ := by
  let S : Set (IntermediateField K (AlgebraicClosure K)) :=
    ⋃ d ∈ Set.Iic m.factorial, {E | FiniteDimensional K E ∧ IsGalois K E ∧ Module.finrank K E = d}
  have hS : S.Finite := (Set.finite_Iic _).biUnion fun d _ => hK d
  have hS' : ∀ E ∈ S, FiniteDimensional K E ∧ IsGalois K E := by
    intro E hE
    obtain ⟨d, -, h₁, h₂, -⟩ := Set.mem_iUnion₂.1 hE
    exact ⟨h₁, h₂⟩
  have : Finite S := hS
  have h₁ : ∀ E : S, FiniteDimensional K E.1 := fun E => (hS' E E.2).1
  have h₂ : ∀ E : S, Normal K E.1 := fun E => have := (hS' E E.2).2; inferInstance
  have h₃ : ∀ E : S, Algebra.IsSeparable K E.1 := fun E => have := (hS' E E.2).2; inferInstance
  let E₀ : IntermediateField K (AlgebraicClosure K) := ⨆ E : S, E.1
  have : FiniteDimensional K E₀ := inferInstance
  have : Normal K E₀ := inferInstance
  have : Algebra.IsSeparable K E₀ := inferInstance
  have : IsGalois K E₀ := ⟨⟩
  obtain ⟨κ, hκ⟩ := Field.exists_primitive_element K E₀
  have hκ' : K⟮(κ : AlgebraicClosure K)⟯ = E₀ := by
    have := congrArg IntermediateField.lift hκ
    rwa [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at this
  have hgal : ∀ E : IntermediateField K (AlgebraicClosure K), E = E₀ → IsGalois K E := by
    rintro _ rfl
    exact this
  refine ⟨κ, hgal _ hκ', fun z hsep hz => ?_⟩
  rw [hκ']
  have hint : IsIntegral K z := hsep.isIntegral
  let p := minpoly K z
  let E := adjoin K (p.rootSet (AlgebraicClosure K))
  have hsplit : IsSplittingField K E p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K E := IsSplittingField.finiteDimensional E p
  have : IsGalois K E := IsGalois.of_separable_splitting_field (p := p) hsep
  have hE : E ∈ S := Set.mem_iUnion₂.2 ⟨Module.finrank K E,
    finrank_adjoin_rootSet_le_of_separable hsep hz, ‹_›, this, rfl⟩
  have h₃ : E ≤ E₀ := le_iSup (fun E : S => E.1) ⟨E, hE⟩
  exact h₃ (subset_adjoin K _ (mem_rootSet.2 ⟨minpoly.ne_zero hint, minpoly.aeval K z⟩))

/-- Let `K(κ)` contain all roots of a monic polynomial. Then this polynomial is a product of linear
factors modulo the minimal polynomial of `κ`. -/
theorem exists_dvd_coeff_factorDiff_of_forall {κ : AlgebraicClosure K} {n : ℕ} (a : Fin n → K)
    (hκ : ∀ z : AlgebraicClosure K, aeval z (X ^ n + polyOf a) = 0 → z ∈ K⟮κ⟯) :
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
    obtain ⟨r, hr⟩ : ∃ r : K[X], aeval κ r = z j := by
      have h := hκ _ hroot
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

section Bezout

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Let `f` be the monic polynomial with coefficients `a`, and let `u` and `v` be the polynomials
with coefficients `b (0, ·)` and `b (1, ·)`. This is the polynomial `u * f + v * f' - 1`. -/
noncomputable def bezoutDiff {n l : ℕ} (a : Fin n → A) (b : Fin 2 × Fin l → A) : A[X] :=
  polyOf (fun i => b (0, i)) * (X ^ n + polyOf a) +
    polyOf (fun i => b (1, i)) * derivative (X ^ n + polyOf a) - 1

theorem map_bezoutDiff (f : A →+* B) {n l : ℕ} (a : Fin n → A) (b : Fin 2 × Fin l → A) :
    (bezoutDiff a b).map f = bezoutDiff (fun i => f (a i)) fun i => f (b i) := by
  simp only [bezoutDiff, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, map_polyOf, ← derivative_map]

end Bezout

variable [Field U] [Algebra K U]

/-- A divisibility of coefficients that holds over `K` for all coefficients `a` of separable
polynomials and suitable coefficients `y` holds over every elementary extension. -/
theorem IsElementaryExtension.exists_dvd_coeff_factorDiff_of_separable
    (h : IsElementaryExtension K U) {q : K[X]} (hq : q.Monic) {n e : ℕ}
    (hK : ∀ a : Fin n → K, (X ^ n + polyOf a).Separable →
      ∃ y : Fin n × Fin e → K, ∀ t, q ∣ (factorDiff a y).coeff t)
    {a : Fin n → U} (ha : (X ^ n + polyOf a).Separable) :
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
  -- Separability is the existence of two more polynomials `b 0` and `b 1`.
  obtain ⟨u, v, huv⟩ := ha
  let l := max u.natDegree v.natDegree + 1
  let R' := MvPolynomial (Fin n ⊕ Fin 2 × Fin l) K
  let H : R'[X] :=
    bezoutDiff (fun i => MvPolynomial.X (Sum.inl i)) fun p => MvPolynomial.X (Sum.inr p)
  have keyH : ∀ (M : Type u) [Field M] (i : K →+* M) (a : Fin n → M) (b : Fin 2 × Fin l → M),
      (∀ s : Fin (H.natDegree + 1), MvPolynomial.eval₂ i (Sum.elim a b) (H.coeff s) = 0) ↔
        bezoutDiff a b = 0 := by
    intro M _ i a b
    let ev : R' →+* M := MvPolynomial.eval₂Hom i (Sum.elim a b)
    have hH : H.map ev = bezoutDiff a b := by
      rw [map_bezoutDiff]
      exact congrArg₂ bezoutDiff (funext fun _ => MvPolynomial.eval₂_X _ _ _)
        (funext fun _ => MvPolynomial.eval₂_X _ _ _)
    rw [← hH]
    constructor
    · intro h
      ext s
      rw [coeff_map, coeff_zero]
      by_cases hs : s < H.natDegree + 1
      · exact h ⟨s, hs⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · intro h s
      change ev (H.coeff s) = 0
      rw [← coeff_map, h, coeff_zero]
  obtain ⟨y, hy⟩ := forall_exists_solution_of_forall j (algebraMap K U) hj
    (fun s : Fin (H.natDegree + 1) => H.coeff s)
    (fun p : Fin (G.natDegree + 1) × Fin (q.natDegree + 1) =>
      MvPolynomial.rename (Sum.map Sum.inl id) ((c p.1).coeff p.2)) (fun x hx => by
        have h₁ := (keyH K (RingHom.id K) (x ∘ Sum.inl) (x ∘ Sum.inr)).1 (by
          rw [Sum.elim_comp_inl_inr]
          exact hx)
        obtain ⟨y, hy⟩ := hK (x ∘ Sum.inl) ⟨_, _, sub_eq_zero.1 h₁⟩
        refine ⟨y, fun t => ?_⟩
        rw [MvPolynomial.eval_rename, Sum.elim_comp_map]
        exact (key K (RingHom.id K) _ y).2 (by simpa using hy) t)
    (Sum.elim a fun p => if p.1 = 0 then u.coeff p.2 else v.coeff p.2)
    ((keyH U (algebraMap K U) a _).2 (by
      have hu : polyOf (fun i : Fin l => u.coeff i) = u := (eq_polyOf
        (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (le_max_left _ _)))).symm
      have hv : polyOf (fun i : Fin l => v.coeff i) = v := (eq_polyOf
        (degree_le_natDegree.trans_lt
          (by exact_mod_cast Nat.lt_succ_of_le (le_max_right _ _)))).symm
      refine sub_eq_zero.2 ?_
      rw [← huv]
      exact congrArg₂ (· * _ + · * _) hu hv))
  refine ⟨y, (key U (algebraMap K U) a y).1 fun t => ?_⟩
  have := hy t
  rwa [MvPolynomial.eval₂_rename, Sum.elim_comp_map] at this

/-- **The separable closure of an elementary extension.** Let `K` be a bounded field. For every `m`
there is an irreducible separable polynomial `q` over `K` with the following property. Let `U` be an
elementary extension of `K`, and let `κ` be a root of `q` in an extension field `Ω` of `U`. Then all
separable elements of `Ω` of degree at most `m` over `U` belong to `U[κ]`. -/
theorem IsBounded.exists_eq_aeval_of_isSeparable (hK : IsBounded K) (m : ℕ) :
    ∃ q : K[X], q.Monic ∧ Irreducible q ∧ q.Separable ∧
      ∀ (U : Type u) [Field U] [Algebra K U], IsElementaryExtension K U →
        ∀ (Ω : Type u) [Field Ω] [Algebra U Ω] (κ : Ω),
          eval₂ ((algebraMap U Ω).comp (algebraMap K U)) κ q = 0 →
          ∀ z : Ω, IsSeparable U z → (minpoly U z).natDegree ≤ m →
            ∃ s : U[X], s.degree < q.degree ∧ aeval κ s = z := by
  obtain ⟨κ₀, hgal, hκ₀⟩ := hK.exists_primitive_of_isSeparable m
  have hint : IsIntegral K κ₀ := Algebra.IsIntegral.isIntegral κ₀
  have hsepκ : IsSeparable K κ₀ := (isSeparable_adjoin_simple_iff_isSeparable K _).1 inferInstance
  refine ⟨minpoly K κ₀, minpoly.monic hint, minpoly.irreducible hint, hsepκ,
    fun U _ _ hU Ω _ _ κ hκ z hsep hzm => ?_⟩
  have hz : IsIntegral U z := hsep.isIntegral
  obtain ⟨y, hy⟩ := hU.exists_dvd_coeff_factorDiff_of_separable (minpoly.monic hint)
    (n := (minpoly U z).natDegree) (fun a ha => exists_dvd_coeff_factorDiff_of_forall a
      fun w hw => by
        have h₁ : minpoly K w ∣ X ^ (minpoly U z).natDegree + polyOf a := minpoly.dvd K w hw
        obtain ⟨hP, hPn⟩ := monic_X_pow_add_polyOf a
        exact hκ₀ w (ha.of_dvd h₁) ((natDegree_le_of_dvd h₁ hP.ne_zero).trans (hPn.trans_le hzm)))
    (a := fun i => (minpoly U z).coeff i) (by
      rw [← eq_X_pow_add_polyOf (minpoly.monic hz) rfl]
      exact hsep)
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

/-- **Elementary extensions are separable.** -/
theorem IsElementaryExtension.isSeparableHom (p : ℕ) (h : IsElementaryExtension K U) :
    IsSeparableHom p (algebraMap K U) := by
  obtain ⟨_, _, j, hj⟩ := h
  intro n x hx c hc i
  by_contra hi
  obtain ⟨d, hd⟩ := exists_solution (β := Option (Fin n)) (T := Bool) j (algebraMap K U) hj
    (fun t => if t then ∑ l, MvPolynomial.X (some l) ^ p * MvPolynomial.C (x l) else
      MvPolynomial.X (some i) * MvPolynomial.X none - 1)
    (y := fun o => o.elim (c i)⁻¹ c) (by
      intro t
      let ev := MvPolynomial.eval₂Hom (algebraMap K U) fun o : Option (Fin n) => o.elim (c i)⁻¹ c
      rcases t with _ | _
      · change ev (MvPolynomial.X _ * MvPolynomial.X _ - 1) = _
        simp only [ev, map_sub, map_mul, map_one, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        exact sub_eq_zero.2 (mul_inv_cancel₀ hi)
      · change ev (∑ l : Fin n, _) = _
        simpa [ev] using hc)
  have h₁ := hx (fun l => d (some l)) (by simpa using hd true) i
  have h₂ := hd false
  simp [h₁] at h₂

/-- **Relative algebraic closure.** Let `M ⊆ M'` be elementary extensions of a bounded field of
characteristic `p` such that `M'` is separable over `M`. Then `M` is algebraically closed in
`M'`. -/
theorem IsBounded.isIntegrallyClosedIn_of_isSeparableHom {p : ℕ} [Fact p.Prime] [CharP K p]
    (hK : IsBounded K) {M M' : Type u} [Field M] [Field M'] [Algebra K M] [Algebra K M']
    [Algebra M M'] [IsScalarTower K M M'] (hM : IsElementaryExtension K M)
    (hM' : IsElementaryExtension K M') (hsep : IsSeparableHom p (algebraMap M M')) :
    IsIntegrallyClosedIn M M' := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap M M').injective, fun {x} hx => ?_⟩
  have hxs : IsSeparable M x := hsep.isSeparable hx.isAlgebraic
  obtain ⟨q, hq, hirr, -, key⟩ := hK.exists_eq_aeval_of_isSeparable (minpoly M x).natDegree
  let Ω := AlgebraicClosure M'
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible hirr).ne'
  have hmin : minpoly K κ = q := (minpoly.eq_of_irreducible_of_monic hirr hκ hq).symm
  have hint : IsIntegral K κ := ⟨q, hq, hκ⟩
  have hmin' : minpoly M' κ = q.map (algebraMap K M') := by
    rw [← TauCeti.minpoly.map_algebraMap_of_isIntegrallyClosedIn hM'.isIntegrallyClosedIn hint,
      hmin]
  have hinj : Function.Injective (algebraMap M' Ω) := (algebraMap M' Ω).injective
  have hmin₂ : minpoly M (algebraMap M' Ω x) = minpoly M x := minpoly.algebraMap_eq hinj x
  obtain ⟨s, hs, hsx⟩ := key M hM Ω κ
    (by rwa [← IsScalarTower.algebraMap_eq K M Ω]) (algebraMap M' Ω x)
    (by rw [IsSeparable, hmin₂]; exact hxs) (by rw [hmin₂])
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
