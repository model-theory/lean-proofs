module

public import Formalized.P0102.PropertyU.Tuples
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# A common denominator, and points of the variety from points of the cone

Let `R` be a finitely generated `K`-algebra without zero divisors, `F` its field of fractions and
`a` a tuple of elements of `F` whose quotients generate `F`. Let `B` be a tuple of nonzero
elements of `R` and `g ≠ 0` an element of `R`.

* `P0102.IsEmb.exists_isHomogeneous_mul_eq`: every element of `F` is a quotient `u(a) / v(a)` of
  two homogeneous polynomials of the same degree.
* `P0102.IsEmb.exists_common_denominator`: finitely many elements of `F` have a common
  denominator `G(a)`, where `G` is homogeneous and divisible by a given variable `T_{i₀}`, with
  numerators `N(a)` of the same degree.
* `P0102.exists_denominator`: there are a homogeneous polynomial `G` with `G(a) ≠ 0`, divisible
  by a given variable `T_{i₀}`, a number `t` and homogeneous polynomials `N_j` of the degree of
  `G ^ t` such that `B_j / B_{j₀} = N_j(a) / G(a) ^ t`, with `N_{j₀} = G ^ t`, and such that every
  point `x` of the cone of `a` over `K` with `G(x) ≠ 0` comes from a point `φ` of `R` over `K`
  with `φ g ≠ 0`, `φ (B_{j₀}) ≠ 0` and `φ (B_j) / φ (B_{j₀}) = N_j(x) / G(x) ^ t`.
* `P0102.exists_algHom_ne_zero`: over an algebraically closed field `K`, the algebra `R` has a
  point `φ` with `φ g ≠ 0`.

Proof of the third statement. Let `G` be a common denominator of the generators of `R`, of the
`B_j / B_{j₀}` and of `1 / (g B_{j₀})`. Let `x` be a point of the cone with `G(x) ≠ 0`. The pairs
`(N(a) / G(a) ^ n, N(x) / G(x) ^ n)`, for all `n` and all homogeneous `N` of the degree of `G ^ n`,
form a subalgebra of `F × K` (`P0102.evalGraph`). It contains no pair `(0, c)` with `c ≠ 0`,
because every homogeneous polynomial that vanishes at `a` vanishes at `x`. So it is the graph of a
`K`-algebra map from a subalgebra of `F` to `K`. This subalgebra of `F` contains the generators of
`R`, hence `R`, and `φ` is the restriction of the map to `R`. It also contains `1 / (g B_{j₀})`, so
`φ (g B_{j₀})` is a unit.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

section Quotients

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*} {a : ι → F}

/-- If the quotients of the entries of `a` generate `F`, then every element of `F` is a quotient
`u(a) / v(a)` of two homogeneous polynomials of the same degree. -/
theorem IsEmb.exists_isHomogeneous_mul_eq (ha : IsEmb K a) (z : F) :
    ∃ (n : ℕ) (u v : MvPolynomial ι K), u.IsHomogeneous n ∧ v.IsHomogeneous n ∧
      aeval a v ≠ 0 ∧ z * aeval a v = aeval a u := by
  have hz : z ∈ IntermediateField.adjoin K {x : F | ∃ i j, x = a i / a j} := by
    rw [ha.2.2]
    exact IntermediateField.mem_top
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, j, rfl⟩ := hx
    refine ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, ?_, ?_⟩
    · rw [aeval_X]
      exact ha.2.1 j
    · rw [aeval_X, aeval_X, div_mul_cancel₀ _ (ha.2.1 j)]
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, u, v, hu, hv, h0, h⟩ := hx
    obtain ⟨m, u', v', hu', hv', h0', h'⟩ := hy
    refine ⟨n + m, u * v' + v * u', v * v', (hu.mul hv').add (hv.mul hu'), hv.mul hv', ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero h0 h0'
    · simp only [map_mul, map_add, ← h, ← h']
      ring
  | inv x _ hx =>
    obtain ⟨n, u, v, hu, hv, h0, h⟩ := hx
    by_cases hx0 : x = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [hx0]⟩
    · refine ⟨n, v, u, hv, hu, ?_, ?_⟩
      · rw [← h]
        exact mul_ne_zero hx0 h0
      · rw [← h, inv_mul_cancel_left₀ hx0]
  | mul x y _ _ hx hy =>
    obtain ⟨n, u, v, hu, hv, h0, h⟩ := hx
    obtain ⟨m, u', v', hu', hv', h0', h'⟩ := hy
    refine ⟨n + m, u * u', v * v', hu.mul hu', hv.mul hv', ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero h0 h0'
    · simp only [map_mul, ← h, ← h']
      ring

/-- Finitely many elements of `F` have a common denominator `G(a)`: there is a homogeneous
polynomial `G` with `G(a) ≠ 0`, divisible by a given variable, such that each of the elements is
`N(a) / G(a)` for a homogeneous polynomial `N` of the degree of `G`. -/
theorem IsEmb.exists_common_denominator (ha : IsEmb K a) (i₀ : ι) {τ : Type*} [Finite τ]
    (z : τ → F) :
    ∃ (G : MvPolynomial ι K) (e : ℕ), G.IsHomogeneous e ∧ X i₀ ∣ G ∧ aeval a G ≠ 0 ∧
      ∀ k, ∃ N : MvPolynomial ι K, N.IsHomogeneous e ∧ z k * aeval a G = aeval a N := by
  classical
  have := Fintype.ofFinite τ
  choose n u v hu hv h0 h using fun k => ha.exists_isHomogeneous_mul_eq (z k)
  refine ⟨X i₀ * ∏ k, v k, 1 + ∑ k, n k,
    (isHomogeneous_X K i₀).mul (.prod _ _ _ fun k _ => hv k), dvd_mul_right _ _, ?_, fun k => ?_⟩
  · rw [map_mul, map_prod, aeval_X]
    exact mul_ne_zero (ha.2.1 i₀) (Finset.prod_ne_zero_iff.mpr fun k _ => h0 k)
  · refine ⟨X i₀ * (u k * ∏ k' ∈ Finset.univ.erase k, v k'), ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      exact (isHomogeneous_X K i₀).mul ((hu k).mul (.prod _ _ _ fun k _ => hv k))
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      simp only [map_mul, ← h]
      ring

end Quotients

section Graph

/-- A subalgebra `T` of `F × L` that contains no pair `(0, c)` with `c ≠ 0` is the graph of a map
to `L`. If `R` maps to `F` and `T` has a pair over each of some generators of `R`, then the map is
defined on the image of `R`. -/
theorem exists_algHom_of_graph {K R F L : Type*} [CommRing K] [CommRing R] [CommRing F]
    [CommRing L] [Algebra K R] [Algebra K F] [Algebra K L] (T : Subalgebra K (F × L))
    (hT : ∀ c, ((0 : F), c) ∈ T → c = 0) (f : R →ₐ[K] F) {s : Set R}
    (hs : Algebra.adjoin K s = ⊤) (h : ∀ r ∈ s, ∃ c, (f r, c) ∈ T) :
    ∃ φ : R →ₐ[K] L, ∀ r c, (f r, c) ∈ T ↔ c = φ r := by
  have hall : ∀ r, ∃ c, (f r, c) ∈ T := by
    intro r
    have hr : r ∈ Algebra.adjoin K s := hs ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem r hr => exact h r hr
    | algebraMap c => exact ⟨algebraMap K L c, by rw [f.commutes]; exact T.algebraMap_mem c⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [map_add]; exact T.add_mem hc hd⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c * d, by rw [map_mul]; exact T.mul_mem hc hd⟩
  have huniq : ∀ {z : F} {c d : L}, (z, c) ∈ T → (z, d) ∈ T → c = d := by
    intro z c d hc hd
    have hcd := T.sub_mem hc hd
    rw [Prod.mk_sub_mk, sub_self] at hcd
    exact sub_eq_zero.mp (hT _ hcd)
  choose φ hφ using hall
  refine ⟨{ toFun := φ
            map_one' := huniq (hφ 1) (by rw [map_one]; exact T.one_mem)
            map_mul' := fun x y => huniq (hφ _) (by rw [map_mul]; exact T.mul_mem (hφ x) (hφ y))
            map_zero' := huniq (hφ 0) (by rw [map_zero]; exact T.zero_mem)
            map_add' := fun x y => huniq (hφ _) (by rw [map_add]; exact T.add_mem (hφ x) (hφ y))
            commutes' := fun c => huniq (hφ _) (by rw [f.commutes]; exact T.algebraMap_mem c) },
    fun r c => ⟨fun hc => huniq hc (hφ r), ?_⟩⟩
  rintro rfl
  exact hφ r

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*}

/-- The pairs `(N(a) / G(a) ^ n, N(x) / G(x) ^ n)` for all `n` and all homogeneous polynomials `N`
of the degree of `G ^ n`: a subalgebra of `F × K`. The definition is written without division. -/
def evalGraph (a : ι → F) (x : ι → K) {G : MvPolynomial ι K} {e : ℕ} (hG : G.IsHomogeneous e) :
    Subalgebra K (F × K) where
  carrier := {p | ∃ (n : ℕ) (N : MvPolynomial ι K), N.IsHomogeneous (e * n) ∧
    p.1 * aeval a G ^ n = aeval a N ∧ p.2 * eval x G ^ n = eval x N}
  mul_mem' := by
    rintro p q ⟨n, N, hN, h1, h2⟩ ⟨n', N', hN', h1', h2'⟩
    refine ⟨n + n', N * N', by rw [mul_add]; exact hN.mul hN', ?_, ?_⟩
    · rw [map_mul, ← h1, ← h1', Prod.fst_mul]
      ring
    · rw [map_mul, ← h2, ← h2', Prod.snd_mul]
      ring
  add_mem' := by
    rintro p q ⟨n, N, hN, h1, h2⟩ ⟨n', N', hN', h1', h2'⟩
    refine ⟨n + n', N * G ^ n' + G ^ n * N', ?_, ?_, ?_⟩
    · rw [mul_add]
      exact (hN.mul (hG.pow n')).add ((hG.pow n).mul hN')
    · simp only [map_mul, map_add, map_pow, ← h1, ← h1', Prod.fst_add]
      ring
    · simp only [map_mul, map_add, map_pow, ← h2, ← h2', Prod.snd_add]
      ring
  algebraMap_mem' c := ⟨0, C c, isHomogeneous_C _ _, by simp, by simp⟩

/-- If every homogeneous polynomial that vanishes at `a` vanishes at `x`, and `G(x) ≠ 0`, then the
subalgebra `P0102.evalGraph` of `F × K` contains no pair `(0, c)` with `c ≠ 0`. So the second entry
of a pair in it is determined by the first. -/
theorem eq_zero_of_mem_evalGraph {a : ι → F} {x : ι → K} {G : MvPolynomial ι K} {e : ℕ}
    (hG : G.IsHomogeneous e) (hx : ∀ (n : ℕ) (u : MvPolynomial ι K), u.IsHomogeneous n →
      aeval a u = 0 → eval x u = 0) (hGx : eval x G ≠ 0) (c : K)
    (hc : ((0 : F), c) ∈ evalGraph a x hG) : c = 0 := by
  obtain ⟨n, N, hN, h1, h2⟩ := hc
  rw [zero_mul] at h1
  rw [hx _ N hN h1.symm] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero n hGx)

end Graph

/-- Let `a` be a tuple of elements of the field of fractions of `R` whose quotients generate this
field, `B` a tuple of nonzero elements of `R` and `g ≠ 0` in `R`. There are a homogeneous
polynomial `G` with `G(a) ≠ 0`, divisible by `T_{i₀}`, a number `t` and homogeneous polynomials
`N_j` of the degree of `G ^ t`, with `N_{j₀} = G ^ t` and `B_j / B_{j₀} = N_j(a) / G(a) ^ t`, such
that every point `x` of the cone of `a` with `G(x) ≠ 0` gives a point `φ` of `R` over `K` with
`φ g ≠ 0`, `φ (B_{j₀}) ≠ 0` and `φ (B_j) / φ (B_{j₀}) = N_j(x) / G(x) ^ t`. A point of the cone is
a zero of all homogeneous polynomials that vanish at `a`. -/
theorem exists_denominator {K : Type*} [Field K] {R : Type*} [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] {ι κ : Type*} [Finite ι] [Finite κ]
    {a : ι → FractionRing R} (ha : IsEmb K a) (i₀ : ι) (B : κ → R) (hB : ∀ j, B j ≠ 0) (j₀ : κ)
    {g : R} (hg : g ≠ 0) :
    ∃ (G : MvPolynomial ι K) (eG t : ℕ) (Nm : κ → MvPolynomial ι K),
      G.IsHomogeneous eG ∧ X i₀ ∣ G ∧ aeval a G ≠ 0 ∧ (∀ j, (Nm j).IsHomogeneous (t * eG)) ∧
      Nm j₀ = G ^ t ∧
      (∀ j, algebraMap R (FractionRing R) (B j) * aeval a (G ^ t) =
        algebraMap R (FractionRing R) (B j₀) * aeval a (Nm j)) ∧
      ∀ x : ι → K, (∀ (n : ℕ) (u : MvPolynomial ι K), u.IsHomogeneous n → aeval a u = 0 →
          eval x u = 0) → eval x G ≠ 0 →
        ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ φ (B j₀) ≠ 0 ∧
          ∀ j, φ (B j) * eval x G ^ t = φ (B j₀) * eval x (Nm j) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := R)
  let f : R →ₐ[K] FractionRing R := IsScalarTower.toAlgHom K R (FractionRing R)
  have hf : ∀ {r : R}, r ≠ 0 → f r ≠ 0 := fun {r} hr =>
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hr
  have hB₀ : f (B j₀) ≠ 0 := hf (hB j₀)
  -- the generators of `R`, the quotients `B j / B j₀`, and the inverse of `g * B j₀`
  obtain ⟨G, e, hG, hdvd, hGa, hN⟩ := ha.exists_common_denominator i₀
    (Sum.elim (Sum.elim (fun r : s => f r) fun j => f (B j) / f (B j₀))
      fun _ : Unit => (f (g * B j₀))⁻¹)
  choose N hNh hN using hN
  have hN₁ : ∀ r : s, f r * aeval a G = aeval a (N (.inl (.inl r))) := fun r => hN (.inl (.inl r))
  have hN₂ : ∀ j, f (B j) / f (B j₀) * aeval a G = aeval a (N (.inl (.inr j))) :=
    fun j => hN (.inl (.inr j))
  have hN₃ : (f (g * B j₀))⁻¹ * aeval a G = aeval a (N (.inr ())) := hN (.inr ())
  refine ⟨G, e, 1, fun j => if j = j₀ then G else N (.inl (.inr j)), hG, hdvd, hGa,
    fun j => ?_, by simp, fun j => ?_, fun x hx hGx => ?_⟩
  · rw [one_mul]
    dsimp only
    split_ifs
    exacts [hG, hNh _]
  · rw [pow_one]
    dsimp only
    split_ifs with hj
    · rw [hj]
    · rw [← hN₂ j, ← mul_assoc]
      exact congrArg (· * _) (mul_div_cancel₀ (f (B j)) hB₀).symm
  · -- each of the chosen elements has a partner in the graph of the evaluation at `x`
    have hmem : ∀ (k) (z : FractionRing R), z * aeval a G = aeval a (N k) →
        (z, eval x (N k) / eval x G) ∈ evalGraph a x hG := fun k z hz =>
      ⟨1, N k, by rw [mul_one]; exact hNh k, by rw [pow_one]; exact hz,
        by rw [pow_one]; exact div_mul_cancel₀ _ hGx⟩
    obtain ⟨φ, hφ⟩ := exists_algHom_of_graph (evalGraph a x hG)
      (eq_zero_of_mem_evalGraph hG hx hGx) f hs
      fun r hr => ⟨_, hmem _ (f r) (hN₁ ⟨r, hr⟩)⟩
    have hgB : φ (g * B j₀) ≠ 0 := by
      have h1 := (evalGraph a x hG).mul_mem ((hφ (g * B j₀) _).mpr rfl)
        (hmem _ _ hN₃)
      rw [Prod.mk_mul_mk, mul_inv_cancel₀ (hf (mul_ne_zero hg (hB j₀))), ← map_one f, hφ,
        map_one] at h1
      exact left_ne_zero_of_mul_eq_one h1
    rw [map_mul] at hgB
    refine ⟨φ, left_ne_zero_of_mul hgB, right_ne_zero_of_mul hgB, fun j => ?_⟩
    rw [pow_one]
    dsimp only
    split_ifs with hj
    · rw [hj]
    · have h1 := (evalGraph a x hG).mul_mem ((hφ (B j₀) _).mpr rfl)
        (hmem _ _ (hN₂ j))
      rw [Prod.mk_mul_mk, mul_div_cancel₀ _ hB₀, hφ] at h1
      rw [← h1, mul_assoc, div_mul_cancel₀ _ hGx]

/-- A finitely generated algebra without zero divisors over an algebraically closed field `K` has
a point over `K` outside a given hypersurface `g = 0`: some maximal ideal does not contain `g`, and
its residue field is a finite extension of `K` by Zariski's lemma, hence `K`. -/
theorem exists_algHom_ne_zero {K : Type*} [Field K] [IsAlgClosed K] {R : Type*} [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] {g : R} (hg : g ≠ 0) :
    ∃ φ : R →ₐ[K] K, φ g ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨m, hm, hgm⟩ : ∃ m : Ideal R, m.IsMaximal ∧ g ∉ m := by
    by_contra! h
    have h0 : g ∈ (⊥ : Ideal R).jacobson := by
      rw [Ideal.jacobson, Ideal.mem_sInf]
      exact fun {m} hm => h m hm.2
    rw [← Ideal.radical_eq_jacobson, Ideal.IsPrime.radical Ideal.isPrime_bot] at h0
    exact hg h0
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let e : K ≃ₐ[K] R ⧸ m :=
    AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(e.symm : (R ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m), fun h => hgm ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (map_eq_zero_iff e.symm e.symm.injective).mp h

end P0102
