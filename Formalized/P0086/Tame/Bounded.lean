module

public import Formalized.P0086.Tame.MatrixPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Formalized.Common.ValuedExtension
import Mathlib.FieldTheory.Galois.Basic

/-!
# P0086: bounded fields

A field is called *bounded* if it has only finitely many extensions of each degree. We describe this
property by sentences. Let `N` be a subfield of `U`. We say that `U` is *bounded over* `N`
(`P0086.Tame.IsBoundedOver`) if for every `n ≠ 0` there are commuting matrices over `N` such that
every monic polynomial of degree `n` over `U` vanishes at some linear combination of these matrices
with coefficients in `U`.

* `P0086.Tame.isBoundedOver_of_finite`: if `K` has only finitely many extensions of each degree,
  then `K` is bounded over `K`.
* `P0086.Tame.IsBoundedOver.of_elementarilyEquivalent` and
  `P0086.Tame.IsElementarySubfield.isBoundedOver`: this passes to elementarily equivalent fields
  and from an elementary subfield `N` to `U`.
* `P0086.Tame.IsBoundedOver.exists_finite`: if `U` is bounded over `N`, then for every `n` there is
  a finite set `T` of elements that are algebraic over `N` such that `U(T)` contains all elements of
  degree at most `n` over `U`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language IntermediateField Module Polynomial TauCeti

universe w

namespace P0086.Tame

/-- The field `U` is *bounded over* the subfield `N`: for every `n ≠ 0` there are commuting matrices
over `N` such that every monic polynomial of degree `n` over `U` vanishes at a linear combination of
these matrices with coefficients in `U`. -/
def IsBoundedOver (N U : Type*) [Field N] [Field U] [Algebra N U] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ (m : ℕ) (M : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) N),
    (∀ k k', M k * M k' = M k' * M k) ∧ ∀ a : Fin n → U, ∃ x : Fin (m + 1) → U,
      matrixPoly (fun k => (M k).map (algebraMap N U)) a x = 0

/-! ### Fields with finitely many extensions of each degree -/

/-- The matrices of the multiplication by the elements of a basis: a polynomial at a linear
combination of these matrices is the matrix of the multiplication by the value of the polynomial. -/
theorem matrixPoly_leftMulMatrix {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]
    [DecidableEq ι] (θ : Basis ι K L) {n : ℕ} (a : Fin n → K) (y : L) :
    matrixPoly (fun k => Algebra.leftMulMatrix θ (θ k)) a (θ.repr y) =
      Algebra.leftMulMatrix θ (y ^ n + ∑ i : Fin n, a i • y ^ (i : ℕ)) := by
  have h1 : ∑ k, θ.repr y k • Algebra.leftMulMatrix θ (θ k) = Algebra.leftMulMatrix θ y := by
    conv_rhs => rw [← θ.sum_repr y, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm
  rw [matrixPoly, h1, map_add, map_pow, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_pow]

/-- The monic polynomial with given coefficients has the expected degree. -/
theorem monic_and_natDegree_eq {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    (X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ) : K[X]).Monic ∧
      (X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ) : K[X]).natDegree = n := by
  have h1 : (∑ i : Fin n, C (a i) * X ^ (i : ℕ) : K[X]).degree < n := degree_sum_fin_lt a
  have h2 : (X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ) : K[X]).degree = n := by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  exact ⟨monic_X_pow_add h1, natDegree_eq_of_degree_eq_some h2⟩

/-- **Fields with finitely many extensions of each degree** are bounded. -/
theorem isBoundedOver_of_finite {K : Type*} [Field K] (h : ∀ n : ℕ, n ≠ 0 →
    {E : IntermediateField K (AlgebraicClosure K) | finrank K E = n}.Finite) :
    IsBoundedOver K K := by
  intro n hn
  -- a finite extension that contains all extensions of degree at most `n`
  let 𝒮 : Set (IntermediateField K (AlgebraicClosure K)) := {E | finrank K E ∈ Finset.Icc 1 n}
  have h𝒮 : 𝒮.Finite := by
    have h1 : 𝒮 = ⋃ d ∈ Finset.Icc 1 n,
        {E : IntermediateField K (AlgebraicClosure K) | finrank K E = d} := by
      ext E
      simp [𝒮]
    rw [h1]
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun d hd => h d ?_
    have := Finset.mem_Icc.1 hd
    omega
  have hE (E : 𝒮) : FiniteDimensional K E.1 :=
    FiniteDimensional.of_finrank_pos
      (Finset.mem_Icc.1 (show finrank K E.1 ∈ Finset.Icc 1 n from E.2)).1
  have : Finite 𝒮 := h𝒮
  let L : IntermediateField K (AlgebraicClosure K) := ⨆ E : 𝒮, E.1
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_iSup_of_finite
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := K) (M := L)).ne'
  let θ : Basis (Fin (m + 1)) K L := finBasisOfFinrankEq K L hm
  refine ⟨m, fun k => Algebra.leftMulMatrix θ (θ k), fun k k' => by
    rw [← map_mul, mul_comm, map_mul], fun a => ?_⟩
  -- a root of the polynomial
  obtain ⟨hf, hfn⟩ := monic_and_natDegree_eq a
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K)
    (X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ) : K[X]) fun h0 =>
      hn (hfn.symm.trans (natDegree_eq_of_degree_eq_some h0))
  have hyint : IsIntegral K y := ⟨_, hf, hy⟩
  have hyL : y ∈ L := by
    have h1 : K⟮y⟯ ∈ 𝒮 := by
      change finrank K K⟮y⟯ ∈ Finset.Icc 1 n
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have := adjoin.finiteDimensional hyint
        exact finrank_pos
      · rw [adjoin.finrank hyint, ← hfn]
        exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hf.ne_zero hy)
    exact le_iSup (fun E : 𝒮 => E.1) ⟨_, h1⟩ (mem_adjoin_simple_self K y)
  refine ⟨θ.repr ⟨y, hyL⟩, ?_⟩
  have h1 : (⟨y, hyL⟩ : L) ^ n + ∑ i : Fin n, a i • (⟨y, hyL⟩ : L) ^ (i : ℕ) = 0 := by
    refine L.val.injective ?_
    rw [map_zero, ← hy]
    simp [Algebra.smul_def]
  have h2 := matrixPoly_leftMulMatrix θ a ⟨y, hyL⟩
  rw [h1, map_zero] at h2
  have h3 (k : Fin (m + 1)) : (Algebra.leftMulMatrix θ (θ k)).map (algebraMap K K) =
      Algebra.leftMulMatrix θ (θ k) := Matrix.map_id _
  simp only [h3]
  exact h2

/-! ### Elementarily equivalent fields and elementary subfields -/

/-- Fields that are isomorphic to a bounded field are bounded. -/
theorem IsBoundedOver.of_ringEquiv {K K' : Type*} [Field K] [Field K'] (e : K ≃+* K')
    (h : IsBoundedOver K K) : IsBoundedOver K' K' := by
  intro n hn
  obtain ⟨m, M, hM, hx⟩ := h n hn
  refine ⟨m, fun k => (M k).map e, fun k k' => ?_, fun a => ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hM]
  · obtain ⟨x, hx⟩ := hx fun i => e.symm (a i)
    refine ⟨fun k => e (x k), ?_⟩
    have h1 := map_matrixPoly (e : K →+* K') _ _ _ |>.symm.trans (congrArg (fun A => A.map e) hx)
    rw [Matrix.map_zero _ (map_zero e)] at h1
    rw [← h1]
    congr 1
    funext i
    exact (e.apply_symm_apply (a i)).symm

section Definability

open MvPolynomial (aeval_X)

/-- It is a definable condition on the entries of finitely many matrices that every monic polynomial
of degree `n` vanishes at a linear combination of them. -/
theorem definable_forall_exists_matrixPoly (n : ℕ) (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq κ] : ValuedFieldType.Definable.{w} fun F (v : ι × κ × κ → F.carrier) =>
      ∀ a : Fin n → F.carrier, ∃ x : ι → F.carrier,
        matrixPoly (fun k => Matrix.of fun i j => v (k, i, j)) a x = 0 := by
  have h := definable_matrixPoly.{w} (σ := ((ι × κ × κ) ⊕ Fin n) ⊕ ι)
    (fun k => Matrix.of fun i j : κ => MvPolynomial.X (.inl (.inl (k, i, j))))
    (fun i : Fin n => MvPolynomial.X (.inl (.inr i))) (fun k => MvPolynomial.X (.inr k))
  refine h.exists_tuple.forall_tuple.congr fun F v => forall_congr' fun a => exists_congr fun x =>
    iff_of_eq (congrArg (· = 0) ?_)
  congr 1
  · funext k
    ext i j
    simp
  · funext i
    simp
  · funext k
    simp

/-- The condition in `P0086.Tame.IsBoundedOver` for a field over itself, for a fixed degree and a
fixed size of the matrices, is definable. -/
theorem definable_isBoundedOver (n m : ℕ) : ValuedFieldType.Definable.{w} (α := Empty) fun F _ =>
    ∃ v : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → F.carrier,
      (∀ k k', (Matrix.of fun i j => v (k, i, j)) * (Matrix.of fun i j => v (k', i, j)) =
        (Matrix.of fun i j => v (k', i, j)) * Matrix.of fun i j => v (k, i, j)) ∧
        ∀ a : Fin n → F.carrier, ∃ x : Fin (m + 1) → F.carrier,
          matrixPoly (fun k => Matrix.of fun i j => v (k, i, j)) a x = 0 := by
  let Q (k : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1))
    (MvPolynomial (Empty ⊕ Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) ℤ) :=
      Matrix.of fun i j => MvPolynomial.X (.inr (k, i, j))
  have h1 : ValuedFieldType.Definable.{w}
      fun F (v : Empty ⊕ Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → F.carrier) =>
        ∀ k k', (Matrix.of fun i j => v (.inr (k, i, j))) *
            (Matrix.of fun i j => v (.inr (k', i, j))) =
          (Matrix.of fun i j => v (.inr (k', i, j))) *
            Matrix.of fun i j => v (.inr (k, i, j)) := by
    refine (UniformlyDefinableOver.forall_finite fun k => .forall_finite fun k' =>
      definable_matrix_eq_zero (Q k * Q k' - Q k' * Q k)).congr fun F v => forall₂_congr
        fun k k' => ?_
    rw [← sub_eq_zero (b := (Matrix.of fun i j => v (.inr (k', i, j))) * _)]
    refine iff_of_eq (congrArg (· = 0) ?_)
    ext i j
    simp [Q, Matrix.mul_apply]
  exact (h1.and ((definable_forall_exists_matrixPoly.{w} n (Fin (m + 1)) (Fin (m + 1))).relabel
    Sum.inr)).exists_tuple

variable {K U : Type w} [Field K] [Field U] {V : ValuationSubring K} {W : ValuationSubring U}

/-- A field is bounded over itself if and only if it satisfies some of the definable conditions. -/
theorem isBoundedOver_self_iff : IsBoundedOver K K ↔ ∀ n : ℕ, n ≠ 0 → ∃ m : ℕ,
    ∃ v : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → K,
      (∀ k k', (Matrix.of fun i j => v (k, i, j)) * (Matrix.of fun i j => v (k', i, j)) =
        (Matrix.of fun i j => v (k', i, j)) * Matrix.of fun i j => v (k, i, j)) ∧
        ∀ a : Fin n → K, ∃ x : Fin (m + 1) → K,
          matrixPoly (fun k => Matrix.of fun i j => v (k, i, j)) a x = 0 := by
  refine forall₂_congr fun n _ => exists_congr fun m => ⟨?_, ?_⟩
  · rintro ⟨M, hM, h⟩
    refine ⟨fun p => M p.1 p.2.1 p.2.2, hM, fun a => ?_⟩
    obtain ⟨x, hx⟩ := h a
    refine ⟨x, ?_⟩
    rw [← hx]
    rfl
  · rintro ⟨v, hv, h⟩
    refine ⟨fun k => Matrix.of fun i j => v (k, i, j), hv, fun a => ?_⟩
    obtain ⟨x, hx⟩ := h a
    refine ⟨x, ?_⟩
    rw [← hx]
    rfl

/-- **Bounded fields and elementary equivalence.** If a valued field is bounded, then all
elementarily equivalent valued fields are bounded. -/
theorem IsBoundedOver.of_elementarilyEquivalent (hK : IsBoundedOver K K)
    (h : @ElementarilyEquivalent valLang K U V.valStructure W.valStructure) :
    IsBoundedOver U U := by
  rw [isBoundedOver_self_iff] at hK ⊢
  intro n hn
  obtain ⟨m, hm⟩ := hK n hn
  exact ⟨m, ((definable_isBoundedOver.{w} n m).iff_of_elementarilyEquivalent
    (F := ⟨K, V⟩) (G := ⟨U, W⟩) h).1 hm⟩

/-- **Bounded elementary subfields.** If an elementary subfield `N` of a valued field `U` is
bounded, then `U` is bounded over `N`. -/
theorem IsElementarySubfield.isBoundedOver {N : Subfield U} (hN : IsElementarySubfield W N)
    (h : IsBoundedOver N N) : IsBoundedOver N U := by
  intro n hn
  obtain ⟨m, M, hM, hx⟩ := h n hn
  refine ⟨m, M, hM, ?_⟩
  exact (hN.definable_iff (definable_forall_exists_matrixPoly.{w} n (Fin (m + 1)) (Fin (m + 1)))
    fun p => M p.1 p.2.1 p.2.2).1 hx

end Definability

/-! ### The elements of a fixed degree -/

/-- **Elements of bounded degree.** Let `U` be bounded over `N`, and let `Ω` be an algebraic closure
of `U`. For every `n` there is a finite set `T` of elements that are algebraic over `N` such that
all elements of `Ω` of degree at most `n` over `U` belong to `U(T)`. -/
theorem IsBoundedOver.exists_finite {N U Ω : Type*} [Field N] [Field U] [Field Ω] [Algebra N U]
    [Algebra U Ω] [Algebra N Ω] [IsScalarTower N U Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic U Ω]
    (h : IsBoundedOver N U) (n : ℕ) : ∃ T : Set Ω, T.Finite ∧ (∀ t ∈ T, IsAlgebraic N t) ∧
      ∀ y : Ω, (minpoly U y).natDegree ≤ n → y ∈ adjoin U T := by
  have : IsAlgClosure U Ω := ⟨inferInstance, inferInstance⟩
  have : Normal U Ω := IsAlgClosure.normal U Ω
  have key (d : ℕ) (hd : d ≠ 0) : ∃ T : Set Ω, T.Finite ∧ (∀ t ∈ T, IsAlgebraic N t) ∧
      ∀ y : Ω, (minpoly U y).natDegree = d → y ∈ adjoin U T := by
    obtain ⟨m, M, hM, hx⟩ := h d hd
    obtain ⟨l, hl, hlx⟩ := exists_eval_eq_zero_of_commute (F := U) (Ω := Ω)
      (M := fun k => (M k).map (algebraMap N U)) fun k k' => by
        rw [← Matrix.map_mul, ← Matrix.map_mul, hM]
    have hl' (k : Fin (m + 1)) : aeval (l k) (M k).charpoly = 0 := by
      have h1 := hl k
      rwa [Matrix.charpoly_map, aeval_map_algebraMap] at h1
    have hne (k : Fin (m + 1)) : (M k).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    refine ⟨⋃ k, {z | aeval z (M k).charpoly = 0}, Set.finite_iUnion fun k => ?_, ?_,
      fun y hy => ?_⟩
    · refine ((M k).charpoly.rootSet_finite Ω).subset fun z hz => ?_
      exact (mem_rootSet_of_ne (hne k)).2 hz
    · intro t ht
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
      exact ⟨_, hne k, hk⟩
    · have hyint : IsIntegral U y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
      obtain ⟨x, hx⟩ := hx fun i => (minpoly U y).coeff i
      let z := ∑ k, algebraMap U Ω (x k) * l k
      have hz : aeval z (minpoly U y) = 0 := by
        have h1 := hlx d _ x hx
        rw [(minpoly.monic hyint).as_sum, hy, Finset.sum_range]
        simpa [z] using h1
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic y) hz
      have h1 : y = ∑ k, algebraMap U Ω (x k) * σ (l k) := by
        rw [← hσ, map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_mul, σ.commutes]
      rw [h1]
      refine sum_mem fun k _ => mul_mem (_root_.algebraMap_mem _ _) (subset_adjoin U _ ?_)
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      have h2 : aeval (σ (l k)) ((M k).charpoly.map (algebraMap N U)) =
          σ (aeval (l k) ((M k).charpoly.map (algebraMap N U))) :=
        aeval_algHom_apply (σ : Ω →ₐ[U] Ω) _ _
      rwa [aeval_map_algebraMap, aeval_map_algebraMap, hl', map_zero] at h2
  choose! T hT hTN hTy using key
  refine ⟨⋃ d ∈ Finset.Icc 1 n, T d, Set.Finite.biUnion (Finset.finite_toSet _) fun d hd =>
    hT d ?_, fun t ht => ?_, fun y hy => ?_⟩
  · have := (Finset.mem_Icc.1 hd).1
    omega
  · obtain ⟨d, hd, htd⟩ := Set.mem_iUnion₂.1 ht
    have := (Finset.mem_Icc.1 hd).1
    exact hTN d (by omega) t htd
  · have h1 := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := U) y).isIntegral
    refine adjoin.mono U _ _ ?_ (hTy _ h1.ne' y rfl)
    exact Set.subset_biUnion_of_mem (u := T) (Finset.mem_Icc.2 ⟨h1, hy⟩)

end P0086.Tame
