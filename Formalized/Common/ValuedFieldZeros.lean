module

public import Formalized.Common.ValuedFieldEmbedding
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Formalized.Common.IsolatedZeros
import Formalized.Common.ValuedFieldQE
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Zeros of polynomials near a given point in an algebraically closed valued field

Let `K` be an algebraically closed field with a nontrivial valuation ring `O`, and let `m` be the
maximal ideal of `O`. We ask when a system of polynomials over `O` has a zero that is congruent to a
given point `w` modulo `m`.

* `ValuationSubring.exists_forall_valuation_eval_le_iff`: finitely many inequalities between values
  of polynomials that are satisfied by a point over an algebraically closed valued extension of `K`
  are satisfied by a point over `K`. This is a form of the model completeness of the theory of
  algebraically closed valued fields.
* `ValuationSubring.exists_aeval_eq_zero_of_isPrime`: let `Q` be a prime ideal of the polynomial
  ring over `O` that contains no constant except zero, and suppose that all polynomials in `Q`
  vanish at `w` modulo `m`. Then `Q` has a zero that is congruent to `w`.
* `ValuationSubring.exists_aeval_eq_zero_of_isolated`: a system with as many polynomials as unknowns
  has a zero that is congruent to `w` if `w` is an isolated zero of the system modulo `m`. No
  condition on derivatives is needed.
* `ValuationSubring.exists_aeval_eq_zero_of_ringHom` and
  `ValuationSubring.exists_eval₂_eq_zero_of_eval₂_eq_zero`: versions for torsion-free families and
  for families that are constant over a field.
-/

public section

open FirstOrder FirstOrder.Language TauCeti

open IsLocalRing (maximalIdeal)

universe u

namespace ValuationSubring

/-- **Points of an extension can be moved into the smaller field.** Let `e : K → L` be a
homomorphism of algebraically closed fields, let `W` be a valuation ring of `L`, and suppose that
`W` induces a nontrivial valuation on `K`. For every point `z` with coordinates in `L` and finitely
many pairs of polynomials with coefficients in `K` there is a point `z'` with coordinates in `K`
that satisfies the same inequalities between the values of these polynomials. -/
theorem exists_forall_valuation_eval_le_iff {K L : Type u} [Field K] [IsAlgClosed K] [Field L]
    [IsAlgClosed L] (W : ValuationSubring L) (e : K →+* L) (hV : W.comap e ≠ ⊤) {σ : Type}
    [Finite σ] (z : σ → L) {κ : Type} [Finite κ] (P Q : κ → MvPolynomial σ K) :
    ∃ z' : σ → K, ∀ k, (W.comap e).valuation (MvPolynomial.eval z' (P k)) ≤
        (W.comap e).valuation (MvPolynomial.eval z' (Q k)) ↔
      W.valuation (MvPolynomial.eval₂ e z (P k)) ≤ W.valuation (MvPolynomial.eval₂ e z (Q k)) := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite σ
  -- the polynomials are specializations of polynomials with integer coefficients
  let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun k => (P k).support ∪ (Q k).support
  let R (b : Bool) (k : κ) : MvPolynomial σ K := if b then P k else Q k
  have hR (b k) : (R b k).support ⊆ S := by
    intro m hm
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_union.2 ?_⟩
    cases b
    · exact .inr hm
    · exact .inl hm
  let ι := (Bool × κ) × S
  let U (b : Bool) (k : κ) : MvPolynomial (ι ⊕ σ) ℤ :=
    ∑ m : S, MvPolynomial.X (.inl ((b, k), m)) * ∏ i, MvPolynomial.X (.inr i) ^ (m.1 i)
  let c : ι → K := fun i => (R i.1.1 i.1.2).coeff i.2
  have hU {F : Type u} [Field F] (g : K →+* F) (x : σ → F) (b k) :
      MvPolynomial.aeval (Sum.elim (g ∘ c) x) (U b k) = MvPolynomial.eval₂ g x (R b k) := by
    rw [MvPolynomial.eval₂_eq', Finset.sum_subset (hR b k)]
    · rw [← Finset.sum_coe_sort S]
      simp [U, c]
    · intro m _ hm
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, zero_mul]
  -- the formula that describes the position of `z`
  choose θ hθ hθ' using fun k => exists_isQF_realize_iff_valuation_le (U true k) (U false k)
  let ψ (k : κ) : valLang.Formula (ι ⊕ σ) :=
    if W.valuation (MvPolynomial.eval₂ e z (P k)) ≤ W.valuation (MvPolynomial.eval₂ e z (Q k))
      then θ k else ∼(θ k)
  let φ : valLang.Formula ι := (Formula.iInf ψ).iExs σ
  have hφ {F : Type u} [Field F] (V : ValuationSubring F) (g : K →+* F) :
      V.Realize φ (g ∘ c) ↔ ∃ x : σ → F, ∀ k,
        V.valuation (MvPolynomial.eval₂ g x (P k)) ≤ V.valuation (MvPolynomial.eval₂ g x (Q k)) ↔
        W.valuation (MvPolynomial.eval₂ e z (P k)) ≤
          W.valuation (MvPolynomial.eval₂ e z (Q k)) := by
    let := V.valStructure
    refine Formula.realize_iExs.trans (exists_congr fun x => Formula.realize_iInf.trans
      (forall_congr' fun k => ?_))
    have h := hθ' k F V (Sum.elim (g ∘ c) x)
    rw [hU, hU] at h
    change _ ↔ V.valuation (MvPolynomial.eval₂ g x (P k)) ≤
      V.valuation (MvPolynomial.eval₂ g x (Q k)) at h
    by_cases hk : W.valuation (MvPolynomial.eval₂ e z (P k)) ≤
      W.valuation (MvPolynomial.eval₂ e z (Q k))
    · simp only [ψ, hk, ite_true, iff_true]
      exact h
    · simp only [ψ, hk, ite_false, iff_false]
      exact Formula.realize_not.trans h.not
  -- quantifier elimination
  obtain ⟨φ', hφ', H⟩ := exists_isQF_realize_iff.{u} φ
  have hW : W ≠ ⊤ := fun h => hV (by rw [h]; ext; simp)
  have h₁ := (H L W hW _).1 ((hφ W e).2 ⟨z, fun k => Iff.rfl⟩)
  have h₂ := (H K (W.comap e) hV c).2 ((W.realize_comap_iff e hφ' c).2 h₁)
  exact (hφ (W.comap e) (RingHom.id K)).1 h₂

variable {K : Type u} [Field K] [IsAlgClosed K] (O : ValuationSubring K)

/-- **Points near a specialization.** Let `Q` be a prime ideal of the polynomial ring over the
valuation ring `O` that contains no constants except zero, and let `w` be a point such that all
polynomials in `Q` have values in the maximal ideal at `w`. Then there is a common zero `z` of the
polynomials in `Q` that is congruent to `w` modulo the maximal ideal, and a given polynomial
`G ∉ Q` does not vanish at `z`. -/
theorem exists_aeval_eq_zero_of_isPrime (hO : O ≠ ⊤) {σ : Type} [Finite σ]
    (Q : Ideal (MvPolynomial σ O)) [Q.IsPrime] (hQ : ∀ a : O, MvPolynomial.C a ∈ Q → a = 0)
    (w : σ → O) (hw : ∀ H ∈ Q, MvPolynomial.eval w H ∈ maximalIdeal O) {G : MvPolynomial σ O}
    (hG : G ∉ Q) : ∃ z : σ → K, (∀ i, O.valuation (z i - w i) < 1) ∧
      (∀ H ∈ Q, MvPolynomial.aeval z H = 0) ∧ MvPolynomial.aeval z G ≠ 0 := by
  -- a valuation ring of an extension `L` that is centered at the given point
  let L := AlgebraicClosure Q.ResidueField
  let φ : MvPolynomial σ O →+* L :=
    (algebraMap Q.ResidueField L).comp (algebraMap (MvPolynomial σ O) Q.ResidueField)
  have hφ (H) : φ H = 0 ↔ H ∈ Q := by
    simp only [φ, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (algebraMap Q.ResidueField L).injective,
      Ideal.algebraMap_residueField_eq_zero]
  let n : Ideal (MvPolynomial σ O) := (maximalIdeal O).comap (MvPolynomial.eval w)
  obtain ⟨W, hW, hWn⟩ := RingHom.exists_valuationSubring_mem_and_mem_nonunits_iff φ n
    (fun H hH => hw H ((hφ H).1 hH))
  have hinj : Function.Injective (φ.comp MvPolynomial.C : O →+* L) :=
    (injective_iff_map_eq_zero _).2 fun a ha => hQ a ((hφ _).1 ha)
  let e : K →+* L := IsFractionRing.lift hinj
  have he (a : O) : e a = φ (MvPolynomial.C a) := IsFractionRing.lift_algebraMap hinj a
  have hcomap : W.comap e = O := by
    refine comap_eq_of_map_maximalIdeal_le MvPolynomial.C φ (Q := n) ?_ hW
      (fun s hs => (hWn s).2 hs) e he
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simpa [n] using ha
  -- finitely many elements of `Q` are enough
  let ν : MvPolynomial σ O →+* MvPolynomial σ K := MvPolynomial.map (algebraMap O K)
  have hν (z : σ → K) (H) : MvPolynomial.eval z (ν H) = MvPolynomial.aeval z H := by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have hνe (H) : MvPolynomial.eval₂ e (fun i => φ (MvPolynomial.X i)) (ν H) = φ H := by
    have h : MvPolynomial.eval₂Hom (e.comp (algebraMap O K)) (fun i => φ (MvPolynomial.X i)) = φ :=
      MvPolynomial.ringHom_ext (fun a => by simpa using he a) (fun i => by simp)
    rw [MvPolynomial.eval₂_map]
    exact DFunLike.congr_fun h H
  obtain ⟨t, ht, htJ⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial σ K)
    (ν '' Q)).1 (IsNoetherian.noetherian _)
  -- the point given by the variables satisfies finitely many inequalities, so there is such a point
  -- in `K`
  obtain ⟨z, hz⟩ := W.exists_forall_valuation_eval_le_iff e (by rwa [hcomap])
    (fun i => φ (MvPolynomial.X i)) (κ := σ ⊕ (Fin t.card ⊕ Unit))
    (Sum.elim (fun _ => 1) (Sum.elim (fun j => t.equivFin.symm j) fun _ => ν G))
    (Sum.elim (fun i => ν (MvPolynomial.X i - MvPolynomial.C (w i))) fun _ => 0)
  rw [hcomap] at hz
  have hzero : ∀ H ∈ Q, MvPolynomial.aeval z H = 0 := by
    have h₁ : (t : Set (MvPolynomial σ K)) ⊆ RingHom.ker (MvPolynomial.eval z) := fun H hH => by
      have h := hz (.inr (.inl (t.equivFin ⟨H, hH⟩)))
      obtain ⟨H', hH', rfl⟩ := ht hH
      simpa [hνe, (hφ H').2 hH'] using h
    intro H hH
    have h₂ : ν H ∈ RingHom.ker (MvPolynomial.eval z) := by
      refine (Ideal.span_le.2 h₁) ?_
      change _ ∈ Submodule.span _ _
      rw [← htJ]
      exact Submodule.subset_span ⟨H, hH, rfl⟩
    rwa [RingHom.mem_ker, hν] at h₂
  refine ⟨z, fun i => ?_, hzero, fun h₀ => ?_⟩
  · have h := hz (.inl i)
    have h₁ : W.valuation (φ (MvPolynomial.X i - MvPolynomial.C (w i))) < 1 := by
      refine (W.mem_nonunits_iff).1 ((hWn _).2 ?_)
      simp [n]
    simp only [Sum.elim_inl, hν, hνe, map_one] at h
    have h₂ := lt_of_not_ge (h.not.2 (by simpa using h₁.not_ge))
    simpa [map_sub] using h₂
  · have h := hz (.inr (.inr ()))
    simp only [Sum.elim_inr, hν, hνe, map_zero, h₀, le_refl, true_iff] at h
    exact hG ((hφ G).1 (by simpa using h))

/-- **Isolated zeros persist.** Let `F` be a system of polynomials over `O` with as many polynomials
as variables, and let `w` be a zero of `F` modulo the maximal ideal that is isolated modulo the
maximal ideal. Then `F` has a zero `z` in `K` that is congruent to `w` modulo the maximal ideal. The
condition that `w` is isolated is expressed as in `MvPolynomial.exists_isPrime_of_isolated`. -/
theorem exists_aeval_eq_zero_of_isolated (hO : O ≠ ⊤) {σ : Type} [Finite σ]
    {F : σ → MvPolynomial σ O} {w : σ → O}
    (hw : ∀ i, MvPolynomial.eval w (F i) ∈ maximalIdeal O)
    (hiso : ∀ i, ∃ (N : ℕ) (s : MvPolynomial σ O), MvPolynomial.eval w s ∉ maximalIdeal O ∧
      s * (MvPolynomial.X i - MvPolynomial.C (w i)) ^ N ∈ Ideal.span (Set.range F) ⊔
        Ideal.map (MvPolynomial.C : O →+* MvPolynomial σ O) (maximalIdeal O)) :
    ∃ z : σ → K, (∀ i, O.valuation (z i - w i) < 1) ∧ ∀ i, MvPolynomial.aeval z (F i) = 0 := by
  obtain ⟨Q, hQ, hFQ, hQ₀, hQw⟩ := MvPolynomial.exists_isPrime_of_isolated hw hiso
  obtain ⟨z, hz, hz₀, -⟩ := O.exists_aeval_eq_zero_of_isPrime hO Q hQ₀ w hQw (G := 1)
    ((Ideal.ne_top_iff_one _).1 hQ.ne_top)
  exact ⟨z, hz, fun i => hz₀ _ (hFQ i)⟩

/-- **Zeros of a torsion-free family.** Let `Θ` be a homomorphism from the polynomial ring over `O`
to a ring `S` that is torsion-free over `O`, and suppose that the evaluation at `w` modulo the
maximal ideal factors through `Θ`. Let `G` be a polynomial such that `Θ G` is not a zero divisor.
Then there is a point `z` with coordinates in `K` that is congruent to `w` modulo the maximal ideal
and is a zero of all polynomials in the kernel of `Θ`, and `G` does not vanish at `z`. -/
theorem exists_aeval_eq_zero_of_ringHom (hO : O ≠ ⊤) {σ : Type} [Finite σ] {S : Type*} [CommRing S]
    (Θ : MvPolynomial σ O →+* S) (χ : S →+* IsLocalRing.ResidueField O) (w : σ → O)
    (hχ : ∀ H, χ (Θ H) = IsLocalRing.residue O (MvPolynomial.eval w H))
    (htf : ∀ (a : O) (s : S), Θ (MvPolynomial.C a) * s = 0 → a = 0 ∨ s = 0)
    (G : MvPolynomial σ O) (hG : ∀ s, Θ G * s = 0 → s = 0) :
    ∃ z : σ → K, (∀ i, O.valuation (z i - w i) < 1) ∧
      (∀ H, Θ H = 0 → MvPolynomial.aeval z H = 0) ∧ MvPolynomial.aeval z G ≠ 0 := by
  -- the products of polynomials that are units at `w`, of constants different from zero, and of
  -- powers of `G`
  let T : Submonoid (MvPolynomial σ O) :=
    { carrier := {H | ∃ s a, ∃ n : ℕ, χ (Θ s) ≠ 0 ∧ a ≠ 0 ∧ H = s * MvPolynomial.C a * G ^ n}
      one_mem' := ⟨1, 1, 0, by simp, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s, a, n, hs, ha, rfl⟩ ⟨s', a', n', hs', ha', rfl⟩
        refine ⟨s * s', a * a', n + n', ?_, mul_ne_zero ha ha', by rw [map_mul]; ring⟩
        rw [map_mul, map_mul]
        exact mul_ne_zero hs hs' }
  have hGn (n : ℕ) (s : S) (h : Θ G ^ n * s = 0) : s = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih => exact ih (hG _ (by rw [← h]; ring))
  have hT : Disjoint (RingHom.ker Θ : Set (MvPolynomial σ O)) T := by
    rw [Set.disjoint_left]
    rintro _ hH ⟨s, a, n, hs, ha, rfl⟩
    have h : Θ G ^ n * (Θ (MvPolynomial.C a) * Θ s) = 0 := by
      rw [← map_mul, ← map_pow, ← map_mul, show G ^ n * (MvPolynomial.C a * s) =
        s * MvPolynomial.C a * G ^ n by ring]
      exact hH
    exact hs (by rw [(htf a _ (hGn n _ h)).resolve_left ha, map_zero])
  obtain ⟨Q, hQ, hΘQ, hQT⟩ := Ideal.exists_le_prime_disjoint _ T hT
  have h₁ : ∀ a : O, MvPolynomial.C a ∈ Q → a = 0 := fun a ha => by
    by_contra h₀
    exact Set.disjoint_left.1 hQT ha ⟨1, a, 0, by simp, h₀, by simp⟩
  have h₂ : ∀ H ∈ Q, MvPolynomial.eval w H ∈ maximalIdeal O := fun H hH => by
    by_contra h₀
    refine Set.disjoint_left.1 hQT hH ⟨H, 1, 0, ?_, one_ne_zero, by simp⟩
    rwa [hχ, Ne, IsLocalRing.residue_eq_zero_iff]
  obtain ⟨z, hz, hz₀, hzG⟩ := O.exists_aeval_eq_zero_of_isPrime hO Q h₁ w h₂ (G := G)
    fun hG => Set.disjoint_left.1 hQT hG ⟨1, 1, 1, by simp, one_ne_zero, by simp⟩
  exact ⟨z, hz, fun H hH => hz₀ H (hΘQ hH), hzG⟩

open scoped TensorProduct in
/-- **Zeros of a constant family.** Let `F` be a field and `B` an algebra over `F`. Let `f` be a
homomorphism from `F` to `O`, and let `r` be a homomorphism from `B` to the residue field of `O`
that is compatible with `f`. Let `b` be a point with coordinates in `B`, and let `w` be a point with
coordinates in `O` and with the residues `r (b i)`. Then there is a point `z` with coordinates in
`K` that is congruent to `w` modulo the maximal ideal and satisfies all polynomial relations over
`F` that hold for `b`. If the value of the polynomial `G` over `F` at `b` is not a zero divisor,
then we can choose `z` such that `G` does not vanish at `z`. -/
theorem exists_eval₂_eq_zero_of_eval₂_eq_zero (hO : O ≠ ⊤) {F B : Type*} [Field F] [CommRing B]
    (f : F →+* O) (g : F →+* B) (r : B →+* IsLocalRing.ResidueField O)
    (h : ∀ x, r (g x) = IsLocalRing.residue O (f x)) {σ : Type} [Finite σ] (b : σ → B) (w : σ → O)
    (hw : ∀ i, IsLocalRing.residue O (w i) = r (b i)) (G : MvPolynomial σ F)
    (hG : ∀ s, MvPolynomial.eval₂ g b G * s = 0 → s = 0) :
    ∃ z : σ → K, (∀ i, O.valuation (z i - w i) < 1) ∧
      (∀ H : MvPolynomial σ F, MvPolynomial.eval₂ g b H = 0 →
        MvPolynomial.eval₂ ((algebraMap O K).comp f) z H = 0) ∧
      MvPolynomial.eval₂ ((algebraMap O K).comp f) z G ≠ 0 := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((IsLocalRing.residue O).comp f).toAlgebra
  let r₁ : O →ₐ[F] IsLocalRing.ResidueField O :=
    { IsLocalRing.residue O with commutes' := fun x => rfl }
  let r₂ : B →ₐ[F] IsLocalRing.ResidueField O := { r with commutes' := fun x => h x }
  let Θ : MvPolynomial σ O →+* O ⊗[F] B := MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeLeftRingHom) fun i => 1 ⊗ₜ b i
  let χ : O ⊗[F] B →ₐ[F] IsLocalRing.ResidueField O := Algebra.TensorProduct.productMap r₁ r₂
  have hχ (H) : χ (Θ H) = IsLocalRing.residue O (MvPolynomial.eval w H) := by
    have h₁ : (χ : O ⊗[F] B →+* _).comp Θ = (IsLocalRing.residue O).comp (MvPolynomial.eval w) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Θ, χ, r₁, r₂]) fun i => by
        simp [Θ, χ, r₁, r₂, hw]
    exact DFunLike.congr_fun h₁ H
  have htf (a : O) (s : O ⊗[F] B) (has : Θ (MvPolynomial.C a) * s = 0) : a = 0 ∨ s = 0 := by
    have h₁ : Θ (MvPolynomial.C a) = a • (1 : O ⊗[F] B) := by
      simp [Θ, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
    rw [h₁, smul_mul_assoc, one_mul] at has
    exact smul_eq_zero.1 has
  have h₁ (H : MvPolynomial σ F) :
      Θ (MvPolynomial.map f H) = 1 ⊗ₜ MvPolynomial.eval₂ g b H := by
    have h₂ : Θ.comp (MvPolynomial.map f) = (Algebra.TensorProduct.includeRight :
        B →ₐ[F] O ⊗[F] B).toRingHom.comp (MvPolynomial.eval₂Hom g b) :=
      MvPolynomial.ringHom_ext (fun a => ?_) fun i => by simp [Θ]
    · exact DFunLike.congr_fun h₂ H
    · have h₃ : (f a) ⊗ₜ[F] (1 : B) = (1 : O) ⊗ₜ[F] (g a) :=
        Algebra.TensorProduct.tmul_one_eq_one_tmul a
      simpa [Θ] using h₃
  -- multiplication with the value of `G` is injective, also after the extension of scalars
  have hG' (s : O ⊗[F] B) (hs : Θ (MvPolynomial.map f G) * s = 0) : s = 0 := by
    have hinj : Function.Injective (LinearMap.mulLeft F (MvPolynomial.eval₂ g b G)) :=
      (injective_iff_map_eq_zero _).2 hG
    refine (injective_iff_map_eq_zero _).1
      (Module.Flat.lTensor_preserves_injective_linearMap (M := O) _ hinj) s ?_
    have h₂ : (LinearMap.mulLeft F (MvPolynomial.eval₂ g b G)).lTensor O =
        LinearMap.mulLeft F (Θ (MvPolynomial.map f G)) := by
      ext x y
      simp [h₁]
    rw [h₂]
    exact hs
  obtain ⟨z, hz, hz₀, hzG⟩ := O.exists_aeval_eq_zero_of_ringHom hO Θ χ.toRingHom w hχ htf
    (MvPolynomial.map f G) hG'
  refine ⟨z, hz, fun H hH => ?_, ?_⟩
  · have h₂ := hz₀ _ (by rw [h₁, hH, TensorProduct.tmul_zero])
    rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h₂
  · rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hzG

end ValuationSubring
