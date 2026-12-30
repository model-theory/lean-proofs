module

public import Formalized.P0102.PropertyU.Tuples
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The affine ring of a bihomogeneous ideal

Let `J` be a bihomogeneous ideal of `P = K[T_i, T'_j]`, and `i₀`, `j₀` two indices.

* `P0102.Bigraded.dehom J i₀ j₀`: the ideal `J + (T_{i₀} - 1, T'_{j₀} - 1)`. The quotient
  `P / dehom J i₀ j₀` is the ring of functions of the part `T_{i₀} T'_{j₀} ≠ 0` of the subscheme
  of the product of two projective spaces that `J` defines.
* `P0102.Bigraded.exists_pow_mul_mem_of_mem_dehom`: a bihomogeneous polynomial `f` that is in
  `dehom J i₀ j₀` satisfies `(T_{i₀} T'_{j₀}) ^ t f ∈ J` for some `t`.
* `P0102.exists_pow_mul_mem_of_mem_sup_span_sub_one`: the same for any system of weights of the
  variables.
* `P0102.Bigraded.exists_piece_mk_eq`: every element of `P / dehom J i₀ j₀` is the class of a
  bihomogeneous polynomial, and the bidegree can be raised.
* `P0102.Bigraded.CutData`: the data that the study of the ideal `J = I + (s_1, …, s_d)` uses,
  where `I` is the ideal of a pair of tuples `(a, b)` and the `s_i` are sections: a common
  denominator `G` (see `P0102.exists_denominator`) and the fact that the common zeros of `J` do
  not meet the hypersurface `G = 0`.

Proof of the first statement: let `A` be the localization of `P / J` in which `T_{i₀}` and `T'_{j₀}`
are units, and let `θ : P → A` be the homomorphism with `θ T_i = T_i / T_{i₀}` and
`θ T'_j = T'_j / T'_{j₀}`. A polynomial `f` of bidegree `(n, k)` has the image
`f / (T_{i₀} ^ n T'_{j₀} ^ k)`. So `θ` is zero on the bihomogeneous ideal `J`, and it is zero at
`T_{i₀} - 1` and `T'_{j₀} - 1`. If `f` is in `dehom J i₀ j₀`, then its image is zero, and so `f` is
zero in the localization.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace P0102

/-- Let `w` be weights in a monoid `M`, and `J` an ideal that contains the weighted homogeneous
components of its elements. Let `p` be a multiplicative map from `M` to the polynomials whose
values divide powers of `s`, and `S` a set of variables `T_i` with `p (w i) = T_i`. Then a weighted
homogeneous polynomial in `J + (T_i - 1 : i ∈ S)` is in `J` after multiplication by a power
of `s`. -/
theorem exists_pow_mul_mem_of_mem_sup_span_sub_one {A σ M : Type*} [CommRing A]
    [AddCommMonoid M] {w : σ → M} {J : Ideal (MvPolynomial σ A)}
    (hJ : ∀ f ∈ J, ∀ m, weightedHomogeneousComponent w m f ∈ J)
    (p : Multiplicative M →* MvPolynomial σ A) {s : MvPolynomial σ A}
    (hs : ∀ m, ∃ N : ℕ, p m ∣ s ^ N) {S : Set σ}
    (hS : ∀ i ∈ S, p (Multiplicative.ofAdd (w i)) = X i) {m : M} {f : MvPolynomial σ A}
    (hf : f.IsWeightedHomogeneous w m)
    (h : f ∈ J ⊔ Ideal.span ((fun i => X i - 1) '' S)) : ∃ t : ℕ, s ^ t * f ∈ J := by
  let L := Localization.Away (Ideal.Quotient.mk J s)
  let φ : MvPolynomial σ A →+* L :=
    (algebraMap (MvPolynomial σ A ⧸ J) L).comp (Ideal.Quotient.mk J)
  have hu : ∀ m, IsUnit (φ (p m)) := fun m => by
    obtain ⟨N, hN⟩ := hs m
    refine isUnit_of_dvd_unit (map_dvd φ hN) ?_
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := L) (Ideal.Quotient.mk J s)).pow N
  let q : Multiplicative M →* Lˣ :=
    Units.liftRight ((φ : MvPolynomial σ A →* L).comp p) (fun m => (hu m).unit) fun m => rfl
  have hq : ∀ m, (q m : L) = φ (p m) := fun m => rfl
  let θ : MvPolynomial σ A →+* L :=
    eval₂Hom (φ.comp C) fun i => ((q (Multiplicative.ofAdd (w i)))⁻¹ : Lˣ) * φ (X i)
  have hC : ∀ c, θ (C c) = φ (C c) := fun c => eval₂Hom_C _ _ c
  have hX : ∀ i, θ (X i) = ((q (Multiplicative.ofAdd (w i)))⁻¹ : Lˣ) * φ (X i) :=
    fun i => eval₂Hom_X' _ _ i
  -- the value of `θ` at a monomial
  have hmon : ∀ d : σ →₀ ℕ, ∀ c, θ (monomial d c) =
      ((q (Multiplicative.ofAdd (Finsupp.weight w d)))⁻¹ : Lˣ) * φ (monomial d c) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => intro c; simp [← C_apply, hC]
    | add d d' hd hd' =>
      intro c
      have : monomial (d + d') c = monomial d c * monomial d' 1 := by
        rw [monomial_mul_monomial, mul_one]
      rw [this, map_mul, map_mul, hd, hd', map_add, ofAdd_add, map_mul, mul_inv, Units.val_mul]
      ring
    | single i n =>
      intro c
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hC, hX,
        Finsupp.weight_single, ofAdd_nsmul, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
      ring
  -- the value of `θ` at a weighted homogeneous polynomial
  have hhom : ∀ (n : M) (g : MvPolynomial σ A), g.IsWeightedHomogeneous w n →
      θ g = ((q (Multiplicative.ofAdd n))⁻¹ : Lˣ) * φ g := by
    intro n g hg
    conv_lhs => rw [g.as_sum]
    conv_rhs => rw [g.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hmon, hg (mem_support_iff.1 hd)]
  have hker : J ⊔ Ideal.span ((fun i => X i - 1) '' S) ≤ RingHom.ker θ := by
    refine sup_le (fun g hg => ?_) (Ideal.span_le.2 ?_)
    · rw [RingHom.mem_ker, ← sum_weightedHomogeneousComponent w g,
        finsum_eq_sum _ (weightedHomogeneousComponent_finsupp g), map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [hhom n _ (weightedHomogeneousComponent_isWeightedHomogeneous n g)]
      have : φ (weightedHomogeneousComponent w n g) = 0 := by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hJ g hg n), map_zero]
      rw [this, mul_zero]
    · rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hX, ← hS i hi, ← hq, Units.inv_mul,
        sub_self]
  have h0 : φ f = 0 := by
    have := hker h
    rwa [RingHom.mem_ker, hhom m f hf, Units.mul_right_eq_zero] at this
  obtain ⟨⟨_, t, rfl⟩, ht⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk J s)) L _).1 h0
  exact ⟨t, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul, map_pow]; exact ht)⟩

namespace Bigraded

variable {K : Type*} [Field K] {ι κ : Type*}

/-- The ideal `J + (T_{i₀} - 1, T'_{j₀} - 1)`. -/
def dehom (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (i₀ : ι) (j₀ : κ) :
    Ideal (MvPolynomial (ι ⊕ κ) K) :=
  J ⊔ Ideal.span {X (Sum.inl i₀) - 1, X (Sum.inr j₀) - 1}

theorem le_dehom (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (i₀ : ι) (j₀ : κ) : J ≤ dehom J i₀ j₀ :=
  le_sup_left

theorem mk_dehom_X_inl (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (i₀ : ι) (j₀ : κ) :
    Ideal.Quotient.mk (dehom J i₀ j₀) (X (Sum.inl i₀)) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (dehom J i₀ j₀)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))

theorem mk_dehom_X_inr (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (i₀ : ι) (j₀ : κ) :
    Ideal.Quotient.mk (dehom J i₀ j₀) (X (Sum.inr j₀)) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (dehom J i₀ j₀)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- The quotient map is the evaluation at the classes of the variables. -/
theorem aeval_mk_X (L : Ideal (MvPolynomial (ι ⊕ κ) K)) (f : MvPolynomial (ι ⊕ κ) K) :
    aeval (Sum.elim (fun i => Ideal.Quotient.mk L (X (Sum.inl i)))
      (fun j => Ideal.Quotient.mk L (X (Sum.inr j)))) f = Ideal.Quotient.mk L f := by
  have h : aeval (Sum.elim (fun i => Ideal.Quotient.mk L (X (Sum.inl i)))
      (fun j => Ideal.Quotient.mk L (X (Sum.inr j)))) = Ideal.Quotient.mkₐ K L :=
    algHom_ext fun s => by rcases s with i | j <;> simp
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

/-- The monomial `T_{i₀} ^ n T'_{j₀} ^ k` has the bidegree `(n, k)`. -/
theorem X_pow_mul_X_pow_mem_piece (i₀ : ι) (j₀ : κ) (n k : ℕ) :
    X (Sum.inl i₀) ^ n * X (Sum.inr j₀) ^ k ∈ piece K ι κ n k := by
  have h := ((isWeightedHomogeneous_X K (bw ι κ) (Sum.inl i₀)).pow n).mul
    ((isWeightedHomogeneous_X K (bw ι κ) (Sum.inr j₀)).pow k)
  simpa [bw, piece] using h

/-- A bihomogeneous polynomial in `J + (T_{i₀} - 1, T'_{j₀} - 1)`, for a bihomogeneous ideal `J`,
is in `J` after multiplication by a power of `T_{i₀} T'_{j₀}`. -/
theorem exists_pow_mul_mem_of_mem_dehom [Finite ι] [Finite κ]
    {J : Ideal (MvPolynomial (ι ⊕ κ) K)} (hJ : IsBihom J) (i₀ : ι) (j₀ : κ) {n k : ℕ}
    {f : MvPolynomial (ι ⊕ κ) K} (hf : f ∈ piece K ι κ n k) (h : f ∈ dehom J i₀ j₀) :
    ∃ t : ℕ, (X (Sum.inl i₀) * X (Sum.inr j₀)) ^ t * f ∈ J := by
  let p : Multiplicative (ℕ × ℕ) →* MvPolynomial (ι ⊕ κ) K :=
    { toFun := fun m => X (Sum.inl i₀) ^ m.toAdd.1 * X (Sum.inr j₀) ^ m.toAdd.2
      map_one' := by simp
      map_mul' := fun m m' => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]
        ring }
  refine exists_pow_mul_mem_of_mem_sup_span_sub_one (w := bw ι κ) (m := (n, k))
    (S := {Sum.inl i₀, Sum.inr j₀}) (fun g hg m => hJ g hg m.1 m.2) p (fun m => ?_) ?_ hf ?_
  · refine ⟨m.toAdd.1 + m.toAdd.2, ?_⟩
    rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.le_add_right _ _)) (pow_dvd_pow _ (Nat.le_add_left _ _))
  · rintro s (rfl | rfl) <;> simp [p, bw]
  · rwa [Set.image_pair]

/-- The classes of the polynomials of bidegree `(n, k)` are classes of polynomials of every
larger bidegree. -/
theorem exists_piece_mk_eq_of_le [Finite ι] [Finite κ] (J : Ideal (MvPolynomial (ι ⊕ κ) K))
    (i₀ : ι) (j₀ : κ) {n k n' k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') {f : MvPolynomial (ι ⊕ κ) K}
    (hf : f ∈ piece K ι κ n k) :
    ∃ f' ∈ piece K ι κ n' k', Ideal.Quotient.mk (dehom J i₀ j₀) f' =
      Ideal.Quotient.mk (dehom J i₀ j₀) f := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨X (Sum.inl i₀) ^ a * X (Sum.inr j₀) ^ b * f,
    IsWeightedHomogeneous.mul (X_pow_mul_X_pow_mem_piece i₀ j₀ a b) hf, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, mk_dehom_X_inl, mk_dehom_X_inr, one_pow, one_pow,
    one_mul, one_mul]

/-- Every element of the affine ring is the class of a bihomogeneous polynomial. -/
theorem exists_piece_mk_eq [Finite ι] [Finite κ] (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (i₀ : ι)
    (j₀ : κ) (o : MvPolynomial (ι ⊕ κ) K ⧸ dehom J i₀ j₀) :
    ∃ n k : ℕ, ∃ f ∈ piece K ι κ n k, Ideal.Quotient.mk (dehom J i₀ j₀) f = o := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective o
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨0, 0, C c, isWeightedHomogeneous_C _ c, rfl⟩
  | add g g' hg hg' =>
    obtain ⟨n, k, f, hf, h⟩ := hg
    obtain ⟨n', k', f', hf', h'⟩ := hg'
    obtain ⟨f₁, hf₁, h₁⟩ :=
      exists_piece_mk_eq_of_le J i₀ j₀ (le_max_left n n') (le_max_left k k') hf
    obtain ⟨f₂, hf₂, h₂⟩ :=
      exists_piece_mk_eq_of_le J i₀ j₀ (le_max_right n n') (le_max_right k k') hf'
    exact ⟨_, _, f₁ + f₂, add_mem hf₁ hf₂, by rw [map_add, map_add, h₁, h₂, h, h']⟩
  | mul_X g s hg =>
    obtain ⟨n, k, f, hf, h⟩ := hg
    exact ⟨_, _, f * X s, IsWeightedHomogeneous.mul hf (isWeightedHomogeneous_X K _ s),
      by rw [map_mul, map_mul, h]⟩

/-- The data for the study of the ideal `J = I + (s_1, …, s_d)`, where `I` is the ideal of the
pair `(a, b)` and `s_i = ∑ i, ζ i * T_i ^ l` for the `ζ` in the list `ζs`: a homogeneous
polynomial `G` in the `T_i`, divisible by `T_{i₀}`, with `G(a) ≠ 0`; homogeneous polynomials `N_j`
of the degree of `G ^ t` with `b_j / b_{j₀} = N_j(a) / G(a) ^ t`; and the statement that every
prime ideal that contains `J` and `G` contains all `T_i`. -/
structure CutData [Fintype ι] {F : Type*} [Field F] [Algebra K F] (a : ι → F) (b : κ → F)
    (i₀ : ι) (j₀ : κ) (l : ℕ) (ζs : List (ι → K)) where
  /-- The denominator. -/
  G : MvPolynomial ι K
  /-- The degree of the denominator. -/
  eG : ℕ
  /-- The exponent of the denominator. -/
  t : ℕ
  /-- The numerators of the quotients `b_j / b_{j₀}`. -/
  Nm : κ → MvPolynomial ι K
  isHomogeneous_G : G.IsHomogeneous eG
  dvd : X i₀ ∣ G
  aeval_G : aeval a G ≠ 0
  isHomogeneous_Nm : ∀ j, (Nm j).IsHomogeneous (t * eG)
  Nm_eq : Nm j₀ = G ^ t
  ne_zero : b j₀ ≠ 0
  rel : ∀ j, b j * aeval a (G ^ t) = b j₀ * aeval a (Nm j)
  star : ∀ 𝔭 : Ideal (MvPolynomial (ι ⊕ κ) K), 𝔭.IsPrime →
    cutIdeal (tupleIdeal K a b) l ζs ≤ 𝔭 → incl K ι κ G ∈ 𝔭 → irr K ι κ ≤ 𝔭

end Bigraded

end P0102
