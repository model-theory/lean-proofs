module

public import Formalized.P0102.Places.Triangle
public import Formalized.P0160.Certificate
public import Formalized.P0160.JointHeight
public import Formalized.P0160.TensorRestriction
public import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Amalgamation of globally valued fields over a common subfield

Let `U` and `V` be globally valued fields with Archimedean error `e`, and let `D` be a perfect field
with embeddings into `U` and `V` such that the heights of `U` and `V` agree on `D`. Suppose that
both satisfy the lower bound `P0160.HasLocalEstimate` for the heights of linear maps over `D`.
Then there is a globally valued field with the same Archimedean error that contains `U` and `V`
such that the two copies of `D` coincide (`P0160.exists_amalgam_of_localEstimate`).

This is the amalgamation step of Section 8 for an arbitrary perfect field `D`. In the systems
of the paper, `P0160.System.hasLocalEstimate` supplies the required local bound.

The field is a field of fractions of a quotient of `U ⊗ V`. If the heights have no common extension,
then there is a certificate (`P0160.exists_jointHeight`). Its `N`-th powers give elements of `U ⊗ V`
(`P0160.exists_forall_pow_tensor`). We choose the coefficient field after fixing the finite sets
that occur in the certificate and before choosing `N`. The errors in the inequality
`P0160.height_add_height_le_of_subtensor` grow like `log N`, and the other terms like `N`.
-/

@[expose] public section

open P0102 P0102.GVFHeight
open scoped Pointwise TensorProduct

universe w w' w''

namespace P0160

/-! ### Preparations -/

/-- The number of the products of `N` elements of a finite set grows like a power of `N`. -/
theorem card_pow_le_pow {M : Type*} [CommMonoid M] [DecidableEq M] (P : Finset M) (N : ℕ) :
    (P ^ N).card ≤ (N + 1) ^ P.card := by
  classical
  let F (ν : P → Fin (N + 1)) : M := ∏ p : P, (p : M) ^ (ν p : ℕ)
  have h1 : P ^ N ⊆ Finset.univ.image F := by
    intro a ha
    obtain ⟨f, rfl⟩ := Finset.mem_pow.1 ha
    refine Finset.mem_image.2 ⟨fun p => ⟨(Finset.univ.filter fun i => f i = p).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))⟩,
      Finset.mem_univ _, ?_⟩
    rw [List.prod_ofFn]
    exact (Finset.prod_fiberwise' Finset.univ f fun p : P => (p : M)).symm.trans
      (Finset.prod_congr rfl fun p _ => Finset.prod_const _) |>.symm
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- If a linear function of `N` is bounded by a multiple of `log (N + 1)`, then its slope is at most
`0`. -/
theorem nonpos_of_forall_mul_le_log {δ A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ N : ℕ, N * δ ≤ A + B * Real.log (N + 1)) : δ ≤ 0 := by
  by_contra! hδ
  have h1 : 0 < δ / (4 * (B + 1)) := by positivity
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := ((h2.eventually (Real.isLittleO_log_id_atTop.bound h1)).and
    (h2.eventually (Filter.eventually_ge_atTop (4 * (|A| + δ) / δ)))).exists
  obtain ⟨h3, h4⟩ := hN
  simp only [Function.comp_apply, id, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one] at h3 h4
  have h5 : (0 : ℝ) < N + 1 := by positivity
  rw [abs_of_pos h5] at h3
  rw [div_le_iff₀ hδ] at h4
  have h6 := (le_abs_self _).trans h3
  have h7 : B * Real.log (N + 1) ≤ δ / 4 * (N + 1) := by
    refine (mul_le_mul_of_nonneg_left h6 hB).trans ?_
    have h8 : B * (δ / (4 * (B + 1)) * (N + 1)) = B / (B + 1) * (δ / 4 * (N + 1)) := by
      field_simp
    rw [h8]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have h8 := h N
  have h9 := le_abs_self A
  nlinarith

section Mono

variable {e : ℝ} {D : Type w} {U : Type w'} [Field D] [Field U] {j : D →+* U} {H : GVFHeight e U}
  {C C' : ℝ}

theorem HasEstimate.mono (h : HasEstimate j H C) (hC : C ≤ C') : HasEstimate j H C' := by
  intro n m Y u hY hu
  refine (h n m Y u hY hu).trans ?_
  have h1 : 0 ≤ ((n + 1) * Real.log (n + 1) : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by simp))
  have h2 := mul_le_mul_of_nonneg_right hC h1
  linarith

end Mono

/-! ### The heights of the elements of finite sets -/

section SetHeight

variable {e : ℝ} {K : Type w} [Field K] [DecidableEq K] (H : GVFHeight e K)

omit [DecidableEq K] in
theorem setHeight_eq_height {S : Finset K} (hS : ∃ a ∈ S, a ≠ 0) :
    H.setHeight S = H.height fun a : S => (a : K) := by
  obtain ⟨a, ha, ha'⟩ := hS
  exact max_eq_right (H.height_nonneg (Function.ne_iff.2 ⟨⟨a, ha⟩, ha'⟩))

omit [DecidableEq K] in
theorem height_le_setHeight (S : Finset K) : (H.height fun a : S => (a : K)) ≤ H.setHeight S :=
  le_max_right _ _

end SetHeight

/-! ### The theorem -/

section Amalgam

variable {e : ℝ} {D : Type w} {U : Type w'} {V : Type w''} [Field D] [Field U] [Field V]
  [Algebra D U] [Algebra D V] {H : GVFHeight e U} {H' : GVFHeight e V} {C C' : ℝ}

private theorem mem_field_of_mem_pow {M A : Type*} [CommMonoid M] [DecidableEq M]
    [SetLike A M] [SubmonoidClass A M] {E : A} {X : Finset M} (hX : ∀ x ∈ X, x ∈ E)
    {N : ℕ} {a : M} (ha : a ∈ X ^ N) : a ∈ E := by
  obtain ⟨f, rfl⟩ := Finset.mem_pow.1 ha
  rw [List.prod_ofFn]
  exact prod_mem fun i _ => hX _ (f i).2

private theorem mem_field_of_mem_pow_mul {M A : Type*} [CommMonoid M] [DecidableEq M]
    [SetLike A M] [SubmonoidClass A M] {E : A} {X Y : Finset M}
    (hX : ∀ x ∈ X, x ∈ E) (hY : ∀ y ∈ Y, y ∈ E) {N : ℕ} {a : M} (ha : a ∈ X ^ N * Y) :
    a ∈ E := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.1 ha
  exact mul_mem (mem_field_of_mem_pow hX hx) (hY y hy)

/-- There is no certificate against a common extension of the heights. -/
theorem noCertificate_of_localEstimate [DecidableEq U] [DecidableEq V] {F : Type*} [Field F]
    [DecidableEq F] [IsReduced (U ⊗[D] V)]
    (hD : ∀ {n : ℕ} (x : Fin n → D), H.toFun (algebraMap D U ∘ x) = H'.toFun (algebraMap D V ∘ x))
    (hU : HasLocalEstimate (algebraMap D U) H) (hV : HasLocalEstimate (algebraMap D V) H')
    {π : U ⊗[D] V →+* F} (hπ : RingHom.ker π ∈ minimalPrimes (U ⊗[D] V))
    (hfrac : ∀ x : F, ∃ a b, π b ≠ 0 ∧ x * π b = π a) :
    NoCertificate (leftHom π) (rightHom π) H H' := by
  intro S P T Q c W r hS hT hc hW h
  obtain ⟨W₁, W₂, k, hk⟩ := exists_forall_pow_tensor hπ hfrac hS hT hc hW h
  obtain ⟨K, L, L', C, C', hL, hL', hU, hV, hi⟩ :=
    exists_estimate_fields hU hV (S ∪ P ∪ W₁) (T ∪ Q ∪ W₂)
  have hU' := hU.mono (le_max_left C 0)
  have hV' := hV.mono (le_max_left C' 0)
  set E := max C 0 + max C' 0 + H.rho + 3 * H'.rho with hE
  have hρ := H.rho_nonneg
  have hρ' := H'.rho_nonneg
  have hE0 : 0 ≤ E := by positivity
  have he2 : H'.rho * Real.log 2 ≤ e := by
    have h1 : H'.ht 2 ≤ e := by
      rw [← one_add_one_eq_two]
      exact H'.toFun_two_one_le
    rwa [rho, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  rw [← sub_nonpos]
  refine nonpos_of_forall_mul_le_log (A := H.setHeight W₁ + H'.setHeight W₂ +
    H'.rho * Real.log (k + 1) + E * Real.log (W₁.card + 1)) (B := E * P.card) (by positivity)
    fun N => ?_
  obtain ⟨Θ, hΘ, h1⟩ := hk N
  have h2 := height_add_height_le_of_subtensor (H := H) (H' := H') hD (le_max_right C 0)
    (le_max_right C' 0) hU' hV' hi hΘ (s := fun a : ↥(S ^ N) => (a : U))
    (t := fun a : ↥(T ^ N) => (a : V)) (x := fun a : ↥(P ^ N * W₁) => (a : U))
    (y := fun a : ↥(Q ^ N * W₂) => (a : V)) (M := 2 ^ (r * N) * k)
    (fun a => mem_field_of_mem_pow
      (fun x hx => hL x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))) a.2)
    (fun a => mem_field_of_mem_pow
      (fun x hx => hL' x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))) a.2)
    (fun a => mem_field_of_mem_pow_mul
      (fun x hx => hL x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
      (fun x hx => hL x (Finset.mem_union_right _ hx)) a.2)
    (fun a => mem_field_of_mem_pow_mul
      (fun x hx => hL' x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
      (fun x hx => hL' x (Finset.mem_union_right _ hx)) a.2)
    (by
      obtain ⟨a, ha, ha'⟩ := exists_mem_pow_ne_zero hS N
      exact Function.ne_iff.2 ⟨⟨a, ha⟩, ha'⟩)
    (by
      obtain ⟨a, ha, ha'⟩ := exists_mem_pow_ne_zero hT N
      exact Function.ne_iff.2 ⟨⟨a, ha⟩, ha'⟩)
    (fun a b => by
      obtain ⟨β, _, p, q, hβ, hp, hq, h3⟩ := h1 a a.2 b b.2
      let E := Fintype.equivFin β
      refine ⟨Fintype.card β, fun i => (⟨p (E.symm i), hp _⟩, ⟨q (E.symm i), hq _⟩), hβ, ?_⟩
      rw [h3]
      exact (Equiv.sum_comp E.symm fun i => p i ⊗ₜ[D] q i).symm)
  rw [← setHeight_eq_height H (exists_mem_pow_ne_zero hS N),
    ← setHeight_eq_height H' (exists_mem_pow_ne_zero hT N), H.setHeight_pow, H'.setHeight_pow] at h2
  have h3 : (H.height fun a : ↥(P ^ N * W₁) => (a : U)) ≤ N * H.setHeight P + H.setHeight W₁ := by
    refine (height_le_setHeight H _).trans ((H.isSubadditiveHeight.mul_le _ _).trans_eq ?_)
    rw [H.setHeight_pow]
  have h4 : (H'.height fun a : ↥(Q ^ N * W₂) => (a : V)) ≤
      N * H'.setHeight Q + H'.setHeight W₂ := by
    refine (height_le_setHeight H' _).trans ((H'.isSubadditiveHeight.mul_le _ _).trans_eq ?_)
    rw [H'.setHeight_pow]
  have h5 : Real.log ((2 ^ (r * N) * k : ℕ) : ℝ) ≤ N * r * Real.log 2 + Real.log (k + 1) := by
    have h6 : Real.log ((2 ^ (r * N) * (k + 1) : ℕ) : ℝ) =
        N * r * Real.log 2 + Real.log (k + 1) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rw [← h6]
    obtain h7 | h7 := Nat.eq_zero_or_pos (2 ^ (r * N) * k)
    · rw [h7, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · refine Real.log_le_log (by exact_mod_cast h7) ?_
      exact_mod_cast Nat.mul_le_mul_left _ k.le_succ
  have h6 : Real.log (Fintype.card ↥(P ^ N * W₁) + 1) ≤
      P.card * Real.log (N + 1) + Real.log (W₁.card + 1) := by
    have h7 : Real.log (((N + 1) ^ P.card * (W₁.card + 1) : ℕ) : ℝ) =
        P.card * Real.log (N + 1) + Real.log (W₁.card + 1) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [← h7]
    refine Real.log_le_log (by positivity) ?_
    have h8 : (P ^ N * W₁).card + 1 ≤ (N + 1) ^ P.card * (W₁.card + 1) := by
      have h9 := Finset.card_mul_le (s := P ^ N) (t := W₁)
      have h10 := Nat.mul_le_mul_right W₁.card (card_pow_le_pow P N)
      have h11 : 1 ≤ (N + 1) ^ P.card := Nat.one_le_pow _ _ N.succ_pos
      rw [mul_add, mul_one]
      exact Nat.add_le_add (h9.trans h10) h11
    rw [Fintype.card_coe]
    exact_mod_cast h8
  have h7 := mul_le_mul_of_nonneg_left h5 hρ'
  have h8 := mul_le_mul_of_nonneg_left h6 hE0
  have h9 := mul_le_mul_of_nonneg_left he2 (show (0 : ℝ) ≤ N * r by positivity)
  nlinarith

/-- The special case of uniform constants over the whole field. -/
theorem noCertificate_of_hasEstimate [DecidableEq U] [DecidableEq V] {F : Type*} [Field F]
    [DecidableEq F] [IsReduced (U ⊗[D] V)]
    (hD : ∀ {n : ℕ} (x : Fin n → D), H.toFun (algebraMap D U ∘ x) = H'.toFun (algebraMap D V ∘ x))
    (hU : HasEstimate (algebraMap D U) H C) (hV : HasEstimate (algebraMap D V) H' C')
    {π : U ⊗[D] V →+* F} (hπ : RingHom.ker π ∈ minimalPrimes (U ⊗[D] V))
    (hfrac : ∀ x : F, ∃ a b, π b ≠ 0 ∧ x * π b = π a) :
    NoCertificate (leftHom π) (rightHom π) H H' :=
  noCertificate_of_localEstimate hD hU.localize hV.localize hπ hfrac

/-- All finite sets have a bound as in `P0160.JointBound`, since the field is generated by the
images of `U` and `V`. -/
theorem exists_jointBound [DecidableEq U] [DecidableEq V] {F : Type*} [Field F] [DecidableEq F]
    {π : U ⊗[D] V →+* F} (hfrac : ∀ x : F, ∃ a b, π b ≠ 0 ∧ x * π b = π a) (A : Finset F) :
    ∃ t, JointBound (leftHom π) (rightHom π) H H' A t := by
  obtain ⟨d, hd, hdA⟩ := exists_common_denominator hfrac A
  choose! ω hω using hdA
  choose m α α' hα using fun w : F => TensorProduct.exists_sum_tmul_eq (ω w)
  let P : Finset U := insert 0 (A.biUnion fun w => Finset.univ.image (α w))
  let Q : Finset V := insert 0 (A.biUnion fun w => Finset.univ.image (α' w))
  refine ⟨_, P, Q, (π d)⁻¹, {1}, A.sup m, inv_ne_zero hd, ⟨1, by simp⟩, ?_, le_rfl⟩
  rw [Finset.singleton_one, mul_one, mul_one]
  intro x hx
  let h (i : ℕ) : F := if hi : i < m x then
    (π d)⁻¹ * (leftHom π (α x ⟨i, hi⟩) * rightHom π (α' x ⟨i, hi⟩)) else 0
  have h1 : x = ∑ i ∈ Finset.range (m x), h i := by
    have h2 : x = (π d)⁻¹ * π (ω x) := by rw [hω x hx, inv_mul_cancel_left₀ hd]
    have h3 : ∑ i ∈ Finset.range (m x), h i =
        ∑ i : Fin (m x), (π d)⁻¹ * (leftHom π (α x i) * rightHom π (α' x i)) := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp only [h, i.2, dite_true, Fin.eta]
    rw [h3, ← Finset.mul_sum]
    refine h2.trans (congrArg _ ?_)
    rw [hα x, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_tmul_eq π _ _
  rw [h1]
  refine Places.sum_mem_sums ?_ ((Finset.le_sup hx).trans Nat.lt_two_pow_self.le) fun i hi => ?_
  · refine Finset.mem_mul.2 ⟨_, Finset.mem_singleton_self _, 0, ?_, mul_zero _⟩
    refine Finset.mem_mul.2 ⟨0, ?_, 0, ?_, mul_zero _⟩
    · exact Finset.mem_image.2 ⟨0, Finset.mem_insert_self _ _, map_zero _⟩
    · exact Finset.mem_image.2 ⟨0, Finset.mem_insert_self _ _, map_zero _⟩
  · simp only [h, hi, dite_true]
    refine Finset.mul_mem_mul (Finset.mem_singleton_self _) (Finset.mul_mem_mul
      (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem ?_))
      (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem ?_)))
    · exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- **Amalgamation over a common subfield.** Let `U` and `V` be globally valued fields whose heights
agree on the perfect field `D`, and suppose that both satisfy the local bound for the heights of
linear maps over `D`. Then there is a globally valued field with embeddings of `U` and `V` that
agree on `D`. -/
theorem exists_amalgam_of_localEstimate [PerfectField D]
    (hD : ∀ {n : ℕ} (x : Fin n → D), H.toFun (algebraMap D U ∘ x) = H'.toFun (algebraMap D V ∘ x))
    (hU : HasLocalEstimate (algebraMap D U) H) (hV : HasLocalEstimate (algebraMap D V) H') :
    ∃ (F : Type (max w' w'')) (_ : Field F) (H'' : GVFHeight e F) (f : U →+* F) (g : V →+* F),
      (∀ c : D, f (algebraMap D U c) = g (algebraMap D V c)) ∧
        (∀ {n : ℕ} (x : Fin n → U), H''.toFun (f ∘ x) = H.toFun x) ∧
          ∀ {n : ℕ} (x : Fin n → V), H''.toFun (g ∘ x) = H'.toFun x := by
  classical
  obtain ⟨⟨𝔮, h𝔮⟩⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top (α := Ideal (U ⊗[D] V)))
  have hprime : 𝔮.IsPrime := h𝔮.1.1
  let F := FractionRing ((U ⊗[D] V) ⧸ 𝔮)
  let π : U ⊗[D] V →+* F := (algebraMap ((U ⊗[D] V) ⧸ 𝔮) F).comp (Ideal.Quotient.mk 𝔮)
  have hker : RingHom.ker π = 𝔮 := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective ((U ⊗[D] V) ⧸ 𝔮) F),
      Ideal.mk_ker]
  have hπ : RingHom.ker π ∈ minimalPrimes (U ⊗[D] V) := by rwa [hker]
  have hfrac (x : F) : ∃ a b, π b ≠ 0 ∧ x * π b = π a := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := (U ⊗[D] V) ⧸ 𝔮) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : algebraMap ((U ⊗[D] V) ⧸ 𝔮) F (Ideal.Quotient.mk 𝔮 b) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact ⟨a, b, hb', div_mul_cancel₀ _ hb'⟩
  obtain ⟨H'', h1, h2⟩ := exists_jointHeight (exists_jointBound (H := H) (H' := H') hfrac)
    (noCertificate_of_localEstimate hD hU hV hπ hfrac)
  refine ⟨F, inferInstance, H'', leftHom π, rightHom π, fun c => ?_, h1, h2⟩
  change π (algebraMap D U c ⊗ₜ 1) = π (1 ⊗ₜ algebraMap D V c)
  rw [← Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply']

/-- Amalgamation in the special case of uniform constants over the whole field. -/
theorem exists_amalgam [PerfectField D]
    (hD : ∀ {n : ℕ} (x : Fin n → D), H.toFun (algebraMap D U ∘ x) = H'.toFun (algebraMap D V ∘ x))
    (hU : HasEstimate (algebraMap D U) H C) (hV : HasEstimate (algebraMap D V) H' C') :
    ∃ (F : Type (max w' w'')) (_ : Field F) (H'' : GVFHeight e F) (f : U →+* F) (g : V →+* F),
      (∀ c : D, f (algebraMap D U c) = g (algebraMap D V c)) ∧
        (∀ {n : ℕ} (x : Fin n → U), H''.toFun (f ∘ x) = H.toFun x) ∧
          ∀ {n : ℕ} (x : Fin n → V), H''.toFun (g ∘ x) = H'.toFun x :=
  exists_amalgam_of_localEstimate hD hU.localize hV.localize

end Amalgam

end P0160
