module

public import Formalized.P0087.Additive
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Formalized.P0087.Elimination.AdditivePolynomial
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Reduced
import Mathlib.FieldTheory.SeparableDegree

/-!
# Conjugate elements and additive equations

Let `F` be an infinite field of characteristic `p`, and let `Ω` be an algebraic closure of `F`. For
an element `y` of `Ω` we construct an equation `∑ i, c i * w ^ (p ^ i) = b` with coefficients in `F`
that describes the following property of an automorphism `σ` of `Ω` over `F`: some conjugate of `y`
over `F` has a period under `σ` that is prime to `p` (`P0087.exists_additive_equation`). The
equation has a solution that is fixed by `σ` if and only if `σ` has this property.

Let `z i` be the conjugates of `y`. We choose `u` in `F` such that the elements `1 / (u - z i)` are
linearly independent over the prime field `𝔽_p`. Automorphisms of `Ω` over `F` permute them in the
same way as the conjugates. Let `V` be the group of all linear combinations of these elements over
`𝔽_p` for which the sum of the coefficients is `0`, and let `P` be the additive polynomial
`∏ v ∈ V, (X - v)`. It has the same value `b` at all elements `1 / (u - z i)`. So the solutions of
the equation `P(w) = b` are the linear combinations for which the sum of the coefficients is `1`.
Such a combination is fixed by `σ` if and only if its coefficients are constant on the orbits of
`σ`. If the lengths of all orbits are divisible by `p`, then the sum of these coefficients is `0`
and not `1`. If some orbit has a length that is prime to `p`, then the mean over this orbit is a
solution. Finally, `P` and `b` are fixed by all automorphisms over `F`. So if we raise the
coefficients to the power `p ^ m` for some `m`, they lie in `F`.
-/

public section

open Polynomial

namespace P0087

/-! ### Elements that are fixed by all automorphisms -/

section Fixed

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- If all automorphisms of the algebraic closure `Ω` over `F` fix `x`, then some power
`x ^ (p ^ m)` lies in `F`. -/
theorem exists_pow_mem_range_of_forall_apply_eq {x : Ω} (h : ∀ σ : Ω ≃ₐ[F] Ω, σ x = x) :
    ∃ m, x ^ p ^ m ∈ (algebraMap F Ω).range := by
  classical
  have : Normal F Ω := normal_iff.2 fun y =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic y).isIntegral, IsAlgClosed.splits _⟩
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 ?_
  rw [natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
  refine ⟨x, Finset.ext fun z => ?_⟩
  rw [Multiset.mem_toFinset, ← isConjRoot_iff_mem_minpoly_aroots hx, Finset.mem_singleton]
  constructor
  · intro hz
    obtain ⟨σ, hσ⟩ := hz.symm.exists_algEquiv
    rw [← hσ, h]
  · rintro rfl
    exact IsConjRoot.refl

/-- The previous lemma for finitely many elements, with a common exponent. -/
theorem exists_forall_pow_mem_range {S : Set Ω} (hS : S.Finite)
    (h : ∀ x ∈ S, ∀ σ : Ω ≃ₐ[F] Ω, σ x = x) : ∃ m, ∀ x ∈ S, x ^ p ^ m ∈ (algebraMap F Ω).range := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨m, hm⟩ := ih fun x hx => h x (Set.mem_insert_of_mem a hx)
    obtain ⟨n, hn⟩ := exists_pow_mem_range_of_forall_apply_eq (p := p) (h a (Set.mem_insert a S))
    refine ⟨m + n, ?_⟩
    rintro x (rfl | hx)
    · rw [add_comm, pow_add, pow_mul]
      exact pow_mem hn _
    · rw [pow_add, pow_mul]
      exact pow_mem (hm x hx) _

end Fixed

/-! ### The coefficients of an additive polynomial -/

/-- An additive polynomial over a field of characteristic `p` is a sum of terms `c w ^ (p ^ i)`. -/
theorem IsAdditive.exists_eval_eq_sum {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {P : Ω[X]} (hP : IsAdditive P) :
    ∃ n : ℕ, ∀ x, P.eval x = ∑ i : Fin n, P.coeff (p ^ (i : ℕ)) * x ^ p ^ (i : ℕ) := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  -- the other coefficients are zero
  have h0 (k : ℕ) (hk : ∀ i, k ≠ p ^ i) : P.coeff k = 0 := by
    have h1 := (isAdditive_iff_mem_span p).1 hP
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [coeff_X_pow, ite_eq_right (hk i)]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [coeff_add, hx ((isAdditive_iff_mem_span p).2 ‹_›), hy ((isAdditive_iff_mem_span p).2 ‹_›),
        add_zero]
    | smul a x _ hx =>
      rw [smul_eq_C_mul, coeff_C_mul, hx ((isAdditive_iff_mem_span p).2 ‹_›), mul_zero]
  refine ⟨P.natDegree + 1, fun x => ?_⟩
  rw [eval_eq_sum_range, Fin.sum_univ_eq_sum_range fun i => P.coeff (p ^ i) * x ^ p ^ i,
    ← Finset.sum_image (f := fun k => P.coeff k * x ^ k) (g := fun i => p ^ i)
      fun i _ j _ hij => Nat.pow_right_injective hp hij]
  have h1 (k : ℕ) (hk : P.natDegree < k) : P.coeff k * x ^ k = 0 := by
    rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]
  have h2 (k : ℕ) (hk : ∀ i, k ≠ p ^ i) : P.coeff k * x ^ k = 0 := by rw [h0 k hk, zero_mul]
  -- both sums are equal to the sum over all powers of `p` that are at most the degree
  have h3 : ∑ k ∈ (Finset.range (P.natDegree + 1)).filter fun k => ¬ ∃ i, k = p ^ i,
      P.coeff k * x ^ k = 0 :=
    Finset.sum_eq_zero fun k hk => h2 k fun i hi => (Finset.mem_filter.1 hk).2 ⟨i, hi⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (P.natDegree + 1))
    (fun k => ∃ i, k = p ^ i), h3, add_zero]
  refine Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_
  · obtain ⟨hk1, i, rfl⟩ := Finset.mem_filter.1 hk
    refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, rfl⟩
    exact (Nat.lt_pow_self hp).trans (Finset.mem_range.1 hk1)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    refine h1 _ (not_le.1 fun hle => hk' (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, i, rfl⟩))
    exact Nat.lt_succ_of_le hle

/-! ### The equation -/

/-- **Conjugate elements and additive equations.** Let `F` be an infinite field of characteristic
`p`, let `Ω` be an algebraic closure of `F`, and let `y` be an element of `Ω`. Then there is an
equation `∑ i, c i * w ^ (p ^ i) = b` with coefficients in `F` such that the following holds for
every automorphism `σ` of `Ω` over `F`: the equation has a solution that is fixed by `σ` if and only
if some conjugate `z` of `y` over `F` has a period under `σ` that is prime to `p`. -/
theorem exists_additive_equation {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] [Infinite F] {p : ℕ} [Fact p.Prime] [CharP Ω p] (y : Ω) :
    ∃ (n : ℕ) (c : Fin n → F) (b : F), ∀ σ : Ω ≃ₐ[F] Ω,
      (∃ w, σ w = w ∧ ∑ i, algebraMap F Ω (c i) * w ^ p ^ (i : ℕ) = algebraMap F Ω b) ↔
        ∃ z m, IsConjRoot F y z ∧ ¬ p ∣ m ∧ σ^[m] z = z := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP F p :=
    (RingHom.charP_iff (algebraMap F Ω) (algebraMap F Ω).injective p).2 inferInstance
  let : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  have hy : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  -- the conjugates of `y`, and the elements `e i = 1 / (u - i)`
  let I := (minpoly F y).rootSet Ω
  have hI (z : Ω) : IsConjRoot F y z ↔ z ∈ I := isConjRoot_iff_mem_minpoly_rootSet hy
  have : Fintype I := rootSetFintype _ _
  obtain ⟨u, hu, hind⟩ := exists_linearIndependent_inv_sub (p := p) (F := F)
    (z := fun i : I => (i : Ω)) Subtype.val_injective
  set e : I → Ω := fun i => (algebraMap F Ω u - i)⁻¹ with he
  -- the automorphisms act on `I`
  let act (σ : Ω ≃ₐ[F] Ω) : I ≃ I :=
    { toFun := fun i => ⟨σ i, (hI _).1 (((hI i).2 i.2).trans (isConjRoot_of_algEquiv _ σ))⟩
      invFun := fun i => ⟨σ.symm i,
        (hI _).1 (((hI i).2 i.2).trans (isConjRoot_of_algEquiv _ σ.symm))⟩
      left_inv := fun i => Subtype.ext (σ.symm_apply_apply i)
      right_inv := fun i => Subtype.ext (σ.apply_symm_apply i) }
  have heσ (σ : Ω ≃ₐ[F] Ω) (i : I) : σ (e i) = e (act σ i) := by
    simp only [he, map_inv₀, map_sub, AlgEquiv.commutes]
    rfl
  -- linear combinations
  let L : (I → ZMod p) →+ Ω :=
    { toFun := fun c => ∑ i, c i • e i
      map_zero' := by simp
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
  let S : (I → ZMod p) →+ ZMod p :=
    { toFun := fun c => ∑ i, c i
      map_zero' := by simp
      map_add' := fun c d => by simp [Finset.sum_add_distrib] }
  have hLσ (σ : Ω ≃ₐ[F] Ω) (c : I → ZMod p) : σ (L c) = L (c ∘ (act σ).symm) := by
    have h1 (a : ZMod p) (x : Ω) : σ (a • x) = a • σ x := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      exact RingHom.congr_fun
        (Subsingleton.elim ((σ : Ω →+* Ω).comp (algebraMap (ZMod p) Ω)) (algebraMap (ZMod p) Ω)) a
    change σ (∑ i, c i • e i) = ∑ i, c ((act σ).symm i) • e i
    rw [map_sum, ← Equiv.sum_comp (act σ) fun i => c ((act σ).symm i) • e i]
    exact Finset.sum_congr rfl fun i _ => by rw [h1, heσ, Equiv.symm_apply_apply]
  have hSσ (σ : Ω ≃ₐ[F] Ω) (c : I → ZMod p) : S (c ∘ (act σ).symm) = S c :=
    Equiv.sum_comp (act σ).symm c
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun c hc => funext fun i => ?_
    exact Fintype.linearIndependent_iff.1 hind c hc i
  -- the group `V` and the polynomial `P`
  let V : AddSubgroup Ω := S.ker.map L
  have hV (x : Ω) : x ∈ V ↔ ∃ c, S c = 0 ∧ L c = x := Iff.rfl
  have : Finite V := ((Set.toFinite (S.ker : Set (I → ZMod p))).image L).to_subtype
  have : Fintype V := Fintype.ofFinite V
  let P : Ω[X] := ∏ v : V, (X - C (v : Ω))
  have hP : IsAdditive P := isAdditive_prod_X_sub_C V
  have hPadd (x x' : Ω) : P.eval (x + x') = P.eval x + P.eval x' :=
    hP.eval₂_add (RingHom.id Ω) x x'
  have hP0 (x : Ω) : P.eval x = 0 ↔ x ∈ V := by
    rw [eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨v, -, hv⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hv
      exact hv ▸ v.2
    · exact fun hx => ⟨⟨x, hx⟩, Finset.mem_univ _, by simp⟩
  -- the value of `P` at the elements `e i`
  let i₀ : I := ⟨y, (hI y).1 IsConjRoot.refl⟩
  let b₀ := P.eval (e i₀)
  have hsingle (i : I) : L (Pi.single i 1) = e i := by
    change ∑ j, (Pi.single i 1 : I → ZMod p) j • e j = e i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, one_smul]
  have hSsingle (i : I) : S (Pi.single i 1) = 1 := Finset.sum_pi_single' i 1 _ |>.trans (by simp)
  have hPe (i : I) : P.eval (e i) = b₀ := by
    have h1 : e i - e i₀ ∈ V := (hV _).2 ⟨Pi.single i 1 - Pi.single i₀ 1, by
      rw [map_sub, hSsingle, hSsingle, sub_self], by rw [map_sub, hsingle, hsingle]⟩
    rw [show e i = (e i - e i₀) + e i₀ by ring, hPadd, (hP0 _).2 h1, zero_add]
  -- the automorphisms fix `P` and `b₀`
  have hPσ (σ : Ω ≃ₐ[F] Ω) : P.map (σ : Ω →+* Ω) = P := by
    have h1 (v : V) : σ v ∈ V := by
      obtain ⟨c, hc, hcv⟩ := (hV _).1 v.2
      exact (hV _).2 ⟨_, (hSσ σ c).trans hc, by rw [← hLσ, hcv]⟩
    rw [Polynomial.map_prod]
    refine Fintype.prod_bijective (fun v : V => (⟨σ v, h1 v⟩ : V))
      (Finite.injective_iff_bijective.1 fun v w h => Subtype.ext (σ.injective
        (Subtype.ext_iff.1 h))) _ _ fun v => ?_
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  have hb₀σ (σ : Ω ≃ₐ[F] Ω) : σ b₀ = b₀ := by
    have h1 := eval₂_at_apply (p := P) (σ : Ω →+* Ω) (e i₀)
    rw [← eval_map, hPσ] at h1
    change P.eval (σ (e i₀)) = σ b₀ at h1
    rw [← h1, heσ, hPe]
  have hcoeffσ (σ : Ω ≃ₐ[F] Ω) (k : ℕ) : σ (P.coeff k) = P.coeff k := by
    have h1 := coeff_map (p := P) (σ : Ω →+* Ω) k
    rw [hPσ] at h1
    exact h1.symm
  -- some powers of the coefficients lie in `F`
  obtain ⟨n, hn⟩ := hP.exists_eval_eq_sum (p := p)
  obtain ⟨M, hM⟩ := exists_forall_pow_mem_range (F := F) (p := p)
    (S := insert b₀ (Set.range fun i : Fin n => P.coeff (p ^ (i : ℕ)))) (Set.toFinite _) (by
      rintro x (rfl | ⟨i, rfl⟩) σ
      · exact hb₀σ σ
      · exact hcoeffσ σ _)
  choose c hc using fun i : Fin n => hM _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := hM _ (Set.mem_insert _ _)
  have hinj : Function.Injective fun x : Ω => x ^ p ^ M := iterateFrobenius_inj Ω p M
  have hpow (w : Ω) : ∑ i, algebraMap F Ω (c i) * (w ^ p ^ M) ^ p ^ (i : ℕ) = P.eval w ^ p ^ M := by
    rw [hn, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hc, mul_pow, ← pow_mul, ← pow_mul, mul_comm (p ^ M)]
  refine ⟨n, c, b, fun σ => ?_⟩
  constructor
  · -- a fixed solution gives an orbit whose length is prime to `p`
    rintro ⟨w', hw', h⟩
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w' (pow_pos hp.pos M)
    have hw : σ w = w := hinj ((map_pow σ w _).symm.trans hw')
    rw [hpow, hb] at h
    have hPw : P.eval w = b₀ := hinj h
    have h1 : w - e i₀ ∈ V := by
      rw [← hP0, sub_eq_add_neg, hPadd, hPw]
      have h2 := hPadd (e i₀) (-e i₀)
      rw [add_neg_cancel, (hP0 0).2 V.zero_mem] at h2
      exact h2.symm
    obtain ⟨d, hd, hdw⟩ := (hV _).1 h1
    -- `w` is a linear combination with the sum of coefficients `1`
    set a : I → ZMod p := d + Pi.single i₀ 1 with ha
    have haw : L a = w := by rw [ha, map_add, hdw, hsingle, sub_add_cancel]
    have haS : S a = 1 := by rw [ha, map_add, hd, hSsingle, zero_add]
    have haσ : a ∘ (act σ).symm = a := hLinj (by rw [← hLσ, haw, hw])
    by_contra! hcon
    have h2 : S a = 0 := sum_eq_zero_of_forall_dvd p (act σ).injective (c := a)
      (fun i => by rw [← congrFun haσ (act σ i), Function.comp_apply, Equiv.symm_apply_apply])
      fun i m him => by
        by_contra hm
        refine hcon i m ((hI i).2 i.2) hm ?_
        have h3 (j : ℕ) : (((act σ)^[j] i : I) : Ω) = σ^[j] i := by
          induction j with
          | zero => rfl
          | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
        rw [← h3, him]
    rw [haS] at h2
    exact one_ne_zero h2
  · -- the mean over an orbit whose length is prime to `p`
    rintro ⟨z, m, hz, hm, hσz⟩
    let i : I := ⟨z, (hI z).1 hz⟩
    have h1 (j : ℕ) : ∃ k : I, σ^[j] (e i) = e k := by
      induction j with
      | zero => exact ⟨i, rfl⟩
      | succ j ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨act σ k, by rw [Function.iterate_succ_apply', hk, heσ]⟩
    have h2 : σ^[m] (e i) = e i := by
      have h3 (j : ℕ) : σ^[j] (e i) = (algebraMap F Ω u - σ^[j] z)⁻¹ := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_inv₀, map_sub,
            AlgEquiv.commutes]
      rw [h3, hσz]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : Ω) * m = 1 := by
      obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
        ((hp.coprime_iff_not_dvd.2 hm).symm) hp.one_lt
      exact ⟨k, by
        rw [← Nat.cast_mul, mul_comm, CharP.natCast_eq_natCast_mod Ω p, hk, Nat.cast_one]⟩
    have hP00 : P.eval 0 = 0 := (hP0 0).2 V.zero_mem
    let Phom : Ω →+ Ω := { toFun := fun x => P.eval x, map_zero' := hP00, map_add' := hPadd }
    let w : Ω := k • ∑ j ∈ Finset.range m, σ^[j] (e i)
    have hw : σ w = w := by
      have h3 := Finset.sum_range_succ' (fun j => σ^[j] (e i)) m
      rw [Finset.sum_range_succ, h2, Function.iterate_zero, id_eq, add_right_cancel_iff] at h3
      simp only [w, map_nsmul, map_sum]
      rw [h3]
      exact congrArg _ (Finset.sum_congr rfl fun j _ =>
        (Function.iterate_succ_apply' σ j (e i)).symm)
    have hPw : P.eval w = b₀ := by
      change Phom w = b₀
      simp only [w, map_nsmul, map_sum]
      have h3 (j : ℕ) : Phom (σ^[j] (e i)) = b₀ := by
        obtain ⟨l, hl⟩ := h1 j
        rw [hl]
        exact hPe l
      simp only [h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, hk, one_mul]
    exact ⟨w ^ p ^ M, by rw [map_pow, hw], by rw [hpow, hPw, hb]⟩

end P0087
