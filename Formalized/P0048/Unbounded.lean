module

public import Formalized.Common.Forking
public import Formalized.P0048.Defs
public import Formalized.P0048.UnboundedPoint
public import Mathlib.ModelTheory.Algebra.Ring.Basic
import Formalized.Common.ACFStable
import Formalized.Common.NTP2Models
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.PrimitiveElement

/-!
# P0048: a pseudo real closed field whose theory is NTP₂ is bounded

This is one half of a theorem of S. Montenegro, *Pseudo real closed fields, pseudo p-adically closed
fields and NTP₂*, Ann. Pure Appl. Logic 168 (2017), arXiv:1411.7654, Theorem 4.23: the theory of a
pseudo real closed field of characteristic zero is NTP₂ if and only if the field is bounded.
A. Chernikov, I. Kaplan and P. Simon, *Groups and fields with NTP₂*, Proc. Amer. Math. Soc. 143
(2015), arXiv:1212.6213, derive this half in the remark after their Conjecture 5.1 from a theorem of
Z. Chatzidakis (*Independence in (unbounded) PAC fields, and imaginaries*, notes, 2008, Section
3.5): the theory of an unbounded pseudo-algebraically closed field is not NTP₂. Theorem 4.19 in the
paper of Montenegro contains a proof of the theorem of Chatzidakis.

**The proof.** Suppose that the pseudo real closed field `K` has infinitely many Galois extensions
of one degree.

1. By adding a square root of `-1` we find infinitely many Galois extensions `L₀, L₁, …` of one
   degree `n` that contain such a root (`P0048.exists_infinite_of_infinite`). Let `q j` be the
   minimal polynomial of a generator of `L j`.
2. The formula `φ(t; c, a)` says that the algebras `K[X]/(p - c)` and `K[X]/(q)` are isomorphic.
   Here `p` is the monic polynomial of degree `n` with the coefficients `t`, and `q` is the one with
   the coefficients `a` (`P0048.exists_formula_areInverse`).
3. In the array for the tree property of the second kind the parameter in the row `c` and the column
   `j` consists of the number `c` and the coefficients of `q j`. Two formulas in one row have no
   common solution: if `K[X]/(p - c)` is isomorphic to `L j` and to `L j'`, then `j = j'`, because
   different Galois extensions in one algebraic closure are not isomorphic.
4. For every choice of one column in each row, finitely many of the formulas have a common solution
   by `P0048.exists_relations_of_isPRC`. The polynomials `q j` have no zeros in real closed fields,
   because the fields `L j` contain a square root of `-1`.

The idea to twist a generic extension by the given ones is that of the proof of Theorem 4.19 in the
paper of Montenegro. The differences are as follows. That paper works in the field `K(√-1)`, which
is pseudo-algebraically closed, and with extensions whose Galois group is one fixed simple group,
and it uses a theorem on extensions of fields of rational functions with alternating groups as
Galois groups. Here we work in `K` itself, with extensions of one degree and with the symmetric
groups of generic polynomials.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field IntermediateField Polynomial

universe u

namespace P0048

/-! ### The formula -/

section Formula

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The relation between the coefficients `t` of a polynomial `p` of degree `n`, a parameter
`y = (c, a)`, where `a` consists of the coefficients of a polynomial `q` of degree `n`, and the
coefficients `u` and `v` of two polynomials of degree less than `n`: the polynomials `u` and `v`
give inverse isomorphisms between the algebras `A[X]/(p - c)` and `A[X]/(q)`. -/
def AreInverse (t : Fin n → A) (y : Fin (n + 1) → A) (u v : Fin n → A) : Prop :=
  monicPoly (fun k : Fin n => y k.succ) ∣ (monicPoly t - C (y 0)).comp (lowPoly u) ∧
    monicPoly (fun k : Fin n => y k.succ) ∣ (lowPoly v).comp (lowPoly u) - X

/-- A polynomial is mapped to zero if and only if all its coefficients are mapped to zero. -/
theorem map_eq_zero_iff_forall_coeffs {B : Type*} [CommRing B] (f : A →+* B) (p : A[X]) :
    p.map f = 0 ↔ ∀ a ∈ p.coeffs, f a = 0 := by
  constructor
  · intro h a ha
    obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.1 ha
    rw [← coeff_map, h, coeff_zero]
  · intro h
    ext k
    rw [coeff_map, coeff_zero]
    by_cases hk : p.coeff k = 0
    · rw [hk, map_zero]
    · exact h _ (coeff_mem_coeffs hk)

variable (n) in
/-- There is a formula `φ(t; y)` in the language of rings that says: for some `u` and `v` the
relation `P0048.AreInverse` holds. -/
theorem exists_formula_areInverse : ∃ φ : Language.ring.Formula (Fin n ⊕ Fin (n + 1)),
    ∀ (R : Type u) [CommRing R] [CompatibleRing R] (t : Fin n → R) (y : Fin (n + 1) → R),
      φ.Realize (Sum.elim t y) ↔ ∃ u v : Fin n → R, AreInverse t y u v := by
  classical
  -- the polynomials whose coefficients are variables
  let B := MvPolynomial ((Fin n ⊕ Fin (n + 1)) ⊕ (Fin n ⊕ Fin n)) ℤ
  let t (k : Fin n) : B := .X (.inl (.inl k))
  let y (k : Fin (n + 1)) : B := .X (.inl (.inr k))
  let u (k : Fin n) : B := .X (.inr (.inl k))
  let v (k : Fin n) : B := .X (.inr (.inr k))
  let q : B[X] := monicPoly fun k : Fin n => y k.succ
  let p₁ : B[X] := ((monicPoly t - C (y 0)).comp (lowPoly u)) %ₘ q
  let p₂ : B[X] := ((lowPoly v).comp (lowPoly u) - X) %ₘ q
  let S : Finset B := p₁.coeffs ∪ p₂.coeffs
  refine ⟨(Formula.iInf fun P : S => aevalEqZero P.1).iExs (Fin n ⊕ Fin n),
    fun R _ _ t' y' => ?_⟩
  have key (u' v' : Fin n → R) : (∀ P : S, (aevalEqZero P.1).Realize
      (Sum.elim (Sum.elim t' y') (Sum.elim u' v'))) ↔ AreInverse t' y' u' v' := by
    let w := Sum.elim (Sum.elim t' y') (Sum.elim u' v')
    let f : B →+* R := (MvPolynomial.aeval w : B →ₐ[ℤ] R)
    have ht : (fun k => f (t k)) = t' := funext fun k => MvPolynomial.aeval_X _ _
    have hy (k) : f (y k) = y' k := MvPolynomial.aeval_X _ _
    have hu : (fun k => f (u k)) = u' := funext fun k => MvPolynomial.aeval_X _ _
    have hv : (fun k => f (v k)) = v' := funext fun k => MvPolynomial.aeval_X _ _
    have hq : q.map f = monicPoly fun k : Fin n => y' k.succ := by
      rw [map_monicPoly]
      exact congrArg monicPoly (funext fun k => hy _)
    have h₁ : p₁.map f = ((monicPoly t' - C (y' 0)).comp (lowPoly u')) %ₘ
        monicPoly fun k : Fin n => y' k.succ := by
      rw [map_modByMonic _ (monic_monicPoly _), hq, Polynomial.map_comp, Polynomial.map_sub,
        map_monicPoly, ht, map_C, hy, map_lowPoly, hu]
    have h₂ : p₂.map f = ((lowPoly v').comp (lowPoly u') - X) %ₘ
        monicPoly fun k : Fin n => y' k.succ := by
      rw [map_modByMonic _ (monic_monicPoly _), hq, Polynomial.map_sub, Polynomial.map_comp,
        map_lowPoly, hv, map_lowPoly, hu, map_X]
    rw [AreInverse, ← modByMonic_eq_zero_iff_dvd (monic_monicPoly _),
      ← modByMonic_eq_zero_iff_dvd (monic_monicPoly _), ← h₁, ← h₂, map_eq_zero_iff_forall_coeffs,
      map_eq_zero_iff_forall_coeffs]
    simp only [realize_aevalEqZero, Subtype.forall, S, Finset.mem_union]
    exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
      fun h a ha => ha.elim (h.1 a) (h.2 a)⟩
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun k => w (.inl k), fun k => w (.inr k), (key _ _).1 ?_⟩
    have : Sum.elim (fun k => w (.inl k)) (fun k => w (.inr k)) = w := Sum.elim_comp_inl_inr w
    rw [this]
    exact Formula.realize_iInf.1 hw
  · rintro ⟨u', v', h⟩
    exact ⟨Sum.elim u' v', Formula.realize_iInf.2 ((key _ _).2 h)⟩

end Formula

/-! ### Galois extensions inside an algebraically closed field -/

section Galois

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]

/-- Let `θ` and `θ'` have the same minimal polynomial over `K`. If `θ` generates a normal extension,
then `θ'` generates the same extension. -/
theorem adjoin_eq_of_minpoly_eq {θ θ' : Ω} (h : minpoly K θ = minpoly K θ')
    {L : IntermediateField K Ω} [Normal K L] (hL : K⟮θ⟯ = L) : K⟮θ'⟯ = L := by
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := K) (x := θ') (y := θ)
    (Algebra.IsAlgebraic.isAlgebraic θ) (by rw [h]; exact minpoly.aeval K θ')
  have h₁ : L.map (σ : Ω →ₐ[K] Ω) = L := normal_iff_forall_map_eq.1 ‹_› _
  rw [← hL, adjoin_map, Set.image_singleton] at h₁
  rw [← hL, ← h₁]
  exact congrArg (fun z => K⟮z⟯) hσ.symm

/-- Suppose that the algebras `K[X]/(p)` and `K[X]/(q)` are isomorphic, where `p` is monic and `q`
is the minimal polynomial of `α`, of the same degree. Then the field that `α` generates is generated
by an element with the minimal polynomial `p`. -/
theorem exists_minpoly_eq {α : Ω} {p u v : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = (minpoly K α).natDegree) (h₁ : minpoly K α ∣ p.comp u)
    (h₂ : minpoly K α ∣ v.comp u - X) : ∃ θ : Ω, K⟮θ⟯ = K⟮α⟯ ∧ minpoly K θ = p := by
  have hα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let θ := aeval α u
  have hpθ : aeval θ p = 0 := by
    obtain ⟨r, hr⟩ := h₁
    have := congrArg (aeval α) hr
    rwa [map_mul, minpoly.aeval, zero_mul, aeval_comp] at this
  have hvθ : aeval θ v = α := by
    obtain ⟨r, hr⟩ := h₂
    have := congrArg (aeval α) hr
    rw [map_mul, minpoly.aeval, zero_mul, map_sub, aeval_comp, aeval_X] at this
    exact sub_eq_zero.1 this
  have hmem (y : Ω) (r : K[X]) : aeval y r ∈ K⟮y⟯ := by
    have h : aeval y r = aeval (AdjoinSimple.gen K y) r :=
      IntermediateField.aeval_coe K⟮y⟯ (AdjoinSimple.gen K y) r
    exact h ▸ (aeval (AdjoinSimple.gen K y) r).2
  have hθ : K⟮θ⟯ = K⟮α⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact hmem α u
    · have := hmem θ v
      rwa [hvθ] at this
  have hθi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  refine ⟨θ, hθ, ?_⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθi) hp (minpoly.dvd K θ hpθ) ?_).symm
  rw [hdeg, ← adjoin.finrank hα, ← hθ, adjoin.finrank hθi]

/-- Let `L` be a normal extension of `K` in `Ω` that contains a square root of `-1`, and let `α` be
a generator of `L`. Then the minimal polynomial of `α` has no zero in a real closed subfield of `Ω`
that contains `K`. -/
theorem aeval_minpoly_ne_zero {L : IntermediateField K Ω} [Normal K L] {α i : Ω} (hα : K⟮α⟯ = L)
    (hi : i ∈ L) (hi₂ : i * i = -1) (R : Subfield Ω) [IsRealClosed R]
    (hKR : ∀ a : K, algebraMap K Ω a ∈ R) {y : Ω} (hy : y ∈ R) : aeval y (minpoly K α) ≠ 0 := by
  intro h
  have hyα : minpoly K α = minpoly K y :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (Algebra.IsIntegral.isIntegral α)) h
      (minpoly.monic (Algebra.IsIntegral.isIntegral α)))
  have hL : K⟮y⟯ = L := adjoin_eq_of_minpoly_eq hyα hα
  have hle : K⟮y⟯ ≤ R.toIntermediateField hKR := adjoin_simple_le_iff.2 hy
  exact mul_self_ne_neg_one R (hle (hL ▸ hi)) hi₂

end Galois

/-! ### Extensions that contain a square root of `-1` -/

section Reduction

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω] [CharZero K]

/-- If `K` has infinitely many Galois extensions of one degree, then it has infinitely many Galois
extensions of one degree that contain a square root `i` of `-1`. -/
theorem exists_infinite_of_infinite {m : ℕ} (h : {E : IntermediateField K Ω |
    FiniteDimensional K E ∧ IsGalois K E ∧ Module.finrank K E = m}.Infinite) {i : Ω}
    (hi : i * i = -1) : ∃ n, {E : IntermediateField K Ω |
      FiniteDimensional K E ∧ IsGalois K E ∧ Module.finrank K E = n ∧ i ∈ E}.Infinite := by
  have hint : IsIntegral K i := Algebra.IsIntegral.isIntegral i
  have hfd : FiniteDimensional K K⟮i⟯ := adjoin.finiteDimensional hint
  have hnormal : Normal K K⟮i⟯ := by
    refine normal_iff_forall_map_le.2 fun σ => ?_
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    have h₁ : σ i * σ i = i * i := by rw [← map_mul, hi, map_neg, map_one]
    rcases mul_self_eq_mul_self_iff.1 h₁ with h₂ | h₂
    · rw [h₂]
      exact mem_adjoin_simple_self K i
    · rw [h₂]
      exact neg_mem (mem_adjoin_simple_self K i)
  have hgal : IsGalois K K⟮i⟯ := ⟨⟩
  by_contra! hno
  refine h (Set.Finite.of_finite_fibers (fun E => E ⊔ K⟮i⟯) ?_ ?_)
  · -- the fields `E ⊔ K⟮i⟯` have bounded degree
    refine ((Set.finite_Iic (m * Module.finrank K K⟮i⟯)).biUnion fun n _ => hno n).subset ?_
    rintro _ ⟨E, ⟨h₁, h₂, h₃⟩, rfl⟩
    have h₄ : FiniteDimensional K ↥(E ⊔ K⟮i⟯) := inferInstance
    have h₅ : IsGalois K ↥(E ⊔ K⟮i⟯) := inferInstance
    refine Set.mem_biUnion (x := Module.finrank K ↥(E ⊔ K⟮i⟯)) ?_ ⟨h₄, h₅, rfl,
      le_sup_right (a := E) (mem_adjoin_simple_self K i)⟩
    exact h₃ ▸ finrank_sup_le E K⟮i⟯
  · -- a finite Galois extension has only finitely many intermediate fields
    rintro _ ⟨E, ⟨h₁, h₂, -⟩, rfl⟩
    have : FiniteDimensional K ↥(E ⊔ K⟮i⟯) := inferInstance
    have hfin : Finite (IntermediateField K ↥(E ⊔ K⟮i⟯)) :=
      Field.finite_intermediateField_of_exists_primitive_element K _
        (Field.exists_primitive_element K _)
    refine (Set.finite_range (lift : IntermediateField K ↥(E ⊔ K⟮i⟯) → _)).subset ?_
    rintro E' ⟨-, h⟩
    have hle : E' ≤ E ⊔ K⟮i⟯ := le_sup_left.trans_eq h
    exact ⟨restrict hle, lift_restrict hle⟩

end Reduction

/-! ### The theorem -/

/-- **A pseudo real closed field of characteristic zero whose theory is NTP₂ is bounded.** -/
theorem isBounded_of_isNTP2 {K : Type u} [Field K] [CharZero K] [CompatibleRing K] (hK : IsPRC K)
    (h : (Language.ring.completeTheory K).IsNTP2) : IsBounded K := by
  by_contra hb
  obtain ⟨m, hm⟩ := not_forall.1 hb
  let Ω := AlgebraicClosure K
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : Ω)
  obtain ⟨n, hn⟩ := exists_infinite_of_infinite (Ω := Ω) hm hi.symm
  -- a sequence of different Galois extensions of degree `n`, and generators of them
  let L (j : ℕ) : IntermediateField K Ω := (hn.natEmbedding _ j).1
  have hL : Function.Injective L := Subtype.val_injective.comp (hn.natEmbedding _).injective
  have hL₁ (j : ℕ) : FiniteDimensional K (L j) := (hn.natEmbedding _ j).2.1
  have hL₂ (j : ℕ) : IsGalois K (L j) := (hn.natEmbedding _ j).2.2.1
  have hL₃ (j : ℕ) : Module.finrank K (L j) = n := (hn.natEmbedding _ j).2.2.2.1
  have hL₄ (j : ℕ) : i ∈ L j := (hn.natEmbedding _ j).2.2.2.2
  have hn0 : n ≠ 0 := hL₃ 0 ▸ Module.finrank_pos.ne'
  have hα (j : ℕ) : ∃ α : Ω, K⟮α⟯ = L j := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K (L j)
    refine ⟨α, ?_⟩
    have := congrArg lift hα
    rwa [lift_adjoin_simple, lift_top] at this
  choose α hα using hα
  let q (j : ℕ) : K[X] := minpoly K (α j)
  have hint (j : ℕ) : IsIntegral K (α j) := Algebra.IsIntegral.isIntegral _
  have hq (j : ℕ) : (q j).Monic := minpoly.monic (hint j)
  have hqn (j : ℕ) : (q j).natDegree = n := by rw [← adjoin.finrank (hint j), hα, hL₃]
  -- the formula and the array
  obtain ⟨φ, hφ⟩ := exists_formula_areInverse.{u} n
  let b (c j : ℕ) : Fin (n + 1) → K := Fin.cons (c : K) fun k => (q j).coeff k
  have hqb (c j : ℕ) : monicPoly (fun k : Fin n => b c j k.succ) = q j := by
    simpa [b] using monicPoly_coeff (hq j) (hqn j)
  refine h _ _ φ (Formula.HasTreePropertyTwoIn.hasTreePropertyTwo (N := K) ⟨2, b, ?_, ?_⟩)
  · -- two formulas in a row are inconsistent
    rintro c J hJ ⟨t, ht⟩
    have hdeg : (C (c : K)).degree < (monicPoly t).degree := by
      refine degree_C_le.trans_lt ?_
      rw [degree_eq_natDegree (monic_monicPoly t).ne_zero, natDegree_monicPoly]
      exact_mod_cast hn0.bot_lt
    have hp : (monicPoly t - C (c : K)).Monic := (monic_monicPoly t).sub_of_left hdeg
    have hpn : (monicPoly t - C (c : K)).natDegree = n := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by
        rw [natDegree_C, natDegree_monicPoly]; exact hn0.bot_lt), natDegree_monicPoly]
    have key (j : ℕ) (hj : j ∈ J) : ∃ θ : Ω, K⟮θ⟯ = L j ∧
        minpoly K θ = monicPoly t - C (c : K) := by
      obtain ⟨u, v, h₁, h₂⟩ := (hφ K _ _).1 (ht j hj)
      rw [hqb] at h₁ h₂
      obtain ⟨θ, h₃, h₄⟩ := exists_minpoly_eq hp (hpn.trans (hqn j).symm) h₁ h₂
      exact ⟨θ, h₃.trans (hα j), h₄⟩
    obtain ⟨j, j', hne, rfl⟩ := Finset.card_eq_two.1 hJ
    obtain ⟨θ, h₁, h₂⟩ := key j (by simp)
    obtain ⟨θ', h₃, h₄⟩ := key j' (by simp)
    exact hne (hL ((adjoin_eq_of_minpoly_eq (h₂.trans h₄.symm) h₁).symm.trans h₃))
  · -- paths
    intro f m
    obtain ⟨p, u, v, hp, hpn, hrel⟩ := exists_relations_of_isPRC hK hn0
      (q := fun c : Fin (m + 1) => q (f c)) (fun c => hq _) (fun c => hqn _)
      (fun c => (minpoly.irreducible (hint _)).separable) fun R _ hKR c y hy =>
        aeval_minpoly_ne_zero (hα _) (hL₄ _) hi.symm R hKR hy
    refine ⟨fun k => p.coeff k, fun c hc => (hφ K _ _).2 ?_⟩
    let c' : Fin (m + 1) := ⟨c, hc.trans (Nat.lt_succ_self m)⟩
    obtain ⟨hu, hv, h₁, h₂⟩ := hrel c'
    refine ⟨fun k => (u c').coeff k, fun k => (v c').coeff k, ?_, ?_⟩
    · rw [hqb, monicPoly_coeff hp hpn, lowPoly_coeff hu]
      exact h₁
    · rw [hqb, lowPoly_coeff hu, lowPoly_coeff hv]
      exact h₂

end P0048
