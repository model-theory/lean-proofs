module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.Separable

/-!
# P0048: automorphisms that permute the roots of a generic polynomial

Let `Λ` be an algebraically closed field, let `Ω` be an algebraically closed subfield, and let `P`
be a monic polynomial of degree `n` over `Λ` whose coefficients are a transcendence basis of `Λ`
over `Ω`. Let `c i` be finitely many different constants from `Ω`. We consider the roots `x i 0, …,
x i (n - 1)` of the polynomials `P - c i` and call them the row number `i` (`P0048.IsRows`). Every
automorphism of `Λ` over `Ω` that fixes the coefficients of `P` permutes each row. The main theorem
is the converse: every family of permutations of the rows is given by such an automorphism
(`P0048.IsRows.exists_permute`). In other words, the splitting fields of the polynomials `P - c i`
over the field of their coefficients have the full symmetric groups as Galois groups, and they are
linearly disjoint.

**The proof.** It is enough to permute one row, the row number `l`, and to fix all other rows
(`P0048.IsRows.exists_permute_row`).

1. The roots in the row number `l` are a transcendence basis of `Λ` over `Ω`, too. So every
   permutation of them is given by an automorphism `θ` of `Λ` over `Ω`
   (`P0048.exists_ringEquiv_extend`).
2. Let `O` be the integral closure of the polynomial ring `Ω[x l]` in `Λ`. Some homomorphism `φ`
   from `O` to `Ω` is zero on the row number `l` (`P0048.exists_ringHom_of_isIntegral`). For `i ≠ l`
   it maps the elements of the row number `i` to the roots of `X ^ n - (c i - c l)`, which are
   different.
3. The homomorphisms `φ` and `φ ∘ θ⁻¹` agree on `Ω[x l]`. So for finitely many elements of `O` they
   are conjugate by an automorphism of `Λ` over `Ω(x l)` (`P0048.exists_forall_integralAct_eq`). We
   correct `θ` by this automorphism. Then `θ` does not change the values of `φ` at the elements of
   the other rows. So it fixes these elements.
-/

@[expose] public section

open Algebra Polynomial

namespace P0048

variable {Ω Λ : Type*} [Field Ω] [Field Λ] [Algebra Ω Λ] [IsAlgClosed Λ]

/-- **Extension of automorphisms.** Let `Λ` be an algebraically closed field with two transcendence
bases `v` and `w` over `Ω` that have the same index set, and let `g` be an automorphism of `Ω`. Then
some automorphism of `Λ` extends `g` and maps `v i` to `w i`. -/
theorem exists_ringEquiv_extend {ι : Type*} {v w : ι → Λ} (hv : IsTranscendenceBasis Ω v)
    (hw : IsTranscendenceBasis Ω w) (g : Ω ≃+* Ω) :
    ∃ G : Λ ≃+* Λ, (∀ a, G (algebraMap Ω Λ a) = algebraMap Ω Λ (g a)) ∧ ∀ i, G (v i) = w i := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e : adjoin Ω (Set.range v) ≃+* adjoin Ω (Set.range w) :=
    (hv.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv ι g)).trans
      hw.1.aevalEquiv.toRingEquiv
  have he (p : MvPolynomial ι Ω) : e (hv.1.aevalEquiv p) =
      hw.1.aevalEquiv (MvPolynomial.map (g : Ω →+* Ω) p) := by
    change hw.1.aevalEquiv (MvPolynomial.mapEquiv ι g (hv.1.aevalEquiv.symm _)) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have key (p : MvPolynomial ι Ω) : IsAlgClosure.equivOfEquiv Λ Λ e (MvPolynomial.aeval v p) =
      MvPolynomial.aeval w (MvPolynomial.map (g : Ω →+* Ω) p) := by
    have := IsAlgClosure.equivOfEquiv_algebraMap Λ Λ e (hv.1.aevalEquiv p)
    rw [he] at this
    simpa using this
  refine ⟨IsAlgClosure.equivOfEquiv Λ Λ e, fun a => ?_, fun i => ?_⟩
  · simpa using key (.C a)
  · simpa using key (.X i)

/-! ### Conjugate homomorphisms on an integral closure -/

section Conjugate

variable {A E F k : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Field F] [Algebra A F] [Algebra E F] [IsScalarTower A E F] [Normal E F]
  [Field k]

/-- An automorphism of `F` over `E` acts on the integral closure of `A`. -/
noncomputable def integralAct (σ : F ≃ₐ[E] F) : integralClosure A F →ₐ[A] integralClosure A F :=
  (σ.toAlgHom.restrictScalars A).mapIntegralClosure

omit [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A E] [Normal E F] in
theorem coe_integralAct (σ : F ≃ₐ[E] F) (x : integralClosure A F) :
    (integralAct σ x : F) = σ x := rfl

/-- Let `O` be the integral closure of `A` in `F`, and let `φ` and `ψ` be two homomorphisms from `O`
to a field that agree on `A`. Then the value of `ψ` at `w` is the value of `φ` at a conjugate of
`w`. -/
theorem exists_integralAct_eq {φ ψ : integralClosure A F →+* k}
    (h : ∀ a, φ (algebraMap A _ a) = ψ (algebraMap A _ a)) (w : integralClosure A F) :
    ∃ σ : F ≃ₐ[E] F, φ (integralAct σ w) = ψ w := by
  have hw : IsIntegral A (w : F) := w.2
  let p := minpoly A (w : F)
  have hpE : minpoly E (w : F) = p.map (algebraMap A E) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' E hw
  have hpF : (minpoly E (w : F)).map (algebraMap E F) = p.map (algebraMap A F) := by
    rw [hpE, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsplit : (p.map (algebraMap A F)).Splits := hpF ▸ Normal.splits inferInstance (w : F)
  have hmonic : p.Monic := minpoly.monic hw
  -- the roots of `p` are integral
  obtain ⟨s, hs⟩ : ∃ s : Multiset (integralClosure A F),
      s.map (algebraMap (integralClosure A F) F) = (p.map (algebraMap A F)).roots := by
    refine ⟨(p.map (algebraMap A F)).roots.attach.map fun x => ⟨x.1, p, hmonic, ?_⟩, ?_⟩
    · have := (mem_roots'.1 x.2).2
      rwa [IsRoot, eval_map] at this
    · rw [Multiset.map_map]
      exact Multiset.attach_map_val _
  have hprod : p.map (algebraMap A (integralClosure A F)) = (s.map fun x => X - C x).prod := by
    refine Polynomial.map_injective (algebraMap (integralClosure A F) F) Subtype.val_injective ?_
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      hsplit.eq_prod_roots_of_monic (hmonic.map _), ← hs, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => by simp)
  -- apply `φ`, and evaluate at `ψ w`
  have h₁ : ((s.map fun x => X - C (φ x)).prod).eval (ψ w) = 0 := by
    have h₂ : (p.map (algebraMap A (integralClosure A F))).map φ =
        (p.map (algebraMap A (integralClosure A F))).map ψ := by
      rw [Polynomial.map_map, Polynomial.map_map]
      exact congrArg (p.map ·) (RingHom.ext h)
    have h₃ : (p.map (algebraMap A (integralClosure A F))).eval w = 0 := by
      apply Subtype.ext
      have := minpoly.aeval A (w : F)
      rw [eval_map_algebraMap]
      have h₄ := Polynomial.aeval_algebraMap_apply F w p
      exact h₄.symm.trans this
    have h₅ := congrArg (Polynomial.map φ) hprod
    rw [h₂, Polynomial.map_multiset_prod, Multiset.map_map] at h₅
    have h₆ := congrArg (eval (ψ w)) h₅
    rw [eval_map, eval₂_at_apply, h₃, map_zero] at h₆
    rw [h₆]
    simp
  rw [eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h₁
  obtain ⟨x, hx, hx₀⟩ := h₁
  have hroot : aeval (x : F) (minpoly E (w : F)) = 0 := by
    have : (x : F) ∈ (p.map (algebraMap A F)).roots := hs ▸ Multiset.mem_map_of_mem _ hx
    have := (mem_roots'.1 this).2
    rwa [← hpF, IsRoot, eval_map_algebraMap] at this
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) hroot
  refine ⟨σ, ?_⟩
  have : integralAct σ w = x := Subtype.ext hσ
  rw [this]
  have h₇ : ψ w - φ x = 0 := by simpa using hx₀
  exact (sub_eq_zero.1 h₇).symm

/-- **Transitivity.** Let `O` be the integral closure of `A` in `F`, and let `φ` and `ψ` be two
homomorphisms from `O` to an infinite field `k` that agree on `A` and map `A` onto `k`. For finitely
many elements `r i` of `O` there is one automorphism `σ` of `F` over `E` such that the value of `ψ`
at `r i` is the value of `φ` at `σ (r i)`, for all `i`. -/
theorem exists_forall_integralAct_eq [Infinite k] {φ ψ : integralClosure A F →+* k}
    (h : ∀ a, φ (algebraMap A _ a) = ψ (algebraMap A _ a))
    (hs : ∀ b : k, ∃ a : A, φ (algebraMap A _ a) = b) {ι : Type*} [Finite ι]
    (r : ι → integralClosure A F) :
    ∃ σ : F ≃ₐ[E] F, ∀ i, φ (integralAct σ (r i)) = ψ (r i) := by
  by_contra! hno
  have := Fintype.ofFinite ι
  let c (σ : F ≃ₐ[E] F) (i : ι) : k := φ (integralAct σ (r i))
  -- there are only finitely many families of conjugates
  have hfin : (Set.range c).Finite := by
    have hi (i : ι) : (Set.range fun σ : F ≃ₐ[E] F => integralAct σ (r i)).Finite := by
      refine Set.Finite.of_finite_image (f := fun x : integralClosure A F => (x : F))
        (((minpoly E (r i : F)).rootSet_finite F).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      have hint : IsIntegral E (r i : F) := Algebra.IsIntegral.isIntegral _
      refine (mem_rootSet.2 ⟨minpoly.ne_zero hint, ?_⟩)
      change aeval (σ (r i)) _ = 0
      rw [aeval_algHom_apply σ, minpoly.aeval, map_zero]
    refine ((Set.Finite.pi fun i => hi i).image fun x i => φ (x i)).subset ?_
    rintro _ ⟨σ, rfl⟩
    exact ⟨fun i => integralAct σ (r i), fun i _ => ⟨σ, rfl⟩, rfl⟩
  have := hfin.to_subtype
  -- a linear form that separates them from the values of `ψ`
  let p (x : Set.range c) : Subspace k (ι → k) :=
    LinearMap.ker (∑ i, (x.1 i - ψ (r i)) • LinearMap.proj (R := k) (φ := fun _ : ι => k) i)
  have hp (x : Set.range c) (b : ι → k) : b ∈ p x ↔ ∑ i, (x.1 i - ψ (r i)) * b i = 0 := by
    simp [p]
  obtain ⟨b, hb⟩ : ∃ b : ι → k, ∀ x, b ∉ p x := by
    by_contra! hcov
    obtain ⟨x, hx⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p)
      (Set.eq_univ_of_forall fun b => Set.mem_iUnion.2 (hcov b))
    obtain ⟨_, σ, rfl⟩ := x
    obtain ⟨i, hi⟩ := hno σ
    classical
    have := (hp _ (Pi.single i 1)).1 (hx ▸ Submodule.mem_top)
    simp [Pi.single_apply, sub_eq_zero, c] at this
    exact hi this
  choose a ha using fun i => hs (b i)
  obtain ⟨σ, hσ⟩ := exists_integralAct_eq (E := E) h (∑ i, algebraMap A _ (a i) * r i)
  refine hb ⟨c σ, σ, rfl⟩ ((hp _ _).2 ?_)
  have hact : integralAct σ (∑ i, algebraMap A _ (a i) * r i) =
      ∑ i, algebraMap A _ (a i) * integralAct σ (r i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, AlgHom.commutes]
  rw [hact, map_sum, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hσ
  rw [← hσ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, ← h, ha]
  ring

end Conjugate

/-- **Extension of homomorphisms.** Let `O` be an integral extension of `A`, and let `k` be an
algebraically closed field. Every homomorphism from `A` onto `k` whose kernel contains the kernel of
`A → O` extends to `O`. -/
theorem exists_ringHom_of_isIntegral {A O k : Type*} [CommRing A] [CommRing O] [Algebra A O]
    [Algebra.IsIntegral A O] [Field k] [IsAlgClosed k] (φ₀ : A →+* k)
    (hφ₀ : Function.Surjective φ₀) (hker : RingHom.ker (algebraMap A O) ≤ RingHom.ker φ₀) :
    ∃ φ : O →+* k, ∀ a, φ (algebraMap A O a) = φ₀ a := by
  have : (RingHom.ker φ₀).IsMaximal := RingHom.ker_isMaximal_of_surjective φ₀ hφ₀
  obtain ⟨Q, hQ, hQA⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) _ hker
  let g : A →+* O ⧸ Q := (Ideal.Quotient.mk Q).comp (algebraMap A O)
  have hg : RingHom.ker φ₀ ≤ RingHom.ker g := fun a ha => by
    rw [← hQA] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  let f : k →+* O ⧸ Q := RingHom.liftOfSurjective φ₀ hφ₀ ⟨g, hg⟩
  have hf : f.comp φ₀ = g := RingHom.liftOfRightInverse_comp _ _ _ _
  have hint : f.IsIntegral := by
    refine RingHom.IsIntegral.tower_top φ₀ f ?_
    rw [hf]
    exact RingHom.IsIntegral.trans _ _ (fun x => Algebra.IsIntegral.isIntegral x)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  let e := RingEquiv.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f hint)
  refine ⟨(e.symm : O ⧸ Q →+* k).comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  have := RingHom.congr_fun hf a
  change e.symm (g a) = φ₀ a
  rw [← this]
  exact e.symm_apply_apply _

/-! ### The roots of a generic polynomial -/

section Generic

variable {n : ℕ} {ι : Type*} {P : Λ[X]} {c : ι → Ω} {x : ι → Fin n → Λ}

/-- For every `i` the elements `x i 0, …, x i (n - 1)` are the roots of the polynomial `P - c i`. We
call them the row number `i`. -/
def IsRows (P : Λ[X]) (c : ι → Ω) (x : ι → Fin n → Λ) : Prop :=
  ∀ i, P - C (algebraMap Ω Λ (c i)) = ∏ j, (X - C (x i j))

omit [IsAlgClosed Λ] in
/-- If an automorphism permutes one row, then it fixes the coefficients of `P`. -/
theorem IsRows.map_eq (hx : IsRows P c x) (γ : Λ ≃+* Λ) {l : ι}
    (hc : γ (algebraMap Ω Λ (c l)) = algebraMap Ω Λ (c l)) (π : Equiv.Perm (Fin n))
    (hγ : ∀ j, γ (x l j) = x l (π j)) : P.map (γ : Λ →+* Λ) = P := by
  have h := congrArg (Polynomial.map (γ : Λ →+* Λ)) (hx l)
  have h₁ : (∏ j, (X - C (x l j))).map (γ : Λ →+* Λ) = ∏ j, (X - C (x l j)) :=
    (Polynomial.map_prod ..).trans <| (Finset.prod_congr rfl fun j _ => by simp [hγ]).trans
      (Equiv.prod_comp π fun j => X - C (x l j))
  rw [h₁, ← hx l, Polynomial.map_sub, map_C, RingHom.coe_coe, hc] at h
  exact sub_left_injective h

/-- An automorphism that fixes the coefficients of a polynomial permutes its roots. -/
theorem exists_apply_eq_of_map_eq {F : Type*} [Field F] {p : F[X]} {y : Fin n → F}
    (hp : p = ∏ j, (X - C (y j))) {γ : F ≃+* F} (hγ : p.map (γ : F →+* F) = p) (j : Fin n) :
    ∃ j', γ (y j) = y j' := by
  have h₁ : p.eval (y j) = 0 := by
    rw [hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have h₂ : p.eval (γ (y j)) = 0 := by
    conv_lhs => rw [← hγ]
    rw [eval_map, ← RingHom.coe_coe γ, eval₂_at_apply, h₁, map_zero]
  rw [hp, eval_prod, Finset.prod_eq_zero_iff] at h₂
  obtain ⟨j', -, hj'⟩ := h₂
  exact ⟨j', by simpa [sub_eq_zero] using hj'⟩

/-- If the roots are different, then this is a permutation of the index set. -/
theorem exists_perm_of_map_eq {F : Type*} [Field F] {p : F[X]} {y : Fin n → F}
    (hp : p = ∏ j, (X - C (y j))) (hy : Function.Injective y) {γ : F ≃+* F}
    (hγ : p.map (γ : F →+* F) = p) : ∃ π : Equiv.Perm (Fin n), ∀ j, γ (y j) = y (π j) := by
  choose π hπ using exists_apply_eq_of_map_eq hp hγ
  refine ⟨.ofBijective π (Finite.injective_iff_bijective.1 fun i j hij => hy (γ.injective ?_)), hπ⟩
  rw [hπ, hπ, hij]

omit [IsAlgClosed Λ] in
/-- An automorphism that fixes the coefficients of `P` and the constant `c i` fixes the coefficients
of `P - c i`. -/
theorem map_sub_eq {γ : Λ ≃+* Λ} {a : Λ} (hc : γ a = a) (hγ : P.map (γ : Λ →+* Λ) = P) :
    (P - C a).map (γ : Λ →+* Λ) = P - C a := by
  rw [Polynomial.map_sub, hγ, map_C, RingHom.coe_coe, hc]

omit [IsAlgClosed Λ] in
/-- Let `v` be a transcendence basis with `n` elements, and let `w` be a family of `n` elements such
that all `v j` are polynomials in the `w j`. Then `w` is a transcendence basis, too. -/
theorem isTranscendenceBasis_of_forall_mem_adjoin {v w : Fin n → Λ}
    (hv : IsTranscendenceBasis Ω v) (h : ∀ j, v j ∈ adjoin Ω (Set.range w)) :
    IsTranscendenceBasis Ω w := by
  have hle : adjoin Ω (Set.range v) ≤ adjoin Ω (Set.range w) :=
    adjoin_le (Set.range_subset_iff.2 h)
  have halg : Algebra.IsAlgebraic (adjoin Ω (Set.range w)) Λ := ⟨fun z => by
    have := hv.isAlgebraic
    obtain ⟨p, hp, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := adjoin Ω (Set.range v)) z
    refine ⟨p.map (Subalgebra.inclusion hle).toRingHom,
      (Polynomial.map_ne_zero_iff (Subalgebra.inclusion_injective hle)).2 hp, ?_⟩
    rw [aeval_def, eval₂_map]
    exact hpz⟩
  refine Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite Ω w ?_
  rw [← hv.lift_cardinalMk_eq_trdeg]

omit [IsAlgClosed Λ] in
/-- If the coefficients of `P` are a transcendence basis of `Λ` over `Ω`, then each row is one,
too. -/
theorem IsRows.isTranscendenceBasis (hx : IsRows P c x)
    (hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k) (l : ι) :
    IsTranscendenceBasis Ω (x l) := by
  let A := adjoin Ω (Set.range (x l))
  let Y : A[X] := ∏ j, (X - C ⟨x l j, subset_adjoin ⟨j, rfl⟩⟩)
  have hY : Y.map (algebraMap A Λ) = ∏ j, (X - C (x l j)) := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp
  have hcoeff (k : ℕ) : P.coeff k ∈ A := by
    have h : P = (Y + C (algebraMap Ω A (c l))).map (algebraMap A Λ) := by
      rw [Polynomial.map_add, hY, ← hx l, map_C, ← IsScalarTower.algebraMap_apply]
      ring
    rw [h, coeff_map]
    exact Subtype.property _
  exact isTranscendenceBasis_of_forall_mem_adjoin hP fun k => hcoeff k

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **Permutations of one row.** Let `Ω` be algebraically closed, let the coefficients of the monic
polynomial `P` of degree `n` be a transcendence basis of `Λ` over `Ω`, and let the constants `c i`
be different. Then every permutation of one row is given by an automorphism of `Λ` over `Ω` that
fixes all elements of the other rows. -/
theorem IsRows.exists_permute_row [IsAlgClosed Ω] [Finite ι] (hn : (n : Ω) ≠ 0)
    (hx : IsRows P c x) (hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k)
    (hc : Function.Injective c) (l : ι) (π : Equiv.Perm (Fin n)) :
    ∃ δ : Λ ≃ₐ[Ω] Λ, (∀ j, δ (x l j) = x l (π j)) ∧ ∀ i, i ≠ l → ∀ j, δ (x i j) = x i j := by
  have hy := hx.isTranscendenceBasis hP l
  have hfix (γ : Λ ≃ₐ[Ω] Λ) (i : ι) : γ.toRingEquiv (algebraMap Ω Λ (c i)) =
    algebraMap Ω Λ (c i) := γ.commutes _
  let A := adjoin Ω (Set.range (x l))
  let E := IntermediateField.adjoin Ω (Set.range (x l))
  have : IsIntegrallyClosed A := .of_equiv hy.1.aevalEquiv.toRingEquiv
  have : Algebra.IsAlgebraic A Λ := hy.isAlgebraic
  have : Algebra.IsAlgebraic E Λ :=
    Algebra.IsAlgebraic.extendScalars (R := A) (FaithfulSMul.algebraMap_injective A E)
  have : IsAlgClosure E Λ := ⟨inferInstance, inferInstance⟩
  let O := integralClosure A Λ
  let y (j : Fin n) : A := ⟨x l j, subset_adjoin ⟨j, rfl⟩⟩
  -- the homomorphism to `Ω` that maps the row number `l` to zero
  let φ₀ : A →ₐ[Ω] Ω := (MvPolynomial.aeval fun _ => 0).comp hy.1.aevalEquiv.symm.toAlgHom
  have hφ₀ (j : Fin n) : φ₀ (y j) = 0 := by
    have : hy.1.aevalEquiv (.X j) = y j := Subtype.ext (by simp [y])
    change MvPolynomial.aeval _ (hy.1.aevalEquiv.symm (y j)) = 0
    rw [← this, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
  have hsurj : Function.Surjective φ₀ := fun a => ⟨algebraMap Ω A a, φ₀.commutes a⟩
  obtain ⟨φ, hφ⟩ := exists_ringHom_of_isIntegral (O := O) (φ₀ : A →+* Ω) hsurj (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective A O)]
    exact bot_le)
  have hφy (j : Fin n) : φ (algebraMap A O (y j)) = 0 := (hφ _).trans (hφ₀ j)
  have hφΩ (a : Ω) : φ (algebraMap A O (algebraMap Ω A a)) = a := (hφ _).trans (φ₀.commutes a)
  -- the elements `x i j` are integral over `A`
  let R (i : ι) : A[X] := ∏ j, (X - C (y j)) + C (algebraMap Ω A (c l - c i))
  have hR (i : ι) : (R i).map (algebraMap A Λ) = ∏ j, (X - C (x i j)) := by
    have h₁ : (∏ j, (X - C (y j))).map (algebraMap A Λ) = ∏ j, (X - C (x l j)) := by
      rw [Polynomial.map_prod]
      exact Finset.prod_congr rfl fun j _ => by simp [y]
    rw [Polynomial.map_add, h₁, ← hx l, ← hx i, map_C, ← IsScalarTower.algebraMap_apply, map_sub,
      C_sub]
    ring
  have hint (i : ι) (j : Fin n) : IsIntegral A (x i j) := by
    refine ⟨R i, ?_, ?_⟩
    · refine (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).add_of_left ?_
      refine degree_C_le.trans_lt ?_
      rw [degree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
      have : 0 < n := j.pos
      simpa using this
    · rw [← eval_map, hR i, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  let r (i : ι) (j : Fin n) : O := ⟨x i j, hint i j⟩
  -- the values of `φ` at the elements of another row are different
  have hinj (i : ι) (hi : i ≠ l) : Function.Injective fun j => φ (r i j) := by
    have h₁ : (R i).map (algebraMap A O) = ∏ j, (X - C (r i j)) := by
      refine Polynomial.map_injective (algebraMap O Λ) Subtype.val_injective ?_
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hR i, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun j _ => by simp; rfl
    have h₂ : ∏ j, (X - C (φ (r i j))) = X ^ n - C (c i - c l) := by
      have h₃ := congrArg (Polynomial.map φ) h₁
      rw [Polynomial.map_prod] at h₃
      have h₄ : ∏ j, (X - C (φ (r i j))) = ∏ j, (X - C (r i j)).map φ :=
        Finset.prod_congr rfl fun j _ => by rw [Polynomial.map_sub, map_X, map_C]
      rw [h₄, ← h₃, Polynomial.map_map, Polynomial.map_add, Polynomial.map_prod, map_C,
        RingHom.comp_apply, hφΩ]
      have h₅ : ∏ j : Fin n, (X - C (y j)).map (φ.comp (algebraMap A O)) = X ^ n := by
        have h₆ (j : Fin n) : (X - C (y j)).map (φ.comp (algebraMap A O)) = (X : Ω[X]) := by
          rw [Polynomial.map_sub, map_X, map_C, RingHom.comp_apply, hφy, C_0, sub_zero]
        rw [Finset.prod_congr rfl fun j _ => h₆ j]
        simp
      rw [h₅, ← neg_sub (c i), C_neg, ← sub_eq_add_neg]
    refine separable_prod_X_sub_C_iff.1 (h₂ ▸ separable_X_pow_sub_C _ hn ?_)
    exact sub_ne_zero.2 (hc.ne hi)
  -- an automorphism `θ` with the given permutation of the row number `l`
  obtain ⟨θ', hθ'Ω, hθ'⟩ := exists_ringEquiv_extend hy (hy.comp_equiv π) (.refl Ω)
  let θ : Λ ≃ₐ[Ω] Λ := .ofCommutes θ' hθ'Ω
  have hθ (j : Fin n) : θ (x l j) = x l (π j) := hθ' j
  have hθs (j : Fin n) : θ.symm (x l j) = x l (π.symm j) := by
    rw [AlgEquiv.symm_apply_eq, hθ, Equiv.apply_symm_apply]
  choose τ hτ using fun i j => exists_apply_eq_of_map_eq (hx i)
    (map_sub_eq (hfix θ i) (hx.map_eq _ (hfix θ l) π hθ)) j
  -- the homomorphism `ψ = φ ∘ θ⁻¹` agrees with `φ` on `A`
  have hsA (j : Fin n) : hy.1.aevalEquiv.symm (y j) = .X j := by
    rw [AlgEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [y])
  let θA : A →ₐ[Ω] A := (MvPolynomial.aeval fun j => y (π.symm j)).comp
    hy.1.aevalEquiv.symm.toAlgHom
  have hθAy (j : Fin n) : θA (y j) = y (π.symm j) := by
    change MvPolynomial.aeval _ (hy.1.aevalEquiv.symm (y j)) = _
    rw [hsA, MvPolynomial.aeval_X]
  have hθA (a : A) : ((θA a : A) : Λ) = θ.symm a := by
    refine AlgHom.congr_fun (φ₁ := A.val.comp θA) (φ₂ := θ.symm.toAlgHom.comp A.val)
      (AlgHom.adjoin_ext ?_) a
    rintro _ ⟨j, rfl⟩
    exact (congrArg Subtype.val (hθAy j)).trans (hθs j).symm
  have hφθ (a : A) : φ₀ (θA a) = φ₀ a := by
    refine AlgHom.congr_fun (φ₁ := φ₀.comp θA) (φ₂ := φ₀) (AlgHom.adjoin_ext ?_) a
    rintro _ ⟨j, rfl⟩
    exact ((congrArg φ₀ (hθAy j)).trans (hφ₀ _)).trans (hφ₀ j).symm
  let T : O →+* O := ((θ.symm : Λ →+* Λ).comp (algebraMap O Λ)).codRestrict O fun z =>
    IsIntegral.map_of_comp_eq (θA : A →+* A) (θ.symm : Λ →+* Λ)
      (RingHom.ext fun a => hθA a) z.2
  have hagree (a : A) : φ (algebraMap A O a) = (φ.comp T) (algebraMap A O a) := by
    have : T (algebraMap A O a) = algebraMap A O (θA a) := Subtype.ext (hθA a).symm
    rw [RingHom.comp_apply, this, hφ, hφ]
    exact (hφθ a).symm
  -- correct `θ` by an automorphism over `E`
  obtain ⟨σ, hσ⟩ := exists_forall_integralAct_eq (E := E) hagree
    (fun a => ⟨algebraMap Ω A a, hφΩ a⟩) fun q : ι × Fin n => r q.1 (τ q.1 q.2)
  have hσE (j : Fin n) : σ (x l j) = x l j :=
    σ.commutes ⟨x l j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  let δ : Λ ≃ₐ[Ω] Λ := θ.trans (σ.restrictScalars Ω)
  have hδ (j : Fin n) : δ (x l j) = x l (π j) := (congrArg σ (hθ j)).trans (hσE _)
  refine ⟨δ, hδ, fun i hi j => ?_⟩
  obtain ⟨j', hj'⟩ := exists_apply_eq_of_map_eq (hx i)
    (map_sub_eq (hfix δ i) (hx.map_eq _ (hfix δ l) π hδ)) j
  have h₁ : integralAct σ (r i (τ i j)) = r i j' :=
    Subtype.ext ((congrArg σ (hτ i j)).symm.trans hj')
  have h₂ : T (r i (τ i j)) = r i j :=
    Subtype.ext ((congrArg θ.symm (hτ i j)).symm.trans (θ.symm_apply_apply _))
  have h₃ := hσ (i, j)
  change φ (integralAct σ (r i (τ i j))) = φ (T (r i (τ i j))) at h₃
  rw [h₁, h₂] at h₃
  exact hj'.trans (congrArg (x i) (hinj i hi h₃))

/-- **Permutations of all rows.** Under the same assumptions, every family of permutations of the
rows is given by an automorphism of `Λ` over `Ω`. -/
theorem IsRows.exists_permute [IsAlgClosed Ω] [Finite ι] (hn : (n : Ω) ≠ 0)
    (hx : IsRows P c x) (hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k)
    (hc : Function.Injective c) (π : ι → Equiv.Perm (Fin n)) :
    ∃ δ : Λ ≃ₐ[Ω] Λ, ∀ i j, δ (x i j) = x i (π i j) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ δ : Λ ≃ₐ[Ω] Λ, (∀ i ∈ s, ∀ j, δ (x i j) = x i (π i j)) ∧
      ∀ i ∉ s, ∀ j, δ (x i j) = x i j by
    obtain ⟨δ, hδ, -⟩ := this Finset.univ
    exact ⟨δ, fun i => hδ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.refl, by simp, fun _ _ _ => rfl⟩
  | insert l s hl ih =>
    obtain ⟨δ, h₁, h₂⟩ := ih
    obtain ⟨δ', h₃, h₄⟩ := hx.exists_permute_row hn hP hc l (π l)
    refine ⟨δ.trans δ', fun i hi j => ?_, fun i hi j => ?_⟩
    · rw [AlgEquiv.trans_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h₂ _ hl, h₃]
      · rw [h₁ i hi, h₄ i (ne_of_mem_of_not_mem hi hl)]
    · rw [Finset.mem_insert, not_or] at hi
      rw [AlgEquiv.trans_apply, h₂ i hi.2, h₄ i hi.1]

end Generic

end P0048
