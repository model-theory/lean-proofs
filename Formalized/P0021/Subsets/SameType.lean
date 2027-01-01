module

public import Formalized.P0021.Subsets.Near
import Formalized.Common.ValuedExtension
import Formalized.Common.ValuedFieldQE
import Formalized.Common.ValuedFieldZeros
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Definable sets over a subfield, and points that are infinitely near to a generic point

Let `E` be a subfield of the algebraically closed valued field `K`. A subset of `K ^ σ` that is
definable over `E` is a Boolean combination of conditions `v (P x) ≤ v (Q x)` with polynomials `P`
and `Q` over `E` (`P0021.exists_polynomials`).

* `P0021.mem_iff_of_near`: let `a` be a point with coordinates in a larger field `E'`, and let `a'`
  be infinitely near to `a` over `E'` and satisfy all polynomial relations over `E` that hold for
  `a`. Then `a` and `a'` belong to the same sets that are definable over `E`.
* `P0021.mem_of_finite`: let `E` be algebraically closed with a nontrivial valuation. If a set that
  is definable over `E` is finite, then its points have coordinates in `E`.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {E E' : Subfield K} {σ : Type}
  [Finite σ]

/-- A set that is definable over the subfield `E` is a Boolean combination of conditions
`v (P x) ≤ v (Q x)` with polynomials `P` and `Q` over `E`. -/
theorem exists_polynomials {S : Set (σ → K)} (hS : valLang.IsDefinableSetOver (E : Set K) S) :
    ∃ (m : ℕ) (P Q : Fin m → MvPolynomial σ E) (θ : Set (Fin m) → Prop), ∀ x : σ → K,
      x ∈ S ↔ θ {k | v (MvPolynomial.aeval x (P k)) ≤ v (MvPolynomial.aeval x (Q k))} := by
  obtain ⟨s, c, F, hc, hF, rfl⟩ := hS.exists_family
  have h₁ : valLang.DefinableOver (∅ : Set K) fun w : Fin s ⊕ σ → K =>
      (fun i => w (.inr i)) ∈ F fun i => w (.inl i) := by fun_prop
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 (definableOver_iff_definable.1 h₁)
  obtain ⟨ψ, hψ, H⟩ := ValuationSubring.exists_isQF_realize_iff.{u} φ
  obtain ⟨m, P, Q, θ, h⟩ := hψ.exists_realize_iff_valuation_le
  -- substitute the parameters
  let ι : MvPolynomial (Fin s ⊕ σ) ℤ →+* MvPolynomial σ E :=
    MvPolynomial.eval₂Hom (Int.castRingHom _)
      (Sum.elim (fun i => MvPolynomial.C ⟨c i, hc i⟩) MvPolynomial.X)
  have hι (x : σ → K) (R) : MvPolynomial.aeval x (ι R) = MvPolynomial.aeval (Sum.elim c x) R := by
    have h₂ : ((MvPolynomial.aeval (R := E) x : MvPolynomial σ E →ₐ[E] K) : _ →+* K).comp ι =
        ((MvPolynomial.aeval (Sum.elim c x) : MvPolynomial (Fin s ⊕ σ) ℤ →ₐ[ℤ] K) : _ →+* K) := by
      refine MvPolynomial.ringHom_ext (fun n => by simp [ι]) ?_
      rintro (i | i)
      · simp [ι]; rfl
      · simp [ι]
    exact DFunLike.congr_fun h₂ R
  refine ⟨m, fun k => ι (P k), fun k => ι (Q k), θ, fun x => ?_⟩
  simp only [hι]
  have h₂ : Sum.elim c x ∈ ofPred φ.Realize ↔ (O K).Realize ψ (Sum.elim c x) :=
    H K (O K) ValuedField.ne_top (Sum.elim c x)
  rw [← hφ] at h₂
  exact h₂.trans (h K (O K) (Sum.elim c x))

/-! ### Points that are infinitely near to a generic point -/

omit [ValuedField K] [IsAlgClosed K] [Finite σ] in
/-- The value of a polynomial over `E` at a point with coordinates in `E` belongs to `E`. -/
theorem aeval_mem {a : σ → K} (ha : ∀ i, a i ∈ E) (H : MvPolynomial σ E) :
    MvPolynomial.aeval a H ∈ E := by
  induction H using MvPolynomial.induction_on with
  | C x => simp only [MvPolynomial.aeval_C]; exact x.2
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact E.mul_mem hp (ha i)

omit [IsAlgClosed K] [Finite σ] in
/-- The values of a polynomial over `E'` at points that are infinitely near to each other are
infinitely near to each other. -/
theorem near_aeval {a a' : σ → K} (ha : ∀ i, a i ∈ coarse E') (h : ∀ i, Near E' (a' i) (a i))
    (H : MvPolynomial σ E') : Near E' (MvPolynomial.aeval a' H) (MvPolynomial.aeval a H) := by
  have ha' (i) : a' i ∈ coarse E' := (h i).mem_coarse (ha i)
  let f (x : σ → coarse E') : MvPolynomial σ E' →+* coarse E' :=
    MvPolynomial.eval₂Hom (inclCoarse le_rfl) x
  have hf (x : σ → coarse E') (H) : (f x H : K) = MvPolynomial.aeval (fun i => (x i : K)) H := by
    have h₁ : (coarse E').subtype.comp (f x) =
        (MvPolynomial.aeval (R := E') fun i => (x i : K)).toRingHom :=
      MvPolynomial.ringHom_ext (fun x => by simp [f]; rfl) fun i => by simp [f]
    exact DFunLike.congr_fun h₁ H
  have h₂ : (IsLocalRing.residue (coarse E')).comp (f fun i => ⟨a' i, ha' i⟩) =
      (IsLocalRing.residue (coarse E')).comp (f fun i => ⟨a i, ha i⟩) :=
    MvPolynomial.ringHom_ext (fun x => by simp [f]) fun i => by
      simpa [f] using near_iff_residue.1 (h i)
  have h₃ := near_iff_residue.2 (DFunLike.congr_fun h₂ H)
  rwa [hf, hf] at h₃

omit [IsAlgClosed K] [Finite σ] in
/-- Let `a'` be infinitely near to the point `a` with coordinates in `E'`. Then the ideal of `a'`
over a subfield `E` of `E'` is contained in the ideal of `a`. -/
theorem ideal_le_of_near (hE : E ≤ E') {a a' : σ → K} (ha : ∀ i, a i ∈ E')
    (h : ∀ i, Near E' (a' i) (a i)) : ideal E a' ≤ ideal E a := fun H hH => by
  have h₁ := near_aeval (fun i => mem_coarse_of_mem (ha i)) h
    (MvPolynomial.map (Subfield.inclusion hE) H)
  rw [aeval_map_inclusion, aeval_map_inclusion, mem_ideal.1 hH] at h₁
  refine (h₁.eq E'.zero_mem ?_).symm
  rw [← aeval_map_inclusion hE]
  exact aeval_mem ha _

omit [IsAlgClosed K] in
/-- Let `a'` be infinitely near to the point `a` with coordinates in `E'`. If the rank of `a'` over
a subfield `E` of `E'` is not larger than the rank of `a`, then `a` and `a'` have the same ideal
over `E`. -/
theorem ideal_eq_of_near (hE : E ≤ E') {a a' : σ → K} (ha : ∀ i, a i ∈ E')
    (h : ∀ i, Near E' (a' i) (a i)) (hr : (fcl K).rk E (range a') ≤ (fcl K).rk E (range a)) :
    ideal E a' = ideal E a := by
  have h₁ := height_ideal_add_rk E a
  have h₂ := height_ideal_add_rk E a'
  refine Ideal.eq_of_le_of_height_le (I := ideal E a') (ideal_le_of_near hE ha h) ?_
  lift (ideal E a).height to ℕ using
    (ideal E a).height_ne_top (Ideal.IsPrime.ne_top inferInstance) with p
  lift (ideal E a').height to ℕ using
    (ideal E a').height_ne_top (Ideal.IsPrime.ne_top inferInstance) with q
  norm_cast at h₁ h₂ ⊢
  omega

/-- **Points near a generic point have the same type.** Let `a'` be infinitely near over `E'` to the
point `a` with coordinates in `E'`, and suppose that `a'` satisfies all polynomial relations over
the subfield `E` of `E'` that hold for `a`. Then `a` and `a'` belong to the same sets that are
definable over `E`. -/
theorem mem_iff_of_near (hE : E ≤ E') {a a' : σ → K} (ha : ∀ i, a i ∈ E')
    (h : ∀ i, Near E' (a' i) (a i)) (hid : ideal E a ≤ ideal E a') {S : Set (σ → K)}
    (hS : valLang.IsDefinableSetOver (E : Set K) S) : a' ∈ S ↔ a ∈ S := by
  obtain ⟨m, P, Q, θ, hθ⟩ := exists_polynomials hS
  have key (H : MvPolynomial σ E) : v (MvPolynomial.aeval a' H) = v (MvPolynomial.aeval a H) := by
    by_cases h₀ : MvPolynomial.aeval a H = 0
    · rw [h₀, mem_ideal.1 (hid h₀)]
    · have h₁ := near_aeval (fun i => mem_coarse_of_mem (ha i)) h
        (MvPolynomial.map (Subfield.inclusion hE) H)
      rw [aeval_map_inclusion, aeval_map_inclusion] at h₁
      refine Valuation.map_eq_of_sub_lt v (h₁ _ ?_ h₀)
      rw [← aeval_map_inclusion hE]
      exact aeval_mem ha _
  rw [hθ, hθ]
  simp only [key]

/-! ### Definable sets have points in the field of definition -/

/-- Let `E` be an algebraically closed subfield with a nontrivial valuation, and let `S` be
definable over `E`. For finitely many points `x j` with coordinates in `K` there are points `y j`
with coordinates in `E` such that `y j` belongs to `S` if and only if `x j` does, and `y j` and
`y l` are different if `x j` and `x l` are. -/
theorem exists_points [IsAlgClosed E] (hE : ∃ x ∈ E, 1 < v x) {S : Set (σ → K)}
    (hS : valLang.IsDefinableSetOver (E : Set K) S) {r : ℕ} (x : Fin r → σ → K) :
    ∃ y : Fin r → σ → K, (∀ j i, y j i ∈ E) ∧ (∀ j, y j ∈ S ↔ x j ∈ S) ∧
      ∀ j l, x j ≠ x l → y j ≠ y l := by
  classical
  obtain ⟨m, P, Q, θ, hθ⟩ := exists_polynomials hS
  have hV : (O K).comap E.subtype ≠ ⊤ := by
    obtain ⟨a, ha, h₁⟩ := hE
    intro h
    have h₂ : (⟨a, ha⟩ : E) ∈ (O K).comap E.subtype := h ▸ trivial
    exact h₁.not_ge (((O K).valuation_le_one_iff a).2 h₂)
  -- the coordinate at which two different points differ
  have hd (j l : Fin r) : ∃ g : MvPolynomial (Fin r × σ) E,
      (∀ y : Fin r × σ → K, MvPolynomial.aeval y g ≠ 0 → (fun i => y (j, i)) ≠ fun i => y (l, i)) ∧
        (x j ≠ x l → MvPolynomial.aeval (fun p : Fin r × σ => x p.1 p.2) g ≠ 0) := by
    by_cases h : x j = x l
    · exact ⟨0, fun y hy => absurd (map_zero _) hy, fun h' => absurd h h'⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine ⟨MvPolynomial.X (j, i) - MvPolynomial.X (l, i), fun y hy h' => hy ?_, fun _ => ?_⟩
      · simpa [sub_eq_zero] using congrFun h' i
      · simpa [sub_eq_zero] using hi
  choose g hg hg' using hd
  let ρ (j : Fin r) : MvPolynomial σ E →ₐ[E] MvPolynomial (Fin r × σ) E :=
    MvPolynomial.rename fun i => (j, i)
  obtain ⟨z, hz⟩ := (O K).exists_forall_valuation_eval_le_iff E.subtype hV
    (fun p : Fin r × σ => x p.1 p.2) (κ := (Fin r × Fin m) ⊕ (Fin r × Fin r))
    (Sum.elim (fun p => ρ p.1 (P p.2)) fun p => g p.1 p.2)
    (Sum.elim (fun p => ρ p.1 (Q p.2)) fun _ => 0)
  have hev (H : MvPolynomial (Fin r × σ) E) : ((MvPolynomial.eval z H : E) : K) =
      MvPolynomial.aeval (fun p => (z p : K)) H := by
    have h : E.subtype.comp (MvPolynomial.eval z) =
        (MvPolynomial.aeval (R := E) fun p => (z p : K)).toRingHom :=
      MvPolynomial.ringHom_ext (fun x => by simp; rfl) fun i => by simp
    exact DFunLike.congr_fun h H
  simp only [ValuationSubring.valuation_comap_le_iff, Subfield.coe_subtype, hev] at hz
  refine ⟨fun j i => z (j, i), fun j i => (z (j, i)).2, fun j => ?_, fun j l h => ?_⟩
  · rw [hθ, hθ]
    refine iff_of_eq (congrArg θ (Set.ext fun k => ?_))
    have h := hz (.inl (j, k))
    simp only [Sum.elim_inl, ρ, MvPolynomial.aeval_rename] at h
    refine h.trans ?_
    have h₁ (H : MvPolynomial σ E) : MvPolynomial.eval₂ E.subtype (fun p : Fin r × σ => x p.1 p.2)
        (MvPolynomial.rename (fun i => (j, i)) H) = MvPolynomial.aeval (x j) H :=
      MvPolynomial.aeval_rename _ _ H
    rw [h₁, h₁]
    rfl
  · refine hg j l (fun p => (z p : K)) fun h₀ => ?_
    have h₁ := hz (.inr (j, l))
    simp only [Sum.elim_inr, h₀, map_zero, le_refl, true_iff, MvPolynomial.eval₂_zero,
      nonpos_iff_eq_zero, map_eq_zero] at h₁
    exact hg' j l h h₁

/-- Let `E` be an algebraically closed subfield with a nontrivial valuation. The points of a finite
set that is definable over `E` have coordinates in `E`. -/
theorem mem_of_finite [IsAlgClosed E] (hE : ∃ x ∈ E, 1 < v x) {S : Set (σ → K)}
    (hS : valLang.IsDefinableSetOver (E : Set K) S) (hfin : S.Finite) {x : σ → K} (hx : x ∈ S)
    (i : σ) : x i ∈ E := by
  have := hfin.to_subtype
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  obtain ⟨y, hy, hyS, hne⟩ := exists_points hE hS fun j => (e.symm j : σ → K)
  -- the points `y j` are all points of `S`
  let f (j : Fin (Nat.card S)) : S := ⟨y j, (hyS j).2 (e.symm j).2⟩
  have hf : Function.Injective f := fun j l h => by
    by_contra h'
    exact hne j l (fun h => h' (e.symm.injective (Subtype.ext h))) (congrArg Subtype.val h)
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective_of_equiv e.symm).1 hf ⟨x, hx⟩
  rw [← show y j = x from congrArg Subtype.val hj]
  exact hy j i

/-- Let `E` be an algebraically closed subfield with a nontrivial valuation. A nonempty set that is
definable over `E` contains a point with coordinates in `E`. -/
theorem exists_mem_of_nonempty [IsAlgClosed E] (hE : ∃ x ∈ E, 1 < v x) {S : Set (σ → K)}
    (hS : valLang.IsDefinableSetOver (E : Set K) S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ i, x i ∈ E := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hyS, -⟩ := exists_points hE hS (r := 1) fun _ => x
  exact ⟨y 0, (hyS 0).2 hx, hy 0⟩

end P0021
