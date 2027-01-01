module

public import Formalized.P0036.Imaginaries
import Mathlib.Tactic.FinCases

/-!
# The rings of dual numbers do not have the canonical base property

Let `K` be an algebraically closed field of characteristic zero such that the ring `K[ε]` of dual
numbers is a monster model. Let `x`, `y` and `a` be elements of `K` that are algebraically
independent, and let `b = y - a x`. We consider the point `(x, y)` of the line with the coefficients
`(a, b)`, as in `Formalized.P0036.Example`.

* For every number `n` there is an automorphism of `K` that fixes `a` and `b` and maps `x` to
  `x + n`. It maps `y` to `y + n a`.
* For every number `n` there is an automorphism of `K` that fixes `x` and `y` and maps `a` to
  `a + n`.

So both assumptions of `Formalized.P0036.Example` are satisfied. Therefore the type of `(x, y)` over
`(a, b)` is stationary with canonical base `(a, b)`, but the type of `(a, b)` over `(x, y)` is not
almost internal to the family of all types of U-rank `1`
(`P0036.exists_isStationaryWithBase_not_isAlmostInternal`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring Set TrivSqZeroExt

namespace P0036

variable {K : Type 1} [Field K] {A B X Y : DualNumber K}
  {a b : Set (Imaginary Language.ring (DualNumber K))}

/-! ### Elements as imaginaries -/

/-- Every element `z` of `K[ε]` is interdefinable with an imaginary. -/
theorem exists_imaginary_of_element (z : DualNumber K) :
    ∃ e : Imaginary Language.ring (DualNumber K),
      ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, image σ e = e ↔ σ z = z := by
  obtain ⟨e, he⟩ := exists_imaginary (Hyperimaginary.isImaginary_ofElem.{0, 0, 1, 0}
    (L := Language.ring) z)
  exact ⟨e, fun σ => by rw [he, Hyperimaginary.map_ofElem, Hyperimaginary.ofElem_inj]⟩

/-- Automorphisms that agree on the pair `(X, Y)` agree on a tuple that represents it. -/
theorem image_eq_of_isPair (ha : IsPair (toHyper '' a) X Y)
    {ρ σ τ : DualNumber K ≃[Language.ring] DualNumber K} :
    (∀ e ∈ a, image ρ (image σ e) = image τ e) ↔ ρ (σ X) = τ X ∧ ρ (σ Y) = τ Y := by
  have h := ha (τ.symm.comp (ρ.comp σ))
  have h₁ (z : DualNumber K) : (τ.symm.comp (ρ.comp σ)) z = z ↔ ρ (σ z) = τ z := by
    change τ.symm (ρ (σ z)) = z ↔ _
    exact ⟨fun h => (τ.apply_symm_apply _).symm.trans (congrArg τ h), fun h => by
      rw [h, τ.symm_apply_apply]⟩
  rw [fixesAll_toHyper_iff, h₁, h₁] at h
  rw [← h]
  refine forall₂_congr fun e _ => ?_
  rw [image_comp, image_symm_eq_iff, image_comp]

/-! ### The two statements for imaginaries -/

section Monster

variable [IsAlgClosed K] [CharZero K]
  [BigMonster Language.ring Cardinal.univ.{0, 1} (DualNumber K)]

/-- Let `(X, Y)` be a point of the line with the coefficients `(A, B)`, and suppose that the
residue of `X` has infinitely many conjugates over `(A, B)`. Then the type of `(X, Y)` over `(A, B)`
is stationary, and `(A, B)` is its canonical base. -/
theorem isStationaryWithBase_line (hY : Y = A * X + B) (ha : IsPair (toHyper '' a) X Y)
    (hb : IsPair (toHyper '' b) A B) [Small.{0} b]
    (hX : (conjugates (toHyper '' b) (res X)).Infinite) : IsStationaryWithBase ∅ a b := by
  constructor
  · rw [empty_union]
    intro D hD σ τ hσ hτ hσD hτD
    rw [← independent_toHyper_iff, toHyper_image_image] at hσD hτD
    obtain ⟨ρ, hρ, h⟩ := exists_equiv_of_independent hY ha hb hX (fixesAll_toHyper_iff.2 hσ)
      (fixesAll_toHyper_iff.2 hτ) hσD hτD
    rw [← image_union, fixesAll_toHyper_iff] at hρ
    exact ⟨ρ, hρ, (image_eq_of_isPair ha).2 h⟩
  · intro C _ hC hind hst e he ρ hρ
    rw [empty_union] at hC hind
    have : Small.{0} C := small_of_subset_dcl hC
    have : SmallerThan Cardinal.univ.{0, 1} ↥(toHyper '' C) :=
      smallerThan_univ_iff.2 inferInstance
    rw [← independent_toHyper_iff] at hind
    refine fixesAll_toHyper_iff.1 ((hb ρ).2 (fixes_of_stationary hY ha hb hX (fun σ hσ =>
      fixesAll_toHyper_iff.2 fun e he => hC he σ (fixesAll_toHyper_iff.1 hσ)) hind ?_
        (fixesAll_toHyper_iff.2 hρ))) e he
    -- a small set `W` of elements is represented by a set `D` of imaginaries
    intro W _ σ τ hσ hτ h₁ h₂
    obtain ⟨D, hD, hDW⟩ := exists_imaginarySet
      (D := Hyperimaginary.ofSet.{0, 0, 0} Language.ring W) (by
        rintro _ ⟨x, -, rfl⟩
        exact Hyperimaginary.isImaginary_ofElem x)
    have : SmallerThan Cardinal.univ.{0, 1} ↥(Hyperimaginary.ofSet.{0, 0, 0} Language.ring W) :=
      smallerThan_univ_iff.2 inferInstance
    have key {σ : DualNumber K ≃[Language.ring] DualNumber K} (h : Language.Independent
        (Hyperimaginary.map σ '' (toHyper '' a)) (toHyper '' C)
          (Hyperimaginary.ofSet Language.ring W)) : Independent (image σ '' a) C D := by
      rw [← independent_toHyper_iff, toHyper_image_image]
      exact h.mono_right fun σ hσ => fixesAll_toHyper_iff.2
        ((hDW σ).2 (hσ.mono subset_union_right))
    obtain ⟨ρ, hρ, h⟩ := hst D hD σ τ (fixesAll_toHyper_iff.1 hσ) (fixesAll_toHyper_iff.1 hτ)
      (key h₁) (key h₂)
    exact ⟨ρ, fixesAll_ofSet_iff.1 ((hDW ρ).1 fun e he => hρ e (.inr he)),
      (image_eq_of_isPair ha).1 h⟩

/-- Let `(X, Y)` be a point of the line with the coefficients `(A, B)`, and suppose that the
residue of `A` has infinitely many conjugates over `(X, Y)`. Then the type of `(A, B)` over `(X, Y)`
is not almost internal to the family of all types of U-rank `1`. Here the tuple `a` represents the
point, the tuple `b` represents the line, and its entry `e` represents `A`. -/
theorem not_isAlmostInternal_line (hb : IsPair (toHyper '' b) A B) [Small.{0} a]
    {e : Imaginary Language.ring (DualNumber K)} (he : e ∈ b)
    (heA : ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, image σ e = e ↔ σ A = A)
    (hA : (conjugates (toHyper '' a) (res A)).Infinite) : ¬ IsAlmostInternal b a := by
  rintro ⟨S, hS, haS, hind, C, -, hC, hbC⟩
  rw [← independent_toHyper_iff] at hind
  refine false_of_almostInternal (T := toHyper '' S) (C := toHyper '' C) hb hA
    (fun σ hσ => hσ.mono (image_mono haS)) hind ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩ σ hσ k _ _ hk
    rw [← toHyper_image]
    refine fixedByShifts_of_not_uRankGE_two (S := S)
      (fun τ hτ => fixesAll_toHyper_iff.1 (hk τ hτ)) fun h => hC c hc ?_
    have h₁ : image σ.symm '' S = S := (image_congr fun e he => image_symm_eq_iff.2
      (fixesAll_toHyper_iff.1 hσ e he).symm).trans (image_id' S)
    have h₂ := h.map σ.symm
    rwa [image_singleton, image_symm_eq_iff.2 rfl, h₁] at h₂
  · -- `A` has finitely many conjugates, because the conjugates of `e` determine them
    have hfin := hbC he
    have hchoose (e' : Imaginary Language.ring (DualNumber K)) :
        ∃ z, ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, image σ e = e' → σ A = z := by
      by_cases h : ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, image σ e = e'
      · obtain ⟨σ, hσ⟩ := h
        refine ⟨σ A, fun τ hτ => ?_⟩
        have : (σ.symm.comp τ) A = A := (heA _).1 (by
          rw [image_comp, image_symm_eq_iff, hτ, hσ])
        have h₁ := congrArg σ this
        exact (σ.apply_symm_apply _).symm.trans h₁
      · exact ⟨0, fun σ hσ => absurd ⟨σ, hσ⟩ h⟩
    choose g hg using hchoose
    refine (hfin.image g).subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [← image_union, fixesAll_toHyper_iff] at hσ
    exact ⟨image σ e, ⟨σ, hσ, rfl⟩, (hg _ σ rfl).symm⟩

end Monster

/-! ### A generic point of a generic line -/

theorem mapEquiv_inl (θ : K ≃+* K) (x : K) : mapEquiv θ (inl x) = inl (θ x) := by
  ext <;> simp

/-- Let `z` be an element of `K`. If there are automorphisms of `K` that map `z` to `z + n`, for all
numbers `n`, and fix the members of `S` as automorphisms of `K[ε]`, then the residue of `z` has
infinitely many conjugates over `S`. -/
theorem infinite_conjugates [CharZero K]
    {S : Set (Hyperimaginary.{0, 0, 1, 0} Language.ring (DualNumber K))} {z : K}
    (h : ∀ n : ℕ, ∃ θ : K ≃+* K, Language.FixesAll (mapEquiv θ) S ∧ θ z = z + n) :
    (conjugates S (res (inl z))).Infinite := by
  refine infinite_of_injective_forall_mem (f := fun n : ℕ => res (inl (z + n))) ?_ fun n => ?_
  · intro n m hnm
    have := res_eq_res.1 hnm
    rwa [fst_inl, fst_inl, add_right_inj, Nat.cast_inj] at this
  · obtain ⟨θ, hθ, hz⟩ := h n
    refine ⟨mapEquiv θ, hθ, ?_⟩
    rw [map_res, res_eq_res, fst_mapEquiv, fst_inl, fst_inl, hz]

variable (K) in
/-- **The failure of the canonical base property.** Let `K` be an algebraically closed field of
characteristic zero such that the ring of dual numbers `K[ε]` is a monster model. There are finite
tuples `a` and `b` of imaginaries such that the type of `a` over `b` is stationary with canonical
base `b`, but the type of `b` over `a` is not almost internal to the family of all types of U-rank
`1`. -/
theorem exists_isStationaryWithBase_not_isAlmostInternal [IsAlgClosed K] [CharZero K]
    [BigMonster Language.ring Cardinal.univ.{0, 1} (DualNumber K)] :
    ∃ a b : Set (Imaginary Language.ring (DualNumber K)), a.Finite ∧ b.Finite ∧
      IsStationaryWithBase ∅ a b ∧ ¬ IsAlmostInternal b a := by
  -- algebraically independent elements
  let k := FieldClosure.fclSubfield K ∅
  have : Small.{0} k := small_iff_mk_lt_univ.2
    (FieldClosure.mk_fclSubfield_lt aleph0_lt_univ (small_iff_mk_lt_univ.1 inferInstance))
  obtain ⟨t, ht⟩ := exists_notMem k
  obtain ⟨u, -, hu⟩ := exists_algebraicIndependent_seq aleph0_lt_univ (mk_lt_univ k)
    (univ_le_mk K) (transcendental_of_notMem ht)
  obtain ⟨x, y, a, hv⟩ : ∃ x y a : K, AlgebraicIndependent k ![x, y, a] := by
    refine ⟨u 0, u 1, u 2, ?_⟩
    have := hu.comp (Fin.val : Fin 3 → ℕ) Fin.val_injective
    convert this using 1
    funext i
    fin_cases i <;> rfl
  -- imaginaries that represent `x`, `y`, `a` and `b = y - a x`
  have hpair (z w : DualNumber K) : ∃ (e f : Imaginary Language.ring (DualNumber K)),
      (∀ σ : DualNumber K ≃[Language.ring] DualNumber K, image σ e = e ↔ σ z = z) ∧
        IsPair (toHyper '' {e, f}) z w := by
    obtain ⟨e, he⟩ := exists_imaginary_of_element z
    obtain ⟨f, hf⟩ := exists_imaginary_of_element w
    refine ⟨e, f, he, fun σ => ?_⟩
    rw [fixesAll_toHyper_iff, ← he, ← hf]
    exact ⟨fun h => ⟨h e (.inl rfl), h f (.inr rfl)⟩, fun h => by
      rintro _ (rfl | rfl)
      exacts [h.1, h.2]⟩
  obtain ⟨e₁, f₁, -, h₁⟩ := hpair (inl x) (inl y)
  obtain ⟨e₂, f₂, he₂, h₂⟩ := hpair (inl a) (inl (y - a * x))
  have hfin (e f : Imaginary Language.ring (DualNumber K)) :
      ({e, f} : Set (Imaginary Language.ring (DualNumber K))).Finite :=
    (finite_singleton f).insert e
  have := (hfin e₁ f₁).to_subtype
  have := (hfin e₂ f₂).to_subtype
  have hX : (conjugates (toHyper '' {e₂, f₂}) (res (inl x))).Infinite := by
    refine infinite_conjugates fun n => ?_
    have hw : AlgebraicIndependent k ![x + n, y + n * a, a] :=
      algebraicIndependent_of_substitution hv
        ![.X 0 + (n : MvPolynomial (Fin 3) k), .X 1 + (n : MvPolynomial (Fin 3) k) * .X 2, .X 2]
        ![.X 0 - (n : MvPolynomial (Fin 3) k), .X 1 - (n : MvPolynomial (Fin 3) k) * .X 2, .X 2]
        (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    obtain ⟨θ, -, hθ⟩ := exists_ringEquiv hv hw
    have h₀ : θ x = x + n := hθ 0
    have h₃ : θ y = y + n * a := hθ 1
    have h₄ : θ a = a := hθ 2
    refine ⟨θ, (h₂ _).2 ⟨by rw [mapEquiv_inl, h₄], ?_⟩, h₀⟩
    rw [mapEquiv_inl, map_sub, map_mul, h₀, h₃, h₄]
    ring_nf
  have hA : (conjugates (toHyper '' {e₁, f₁}) (res (inl a))).Infinite := by
    refine infinite_conjugates fun n => ?_
    have hw : AlgebraicIndependent k ![x, y, a + n] :=
      algebraicIndependent_of_substitution hv
        ![.X 0, .X 1, .X 2 + (n : MvPolynomial (Fin 3) k)]
        ![.X 0, .X 1, .X 2 - (n : MvPolynomial (Fin 3) k)]
        (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    obtain ⟨θ, -, hθ⟩ := exists_ringEquiv hv hw
    have h₀ : θ x = x := hθ 0
    have h₃ : θ y = y := hθ 1
    exact ⟨θ, (h₁ _).2 ⟨by rw [mapEquiv_inl, h₀], by rw [mapEquiv_inl, h₃]⟩, hθ 2⟩
  exact ⟨_, _, hfin e₁ f₁, hfin e₂ f₂, isStationaryWithBase_line (by ext <;> simp) h₁ h₂ hX,
    not_isAlmostInternal_line h₂ (.inl rfl) he₂ hA⟩

end P0036
