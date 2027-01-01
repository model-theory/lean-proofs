module

public import Formalized.P0086.General.SaturatedEmbedding
public import Formalized.P0086.Tame.SortMap

/-!
# P0086: homomorphisms that follow a sort map, by saturation

Let `U` be a field with a valuation ring `W`, and assume that `(U, W)` is `κ`-saturated as a
structure for the language of valued fields. Let `(L, V)` be a valued field with fewer than `κ`
elements, let `r : L → U` be a sort map, and let `h₀` be a homomorphism from a subfield of `L` to
`U`. We show that `h₀` extends to a homomorphism from `L` to `U` that follows `r`, if this is
possible for finitely many elements of `L` at a time (`P0086.Tame.exists_ringHom_follows`). The
homomorphisms for the finite sets may have values in an ultrapower of `U`.
-/

@[expose] public section

open Cardinal Filter FirstOrder FirstOrder.Language HahnField TauCeti ValuationSubring
open MvPolynomial (aeval X rename)

universe u v w

namespace P0086.Tame

variable {U : Type w} [Field U] {W : ValuationSubring U} {κ : Cardinal.{w}}

/-- **Homomorphisms that follow a sort map, by saturation.** -/
theorem exists_ringHom_follows (hU : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) {L₀ : Type v} {L : Type u} [Field L₀] [Field L] (hL : lift.{w} #L < lift.{u} κ)
    {V : ValuationSubring L} {r : L → U} {i : L₀ →+* L} {h₀ : L₀ →+* U} {ι : Type*}
    {D : Ultrafilter ι}
    (hfin : ∀ w : Finset L, ∃ (E : Type*) (_ : Field E) (left : E →+* (D : Filter ι).Germ L)
      (right : E →+* (D : Filter ι).Germ U),
        (∀ y ∈ w, ∃ e, left e = Germ.constRingHom L (D : Filter ι) y) ∧
        (∀ c, ∃ e, left e = Germ.constRingHom L (D : Filter ι) (i c) ∧
          right e = Germ.constRingHom U (D : Filter ι) (h₀ c)) ∧
        Follows (V.germ D) (W.germ D) (Germ.map r) left right) :
    ∃ h : L →+* U, (∀ c, h (i c) = h₀ c) ∧ Follows V W r (RingHom.id L) h := by
  classical
  let := W.valStructure
  have hL₀ := lift_mk_lt_of_injective i.injective hL
  let Λ := (L₀ ⊕ {P : MvPolynomial L ℤ // aeval id P = 0}) ⊕ (L ⊕ V)
  let T (k : Λ) (u : L → U) : Prop := k.elim
    (Sum.elim (fun c => u (i c) = h₀ c)
      fun P : {P : MvPolynomial L ℤ // aeval id P = 0} => aeval u P.1 = 0)
    (Sum.elim (fun y => W.valuation (u y) = W.valuation (r y))
      fun y : V => W.valuation (u y - r y) < 1)
  -- the conditions are expressed by formulas
  have hT (k : Λ) : ∃ θ : valLang.Formula ((L₀ ⊕ L) ⊕ L), ∀ u : L → U,
      θ.Realize (Sum.elim (Sum.elim h₀ r) u) ↔ T k u := by
    rcases k with (c | P) | (y | y)
    · refine ⟨(Term.var (Sum.inr (i c))).equal (Term.var (Sum.inl (Sum.inl c))), fun u => ?_⟩
      simp [T]
    · obtain ⟨θ, hθ⟩ := exists_realize_iff_valuation_eq W (rename Sum.inr P.1)
        (0 : MvPolynomial ((L₀ ⊕ L) ⊕ L) ℤ)
      refine ⟨θ, fun u => (hθ _).trans ?_⟩
      rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr, map_zero, map_zero, W.valuation.zero_iff]
      rfl
    · obtain ⟨θ, hθ⟩ := exists_realize_iff_valuation_eq W (X (Sum.inr y))
        (X (Sum.inl (Sum.inr y)) : MvPolynomial ((L₀ ⊕ L) ⊕ L) ℤ)
      refine ⟨θ, fun u => (hθ _).trans ?_⟩
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rfl
    · obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, w}
        (1 : MvPolynomial ((L₀ ⊕ L) ⊕ L) ℤ) (X (Sum.inr (y : L)) - X (Sum.inl (Sum.inr (y : L))))
      refine ⟨∼θ, fun u => Formula.realize_not.trans ((hθ U W _).not.trans ?_)⟩
      rw [map_one, map_one, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, not_le]
      rfl
  obtain ⟨u, hu⟩ := hU.exists_forall_of_finset hκ (lift_mk_sum_lt hκ hL₀ hL) hL _ hT fun s => by
    -- the elements of `L` that occur in the conditions
    let w : Finset L := s.toLeft.toLeft.image i ∪ s.toLeft.toRight.biUnion (fun P => P.1.vars) ∪
      (s.toRight.toLeft ∪ s.toRight.toRight.image Subtype.val)
    obtain ⟨E, _, left, right, hw, hL₀E, hf⟩ := hfin w
    choose! e he using hw
    choose f hf' using fun y => Quotient.exists_rep (right (e y))
    -- every condition holds almost everywhere
    have key : ∀ k ∈ s, ∀ᶠ n in (D : Filter ι), T k fun y => f y n := by
      rintro ((c | P) | (y | y)) hk
      · have hcw : i c ∈ w := by
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem i ?_))
          exact Finset.mem_toLeft.2 (Finset.mem_toLeft.2 hk)
        obtain ⟨e', h1, h2⟩ := hL₀E c
        have h3 : e (i c) = e' := left.injective ((he _ hcw).trans h1.symm)
        have h4 := hf' (i c)
        rw [h3, h2] at h4
        exact Germ.coe_eq.1 h4
      · have hPw (y : L) (hy : y ∈ P.1.vars) : y ∈ w := by
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨P, ?_, hy⟩))
          exact Finset.mem_toRight.2 (Finset.mem_toLeft.2 hk)
        have h1 : aeval e P.1 = 0 := by
          refine left.injective ?_
          refine (map_aeval_int left e P.1).trans ?_
          refine Eq.trans ?_ ((map_aeval_int (Germ.constRingHom L (D : Filter ι)) id P.1).symm.trans
            ((congrArg _ P.2).trans ((map_zero _).trans (map_zero _).symm)))
          refine MvPolynomial.hom_congr_vars (f₁ := (aeval (R := ℤ) (left ∘ e)).toRingHom)
            (f₂ := (aeval (R := ℤ) (Germ.constRingHom L (D : Filter ι) ∘ id)).toRingHom)
            (RingHom.ext_int _ _) (fun y hy _ => ?_) rfl
          simpa using he y (hPw y hy)
        have h2 : right ∘ e = fun y => ((f y : ι → U) : (D : Filter ι).Germ U) :=
          funext fun y => (hf' y).symm
        have h3 := (map_aeval_int right e P.1).symm.trans ((congrArg right h1).trans (map_zero _))
        rw [h2] at h3
        exact Germ.coe_eq.1 ((Germ.aeval_coe_eq (D : Filter ι) f P.1).symm.trans h3)
      · have hyw : y ∈ w := Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_toLeft.2 (Finset.mem_toRight.2 hk)))
        have h1 := hf.valuation_eq (e y)
        rw [he y hyw, ← hf' y] at h1
        have h2 := (W.valuation_germ_le_iff (D := D) (f := f y) (g := fun _ => r y)).1 h1.le
        have h3 := (W.valuation_germ_le_iff (D := D) (f := fun _ => r y) (g := f y)).1 h1.ge
        filter_upwards [h2, h3] with n h2 h3 using le_antisymm h2 h3
      · have hyw : (y : L) ∈ w := Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_toRight.2 (Finset.mem_toRight.2 hk))))
        have h1 := hf.sub_lt (e y) (by
          rw [he y hyw]
          exact Eventually.of_forall fun _ => y.2)
        rw [he y hyw, ← hf' y] at h1
        exact (valuation_germ_lt_one_iff W (f := fun n => f y n - r y)).1 h1
    obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset s).2 key).exists
    exact ⟨fun y => f y n, hn⟩
  obtain ⟨h, hh⟩ := exists_ringHom_eq_of_forall_aeval (u := u) fun P h0 => hu (.inl (.inr ⟨P, h0⟩))
  refine ⟨h, fun c => (hh _).trans (hu (.inl (.inl c))), fun y => ?_, fun y hy => ?_⟩
  · rw [hh]
    exact hu (.inr (.inl y))
  · rw [hh]
    exact hu (.inr (.inr ⟨y, hy⟩))

end P0086.Tame
