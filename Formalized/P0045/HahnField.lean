module

public import Formalized.P0045.PowerSeries
public import Mathlib.ModelTheory.Satisfiability
import Formalized.Common.HahnField.NTP2
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.ModelTheory.Skolem

/-!
# P0045: the field of generalized power series with rational exponents

Let `F` be a finite field. The theory of the field `F⟦ℚ⟧` of generalized power series with exponents
in `ℚ` and coefficients in `F`, in the language of rings, is the second example of the paper on
P0045, *Invariant types with the same Morley sequences need not be compatible in NTP₂ theories*. We
prove Theorem 1.3 of the paper for it.

## Main results

* `P0045.main_hahnField`: the theory of the field `F⟦ℚ⟧` is complete and NTP₂, and every
  `κ`-saturated model of it, where `κ` is uncountable, has a countable elementary substructure `M`
  and two global types `p` and `q` in one variable with the properties (i), (ii) and (iii) of the
  theorem (`P0045.IsCounterexample`). In particular, `p` and `q` have the same Morley sequences over
  `M`, and they are not compatible over `M` (`P0045.IsCounterexample.not_compatible`).
* `P0045.exists_set_isCounterexample`: in such a model there are even `2 ^ 2 ^ ℵ₀` global types such
  that any two of them have these properties over the same `M`.

In the language of rings, the symbols of a field are interpreted by its operations. In Lean this is
the assumption `Ring.CompatibleRing F⟦ℚ⟧`. A finite field with `q` elements exists for every prime
power `q`, and it is determined by `q` up to isomorphism.

## The proof

That the theory is NTP₂ is proved in `Formalized.Common.HahnField.NTP2`. Let `M₀` be a countable
elementary substructure of `F⟦ℚ⟧` that contains all powers `t ^ (-i)` and all finite sums of powers
`t ^ i`. We embed it into the saturated model `U`, and we call its image `M`. The types are limits
of the sequence `t ^ (-i)` along nonprincipal ultrafilters on `ℕ`. So they are finitely satisfiable
in `M`.

* There are `2 ^ 2 ^ ℵ₀` ultrafilters on `ℕ`, but only `2 ^ ℵ₀` types over `M` of sequences. So we
  find `2 ^ 2 ^ ℵ₀` ultrafilters such that all limits have the same Morley sequences over `M`
  (`FirstOrder.Language.GlobalType.exists_set_ultrafilter`).
* Let `I` be a set of natural numbers that belongs to one of two ultrafilters and not to the other
  one. Let `z` be an element of `U` with the same type over `M` as the series `∑ t ^ i`, `i ∈ I`.
  The constant term of the product of this series and `t ^ (-i)` is `1` if `i ∈ I`, and `0`
  otherwise. An element of `F⟦ℚ⟧` is of the form `w ^ q - w`, where `q` is the number of elements of
  `F`, if and only if its constant term is zero. So the formula which says that `z x` is not of this
  form belongs to one of the two types, and its negation belongs to the other one.
* The criterion in `Formalized.P0045.Criterion` shows that the two types are a counterexample. The
  finite sums of the `t ^ i` with `i ∈ I` are the points that approximate `z`.

## Differences from the paper

* The paper chooses a sequence of powers of `t` with the theorem of Ramsey, such that the limits
  along *all* nonprincipal ultrafilters have the same Morley sequences. Here the sequence is the one
  of all powers `t ^ (-i)`, and the ultrafilters are found by counting.
* The paper defines the valuation ring by a formula in the language of rings, so that the valuation
  exists in the saturated model as well. Here this is not needed. The formula `P0045.belowFormula`
  takes the place of the comparison of two values.
* The paper cites the fact that the theory is NTP₂ from another paper. Here it is proved.
-/

@[expose] public section

open Cardinal Filter FirstOrder FirstOrder.Language
open scoped HahnSeries

universe u

namespace P0045

/-- The range of an elementary embedding is an elementary substructure. -/
theorem exists_coe_eq_range {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) : ∃ S : L.ElementarySubstructure N, (S : Set N) = Set.range f := by
  refine ⟨⟨f.toEmbedding.toHom.range, fun n φ x => ?_⟩, rfl⟩
  let e : M ≃[L] f.toEmbedding.toHom.range := f.toEmbedding.equivRange
  obtain ⟨y, rfl⟩ : ∃ y : Fin n → M, x = e ∘ y :=
    ⟨e.symm ∘ x, funext fun i => (e.apply_symm_apply (x i)).symm⟩
  exact (f.map_formula φ y).trans (StrongHomClass.realize_formula e φ).symm

variable {F : Type u} [Field F] [Finite F] [Ring.CompatibleRing F⟦ℚ⟧]

/-- **The field `F⟦ℚ⟧`.** Let `F` be a finite field, and let `U` be a `κ`-saturated model of the
theory of the field `F⟦ℚ⟧` in the language of rings, where `κ` is uncountable. Then there are a
countable elementary substructure `M` of `U` and a set of `2 ^ 2 ^ ℵ₀` global types in one variable
any two of which are a counterexample over `M`. -/
theorem exists_set_isCounterexample {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (U : Type)
    [Language.ring.Structure U] [Nonempty U] [U ⊨ Language.ring.completeTheory F⟦ℚ⟧]
    (hU : Language.ring.IsSaturated κ U) :
    ∃ (M : Language.ring.ElementarySubstructure U) (P : Set (Language.ring.GlobalType U (Fin 1))),
      Countable M ∧ #P = 2 ^ (2 ^ (ℵ₀ : Cardinal.{0}) : Cardinal) ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → IsCounterexample M p q := by
  classical
  -- a countable elementary substructure `M₀` that contains the powers of `t` and the finite sums
  let D : Set F⟦ℚ⟧ := Set.range (invPow F) ∪ Set.range fun s : Finset ℕ => digits F (s : Set ℕ)
  have hD : D.Countable := (Set.countable_range _).union (Set.countable_range _)
  have : Infinite F⟦ℚ⟧ := .of_injective (fun g : ℚ => HahnSeries.single g (1 : F)) fun g g' h => by
    by_contra hne
    have := congrArg (fun x : F⟦ℚ⟧ => x.coeff g) h
    simp [HahnSeries.coeff_single_of_ne hne] at this
  obtain ⟨M₀, hDM, hM₀⟩ := exists_elementarySubstructure_card_eq Language.ring D
    (ℵ₀ : Cardinal.{0}) le_rfl (by simpa using hD.le_aleph0) (by simp [Ring.card_ring]) (by simp)
  have : Countable M₀ := by
    rw [← mk_le_aleph0_iff]
    simpa using hM₀.le
  have hu (i : ℕ) : invPow F i ∈ M₀ := hDM (.inl ⟨i, rfl⟩)
  have hy (S : Set ℕ) (i : ℕ) : digits F (S ∩ Set.Iic i) ∈ M₀ :=
    hDM (.inr ⟨((Set.finite_Iic i).inter_of_right S).toFinset,
      congrArg (digits F) (Set.Finite.coe_toFinset _)⟩)
  -- an elementary embedding `j` of `M₀` into `U`
  have hUK : U ≅[Language.ring] F⟦ℚ⟧ :=
    elementarilyEquivalent_iff.2 fun φ => realize_iff_of_model_completeTheory F⟦ℚ⟧ U φ
  obtain ⟨j⟩ := hU.exists_elementaryEmbedding hκ.le (lift_mk_lt_of_countable hκ)
    (M₀.elementarilyEquivalent.trans hUK.symm)
  have hj : Language.ring.SameType ((↑) : M₀ → F⟦ℚ⟧) j :=
    (M₀.subtype.sameType id).symm.trans (j.sameType id)
  obtain ⟨M, hM⟩ := exists_coe_eq_range j
  have hjM (x : M₀) : j x ∈ M := by
    rw [← SetLike.mem_coe, hM]
    exact ⟨x, rfl⟩
  have hMc : (M : Set U).Countable := by
    rw [hM]
    exact Set.countable_range j
  have : Countable M := hMc.to_subtype
  let u : ℕ → U := fun i => j ⟨_, hu i⟩
  -- many ultrafilters whose limits have the same Morley sequences
  obtain ⟨S, hS, hS₁, hS₂⟩ := GlobalType.exists_set_ultrafilter hU hκ hMc (fun i (_ : Fin 1) => u i)
    fun i _ => hjM _
  let p : Ultrafilter ℕ → Language.ring.GlobalType U (Fin 1) := fun 𝒟 =>
    .limit 𝒟 fun i _ => u i
  have hp (𝒟 : Ultrafilter ℕ) : (p 𝒟).IsFinitelySatisfiableIn (M : Set U) :=
    GlobalType.isFinitelySatisfiableIn_limit fun i _ => hjM _
  -- two different ultrafilters in `S` are separated by a point `z`
  have key {𝒟 ℰ : Ultrafilter ℕ} (h𝒟 : 𝒟 ∈ S) (hℰ : ℰ ∈ S) (hne : 𝒟 ≠ ℰ) :
      ∃ z : Unit → U,
        ((p 𝒟).Contains ((redFormula (Nat.card F)).relabel ![.inr (), .inl 0]) z ∧
          ¬ (p ℰ).Contains ((redFormula (Nat.card F)).relabel ![.inr (), .inl 0]) z) ∧
        IsCounterexample M (p 𝒟) (p ℰ) := by
    obtain ⟨I, hI𝒟, hIℰ⟩ : ∃ I, I ∈ 𝒟 ∧ I ∉ ℰ := by
      by_contra! h
      exact hne (Ultrafilter.coe_le_coe.1 fun I hI => h I hI).symm
    -- `z` corresponds to the series `∑ t ^ i`, `i ∈ I`
    obtain ⟨z, hz⟩ := hU.exists_sameType_sumElim hκ.le (lift_mk_lt_of_countable hκ)
      (lift_mk_lt_of_finite hκ.le) hj fun _ : Unit => digits F I
    have hzu (i : ℕ) : (redFormula (Nat.card F)).Realize ![z (), u i] ↔ i ∈ I := by
      have h := hz ((redFormula (Nat.card F)).relabel ![.inr (), .inl ⟨_, hu i⟩])
      rw [realize_relabel_cons, realize_relabel_cons] at h
      rw [← coeff_zero_digits_mul_invPow F I i, ← realize_redFormula]
      exact h.symm
    have hzp (𝒰 : Ultrafilter ℕ) :
        (p 𝒰).Contains ((redFormula (Nat.card F)).relabel ![.inr (), .inl 0]) z ↔ I ∈ 𝒰 := by
      rw [GlobalType.contains_limit]
      simp only [realize_relabel_cons]
      exact eventually_congr (.of_forall hzu)
    have h𝒟 := (hzp 𝒟).2 hI𝒟
    have hℰ := mt (hzp ℰ).1 hIℰ
    refine ⟨z, ⟨h𝒟, hℰ⟩, isCounterexample_of_near (ρ := redFormula (Nat.card F))
      (lt := belowFormula (Nat.card F)) hU hκ M (hp 𝒟) (hp ℰ) (hS₂ 𝒟 ‹_› ℰ ‹_›) (z := z ()) h𝒟 hℰ
      (l := atTop) (y := fun i => j ⟨_, hy I i⟩) (u := u) (fun i => hjM _) (fun i => hjM _)
      (fun i => ?_) fun c hc => ?_⟩
    · have h := hz ((nearFormula (redFormula (Nat.card F)) (belowFormula (Nat.card F))).relabel
        ![.inl ⟨_, hu i⟩, .inl ⟨_, hy I i⟩, .inr ()])
      rw [Formula.realize_relabel, Formula.realize_relabel] at h
      exact realize_nearFormula.1 (h.1 (realize_nearFormula.2 (near_digits I i)))
    · obtain ⟨c, rfl⟩ : ∃ x, j x = c := by rwa [← SetLike.mem_coe, hM] at hc
      refine (eventually_below_invPow (c : F⟦ℚ⟧)).mono fun i hi => ?_
      have h := hj ((belowAllFormula (belowFormula (Nat.card F))).relabel ![c, ⟨_, hu i⟩])
      rw [Formula.realize_relabel, Formula.realize_relabel] at h
      exact realize_belowAllFormula.1 (h.1 (realize_belowAllFormula.2 hi))
  have hinj : Set.InjOn p S := fun 𝒟 h𝒟 ℰ hℰ h => by
    by_contra hne
    obtain ⟨z, ⟨h₁, h₂⟩, -⟩ := key h𝒟 hℰ hne
    exact h₂ (h ▸ h₁)
  refine ⟨M, p '' S, inferInstance, (mk_image_eq_of_injOn p S hinj).trans hS, ?_⟩
  rintro _ ⟨𝒟, h𝒟, rfl⟩ _ ⟨ℰ, hℰ, rfl⟩ hne
  obtain ⟨z, -, h⟩ := key h𝒟 hℰ fun h => hne (h ▸ rfl)
  exact h

variable (F) in
/-- **Theorem 1.3 of the paper for the theory in (b).** Let `F` be a finite field. The theory of the
field `F⟦ℚ⟧` of generalized power series, in the language of rings, is a complete NTP₂ theory. Let
`U` be a `κ`-saturated model of this theory, where `κ` is an uncountable cardinal. Then there are a
countable elementary substructure `M` of `U` and two global types `p` and `q` in one variable with
the following properties. Both types are finitely satisfiable in `M`, and hence invariant over `M`.
All Morley sequences of `p` and of `q` over `M` have the same type over `M`. There are countable
sets `B` and `C` that contain `M` such that `B` is independent from `C` over `M`, but the
restrictions of `p` to `B` and of `q` to `C` have no common realization. Moreover, for no conjugate
`B'` of `B` over `M` the restrictions of `p` to `B'` and of `q` to `C` have a common realization
that is independent from `B' ∪ C` over `M`. -/
theorem main_hahnField :
    (Language.ring.completeTheory F⟦ℚ⟧).IsComplete ∧
      (Language.ring.completeTheory F⟦ℚ⟧).IsNTP2 ∧
      ∀ (κ : Cardinal.{0}) (U : (Language.ring.completeTheory F⟦ℚ⟧).ModelType.{0, 0, 0}), ℵ₀ < κ →
        Language.ring.IsSaturated κ U →
          ∃ (M : Language.ring.ElementarySubstructure U)
            (p q : Language.ring.GlobalType U (Fin 1)), Countable M ∧ IsCounterexample M p q := by
  refine ⟨completeTheory.isComplete _ _, HahnField.isNTP2_hahnSeries ℚ F, fun κ U hκ hU => ?_⟩
  obtain ⟨M, P, hM, hP, h⟩ := exists_set_isCounterexample (F := F) hκ U hU
  have : Nontrivial P := by
    rw [← one_lt_iff_nontrivial, hP]
    exact one_lt_aleph0.trans ((cantor _).trans (cantor _))
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq⟩ := exists_pair_ne P
  exact ⟨M, p, q, hM, h p hp q hq fun h => hpq (Subtype.ext h)⟩

end P0045
