module

public import Formalized.Common.AutomorphismGroup
public import Formalized.Common.FinitelyManyTypes
import Formalized.Common.Hyperimaginary.TypeDefinable
import Mathlib.Tactic.Group

/-!
# Invariant sets in homogeneous structures with finitely many types

Let `M` be a structure whose theory has only finitely many complete types of `k`-tuples, for every
number `k`, and suppose that any two finite tuples of the same type are conjugate under an
automorphism of `M`. Countable models of countably categorical theories and monster models of such
theories have this property.

* `FirstOrder.Language.definable_of_forall_equiv`: a set of finite tuples that is invariant under
  all automorphisms over a finite set `A` is definable over `A`.
* `FirstOrder.Language.exists_isImaginary_smul_eq_iff`: if a group of automorphisms contains all
  automorphisms that fix a given finite tuple, then it is the stabilizer of an imaginary.
* `FirstOrder.Language.IsMonster.exists_mem_fixGroup_of_finite`: compactness for automorphisms of a
  monster model that fix a small set of hyperimaginaries. Here the single conditions depend only on
  the values of the automorphism at finitely many elements.
-/

@[expose] public section

universe u v w l u₁

open Cardinal MulAction

namespace FirstOrder.Language

open scoped AutGroup

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]

/-- Let the theory of `M` have only finitely many complete types of `k`-tuples for every `k`, and
let any two finite tuples of the same type be conjugate. If a set of finite tuples is invariant
under all automorphisms that fix the elements of a finite set `A`, then it is definable over `A`. -/
theorem definable_of_forall_equiv
    (hT : ∀ k : ℕ, Finite ((L.completeTheory M).CompleteType (Fin k)))
    (hM : ∀ (k : ℕ) (a b : Fin k → M), L.SameType a b → ∃ σ : M ≃[L] M, ∀ i, σ (a i) = b i)
    {A : Set M} (hA : A.Finite) {ι : Type u₁} [Finite ι] {X : Set (ι → M)}
    (hX : ∀ σ : M ≃[L] M, (∀ c ∈ A, σ c = c) → ∀ x ∈ X, σ ∘ x ∈ X) : A.Definable L X := by
  have := hA.to_subtype
  have hmod : M ⊨ L.completeTheory M := inferInstance
  have := Fintype.ofFinite (A ⊕ ι)
  let e := Fintype.equivFin (A ⊕ ι)
  have := hT (Fintype.card (A ⊕ ι))
  -- the sets of all tuples with a given type over `A`
  let v : (ι → M) → A ⊕ ι → M := fun x => Sum.elim (↑) x
  let D : (ι → M) → Set (ι → M) := fun x => {y | L.SameType (v x) (v y)}
  have hD : ∀ x, A.Definable L (D x) := fun x => by
    obtain ⟨θ, hθ, hθ'⟩ := Theory.exists_formula_sameType hT hmod (v x)
    exact Set.definable_iff_exists_formula_sum.2
      ⟨θ, Set.ext fun y => ⟨fun h => (h θ).1 hθ, fun h => hθ' hmod _ h⟩⟩
  have hfin : (Set.range D).Finite := by
    let t : (ι → M) → (L.completeTheory M).CompleteType (Fin (Fintype.card (A ⊕ ι))) :=
      fun x => (L.completeTheory M).typeOf (v x ∘ e.symm)
    classical
    let F : (L.completeTheory M).CompleteType (Fin (Fintype.card (A ⊕ ι))) → Set (ι → M) :=
      fun p => if h : ∃ x, t x = p then D h.choose else ∅
    refine (Set.finite_range F).subset ?_
    rintro _ ⟨x, rfl⟩
    have hex : ∃ y, t y = t x := ⟨x, rfl⟩
    refine ⟨t x, ?_⟩
    simp only [F, dite_eq_left hex]
    have h : L.SameType (v hex.choose ∘ e.symm) (v x ∘ e.symm) := fun φ => by
      rw [← Theory.CompleteType.formula_mem_typeOf (T := L.completeTheory M),
        ← Theory.CompleteType.formula_mem_typeOf (T := L.completeTheory M)]
      exact iff_of_eq (congrArg (Formula.equivSentence φ ∈ ·) hex.choose_spec)
    have h' : L.SameType (v hex.choose) (v x) := by simpa [Function.comp_assoc] using h.comp e
    exact Set.ext fun y => ⟨fun hy => h'.symm.trans hy, fun hy => h'.trans hy⟩
  -- `X` is the union of some of these sets
  have hXD : Xᶜ = ⋂₀ ((fun Y => Yᶜ) '' (D '' X)) := by
    ext y
    simp only [Set.mem_compl_iff, Set.sInter_image, Set.mem_image, Set.iInter_exists,
      Set.biInter_and', Set.iInter_iInter_eq_right, Set.mem_iInter]
    refine ⟨fun hy x hx hxy => hy ?_, fun h hy => h y hy (SameType.refl _)⟩
    have h : L.SameType (v x ∘ e.symm) (v y ∘ e.symm) := SameType.comp hxy e.symm
    obtain ⟨σ, hσ⟩ := hM _ _ _ h
    have hσ' : ∀ i, σ (v x i) = v y i := fun i => by simpa using hσ (e i)
    have := hX σ (fun c hc => hσ' (.inl ⟨c, hc⟩)) x hx
    rwa [show σ ∘ x = y from funext fun i => hσ' (.inr i)] at this
  rw [← compl_compl X, hXD]
  refine (Set.Definable.sInter_of_finite ((hfin.subset (Set.image_subset_range D X)).image _)
    ?_).compl
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  exact (hD x).compl

/-- Let the theory of `M` have only finitely many complete types of `k`-tuples for every `k`, and
let any two finite tuples of the same type be conjugate. If a group `K` of automorphisms contains
all automorphisms that fix the finite tuple `t`, then `K` is the stabilizer of an imaginary. -/
theorem exists_isImaginary_smul_eq_iff
    (hT : ∀ k : ℕ, Finite ((L.completeTheory M).CompleteType (Fin k)))
    (hM : ∀ (k : ℕ) (a b : Fin k → M), L.SameType a b → ∃ σ : M ≃[L] M, ∀ i, σ (a i) = b i)
    {J : Type l} [Finite J] (t : J → M) (K : Subgroup (M ≃[L] M))
    (hK : ∀ σ : M ≃[L] M, (∀ j, σ (t j) = t j) → σ ∈ K) :
    ∃ e : Hyperimaginary.{u, v, w, l} L M, e.IsImaginary ∧ ∀ σ : M ≃[L] M, σ • e = e ↔ σ ∈ K := by
  -- automorphisms that agree on `t`
  have hK' : ∀ σ τ : M ≃[L] M, σ ∘ t = τ ∘ t → σ⁻¹ * τ ∈ K := fun σ τ h => hK _ fun j => by
    rw [aut_mul_apply, ← show σ (t j) = τ (t j) from congrFun h j, aut_inv_apply_self]
  let r : Setoid (J → M) :=
    { r := fun x y => x = y ∨ ∃ σ τ : M ≃[L] M, x = σ ∘ t ∧ y = τ ∘ t ∧ σ⁻¹ * τ ∈ K
      iseqv := by
        refine ⟨fun x => .inl rfl, ?_, ?_⟩
        · rintro x y (rfl | ⟨σ, τ, rfl, rfl, h⟩)
          · exact .inl rfl
          · refine .inr ⟨τ, σ, rfl, rfl, ?_⟩
            simpa using K.inv_mem h
        · rintro x y z (rfl | ⟨σ, τ, rfl, rfl, h⟩) h'
          · exact h'
          · rcases h' with rfl | ⟨σ', τ', h₁, rfl, h₂⟩
            · exact .inr ⟨σ, τ, rfl, rfl, h⟩
            · refine .inr ⟨σ, τ', rfl, rfl, ?_⟩
              have h₃ : σ⁻¹ * τ' = (σ⁻¹ * τ) * (τ⁻¹ * σ') * (σ'⁻¹ * τ') := by group
              rw [h₃]
              exact K.mul_mem (K.mul_mem h (hK' _ _ h₁)) h₂ }
  have hdef : (∅ : Set M).Definable L {x : J ⊕ J → M | r (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
    refine definable_of_forall_equiv hT hM Set.finite_empty fun ρ _ x hx => ?_
    rcases hx with hx | ⟨σ, τ, h₁, h₂, h₃⟩
    · exact .inl (congrArg (ρ ∘ ·) hx)
    · refine .inr ⟨ρ * σ, ρ * τ, congrArg (ρ ∘ ·) h₁, congrArg (ρ ∘ ·) h₂, ?_⟩
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let S : HyperSort.{u, v, w, l} L M := ⟨J, r, hdef.typeDefinable⟩
  refine ⟨Hyperimaginary.of S t, ⟨inferInstanceAs (Finite J), hdef⟩, fun σ => ?_⟩
  rw [hyper_smul_def, Hyperimaginary.map_of, Hyperimaginary.of_eq_of]
  constructor
  · rintro (h | ⟨σ', τ', h₁, h₂, h₃⟩)
    · exact hK σ fun j => congrFun h j
    · have h₄ : σ = (1⁻¹ * τ') * (σ'⁻¹ * τ')⁻¹ * (σ⁻¹ * σ')⁻¹ := by group
      rw [h₄]
      exact K.mul_mem (K.mul_mem (hK' _ _ h₂) (K.inv_mem h₃)) (K.inv_mem (hK' _ _ h₁))
  · intro h
    exact .inr ⟨σ, 1, rfl, rfl, by simpa using h⟩

/-! ### Compactness -/

variable {𝕄 : Type (l + 1)} [L.Structure 𝕄] [Nonempty 𝕄]

/-- **Compactness for automorphisms.** Let `𝕄` be a monster model of a theory with only finitely
many complete types of `k`-tuples for every `k`. Let `P i` be a small family of conditions on
automorphisms of `𝕄` with the following property: there are finite sets `U i` and `V i` such that
`P i σ` depends only on the values of `σ` at the elements of `U i`, and `P i σ` implies
`P i (ρ * σ)` if `ρ` fixes the elements of `V i`. Let `X` be a small set of hyperimaginaries. If any
finitely many conditions are satisfied by an automorphism that fixes `X`, then all conditions
together are satisfied by such an automorphism. -/
theorem IsMonster.exists_mem_fixGroup_of_finite (h : L.IsMonster univ.{l, l + 1} 𝕄)
    (hT : ∀ k : ℕ, Finite ((L.completeTheory 𝕄).CompleteType (Fin k)))
    (X : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) [Small.{l} X] {I : Type u₁} [Small.{l} I]
    (P : I → (𝕄 ≃[L] 𝕄) → Prop) {U V : I → Set 𝕄} (hU : ∀ i, (U i).Finite) (hV : ∀ i, (V i).Finite)
    (hP : ∀ i σ τ, P i σ → (∀ x ∈ U i, τ x = σ x) → P i τ)
    (hP' : ∀ i σ ρ, P i σ → (∀ y ∈ V i, ρ y = y) → P i (ρ * σ))
    (hfin : ∀ s : Finset I, ∃ σ ∈ fixGroup X, ∀ i ∈ s, P i σ) :
    ∃ σ ∈ fixGroup X, ∀ i, P i σ := by
  have hhom : ∀ (k : ℕ) (a b : Fin k → 𝕄), L.SameType a b → ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i :=
    fun k a b hab => h.exists_equiv_of_sameType (lift_mk_lt_lift_univ _) hab
  have := fun i => (hU i).countable.to_subtype
  have := fun i => (hV i).countable.to_subtype
  let W : Set 𝕄 := (⋃ e : X, Set.range e.1.rep) ∪ ⋃ i, U i
  let A : Set 𝕄 := W ∪ ⋃ i, V i
  have hW : ∀ e ∈ X, Set.range e.rep ⊆ W := fun e he =>
    (Set.subset_iUnion (fun e : X => Set.range e.1.rep) ⟨e, he⟩).trans Set.subset_union_left
  have hUW : ∀ i, U i ⊆ W := fun i => (Set.subset_iUnion U i).trans Set.subset_union_right
  let Z : Option I → Set (W → 𝕄) := fun i => i.elim
    {x | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ X ∧ ∀ w : W, σ w = x w}
    fun i => {x | ∃ σ : 𝕄 ≃[L] 𝕄, P i σ ∧ ∀ u : U i, σ u = x ⟨u, hUW i u.2⟩}
  obtain ⟨x, hx⟩ : (⋂ i, Z i).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le (A := A)
      (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (_ | i)
      · exact (h.typeDefinable_setOf_conjugate hW).mono Set.subset_union_left
      · have := (hU i).to_subtype
        have h₁ : (V i).Definable L
            {y : U i → 𝕄 | ∃ σ : 𝕄 ≃[L] 𝕄, P i σ ∧ ∀ u : U i, σ u = y u} := by
          refine definable_of_forall_equiv hT hhom (hV i) ?_
          rintro ρ hρ y ⟨σ, hσ, hy⟩
          exact ⟨ρ * σ, hP' i σ ρ hσ hρ, fun u => congrArg ρ (hy u)⟩
        exact (h₁.preimage_comp fun u : U i => (⟨u, hUW i u.2⟩ : W)).typeDefinable.mono
          ((Set.subset_iUnion V i).trans Set.subset_union_right)
    · obtain ⟨σ, hσ, hσs⟩ := hfin s.eraseNone
      refine ⟨σ ∘ (↑), Set.mem_iInter₂.2 ?_⟩
      rintro (_ | i) hi
      · exact ⟨σ, hσ, fun _ => rfl⟩
      · exact ⟨σ, hσs i (Finset.mem_eraseNone.2 hi), fun _ => rfl⟩
  rw [Set.mem_iInter] at hx
  obtain ⟨σ, hσ, hσx⟩ := hx none
  refine ⟨σ, hσ, fun i => ?_⟩
  obtain ⟨τ, hτ, hτx⟩ := hx (some i)
  exact hP i τ σ hτ fun u hu => (hσx ⟨u, hUW i hu⟩).trans (hτx ⟨u, hu⟩).symm

end FirstOrder.Language
