module

public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0021.Field.InterpretedExtension
public import TauCeti.ModelTheory.Saturation.Basic
import Formalized.Common.Monster.Saturated

/-!
# Structures that are interpreted in a saturated structure

Let `j : R → K` be an elementary embedding, and let `M₁` be the structure that is defined in `K` by
the formulas that interpret a structure `M` in `R` (`P0021.SameDefinition`). If `K` is
`κ`-saturated and `R` has fewer than `κ` elements, then `M₁` is `κ`-saturated
(`P0021.SameDefinition.isSaturated`). For a type over fewer than `κ` elements of `M₁` gives a family
of sets that are definable in `K` over fewer than `κ` parameters, and finitely many of these sets
have a common point.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language

universe u v u' v' w w' w''

namespace P0021

variable {L : Language.{u, v}} {R : Type w} {K : Type w''} [L.Structure R] [L.Structure K]
  {j : R ↪ₑ[L] K} {n : ℕ} {L' : Language.{u', v'}} [L'.IsRelational] {M : Type w'} [L'.Structure M]
  {M₁ : Type w''} [L'.Structure M₁] {C : Set (Fin n → R)} {p : (Fin n → R) → M}
  {C₁ : Set (Fin n → K)} {p₁ : (Fin n → K) → M₁}

/-- The relations of the structure `M₁` that are definable over a set `B` of parameters are
definable in `K` over the image of `R` and the coordinates of representatives of the elements of
`B`. -/
theorem SameDefinition.isDefinableSetOver_of_forall (h : SameDefinition j L' C p C₁ p₁) {B : Set M₁}
    {A : Set K} (hA : range j ⊆ A) (hB : ∀ b ∈ B, ∃ z ∈ C₁, p₁ z = b ∧ ∀ l, z l ∈ A) {k : ℕ}
    {S : Set (Fin k → M₁)} (hS : L'.IsDefinableSetOver B S) :
    L.IsDefinableSetOver A {z : Fin k × Fin n → K |
      (∀ i, (fun l => z (i, l)) ∈ C₁) ∧ (fun i => p₁ fun l => z (i, l)) ∈ S} := by
  obtain ⟨s, c, F, hc, hF, rfl⟩ := hS.exists_family
  choose ρ hρ hρ' hρA using fun i => hB (c i) (hc i)
  have hT : L'.IsDefinableSetOver (∅ : Set M₁) {w : Fin (s + k) → M₁ |
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)} := by
    change L'.DefinableOver _ fun w : Fin (s + k) → M₁ =>
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)
    fun_prop
  -- substitute the representatives of the parameters
  have hg : L.DefinableOver A fun (z : Fin k × Fin n → K) (q : Fin (s + k) × Fin n) =>
      Fin.addCases (motive := fun _ => K) (fun i => ρ i q.2) (fun i => z (i, q.2)) q.1 := by
    refine .pi ?_
    rintro ⟨i, l⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.addCases_left]
      exact .const ((L.dcl K).le_closure _ (hρA i l))
    · simp only [Fin.addCases_right]
      fun_prop
  refine (congrArg (L.DefinableOver A) (funext fun z => propext ?_)).mp
    (DefinableOver.comp ((h.isDefinableSetOver hT).mono hA) hg)
  have h₁ : (fun i => p₁ fun l => Fin.addCases (motive := fun _ => K) (fun i => ρ i l)
      (fun i => z (i, l)) (Fin.castAdd k i)) = c := funext fun i => by simp [hρ']
  simp only [mem_ofPred_eq, h₁, Fin.addCases_right]
  refine and_congr_left fun _ => ⟨fun h₂ i => by simpa using h₂ (Fin.natAdd s i), fun h₂ => ?_⟩
  refine Fin.addCases (fun i => ?_) fun i => ?_
  · simpa using hρ i
  · simpa using h₂ i

/-- The structure `M₁` is interpreted in `K`. -/
def SameDefinition.inducedReduct (h : SameDefinition j L' C p C₁ p₁) :
    Trichotomy.InducedReduct L K L' M₁ where
  n := n
  carrier := C₁
  proj := p₁
  surjOn := h.surjOn₁
  definable _ _ hS := isDefinableSetOver_iff_definable.1 (h.isDefinableSetOver_of_forall
    (subset_univ _) (fun b _ => by
      obtain ⟨z, hz, hz'⟩ := h.surjOn₁ (mem_univ b)
      exact ⟨z, hz, hz', fun _ => mem_univ _⟩) (isDefinableSetOver_iff_definable.2 hS))

/-- **Saturation.** If `K` is saturated, then the structure `M₁` is saturated. -/
theorem SameDefinition.isSaturated [Nonempty M₁] (h : SameDefinition j L' C p C₁ p₁)
    {κ : Cardinal.{w''}} (hK : L.IsSaturated κ K) (hκ : ℵ₀ < κ) (hj : #(range j) < κ) :
    L'.IsSaturated κ M₁ := by
  classical
  refine ⟨fun {ι} a ha => ?_⟩
  let : (constantsOn ι).Structure M₁ := constantsOn.structure a
  intro q
  -- the sentences of `q` as formulas with the variables `ι` for the parameters
  let c (σ : L'[[ι]][[Unit]].Sentence) : L'.Formula (ι ⊕ Unit) :=
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
  have hc (σ : L'[[ι]][[Unit]].Sentence) (x : Unit → M₁) : (c σ).Realize (Sum.elim a x) ↔
      σ ∈ (L'[[ι]].completeTheory M₁).typeOf x :=
    BoundedFormula.realize_constantsVarsEquiv.trans Theory.CompleteType.mem_typeOf.symm
  -- representatives of the parameters
  choose ρ hρ hρ' using fun m : M₁ => h.surjOn₁ (mem_univ m)
  let A : Set K := range j ∪ ⋃ i, range (ρ (a i))
  have hA : #A < κ := by
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hj ?_)
    refine (mk_iUnion_le _).trans_lt (mul_lt_of_lt hκ.le ha ?_)
    exact lt_of_le_of_lt (ciSup_le' fun i => (finite_range (ρ (a i))).mk_lt_aleph0.le) hκ
  have hX (σ : L'[[ι]][[Unit]].Sentence) : A.Definable L
      {z : Fin n → K | z ∈ C₁ ∧ (c σ).Realize (Sum.elim a fun _ => p₁ z)} := by
    have h₁ : L'.IsDefinableSetOver (range a)
        {v : Fin 1 → M₁ | (c σ).Realize (Sum.elim a fun _ => v 0)} := by
      refine isDefinableSetOver_iff_definable.2 (definable_iff_exists_formula_sum.2
        ⟨(c σ).relabel (Sum.map (rangeFactorization a) fun _ => 0), Set.ext fun v => ?_⟩)
      rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      rcases i with i | i <;> rfl
    have h₂ := h.isDefinableSetOver_of_forall (A := A) subset_union_left (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hρ _, hρ' _, fun l => .inr (mem_iUnion.2 ⟨i, mem_range_self l⟩)⟩) h₁
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp
      (DefinableOver.comp h₂ (g := fun (z : Fin n → K) (q : Fin 1 × Fin n) => z q.2)
        (by fun_prop)))
    exact ⟨fun h => ⟨h.1 0, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩
  obtain ⟨z, hz⟩ := hK.iInter_nonempty hκ.le hA (J := Fin n) (lift_mk_lt_of_finite hκ.le)
    (γ := {σ // σ ∈ q}) (fun σ => hX σ) fun s => by
      obtain ⟨x, hx⟩ := q.exists_forall_mem_typeOf (s.image Subtype.val) (by
        intro σ hσ
        obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hσ
        exact σ.2)
      refine ⟨ρ (x ()), mem_iInter₂.2 fun σ hσ => ⟨hρ _, ?_⟩⟩
      rw [hρ']
      exact (hc σ x).2 (hx σ (Finset.mem_image_of_mem _ hσ))
  have hz' (σ : L'[[ι]][[Unit]].Sentence) (hσ : σ ∈ q) :
      σ ∈ (L'[[ι]].completeTheory M₁).typeOf fun _ => p₁ z :=
    (hc σ _).1 (mem_iInter.1 hz ⟨σ, hσ⟩).2
  refine ⟨inferInstance, fun _ => p₁ z, SetLike.ext fun σ => ⟨fun hσ => ?_, hz' σ⟩⟩
  by_contra hn
  exact (Theory.CompleteType.not_mem_iff _ σ).1 (hz' _ ((q.not_mem_iff σ).2 hn)) hσ

end P0021
