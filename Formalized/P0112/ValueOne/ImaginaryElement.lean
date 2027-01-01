module

public import Formalized.P0112.ValueOne.Quotient
public import Formalized.Common.Monster.Imaginary
import Formalized.Common.Monster.Code
import Formalized.Common.Hyperimaginary.Forking
import Formalized.Common.Simple.Sequences
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The imaginary element

Let `F` be an equivalence relation as in `Formalized.P0112.ValueOne.EquivOn`, on the set of the
conjugates of `y₀` over `A`, and let `R` be the definable relation of
`P0112.exists_definable_fibres`. We consider the code `e` of the definable set `{z | (y₀, z) ∈ R}`.
If no member of the class of `y₀` is independent from `y₀` over `A`, then `e` is not algebraic over
`A`. But `e` is algebraic over every set `D ⊇ A` such that all sequences of conjugates of `y₀` over
`D` that are indiscernible over `D` are linked (`P0112.exists_imaginary`).
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {A : Set 𝕄}
  {α : Type u₁} {β : Type u₂} {y₀ : α → 𝕄} {F : (α → 𝕄) → (α → 𝕄) → Prop}
  [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A]

include κ

/-- The code of the fibre of `y₀` is algebraic over every set over which conjugates of `y₀` are
linked, but not over `A`. -/
theorem exists_imaginary_of_fibres [IsSimpleIn L 𝕄] [Finite α] (hF : IsEquivOn L A y₀ F)
    (hdep : ∀ x, F x y₀ → ¬ L.ForkIndep A (range x) (range y₀)) {R : Set (α ⊕ α → 𝕄)}
    (hR : A.Definable L R)
    (hlink : ∀ y y', Link L A F y y' → ∀ z, Sum.elim y z ∈ R ↔ Sum.elim y' z ∈ R)
    (hnear : ∀ y, L.ConjOver A y₀ y → (∀ z, Sum.elim y₀ z ∈ R ↔ Sum.elim y z ∈ R) →
      Near L A F y₀ y) :
    ∃ e : Imaginary L 𝕄, e ∉ L.aclEq A ∧ ∀ D : Set 𝕄, SmallerThan κ D → A ⊆ D →
      (∀ I : ℕ → α → 𝕄, L.IsIndiscernibleSeq D I → L.ConjOver D y₀ (I 0) →
        Link L A F (I 0) (I 1)) → e ∈ L.aclEq D := by
  have hfib (y : α → 𝕄) : (A ∪ range y).Definable L {z : α → 𝕄 | Sum.elim y z ∈ R} := by
    obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hR
    refine definable_iff_exists_formula_sum.2 ⟨φ.relabel (Sum.elim (fun a => .inl ⟨a.1, .inl a.2⟩)
      (Sum.elim (fun i => .inl ⟨y i, .inr ⟨i, rfl⟩⟩) Sum.inr)), ?_⟩
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with a | i | i <;> rfl
  obtain ⟨e, he⟩ := Imaginary.exists_code ((hfib y₀).mono (subset_univ _))
  -- two conjugates of `e` over `A` are equal if and only if the fibres are equal
  have key {σ τ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) (hτ : τ.Fixes A) :
      e.map σ = e.map τ ↔ ∀ z, Sum.elim (σ ∘ y₀) z ∈ R ↔ Sum.elim (τ ∘ y₀) z ∈ R := by
    have h {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) (z : α → 𝕄) :
        Sum.elim y₀ (σ.symm ∘ z) ∈ R ↔ Sum.elim (σ ∘ y₀) z ∈ R := by
      have := hR.equiv_comp_mem_iff σ hσ (Sum.elim y₀ (σ.symm ∘ z))
      rw [Sum.comp_elim, Equiv.comp_symm_comp] at this
      exact this.symm
    rw [he]
    exact forall_congr' fun z => iff_congr (h hσ z) (h hτ z)
  refine ⟨e, fun hA => ?_, fun D _ hAD hD => ?_⟩
  · -- a Morley sequence of conjugates of `y₀`; two members have the same fibre
    obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L A y₀
    obtain ⟨hind, hmor⟩ := isMorleySequenceOver_iff.1 hc
    choose σ hσ hσc using fun i => hind.conjOver 0 i
    rw [hc₀] at hσc
    obtain ⟨i, j, hij, h⟩ : ∃ i j, i < j ∧ e.map (σ i) = e.map (σ j) := by
      have := (mem_aclEq_iff.1 hA).to_subtype
      obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ =>
        (⟨e.map (σ i), σ i, hσ i, rfl⟩ : {e' | ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ e.map σ = e'})
      obtain hij | hij := hij.lt_or_gt
      exacts [⟨i, j, hij, congrArg Subtype.val h⟩, ⟨j, i, hij, congrArg Subtype.val h.symm⟩]
    have h₁ : L.ForkIndep A (range (c j)) (range (c i)) :=
      (hmor j).mono_right fun _ ⟨k, hk⟩ => ⟨i, hij, k, hk⟩
    -- we move the two members such that the first one becomes `y₀`
    have h₂ : ((σ i).symm.comp (σ j)).Fixes A := (hσ i).symm.comp (hσ j)
    have h₃ := (key (.refl A) h₂).1 (by
      rw [← Imaginary.map_map, ← h, Imaginary.map_map]
      congr 1
      ext x
      exact ((σ i).symm_apply_apply x).symm)
    obtain ⟨⟨x, hx, hxy⟩, -⟩ := hnear _ ⟨_, h₂, rfl⟩ h₃ y₀ _ (hF.refl (.refl A y₀))
      (hF.refl ⟨_, h₂, rfl⟩)
    have h₄ : L.ForkIndep A (range (((σ i).symm.comp (σ j)) ∘ y₀)) (range y₀) := by
      have := h₁.image_of_fixes forkSmall_isInvariant (hσ i).symm
      rwa [← range_comp, ← range_comp, ← hσc j, ← hσc i, Equiv.symm_comp_comp] at this
    exact hdep x hx (by indep only [h₄, hxy])
  · -- otherwise there is an indiscernible sequence with pairwise different fibres
    by_contra hno
    have hinf : {e' | ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes D ∧ e.map σ = e'}.Infinite := fun h =>
      hno (mem_aclEq_iff.2 h)
    let f := hinf.natEmbedding
    choose σ hσ hσf using fun n => (f n).2
    have hne {i j : ℕ} (hij : i ≠ j) : e.map (σ i) ≠ e.map (σ j) := by
      rw [hσf, hσf]
      exact fun h => hij (f.injective (Subtype.ext h))
    obtain ⟨I, hI⟩ := exists_isExtraction L (fun n => σ n ∘ y₀) D
    have hdef (i j : ℕ) : A.Definable L {w : (ℕ × α) ⊕ α → 𝕄 |
        w ∘ (Sum.elim (fun k => .inl (i, k)) Sum.inr : α ⊕ α → (ℕ × α) ⊕ α) ∈ R ∧
          w ∘ (Sum.elim (fun k => .inl (j, k)) Sum.inr : α ⊕ α → (ℕ × α) ⊕ α) ∉ R} :=
      (hR.preimage_comp _).inter (hR.preimage_comp _).compl
    have hX : D.TypeDefinable L ({w : ℕ × α → 𝕄 | L.ConjOver D y₀ fun k => w (0, k)} ∩
        ({w | ∃ z : α → 𝕄, Sum.elim (fun k => w (0, k)) z ∈ R ∧
            Sum.elim (fun k => w (1, k)) z ∉ R} ∪
          {w | ∃ z : α → 𝕄, Sum.elim (fun k => w (1, k)) z ∈ R ∧
            Sum.elim (fun k => w (0, k)) z ∉ R})) := by
      refine ((typeDefinable_setOf_conjOver (κ := κ) y₀).preimage_comp _).inter
        (Definable.typeDefinable (Definable.union ?_ ?_))
      · convert ((hdef 0 1).mono hAD).exists_tuple using 1
        ext w
        refine exists_congr fun z => and_congr (iff_of_eq (congrArg (· ∈ R) ?_))
          (iff_of_eq (congrArg (· ∉ R) ?_)) <;> funext k <;> rcases k with k | k <;> rfl
      · convert ((hdef 1 0).mono hAD).exists_tuple using 1
        ext w
        refine exists_congr fun z => and_congr (iff_of_eq (congrArg (· ∈ R) ?_))
          (iff_of_eq (congrArg (· ∉ R) ?_)) <;> funext k <;> rcases k with k | k <;> rfl
    obtain ⟨h₁, h₂⟩ := hI.mem_of_typeDefinable hX fun g hg => by
      refine ⟨⟨σ (g 0), hσ _, rfl⟩, ?_⟩
      have h := hne (hg zero_lt_one).ne
      rw [Ne, key ((hσ _).mono hAD) ((hσ _).mono hAD)] at h
      push Not at h
      obtain ⟨z, h | h⟩ := h
      · exact .inl ⟨z, h⟩
      · exact .inr ⟨z, h.2, h.1⟩
    have h₃ := hlink _ _ (hD I hI.isIndiscernibleSeq h₁)
    obtain ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩ := h₂
    · exact hz' ((h₃ z).1 hz)
    · exact hz' ((h₃ z).2 hz)

end P0112
