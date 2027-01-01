module

public import Formalized.Common.Simple.Sequences

/-!
# Type-definable sets in a monster model

A set of tuples is type-definable over `D` if it is defined by a set of formulas with parameters
from `D`. This is the case if and only if the set is closed under limits of types over `D`. With
this criterion we show that some sets are type-definable.

* `FirstOrder.Language.typeDefinable_of_forall_realizesLimit`: the criterion.
* `Set.TypeDefinable.union`, `Set.TypeDefinable.exists_sumElim`: unions and projections of
  type-definable sets.
* `FirstOrder.Language.typeDefinable_setOf_isIndiscernibleSeq`: the set of all indiscernible
  sequences.
* `FirstOrder.Language.typeDefinable_setOf_forkIndep`: let the theory be simple. The tuples
  `(x, z, d)` such that `(x, d)` has a given type and `d` is independent from `z` over `x` form a
  type-definable set.
* `FirstOrder.Language.IsExtraction.mem_of_typeDefinable`: a type-definable property of all
  subsequences of a sequence passes to the indiscernible sequences that are extracted from it.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {D : Set 𝕄} {γ : Type u₁} {δ : Type u₂}

/-- Let `X` be a type-definable set over `D` of sequences of tuples, and let `a'` be an
indiscernible sequence over `D` that is extracted from the sequence `a`. If all subsequences of `a`
belong to `X`, then `a'` belongs to `X`. -/
theorem IsExtraction.mem_of_typeDefinable {a a' : ℕ → γ → 𝕄} (h : L.IsExtraction D a a')
    {X : Set (ℕ × γ → 𝕄)} (hX : D.TypeDefinable L X)
    (ha : ∀ g : ℕ → ℕ, StrictMono g → (fun p : ℕ × γ => a (g p.1) p.2) ∈ X) :
    (fun p : ℕ × γ => a' p.1 p.2) ∈ X := by
  obtain ⟨Φ, rfl⟩ := typeDefinable_iff_exists_formula.1 hX
  intro φ hφ
  by_contra hφ'
  obtain ⟨g, hg, h'⟩ := h.exists_strictMono_realize φ.not (d := ((↑) : D → 𝕄)) (fun i => i.2)
    (Formula.realize_not.2 hφ')
  exact Formula.realize_not.1 h' (ha g hg φ hφ)

/-- A set of tuples is type-definable over `D` if it is closed under limits of types over `D`. -/
theorem typeDefinable_of_forall_realizesLimit {X : Set (γ → 𝕄)}
    (h : ∀ (𝒰 : Ultrafilter (γ → 𝕄)) (a : γ → 𝕄), (∀ᶠ x in 𝒰, x ∈ X) → L.RealizesLimit 𝒰 D a →
      a ∈ X) : D.TypeDefinable L X := by
  refine typeDefinable_iff_forall_mem.2 fun a ha => ?_
  obtain ⟨𝒰, h𝒰, hlim⟩ := exists_ultrafilter_realizesLimit (L := L) (B := D)
    (𝓕 := Filter.principal X) (a := a) fun φ hφ => Filter.frequently_principal.2 (by
      by_contra! hno
      have := ha {x | (φ.relabel Sum.swap).not.Realize (Sum.elim (↑) x)}
        (definable_iff_exists_formula_sum.2 ⟨_, rfl⟩) fun x hx => by
          rw [mem_ofPred_eq, Formula.realize_not, Formula.realize_relabel, Sum.elim_swap]
          exact hno x hx
      rw [mem_ofPred_eq, Formula.realize_not, Formula.realize_relabel, Sum.elim_swap] at this
      exact this hφ)
  exact h 𝒰 a (h𝒰 (Filter.mem_principal_self X)) hlim

/-- The union of two type-definable sets is type-definable. -/
theorem _root_.Set.TypeDefinable.union {X Y : Set (γ → 𝕄)} (hX : D.TypeDefinable L X)
    (hY : D.TypeDefinable L Y) : D.TypeDefinable L (X ∪ Y) :=
  typeDefinable_of_forall_realizesLimit fun 𝒰 a h𝒰 ha => by
    obtain h | h := Ultrafilter.eventually_or.1 h𝒰
    · exact .inl (ha.mem_of_typeDefinable hX h)
    · exact .inr (ha.mem_of_typeDefinable hY h)

/-- The set of all indiscernible sequences over the empty set is type-definable. -/
theorem typeDefinable_setOf_isIndiscernibleSeq :
    (∅ : Set 𝕄).TypeDefinable L
      {x : ℕ × δ → 𝕄 | L.IsIndiscernibleSeq ∅ fun n i => x (n, i)} := by
  refine typeDefinable_of_forall_realizesLimit fun 𝒰 a h𝒰 ha => ?_
  change L.IsIndiscernibleSeq ∅ fun n i => a (n, i)
  refine isIndiscernibleSeq_empty_iff.2 fun n f f' hf hf' φ => ?_
  let ψ : L.Formula (ℕ × δ) :=
    (φ.relabel fun p => (f p.1, p.2)).iff (φ.relabel fun p => (f' p.1, p.2))
  have hψ (x : ℕ × δ → 𝕄) : ψ.Realize x ↔
      (φ.Realize (fun p => x (f p.1, p.2)) ↔ φ.Realize fun p => x (f' p.1, p.2)) := by
    simp only [ψ, Formula.realize_iff, Formula.realize_relabel]
    exact Iff.rfl
  refine (hψ a).1 (ha.mem_of_typeDefinable (X := {x | ψ.Realize x})
    (Definable.typeDefinable (empty_definable_iff.2 ⟨ψ, rfl⟩)) (h𝒰.mono fun x hx => ?_))
  exact (hψ x).2 (isIndiscernibleSeq_empty_iff.1 (mem_ofPred.1 hx) n f f' hf hf' φ)

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

/-- In a monster model, projections of type-definable sets are type-definable. -/
theorem _root_.Set.TypeDefinable.exists_sumElim [SmallerThan κ D] [SmallerThan κ γ]
    [SmallerThan κ δ] {X : Set (γ ⊕ δ → 𝕄)} (hX : D.TypeDefinable L X) :
    D.TypeDefinable L {x : γ → 𝕄 | ∃ y : δ → 𝕄, Sum.elim x y ∈ X} := by
  refine typeDefinable_of_forall_realizesLimit fun 𝒰 a h𝒰 ha => ?_
  obtain ⟨x₀, y₀, -⟩ := h𝒰.exists
  have h (x : γ → 𝕄) : ∃ y : δ → 𝕄, (∃ y, Sum.elim x y ∈ X) → Sum.elim x y ∈ X := by
    by_cases h : ∃ y, Sum.elim x y ∈ X
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨y₀, fun h' => absurd h' h⟩
  choose y hy using h
  obtain ⟨z, hz⟩ := exists_realizesLimit L (𝒰.map fun x => Sum.elim x (y x)) D
  have h₁ : L.RealizesLimit 𝒰 D (z ∘ Sum.inl) := by
    have := hz.comp Sum.inl
    rwa [Ultrafilter.map_map, show ((fun x : γ ⊕ δ → 𝕄 => x ∘ Sum.inl) ∘
      fun x => Sum.elim x (y x)) = id from rfl, Ultrafilter.map_id] at this
  obtain ⟨θ, hθ, hθz⟩ := h₁.conjOver ha
  refine ⟨θ ∘ z ∘ Sum.inr, ?_⟩
  have := (hz.image hθ).mem_of_typeDefinable hX (h𝒰.mono fun x hx => hy x hx)
  rwa [← Sum.elim_comp_inl_inr (θ ∘ z), Function.comp_assoc, Function.comp_assoc, hθz] at this

/-- Nonforking is a closed condition, if the type over the base is fixed: the tuples `(x, z, d)`
such that `(x, d)` has the type of `(m, a)` and `d` is independent from `z` over `x` form a
type-definable set. This uses a Morley sequence in the type of `a` over `m`. -/
theorem typeDefinable_setOf_forkIndep [IsSimpleIn L 𝕄] {ι : Type u₃} [SmallerThan κ ι]
    [SmallerThan κ γ] (a : γ → 𝕄) (m : ι → 𝕄) :
    (∅ : Set 𝕄).TypeDefinable L {w : (ι ⊕ ι) ⊕ γ → 𝕄 | ∃ σ : 𝕄 ≃[L] 𝕄,
      (∀ i, σ (m i) = w (.inl (.inl i))) ∧ (∀ g, σ (a g) = w (.inr g)) ∧
        L.ForkIndep (range fun i => w (.inl (.inl i))) (range fun g => w (.inr g))
          (range fun i => w (.inl (.inr i)))} := by
  obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L (range m) a
  let f₁ : (ι ⊕ γ) ⊕ (ℕ × γ) → ((ι ⊕ ι) ⊕ γ) ⊕ (ℕ × γ) :=
    Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) fun g => .inl (.inr g)) Sum.inr
  let f₂ : ℕ × ((ι ⊕ ι) ⊕ γ) → ((ι ⊕ ι) ⊕ γ) ⊕ (ℕ × γ) :=
    fun p => Sum.elim (fun i => .inl (.inl i)) (fun g => .inr (p.1, g)) p.2
  have key := (((typeDefinable_setOf_sameTypeOver (L := L) (A := ∅)
    (Sum.elim (Sum.elim m a) fun p : ℕ × γ => c p.1 p.2)).preimage_comp f₁).inter
      ((typeDefinable_setOf_isIndiscernibleSeq (L := L) (𝕄 := 𝕄)
        (δ := (ι ⊕ ι) ⊕ γ)).preimage_comp f₂)).exists_sumElim
  have hf₂ (w : (ι ⊕ ι) ⊕ γ → 𝕄) (I : ℕ × γ → 𝕄) : (fun n i => Sum.elim w I (f₂ (n, i))) =
      fun n => Sum.elim (fun i => w (.inl i)) fun g => I (n, g) :=
    funext fun n => funext fun i => by rcases i with i | g <;> rfl
  convert key using 1
  ext w
  constructor
  · rintro ⟨σ, hσm, hσa, h⟩
    have hX : σ '' range m = range fun i => w (.inl (.inl i)) := by
      rw [← range_comp]
      exact congrArg range (funext hσm)
    have hd : σ ∘ c 0 = fun g => w (.inr g) := by
      rw [hc₀]
      exact funext hσa
    have hcσ := hc.image σ
    rw [hX] at hcσ
    obtain ⟨ρ, hρ, hρc, -⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq_entries
      (c := fun i => σ ∘ c i) (by rw [hd]; exact ForkIndep.symm h)
        (isMorleySequenceOver_iff.1 hcσ).1
    rw [hd] at hρ
    refine ⟨fun p => ρ (σ (c p.1 p.2)), ?_, ?_⟩
    · have := (ρ.comp σ).sameTypeOver (A := ∅) (by simp)
        (Sum.elim (Sum.elim m a) fun p : ℕ × γ => c p.1 p.2)
      have he : (ρ.comp σ) ∘ (Sum.elim (Sum.elim m a) fun p : ℕ × γ => c p.1 p.2) =
          (Sum.elim w fun p : ℕ × γ => ρ (σ (c p.1 p.2))) ∘ f₁ := by
        funext p
        obtain ((i | g) | p) := p
        · exact (congrArg ρ (hσm i)).trans (hρ _ (.inl ⟨i, rfl⟩))
        · exact (congrArg ρ (hσa g)).trans (hρ _ (.inr ⟨g, rfl⟩))
        · rfl
      rwa [he] at this
    · have h' : L.IsIndiscernibleSeq (∅ ∪ range fun i => w (.inl i)) fun n => ρ ∘ σ ∘ c n := by
        refine hρc.mono ?_
        rintro _ (h | ⟨i | i, rfl⟩)
        · exact absurd h (notMem_empty _)
        · exact .inl ⟨i, rfl⟩
        · exact .inr ⟨i, rfl⟩
      have := h'.sumElim_const
      change L.IsIndiscernibleSeq ∅ fun n i => Sum.elim w _ (f₂ (n, i))
      rwa [hf₂]
  · rintro ⟨I, h₁, h₂⟩
    obtain ⟨σ, -, hσ⟩ := conjOver_iff_sameTypeOver.2 h₁
    have hσm (i) : σ (m i) = w (.inl (.inl i)) := congr_fun hσ (.inl (.inl i))
    have hσa (g) : σ (a g) = w (.inr g) := congr_fun hσ (.inl (.inr g))
    have hσI : (fun n => σ ∘ c n) = fun n g => I (n, g) :=
      funext fun n => funext fun g => congr_fun hσ (.inr (n, g))
    have hX : σ '' range m = range fun i => w (.inl (.inl i)) := by
      rw [← range_comp]
      exact congrArg range (funext hσm)
    have hcσ := hc.image σ
    rw [hX, hσI] at hcσ
    have h₃ : L.IsIndiscernibleSeq (∅ ∪ range fun i => w (.inl i)) fun n g => I (n, g) := by
      refine IsIndiscernibleSeq.of_sumElim_const ?_
      rw [← hf₂]
      exact h₂
    refine ⟨σ, hσm, hσa, ?_⟩
    have h₄ := hcσ.forkIndep_of_isIndiscernibleSeq (D := range fun i => w (.inl (.inr i)))
      (h₃.mono (by
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact .inr ⟨.inl i, rfl⟩
        · exact .inr ⟨.inr i, rfl⟩))
    refine (ForkIndep.symm h₄).mono_left ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨0, mem_univ _, g, ?_⟩
    have h₅ : σ (c 0 g) = I (0, g) := congr_fun (congr_fun hσI 0) g
    rw [hc₀] at h₅
    exact h₅.symm.trans (hσa g)

end FirstOrder.Language
