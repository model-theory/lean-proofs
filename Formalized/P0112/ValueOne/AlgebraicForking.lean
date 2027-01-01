module

public import Formalized.Common.Monster.ImaginaryForking
public import Formalized.Common.NSOP1.Sequences
public import Formalized.P0112.ValueOne.Defs
import Formalized.Common.NSOP1.Transfer
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Algebraic forking implies `F_Mb(p) = 1`

* `FirstOrder.Language.IsIndiscernibleSeq.forkIndep_of_imaginary`: let `a₀, a₁, …` be indiscernible
  over `A`, and suppose that `a₁` is independent from `a₀` over `A`. If some `aₙ` depends over `A`
  on `a₀, …, aₙ₋₁`, then there is no imaginary element in `acl^eq(Aaₙ) ∩ acl^eq(Aa₀…aₙ₋₁)` outside
  of `acl^eq(A)`.
* `P0112.CompleteType.HasAlgebraicForking.fMb_eq_one`: if `p` has algebraic forking, then
  `F_Mb(p) = 1`. This is due to J. Baldwin, J. Freitag and S. Mutchnik (arXiv:2405.08211,
  Proposition 2.1.10). It holds in every theory.
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄] [BigMonster L κ 𝕄]
  [RegularUncountable κ] {A : Set 𝕄} [SmallerThan κ A] {γ : Type u₁} [SmallerThan κ γ]

include κ

/-- Let `a₀, a₁, …` be indiscernible over `A` such that `a₁` is independent from `a₀` over `A`. Then
the imaginary elements that are algebraic over `A ∪ aₙ` and over `A ∪ a₀ … aₙ₋₁` are algebraic over
`A`. -/
theorem IsIndiscernibleSeq.mem_aclEq {a : ℕ → γ → 𝕄} (ha : L.IsIndiscernibleSeq A a)
    (h : L.ForkIndep A (range (a 1)) (range (a 0))) {n : ℕ} {e : Imaginary L 𝕄}
    (he : e ∈ L.aclEq (A ∪ range (a n))) (he' : e ∈ L.aclEq (A ∪ entries a (Iio n))) :
    e ∈ L.aclEq A := by
  -- automorphisms over `A a₀ … aₙ₋₁` that map `aₙ` to `aₙ₊ᵢ`
  have h₁ (i : ℕ) : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (A ∪ entries a (Iio n)) ∧ σ ∘ a n = a (n + i) :=
    (ha.tail n).conjOver 0 i
  choose σ hσ hσa using h₁
  -- two of them map `e` to the same element `e'`
  have hfin := mem_aclEq_iff.1 he'
  obtain ⟨i, j, hij, h'⟩ : ∃ i j, i < j ∧ e.map (σ i) = e.map (σ j) := by
    have := hfin.to_subtype
    obtain ⟨i, j, hij, h'⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ =>
      (⟨e.map (σ i), σ i, hσ i, rfl⟩ :
        {e' | ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (A ∪ entries a (Iio n)) ∧ e.map σ = e'})
    obtain hij | hij := hij.lt_or_gt
    exacts [⟨i, j, hij, congrArg Subtype.val h'⟩, ⟨j, i, hij, congrArg Subtype.val h'.symm⟩]
  -- the element `e'` is algebraic over `A aₙ₊ᵢ` and over `A aₙ₊ⱼ`, so it is algebraic over `A`
  have h₂ (i : ℕ) : e.map (σ i) ∈ L.aclEq (A ∪ range (a (n + i))) := by
    have := Imaginary.map_mem_aclEq he (σ i)
    rwa [image_union, ((hσ i).mono subset_union_left).image_eq, ← range_comp, hσa] at this
  have h₃ : L.ForkIndep A (range (a (n + j))) (range (a (n + i))) := by
    obtain ⟨τ, hτ, hτ'⟩ := ha.exists_fixes (J := Bool) (e := fun b => bif b then 1 else 0)
      (e' := fun b => bif b then n + j else n + i) (by simp [hij, hij.le])
    have h₄ : τ ∘ a 1 = a (n + j) := hτ' true
    have h₅ : τ ∘ a 0 = a (n + i) := hτ' false
    have := h.image forkSmall_isInvariant τ
    rwa [hτ.image_eq, ← range_comp, ← range_comp, h₄, h₅] at this
  have h₄ : e.map (σ i) ∈ L.aclEq A := mem_aclEq_of_forkIndep h₃ (h' ▸ h₂ j) (h₂ i)
  have hσA := (hσ i).mono (subset_union_left (s := A))
  rwa [← hσA.image_eq, Imaginary.map_mem_aclEq_iff] at h₄

end FirstOrder.Language

namespace P0112.CompleteType

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {α : Type u₁}
  {p : CompleteType L A α}

/-- If the complete type `p` has algebraic forking, then `F_Mb(p) = 1`. -/
theorem HasAlgebraicForking.fMb_eq_one (h : p.HasAlgebraicForking) : p.fMb = 1 := by
  refine fMb_eq_iff.2 ⟨⟨le_rfl, fun N _ e a ha hind hmor => ?_⟩, fun n hn => hn.1⟩
  have : Nonempty N := Nonempty.map e inferInstance
  by_contra hfork
  -- we go to a monster model
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ := exists_elementaryEmbedding_bigMonster.{u, v, w, u₁} (L := L) N
    (e '' A) α
  have himage : (f.comp e) '' A = f '' (e '' A) := image_comp f e A
  have hind' := (isIndiscernibleSeq_comp_iff f).2 hind
  have h₀ : L.ForkIndep (f '' (e '' A)) (range (f ∘ a 1)) (range (f ∘ a 0)) := by
    rw [range_comp, range_comp, forkIndep_image_iff, forkIndep_range_iff]
    convert hfork using 4
    ext x
    simp [eq_comm]
  refine hmor (isMorleySequenceOver_iff.2 ⟨hind, fun n => ?_⟩)
  by_contra hn
  rw [← forkIndep_image_iff f, ← range_comp, image_entries_elementaryEmbedding, forkIndep_range_iff,
    not_not, ← himage] at hn
  have h₁ := h 𝕄 (f.comp e) (f ∘ a n) _ ((ha n).comp f) hn
  refine h₁ (Subset.antisymm ?_ fun e he => ⟨?_, ?_⟩)
  · rw [himage]
    exact fun e he => hind'.mem_aclEq h₀ he.1 he.2
  · exact aclEq_mono subset_union_left he
  · exact aclEq_mono subset_union_left he

end P0112.CompleteType
