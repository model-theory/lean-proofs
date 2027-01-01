module

public import Formalized.Common.Hyperimaginary
public import Formalized.Common.Monster.Imaginary
public import Formalized.Common.NSOP1.ForkingCalculus
public import Formalized.Common.Simple.Basic
public import Formalized.Common.Supersimple
import Formalized.Common.ForkingUniverse
import Formalized.Common.Hyperimaginary.CanonicalBase
import Formalized.Common.ImaginaryTransfer
import Formalized.Common.Monster.ImaginaryForking
import Formalized.Common.Monster.ImaginaryStrong
import Formalized.Common.Simple.Supersimple
import Formalized.P0112.ValueOne.ParallelClasses

/-!
# Imaginary elements if hyperimaginaries are eliminated

Let `u` be independent from `b` over `A ∪ {a}` and from `a` over `A ∪ {b}`, but not from `a` over
`A`. The canonical base `e` of the strong type of `u` over `A ∪ {a}` is a hyperimaginary that is
bounded over `A ∪ {a}` and over `A ∪ {b}`, but not over `A`. If `e` is interdefinable with a
sequence of imaginary elements, then one of them is algebraic over `A ∪ {a}` and over `A ∪ {b}`, but
not over `A` (`P0112.exists_imaginary_of_eliminatesHyperimaginaries`).

The elimination of hyperimaginaries of a theory is defined with monster models in one universe. If
the theory is supersimple and the tuples are finite, then we can replace `A` by a finite subset and
pass to such a monster model (`P0112.exists_imaginary_of_theory_eliminatesHyperimaginaries`).
-/

@[expose] public section

universe u v w l u₁ u₂ u₃

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

/-- The imaginary elements among the hyperimaginaries are imaginary elements. -/
theorem exists_imaginary_of_isImaginary {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {s : Hyperimaginary.{u, v, w, l} L M} (hs : s.IsImaginary) :
    ∃ t : Imaginary L M, ∀ σ : M ≃[L] M, s.map σ = s ↔ t.map σ = t := by
  obtain ⟨hfin, hdef⟩ := hs
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin s.sort.Index
  let S : ImaginarySort L M :=
    { arity := n
      rel := s.sort.rel.comap (· ∘ g)
      definable := hdef.preimage_comp (Sum.map g g) }
  refine ⟨Imaginary.of S (s.rep ∘ g.symm), fun σ => ?_⟩
  rw [Hyperimaginary.map_eq_self_iff, Imaginary.map_of, Imaginary.of_eq_of]
  change _ ↔ s.sort.rel ((σ ∘ s.rep ∘ g.symm) ∘ g) ((s.rep ∘ g.symm) ∘ g)
  have h : (s.rep ∘ g.symm) ∘ g = s.rep := funext fun i => by simp
  rw [h, Function.comp_assoc, h]

section Monster

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄] {A : Set 𝕄} {α : Type u₁}
  {β : Type u₂} {γ : Type u₃}

/-- Let `u` be independent from `b` over `A ∪ {a}` and from `a` over `A ∪ {b}`, but not from `a`
over `A`. If hyperimaginaries are eliminated, then there is an imaginary element that is algebraic
over `A ∪ {a}` and over `A ∪ {b}`, but not over `A`. -/
theorem exists_imaginary_of_eliminatesHyperimaginaries
    [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] [IsSimpleIn L 𝕄]
    [SmallerThan Cardinal.univ.{l, l + 1} A] [SmallerThan Cardinal.univ.{l, l + 1} α]
    [SmallerThan Cardinal.univ.{l, l + 1} β] [SmallerThan Cardinal.univ.{l, l + 1} γ]
    (hE : EliminatesHyperimaginaries.{u, v, l + 1, l} L 𝕄) {a : α → 𝕄} {b : β → 𝕄} {u : γ → 𝕄}
    (h₁ : L.ForkIndep (A ∪ range a) (range u) (range b))
    (h₂ : L.ForkIndep (A ∪ range b) (range u) (range a))
    (h₃ : ¬ L.ForkIndep A (range u) (range a)) :
    ∃ e : Imaginary L 𝕄, e ∉ L.aclEq A ∧ e ∈ L.aclEq (A ∪ range a) ∧
      e ∈ L.aclEq (A ∪ range b) := by
  obtain ⟨e₀, he₀⟩ := exists_isCanonicalBase L u (A ∪ range a)
  obtain ⟨I, s, hs, hsσ⟩ := hE e₀
  choose t ht using fun i => exists_imaginary_of_isImaginary (hs i)
  let y₀ : α ⊕ γ → 𝕄 := Sum.elim a u
  -- automorphisms that preserve the class of `(a, u)` fix all these imaginary elements
  have key {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) :
      (∀ i, (t i).map σ = t i) ↔ ParallelRel L Cardinal.univ.{l, l + 1} A y₀ (σ ∘ y₀) y₀ := by
    have h : (∀ i, (t i).map σ = t i) ↔ e₀.map σ = e₀ := by
      rw [hsσ]
      exact forall_congr' fun i => (ht i σ).symm
    rw [h, he₀ σ, image_union, hσ.image_eq, ← range_comp]
    exact ⟨fun h => ⟨⟨σ, hσ, rfl⟩, .refl A y₀, h⟩, fun h => h.2.2⟩
  have hstrong {D : Set 𝕄} [SmallerThan Cardinal.univ.{l, l + 1} D] (hAD : A ⊆ D)
      (hD : ∀ y, L.SameLascarType D y₀ y →
        ParallelRel L Cardinal.univ.{l, l + 1} A y₀ y₀ y) (i : I) : t i ∈ L.aclEq D := by
    refine mem_aclEq_of_forall_fixes fun M _ _ hDM σ hσ => ?_
    refine (key (hσ.mono (hAD.trans hDM))).2 ?_ i
    exact (isEquivOn_parallelRel y₀).symm (hD _ (SameLascarType.of_fixes hDM hσ y₀))
  obtain ⟨i, hi⟩ : ∃ i, t i ∉ L.aclEq A := by
    by_contra! hall
    obtain ⟨M, _, _, hAM, hM⟩ := exists_isModelSet_forkIndep L A (range y₀)
    obtain ⟨σ, hσ, hσy⟩ := exists_fixes_forkIndep L M (range y₀) (range y₀)
    have h := (key (hσ.mono hAM)).1 fun i => Imaginary.map_eq_of_mem_aclEq hAM (hall i) hσ
    refine h.not_forkIndep h₃ ?_
    rw [range_comp]
    indep only [hM, hσy, hAM]
  refine ⟨t i, hi, hstrong subset_union_left (fun y hy => ?_) i,
    hstrong subset_union_left (fun y hy => ?_) i⟩
  · exact parallelRel_of_sameLascarType_left (.refl _ _) hy
  · exact parallelRel_of_sameLascarType_right h₁ h₂ (.refl _ _) hy

end Monster

/-- Let the supersimple theory `T` eliminate hyperimaginaries. In a monster model of `T` let `a`,
`b` and `u` be finite tuples such that `u` is independent from `b` over `C ∪ {a}` and from `a` over
`C ∪ {b}`, but not from `a` over `C`. Then there is an imaginary element that is algebraic over
`C ∪ {a}` and over `C ∪ {b}`, but not over `C`. -/
theorem exists_imaginary_of_theory_eliminatesHyperimaginaries {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsSupersimple) (hE : T.EliminatesHyperimaginaries) {𝕄 : Type w} [L.Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ T] {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    {C : Set 𝕄} [SmallerThan κ C] {n m k : ℕ} {a : Fin n → 𝕄} {b : Fin m → 𝕄} {u : Fin k → 𝕄}
    (h₁ : L.ForkIndep (C ∪ range a) (range u) (range b))
    (h₂ : L.ForkIndep (C ∪ range b) (range u) (range a))
    (h₃ : ¬ L.ForkIndep C (range u) (range a)) :
    ∃ e : Imaginary L 𝕄, e ∉ L.aclEq C ∧ e ∈ L.aclEq (C ∪ range a) ∧
      e ∈ L.aclEq (C ∪ range b) := by
  have := hT.isSupersimpleIn (𝕄 := 𝕄)
  -- a finite base
  obtain ⟨C₀, hC₀, hfin, hind⟩ := IsSupersimpleIn.exists_finite (L := L)
    (range a ∪ range b ∪ range u) C
    (((finite_range a).union (finite_range b)).union (finite_range u))
  have : SmallerThan κ C₀ := .of_subset hC₀
  replace h₁ : L.ForkIndep (C₀ ∪ range a) (range u) (range b) := by indep only [h₁, hind, hC₀]
  replace h₂ : L.ForkIndep (C₀ ∪ range b) (range u) (range a) := by indep only [h₂, hind, hC₀]
  replace h₃ : ¬ L.ForkIndep C₀ (range u) (range a) := fun h => h₃ (by
    indep only [h, hind, hC₀])
  -- a small elementary substructure that contains all these elements
  obtain ⟨N, _, f, hf⟩ := exists_elementaryEmbedding_of_countable (L := L) 𝕄
    (s := C₀ ∪ (range a ∪ range b ∪ range u)) (hfin.countable.union
      (((countable_range a).union (countable_range b)).union (countable_range u)))
  have hCf : f '' (f ⁻¹' C₀) = C₀ := image_preimage_eq_of_subset (subset_union_left.trans hf)
  choose a' ha' using fun i => hf (.inr (.inl (.inl (mem_range_self (f := a) i))))
  choose b' hb' using fun i => hf (.inr (.inl (.inr (mem_range_self (f := b) i))))
  choose u' hu' using fun i => hf (.inr (.inr (mem_range_self (f := u) i)))
  obtain rfl : f ∘ a' = a := funext ha'
  obtain rfl : f ∘ b' = b := funext hb'
  obtain rfl : f ∘ u' = u := funext hu'
  have : Nonempty N := (f.elementarilyEquivalent.nonempty_iff).2 inferInstance
  have : N ⊨ T := (f.theory_model_iff T).2 inferInstance
  set C₁ := f ⁻¹' C₀
  have hC₁ : C₁.Finite := hfin.preimage f.injective.injOn
  rw [← hCf, range_comp, range_comp, range_comp, ← image_union,
    forkIndep_image_iff_of_finite f (hC₁.union (finite_range _))] at h₁ h₂
  rw [← hCf, range_comp, range_comp, forkIndep_image_iff_of_finite f hC₁] at h₃
  -- an imaginary element of `N`, found in a monster model in the next universe
  obtain ⟨S, x, hx₁, hx₂, hx₃⟩ : ∃ (S : ImaginarySort L N) (x : Fin S.arity → N),
      Imaginary.of S x ∉ L.aclEq C₁ ∧ Imaginary.of S x ∈ L.aclEq (C₁ ∪ range a') ∧
        Imaginary.of S x ∈ L.aclEq (C₁ ∪ range b') := by
    obtain ⟨𝕄', _, ⟨g⟩, h𝕄'⟩ := exists_isMonster.{u, v, max u v, max u v + 1} (L := L) N
      Cardinal.univ.{max u v, max u v + 1}
    have : Nonempty 𝕄' := Nonempty.map g inferInstance
    have : 𝕄' ⊨ T := (g.theory_model_iff T).1 inferInstance
    have := h𝕄'.bigMonster
    have := hT.isSimple.isSimpleIn (𝕄 := 𝕄')
    have : SmallerThan Cardinal.univ.{max u v, max u v + 1} (g '' C₁) :=
      have := (hC₁.image g).to_subtype
      inferInstance
    rw [← forkIndep_image_iff_of_finite g (hC₁.union (finite_range _)), image_union,
      ← range_comp, ← range_comp, ← range_comp] at h₁ h₂
    rw [← forkIndep_image_iff_of_finite g hC₁, ← range_comp, ← range_comp] at h₃
    have hE' : EliminatesHyperimaginaries.{u, v, max u v + 1, max u v} L 𝕄' :=
      hE (Theory.ModelType.of T 𝕄') h𝕄'
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_imaginary_of_eliminatesHyperimaginaries hE' h₁ h₂ h₃
    rw [range_comp, ← image_union] at he₂ he₃
    obtain ⟨x, hx⟩ := Imaginary.exists_of_eq_of_mem_aclEq g he₂
    rw [← hx] at he₁ he₂ he₃
    exact ⟨e.sort.comap g, x, fun h => he₁ ((Imaginary.of_mem_aclEq_comap_iff g).1 h),
      (Imaginary.of_mem_aclEq_comap_iff g).2 he₂, (Imaginary.of_mem_aclEq_comap_iff g).2 he₃⟩
  -- we regard it as an element of the given monster model
  obtain ⟨S, rfl⟩ := ImaginarySort.exists_comap_eq f S
  replace hx₂ := (Imaginary.of_mem_aclEq_comap_iff f).1 hx₂
  replace hx₃ := (Imaginary.of_mem_aclEq_comap_iff f).1 hx₃
  rw [image_union, hCf, ← range_comp] at hx₂ hx₃
  refine ⟨_, fun h => hx₁ ((Imaginary.of_mem_aclEq_comap_iff f).2 ?_),
    aclEq_mono (union_subset_union_left _ hC₀) hx₂,
    aclEq_mono (union_subset_union_left _ hC₀) hx₃⟩
  rw [hCf]
  refine mem_aclEq_of_forkIndep (D := range (f ∘ a')) (B := C) ?_ hx₂ ?_
  · indep only [hind]
  · exact aclEq_mono subset_union_right h

end P0112
