module

public import TauCeti.ModelTheory.Sublanguage
public import Mathlib.ModelTheory.Encoding

/-!
# A countable sublanguage that is closed under a choice of finitely many formulas

Let `L` be a first-order language. For sets `F` and `R` of function and relation symbols we say
that a formula is *over* `F` and `R` if it is the image of a formula of the sublanguage with these
symbols (`P0158.Over`).

`P0158.exists_countable_sublanguage`: let `G` assign a finite set of formulas to every pair of
formulas `χ₁(w; y₁)` and `χ₂(w; y₂)`, and let `φ` be a formula. There are countable sets `F` and
`R` of symbols such that `φ` is over `F` and `R`, and such that for all `χ₁` and `χ₂` over `F` and
`R` all formulas in `G χ₁ χ₂` are over `F` and `R`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Set

namespace P0158

variable {L : Language.{u, v}}

/-- The formula `ψ` is the image of a formula of the sublanguage with the symbols `F` and `R`. -/
def Over (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n)) {α : Type*}
    (ψ : L.Formula α) : Prop :=
  ψ ∈ Set.range ((symbSublangIncl F R).onFormula : (symbSublang F R).Formula α → L.Formula α)

theorem Over.mono {F F' : Set (Σ n, L.Functions n)} {R R' : Set (Σ n, L.Relations n)}
    {α : Type*} {ψ : L.Formula α} (h : Over F R ψ) (hF : F ⊆ F') (hR : R ⊆ R') :
    Over F' R' ψ := by
  obtain ⟨ψ', rfl⟩ := h
  refine ⟨(symbSublangInclusion hF hR).onFormula ψ', ?_⟩
  have := congr_fun (LHom.comp_onBoundedFormula (α := α) (n := 0) (symbSublangIncl F' R')
    (symbSublangInclusion hF hR)) ψ'
  rw [symbSublangIncl_comp_symbSublangInclusion] at this
  exact this.symm

/-- A formula is over every pair of sets that contain finitely many symbols. -/
theorem exists_finite_forall_over {α : Type*} (ψ : L.Formula α) :
    ∃ F₀ : Set (Σ k, L.Functions k), F₀.Finite ∧ ∃ R₀ : Set (Σ k, L.Relations k), R₀.Finite ∧
      ∀ F R, F₀ ⊆ F → R₀ ⊆ R → Over F R ψ :=
  BoundedFormula.exists_finite_forall_mem_range_onBoundedFormula ψ

/-- A formula over the union of two increasing sequences of sets of symbols is over some members
of the sequences. -/
theorem Over.exists_of_iUnion {Fs : ℕ → Set (Σ n, L.Functions n)}
    {Rs : ℕ → Set (Σ n, L.Relations n)} (hF : Monotone Fs) (hR : Monotone Rs) {α : Type*}
    {ψ : L.Formula α} (h : Over (⋃ n, Fs n) (⋃ n, Rs n) ψ) : ∃ n, Over (Fs n) (Rs n) ψ := by
  classical
  obtain ⟨ψ', rfl⟩ := h
  obtain ⟨F₀, hF₀, R₀, hR₀, hrange⟩ := exists_finite_forall_over ψ'
  obtain ⟨ψ'', hψ''⟩ := hrange F₀ R₀ subset_rfl subset_rfl
  -- an index for all symbols that occur
  have hidxF : ∀ s : Σ k, (symbSublang (⋃ n, Fs n) (⋃ n, Rs n)).Functions k,
      ∃ n, (⟨s.1, s.2.val⟩ : Σ k, L.Functions k) ∈ Fs n := fun s => mem_iUnion.1 s.2.2
  have hidxR : ∀ s : Σ k, (symbSublang (⋃ n, Fs n) (⋃ n, Rs n)).Relations k,
      ∃ n, (⟨s.1, s.2.val⟩ : Σ k, L.Relations k) ∈ Rs n := fun s => mem_iUnion.1 s.2.2
  choose iF hiF using hidxF
  choose iR hiR using hidxR
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (∀ s ∈ F₀, iF s ≤ n) ∧ ∀ s ∈ R₀, iR s ≤ n :=
    ⟨max (hF₀.toFinset.sup iF) (hR₀.toFinset.sup iR),
      fun s hs => (Finset.le_sup (hF₀.mem_toFinset.2 hs)).trans (le_max_left _ _),
      fun s hs => (Finset.le_sup (hR₀.mem_toFinset.2 hs)).trans (le_max_right _ _)⟩
  obtain ⟨g, hg⟩ := LHom.exists_comp_eq_symbSublangIncl
    (symbSublangInclusion (subset_iUnion Fs n) (subset_iUnion Rs n)) (F := F₀) (R := R₀)
    (fun s hs => ⟨⟨s.1, ⟨s.2.val, hF (hn.1 s hs) (hiF s)⟩⟩, by
      simp only [symbSublangInclusion_onFunction]⟩)
    (fun s hs => ⟨⟨s.1, ⟨s.2.val, hR (hn.2 s hs) (hiR s)⟩⟩, by
      simp only [symbSublangInclusion_onRelation]⟩)
  refine ⟨n, g.onFormula ψ'', ?_⟩
  have h1 := congr_fun (LHom.comp_onBoundedFormula (α := α) (n := 0)
    (symbSublangIncl (⋃ n, Fs n) (⋃ n, Rs n))
    (symbSublangInclusion (subset_iUnion Fs n) (subset_iUnion Rs n))) (g.onFormula ψ'')
  rw [symbSublangIncl_comp_symbSublangInclusion] at h1
  have h2 := congr_fun (LHom.comp_onBoundedFormula (α := α) (n := 0)
    (symbSublangInclusion (subset_iUnion Fs n) (subset_iUnion Rs n)) g) ψ''
  rw [hg] at h2
  exact h1.trans (congrArg (symbSublangIncl (⋃ n, Fs n) (⋃ n, Rs n)).onBoundedFormula
    (h2.symm.trans hψ''))

/-- **A countable sublanguage that is closed under a choice of finitely many formulas.** -/
theorem exists_countable_sublanguage {l : ℕ} {α₀ : Type*} (φ : L.Formula α₀)
    (G : ∀ k₁ k₂ : ℕ, L.Formula (Fin l ⊕ Fin k₁) → L.Formula (Fin l ⊕ Fin k₂) →
      Finset (L.Formula (Fin l))) :
    ∃ (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n)), F.Countable ∧
      R.Countable ∧ Over F R φ ∧
      ∀ (k₁ k₂ : ℕ) (χ₁ : L.Formula (Fin l ⊕ Fin k₁)) (χ₂ : L.Formula (Fin l ⊕ Fin k₂)),
        Over F R χ₁ → Over F R χ₂ → ∀ ψ ∈ G k₁ k₂ χ₁ χ₂, Over F R ψ := by
  classical
  obtain ⟨Fφ, hFφ, Rφ, hRφ, hφ⟩ := exists_finite_forall_over φ
  choose symF hsymF symR hsymR hsym using
    fun ψ : L.Formula (Fin l) => exists_finite_forall_over ψ
  -- one step: the symbols of all chosen formulas are added
  let stepF : Set (Σ n, L.Functions n) → Set (Σ n, L.Relations n) → Set (Σ n, L.Functions n) :=
    fun F R => F ∪ ⋃ (x : Σ k₁ : ℕ, Σ k₂ : ℕ, (symbSublang F R).Formula (Fin l ⊕ Fin k₁) ×
      (symbSublang F R).Formula (Fin l ⊕ Fin k₂)),
      ⋃ ψ ∈ G x.1 x.2.1 ((symbSublangIncl F R).onFormula x.2.2.1)
        ((symbSublangIncl F R).onFormula x.2.2.2), symF ψ
  let stepR : Set (Σ n, L.Functions n) → Set (Σ n, L.Relations n) → Set (Σ n, L.Relations n) :=
    fun F R => R ∪ ⋃ (x : Σ k₁ : ℕ, Σ k₂ : ℕ, (symbSublang F R).Formula (Fin l ⊕ Fin k₁) ×
      (symbSublang F R).Formula (Fin l ⊕ Fin k₂)),
      ⋃ ψ ∈ G x.1 x.2.1 ((symbSublangIncl F R).onFormula x.2.2.1)
        ((symbSublangIncl F R).onFormula x.2.2.2), symR ψ
  let FR : ℕ → Set (Σ n, L.Functions n) × Set (Σ n, L.Relations n) := fun n =>
    Nat.rec (Fφ, Rφ) (fun _ x => (stepF x.1 x.2, stepR x.1 x.2)) n
  have hsucc : ∀ n, FR (n + 1) = (stepF (FR n).1 (FR n).2, stepR (FR n).1 (FR n).2) :=
    fun _ => rfl
  have hcount : ∀ n, (FR n).1.Countable ∧ (FR n).2.Countable := by
    intro n
    induction n with
    | zero => exact ⟨hFφ.countable, hRφ.countable⟩
    | succ n ih =>
      have := ih.1.to_subtype
      have := ih.2.to_subtype
      have : Countable (symbSublang (FR n).1 (FR n).2).Symbols :=
        inferInstanceAs (Countable ((Σ k, (symbSublang (FR n).1 (FR n).2).Functions k) ⊕
          (Σ k, (symbSublang (FR n).1 (FR n).2).Relations k)))
      rw [hsucc]
      exact ⟨ih.1.union (countable_iUnion fun x => (Finset.countable_toSet _).biUnion
          fun ψ _ => (hsymF ψ).countable),
        ih.2.union (countable_iUnion fun x => (Finset.countable_toSet _).biUnion
          fun ψ _ => (hsymR ψ).countable)⟩
  have hmonoF : Monotone fun n => (FR n).1 := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact subset_union_left
  have hmonoR : Monotone fun n => (FR n).2 := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact subset_union_left
  refine ⟨⋃ n, (FR n).1, ⋃ n, (FR n).2, countable_iUnion fun n => (hcount n).1,
    countable_iUnion fun n => (hcount n).2,
    hφ _ _ (subset_iUnion (fun n => (FR n).1) 0) (subset_iUnion (fun n => (FR n).2) 0), ?_⟩
  intro k₁ k₂ χ₁ χ₂ h₁ h₂ ψ hψ
  obtain ⟨n₁, hn₁⟩ := h₁.exists_of_iUnion hmonoF hmonoR
  obtain ⟨n₂, hn₂⟩ := h₂.exists_of_iUnion hmonoF hmonoR
  obtain ⟨χ₁', rfl⟩ := hn₁.mono (hmonoF (le_max_left n₁ n₂)) (hmonoR (le_max_left n₁ n₂))
  obtain ⟨χ₂', rfl⟩ := hn₂.mono (hmonoF (le_max_right n₁ n₂)) (hmonoR (le_max_right n₁ n₂))
  refine hsym ψ _ _ ?_ ?_
  · refine subset_trans ?_ (subset_iUnion (fun n => (FR n).1) (max n₁ n₂ + 1))
    intro s hs
    exact Or.inr (mem_iUnion.2 ⟨⟨k₁, k₂, χ₁', χ₂'⟩, mem_iUnion₂.2 ⟨ψ, hψ, hs⟩⟩)
  · refine subset_trans ?_ (subset_iUnion (fun n => (FR n).2) (max n₁ n₂ + 1))
    intro s hs
    exact Or.inr (mem_iUnion.2 ⟨⟨k₁, k₂, χ₁', χ₂'⟩, mem_iUnion₂.2 ⟨ψ, hψ, hs⟩⟩)

end P0158
