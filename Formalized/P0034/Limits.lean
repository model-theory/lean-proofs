module

public import Formalized.Common.IteratedUltrafilter
public import Formalized.Common.RecursiveFormulas
public import Formalized.P0034.Ultrafilter

/-!
# P0034: coded functions of finitely many coordinates and their limits

Let `D` be the ultrafilter on `ℕ` from `Formalized.P0034.Ultrafilter`, and let `iter D ℤ` be the
iterated ultrafilter on the set of all functions `ω : ℤ → ℕ`
(`Formalized.Common.IteratedUltrafilter`). We consider functions `f` that take `ω` to an element of
`M`, depend on finitely many values of `ω` only, and are coded in `M`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Ultrafilter (iterList iter eventually_iterList_nil eventually_iterList_cons
  eventually_iter_iff)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0034

/-- The code `⟪ω i₁, ⟪ω i₂, … ⟪ω iₙ, 0⟫⟫⟫` of the values of `ω` at the indices in the list
`i₁, …, iₙ`. -/
def enc : List ℤ → (ℤ → ℕ) → ℕ
  | [], _ => 0
  | i :: l, ω => Nat.pair (ω i) (enc l ω)

theorem enc_congr {l : List ℤ} {ω ω' : ℤ → ℕ} (h : ∀ i ∈ l, ω i = ω' i) : enc l ω = enc l ω' := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [enc, enc, h i (by simp), ih fun j hj ↦ h j (by simp [hj])]

theorem enc_comp (l : List ℤ) (ω : ℤ → ℕ) (σ : ℤ → ℤ) : enc l (ω ∘ σ) = enc (l.map σ) ω := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, enc, enc, ih, Function.comp_apply]

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {D : Ultrafilter ℕ}

/-- The entries can be read off from the code. -/
theorem exists_entry (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {l : List ℤ} {i : ℤ}
    (hi : i ∈ l) : ∃ f : M → M, (DefFun fun v : Fin 1 → M ↦ f (v 0)) ∧
      ∀ ω, f (enc l ω) = ω i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨fun x ↦ π₁ x, by show_definable, fun ω ↦ by simp [enc, coe_pair_eq_pair_coe]⟩
    · obtain ⟨f, hf, h⟩ := ih hi
      exact ⟨fun x ↦ f (π₂ x), by show_definable [hf.app₁], fun ω ↦ by
        simp [enc, coe_pair_eq_pair_coe, h]⟩

/-- The code for a list of indices is determined by the code for a larger list, and this is
definable. -/
theorem exists_recode (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {l l' : List ℤ}
    (h : l ⊆ l') : ∃ f : M → M, (DefFun fun v : Fin 1 → M ↦ f (v 0)) ∧
      ∀ ω, f (enc l' ω) = enc l ω := by
  induction l with
  | nil => exact ⟨fun _ ↦ 0, by show_definable, fun ω ↦ by simp [enc]⟩
  | cons i l ih =>
    obtain ⟨f, hf, h₁⟩ := ih fun j hj ↦ h (by simp [hj])
    obtain ⟨g, hg, h₂⟩ := exists_entry M (h (show i ∈ i :: l by simp))
    refine ⟨fun x ↦ ⟪g x, f x⟫, by show_definable [hf.app₁, hg.app₁], fun ω ↦ ?_⟩
    change ⟪g _, f _⟫ = _
    rw [h₁, h₂, enc, coe_pair_eq_pair_coe]

/-! ### Limits of coded sets -/

theorem eventually_iterList_apply {l : List ℤ} {i : ℤ} (hi : i ∉ l) (x : ℤ → ℕ) :
    ∀ᶠ ω in (iterList D l x : Filter (ℤ → ℕ)), ω i = x i := by
  induction l generalizing x with
  | nil => exact eventually_iterList_nil.mpr rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    refine eventually_iterList_cons.mpr (.of_forall fun t ↦ (ih hi.2 _).mono fun ω hω ↦ ?_)
    rw [hω, Function.update_of_ne hi.1]

/-- Let `s` be an element of `M`. The set of all standard `j` such that `⟪j, enc l ω⟫ ∈ s` holds for
almost all `ω` is coded in `M`. -/
theorem IsCodedUltrafilter.exists_code_iterList (hD : IsCodedUltrafilter M D) {c : M}
    (hc : IsNonstandardElement c) {l : List ℤ} (hl : l.Nodup) (s : M) :
    ∃ t : M, ∀ (x : ℤ → ℕ) (j : ℕ), (j : M) ∈ t ↔
      ∀ᶠ ω in (iterList D l x : Filter (ℤ → ℕ)), ⟪(j : M), (enc l ω : M)⟫ ∈ s := by
  induction l generalizing s with
  | nil =>
    obtain ⟨t, ht⟩ := DefPred.exists_code (M := M) (P := fun v : Fin 2 → M ↦ ⟪v 0, 0⟫ ∈ v 1)
      (by show_definable) ![s] c
    refine ⟨t, fun x j ↦ ((ht j).trans (and_iff_right (hc j))).trans ?_⟩
    rw [eventually_iterList_nil]
    simp [enc]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨s', hs'⟩ := DefPred.exists_code (M := M) (P := fun v : Fin 2 → M ↦
      ⟪π₁ (π₁ (v 0)), ⟪π₂ (π₁ (v 0)), π₂ (v 0)⟫⟫ ∈ v 1) (by show_definable) ![s] c
    obtain ⟨t', ht'⟩ := ih hl.2 s'
    obtain ⟨t, ht⟩ := hD.exists_code t'
    refine ⟨t, fun x j ↦ ((ht j).trans ?_).trans eventually_iterList_cons.symm⟩
    refine Filter.eventually_congr (.of_forall fun m ↦ ?_)
    rw [← coe_pair_eq_pair_coe, ht' (Function.update x i m)]
    refine Filter.eventually_congr ((eventually_iterList_apply hl.1 _).mono fun ω hω ↦ ?_)
    rw [Function.update_self] at hω
    rw [← coe_pair_eq_pair_coe, hs', and_iff_right (hc _), enc, hω]
    simp [coe_pair_eq_pair_coe]

/-- The list of the elements of `F` in increasing order. -/
abbrev srt (F : Finset ℤ) : List ℤ := F.sort (· ≤ ·)

theorem dependsOn_enc (F : Finset ℤ) : DependsOn (enc (srt F)) (F : Set ℤ) :=
  fun _ _ h ↦ enc_congr fun i hi ↦ h i (by simpa using hi)

/-- **Limits are coded.** Let `P` be a recursive sequence of relations, and let `b` be parameters.
The set of all `j` such that `P j` holds for the code of almost all `ω` is coded in `M`. -/
theorem IsCodedUltrafilter.exists_code_limit (hM : RecursivelySaturated ℒₒᵣ M)
    (hD : IsCodedUltrafilter M D) {c : M} (hc : IsNonstandardElement c) {n : ℕ}
    {P : ℕ → (Fin (n + 1) → M) → Prop} (hP : RecPred P) (b : Fin n → M) (F : Finset ℤ) :
    ∃ t : M, ∀ j : ℕ, (j : M) ∈ t ↔
      ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), P j ((enc (srt F) ω : M) :> b) := by
  obtain ⟨S, hS⟩ := exists_table_of_recPred hM hP b c
  obtain ⟨t, ht⟩ := hD.exists_code_iterList hc (F.sort_nodup (· ≤ ·)) S
  refine ⟨t, fun j ↦ ?_⟩
  rw [eventually_iter_iff (F := F) (fun x y h ↦ by rw [dependsOn_enc F h]) fun _ ↦ 0, ht fun _ ↦ 0]
  exact Filter.eventually_congr (.of_forall fun ω ↦ hS j _ (hc _))

end P0034
