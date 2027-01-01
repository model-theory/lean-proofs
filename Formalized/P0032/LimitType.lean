module

public import Formalized.P0032.Stage
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0032: the type of an element over a submodel as a limit

Let `C` be an elementary submodel of a model `M` of Peano arithmetic, and let `x ∈ M`. Every formula
with parameters in `C` that is true at `x` is satisfied by an element of `C`. So there is an
ultrafilter `U` on `M` with `C ∈ U` such that a formula `φ` with parameters in `C` is true at `x` if
and only if it is true for almost all `a` (`P0032.exists_isLimitType`). This is Step 1 of the proof
of Proposition 5.3 of the paper. If an automorphism `g` agrees on `C` with an automorphism `h` that
maps `C` onto itself, then the image of `U` under `h` is such an ultrafilter for `g x`
(`P0032.IsLimitType.map`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Filter
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M]

/-- The type of `x` over the set `C` is the limit of the types of the elements of `C` along the
ultrafilter `U`. This is equation (5.1) of the paper. -/
structure IsLimitType (U : Ultrafilter M) (C : Set M) (x : M) : Prop where
  eventually_mem : ∀ᶠ a in U, a ∈ C
  eval_iff {k : ℕ} (t : Fin k → M) (ht : ∀ i, t i ∈ C) (φ : ArithmeticSemisentence (k + 1)) :
    M ⊧/(x :> t) φ ↔ ∀ᶠ a in U, M ⊧/(a :> t) φ

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The type of an element over an elementary submodel is a limit. -/
theorem exists_isLimitType (X : Set M) (x : M) : ∃ U : Ultrafilter M, IsLimitType U (scl X) x := by
  -- the sets of the solutions in the submodel of the formulas that are true at `x`
  let 𝓑 : Set (Set M) := {B | ∃ (k : ℕ) (t : Fin k → M) (φ : ArithmeticSemisentence (k + 1)),
    (∀ i, t i ∈ scl X) ∧ M ⊧/(x :> t) φ ∧ B = {a | a ∈ scl X ∧ M ⊧/(a :> t) φ}}
  have hne {B : Set M} (hB : B ∈ 𝓑) : B.Nonempty := by
    obtain ⟨k, t, φ, ht, hφ, rfl⟩ := hB
    obtain ⟨a, ha, ha'⟩ := exists_mem_scl (P := fun v ↦ M ⊧/v φ) ⟨φ, fun _ ↦ .rfl⟩ ht ⟨x, hφ⟩
    exact ⟨a, ha, ha'⟩
  have hinter {B B' : Set M} (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑) : ∃ B'' ∈ 𝓑, B'' ⊆ B ∩ B' := by
    obtain ⟨k, t, φ, ht, hφ, rfl⟩ := hB
    obtain ⟨k', t', φ', ht', hφ', rfl⟩ := hB'
    let ψ : ArithmeticSemisentence (k + k' + 1) :=
      φ ⇜ (#0 :> fun i ↦ #(Fin.castAdd k' i).succ) ⋏ φ' ⇜ (#0 :> fun i ↦ #(Fin.natAdd k i).succ)
    have hψ (a : M) : M ⊧/(a :> Fin.append t t') ψ ↔ M ⊧/(a :> t) φ ∧ M ⊧/(a :> t') φ' := by
      rw [LogicalConnective.HomClass.map_and, Semiformula.eval_substs, Semiformula.eval_substs]
      refine and_congr (iff_of_eq (congrArg (fun e ↦ M ⊧/e φ) (funext fun i ↦ ?_)))
        (iff_of_eq (congrArg (fun e ↦ M ⊧/e φ') (funext fun i ↦ ?_)))
      · cases i using Fin.cases <;> simp
      · cases i using Fin.cases with
        | zero => simp
        | succ i => exact Fin.append_right t t' i
    refine ⟨_, ⟨k + k', Fin.append t t', ψ, fun i ↦ ?_, (hψ x).mpr ⟨hφ, hφ'⟩, rfl⟩, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · rw [Fin.append_left]
        exact ht i
      · rw [Fin.append_right]
        exact ht' i
    · rintro a ⟨ha, ha'⟩
      exact ⟨⟨ha, ((hψ a).mp ha').1⟩, ⟨ha, ((hψ a).mp ha').2⟩⟩
  have hfin (s : Set (Set M)) (hs : s.Finite) : s ⊆ 𝓑 → ∃ B ∈ 𝓑, B ⊆ ⋂₀ s := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      exact fun _ ↦ ⟨_, ⟨0, ![], ⊤, fun i ↦ i.elim0, by simp, rfl⟩, by simp⟩
    | @insert B s _ _ ih =>
      intro hs
      obtain ⟨B', hB', hB's⟩ := ih ((Set.subset_insert _ _).trans hs)
      obtain ⟨B'', hB'', h⟩ := hinter (hs (Set.mem_insert _ _)) hB'
      refine ⟨B'', hB'', ?_⟩
      rw [Set.sInter_insert]
      exact h.trans (Set.inter_subset_inter_right _ hB's)
  have : (generate 𝓑).NeBot := generate_neBot_iff.mpr fun s hs hs' ↦ by
    obtain ⟨B, hB, hBs⟩ := hfin s hs' hs
    exact (hne hB).mono hBs
  let U : Ultrafilter M := Ultrafilter.of (generate 𝓑)
  have hU {k : ℕ} {t : Fin k → M} (ht : ∀ i, t i ∈ scl X) {φ : ArithmeticSemisentence (k + 1)}
      (hφ : M ⊧/(x :> t) φ) : ∀ᶠ a in U, a ∈ scl X ∧ M ⊧/(a :> t) φ :=
    Ultrafilter.of_le _ (GenerateSets.basic ⟨k, t, φ, ht, hφ, rfl⟩)
  refine ⟨U, (hU (t := ![]) (fun i ↦ i.elim0) (φ := ⊤) (by simp)).mono fun a ha ↦ ha.1,
    fun t ht φ ↦ ⟨fun h ↦ (hU ht h).mono fun a ha ↦ ha.2, fun h ↦ ?_⟩⟩
  by_contra hφ
  have h₁ := hU ht (φ := ∼φ) (by simpa using hφ)
  obtain ⟨a, ha, ha'⟩ := (h.and h₁).exists
  exact absurd ha (by simpa using ha'.2)

/-- The image of the ultrafilter belongs to the image of the element. This is equation (5.2) of the
paper. -/
theorem IsLimitType.map {U : Ultrafilter M} {C : Set M} {x : M} (hU : IsLimitType U C x)
    {g h : aut M} (hgh : ∀ t ∈ C, (g : Equiv.Perm M) t = (h : Equiv.Perm M) t)
    (hh : Preserves C h) : IsLimitType (U.map (h : Equiv.Perm M)) C ((g : Equiv.Perm M) x) where
  eventually_mem := eventually_map.mpr (hU.eventually_mem.mono fun a ha ↦ (hh a).mpr ha)
  eval_iff := by
    intro k t ht φ
    let s : Fin k → M := fun i ↦ ((h⁻¹ : aut M) : Equiv.Perm M) (t i)
    have hs (i) : s i ∈ C := (hh.inv _).mpr (ht i)
    have h₁ : ((h : Equiv.Perm M) : M → M) ∘ s = t := funext fun i ↦ by simp [s]
    have h₂ : ((g : Equiv.Perm M) : M → M) ∘ s = t :=
      (funext fun i ↦ hgh _ (hs i)).trans h₁
    have key (g : aut M) (hg : ((g : Equiv.Perm M) : M → M) ∘ s = t) (a : M) :
        M ⊧/((g : Equiv.Perm M) a :> t) φ ↔ M ⊧/(a :> s) φ := by
      rw [← eval_aut g.2 φ (a :> s), ← hg]
      refine iff_of_eq (congrArg (fun e ↦ M ⊧/e φ) (funext fun i ↦ ?_))
      cases i using Fin.cases <;> rfl
    rw [key g h₂, hU.eval_iff s hs φ]
    exact eventually_congr (.of_forall fun a ↦ (key h h₁ a).symm)

end P0032
