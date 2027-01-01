module

public import Formalized.P0158.GS

/-!
# The requirements for all formulas at once

* `P0158.exists_atom_system`: for every `η > 0` there are families of formulas `Γ i h`, indexed by
  all formulas `ρ(w; y)`, with budgets whose sums are at most `η`, such that every tuple `u` that
  satisfies all of them, together with an assignment `σ₀` of the fixed elements, has the property
  on patterns that is needed in `P0158.Frame.exists_isGenericallyStableOver`.
* `P0158.Frame.exists_gs_of_likely`: the form of that theorem for a realization of the likely
  formulas of a scenario.
* `P0158.sameTypeOver_of_forall`: two tuples that satisfy the same formulas with finitely many
  parameters from a set have the same type over this set.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Cardinal Finset

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  {κ : Cardinal.{max u v}} {l m : ℕ} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ} {st : Stages (𝕄 := 𝕄) p φ lam C}

omit [Nonempty 𝕄] in
/-- Two tuples that satisfy the same formulas with finitely many parameters from a set have the
same type over this set. -/
theorem sameTypeOver_of_forall {α : Type*} {M : Set 𝕄} {x y : α → 𝕄}
    (h : ∀ (n : ℕ) (θ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄), (∀ i, b i ∈ M) →
      (θ.Realize (Sum.elim x b) ↔ θ.Realize (Sum.elim y b))) : L.SameTypeOver M x y := by
  intro ψ
  obtain ⟨n, χ, c, hc, hχ⟩ := Formula.exists_fin_parameters ψ
  rw [← hχ x, ← hχ y]
  exact h n χ c hc

/-- The form of `P0158.Frame.exists_isGenericallyStableOver` for a realization of the likely
formulas of a scenario. -/
theorem Frame.exists_gs_of_likely (fr : Frame st) {I K : Type} (sc : Scenario 𝕄 l m I K)
    {𝒰 : Ultrafilter ℕ} {σ : Var L l m I K → 𝕄}
    (hσ : ∀ ψ : L.Formula (Var L l m I K), (fr.sys sc).Likely 𝒰 ψ → ψ.Realize σ) (k₀ : K)
    (hatoms : ∀ (k : ℕ) (ρ : L.Formula (Fin l ⊕ Fin k)),
      ∃ a : ℕ → Fin k → (opLang L l).Term Empty, Function.Surjective a ∧ ∃ t : ℝ, 0 < t ∧
        ∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), t ≤ cprob (st.P j) (fun ω => ∀ i < h,
          (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
            ρ.Realize (Sum.elim (fun c => σ (wVar k₀ c)) fun c' => σ (fixedVar (a i c')))))) :
    ∃ P : L.GlobalType 𝕄 (Fin l), P.IsGenericallyStableOver (fixedSet σ) ∧
      P.Realizes (fixedSet σ) fun c => σ (wVar k₀ c) :=
  fr.exists_isGenericallyStableOver (σ₀ := fun t => σ (fixedVar t))
    (fr.isModelSet_fixed sc hσ) (fun θ ts => fr.realize_fixed_iff sc hσ θ ts) _ hatoms

variable [𝕄 ⊨ T] [Countable L.Symbols]

/-- **The requirements for all formulas at once.** -/
theorem exists_atom_system (fr : Frame st) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (hdp : T.DpRankLE p 1) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {η : ℝ}
    (hη : 0 < η) :
    ∃ (Γ : (Σ k, L.Formula (Fin l ⊕ Fin k)) → ℕ → L.Formula ((opLang L l).Term Empty ⊕ Fin l))
      (b : (Σ k, L.Formula (Fin l ⊕ Fin k)) → ℝ),
      (∀ I : Finset (Σ k, L.Formula (Fin l ⊕ Fin k)), ∑ i ∈ I, b i ≤ η) ∧
      (∀ i H, ∀ᶠ j in (𝒰 : Filter ℕ), cprob (st.P j) (fun ω => ∃ h ≤ H,
        ¬ (Γ i h).Realize (Sum.elim (fr.fix j) (st.Z j ω (false, false)))) ≤ b i) ∧
      ∀ (σ₀ : (opLang L l).Term Empty → 𝕄) (u : Fin l → 𝕄),
        (∀ i h, (Γ i h).Realize (Sum.elim σ₀ u)) →
        ∀ (k : ℕ) (ρ : L.Formula (Fin l ⊕ Fin k)),
          ∃ a : ℕ → Fin k → (opLang L l).Term Empty, Function.Surjective a ∧ ∃ t : ℝ, 0 < t ∧
            ∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), t ≤ cprob (st.P j) (fun ω => ∀ i < h,
              (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
                ρ.Realize (Sum.elim u fun c' => σ₀ (a i c')))) := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat (Σ k, L.Formula (Fin l ⊕ Fin k))
  have ha : ∀ k : ℕ, ∃ a : ℕ → Fin k → (opLang L l).Term Empty, Function.Surjective a :=
    fun k => exists_surjective_nat _
  choose a ha using ha
  have hex : ∀ i : Σ k, L.Formula (Fin l ⊕ Fin k), ∃ t : ℝ, 0 < t ∧
      ∃ γ : ℕ → L.Formula ((opLang L l).Term Empty ⊕ Fin l),
      (∀ H, ∀ᶠ j in (𝒰 : Filter ℕ), cprob (st.P j) (fun ω => ∃ h ≤ H,
        ¬ (γ h).Realize (Sum.elim (fr.fix j) (st.Z j ω (false, false)))) ≤
          η / 2 ^ (enc i + 1)) ∧
      ∀ (σ₀ : (opLang L l).Term Empty → 𝕄) (u : Fin l → 𝕄) (h : ℕ),
        (γ h).Realize (Sum.elim σ₀ u) →
        ∀ᶠ j in (𝒰 : Filter ℕ), t ≤ cprob (st.P j) (fun ω => ∀ i' < h,
          (i.2.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i.1 i' c')) ↔
            i.2.Realize (Sum.elim u fun c' => σ₀ (a i.1 i' c')))) := fun i =>
    exists_atom_formulas fr hκ h𝕄 hdp h𝒰 i.2 (a i.1) (ha i.1) (by positivity)
  choose t ht Γ hΓ1 hΓ2 using hex
  exact ⟨Γ, fun i => η / 2 ^ (enc i + 1),
    fun I => RandSys.sum_div_two_pow_le_of_injective henc hη.le I, hΓ1,
    fun σ₀ u hall k ρ => ⟨a k, ha k, t ⟨k, ρ⟩, ht ⟨k, ρ⟩,
      fun h => hΓ2 ⟨k, ρ⟩ σ₀ u h (hall ⟨k, ρ⟩ h)⟩⟩

end P0158
