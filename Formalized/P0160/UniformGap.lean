module

public import Formalized.P0160.StableCompanion

/-!
# A bound uniform in the location of the gap

In the definition of stability, the length is allowed to depend on both thresholds. On a bounded
set a formula is bounded, so for a fixed positive gap it suffices to check finitely many pairs of
thresholds. This gives the formulation of Theorem 1.1 in terms of ordered tables in existentially
closed globally valued fields.
-/

@[expose] public section

open FirstOrder GaugedLogic P0102

universe u v w

namespace P0160

/-- A stable formula has a uniform bound on the length of ordered tables with a given gap. -/
theorem IsStableFormula.uniform_gap {L : Language.{u, v}} {Δ : Moduli L} {T : Theory L}
    {m n : ℕ} {φ : Formula L (Fin m ⊕ Fin n)} (h : IsStableFormula.{u, v, w} Δ T φ)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ M : Str.{u, v, w} Δ, Models M T → ∀ γ : ℝ,
      ¬ HasOrderPattern φ M R γ (γ + δ) N := by
  obtain ⟨C, -, hC⟩ := Formula.exists_bound.{u, v, w} Δ φ fun _ => R
  have hδ' : 0 < δ / 2 := by linarith
  choose N hN using fun t : ℕ => h R (-C + (t + 1) * (δ / 2)) (-C + (t + 2) * (δ / 2))
    (by nlinarith)
  obtain ⟨B, hB⟩ := exists_nat_ge (2 * C / (δ / 2))
  let k := max 2 ((Finset.range (B + 1)).sup N)
  refine ⟨k, fun M hM γ hp => ?_⟩
  have hγ : -C ≤ γ ∧ γ + δ ≤ C := by
    obtain ⟨a, b, ha, hb, hab⟩ := hp
    have hk : 2 ≤ k := le_max_left _ _
    let i : Fin k := ⟨0, by lia⟩
    let j : Fin k := ⟨1, by lia⟩
    have hij : i < j := Fin.mk_lt_mk.2 zero_lt_one
    have hval (p q) : |φ.value (Sum.elim (a p) (b q))| ≤ C := by
      refine hC M M.isGauged _ ?_
      rintro (s | t)
      exacts [ha p s, hb q t]
    exact ⟨(neg_le_of_abs_le (hval i j)).trans ((hab i j).1 hij),
      ((hab j i).2 hij).trans (le_of_abs_le (hval j i))⟩
  let t := ⌊(γ + C) / (δ / 2)⌋₊
  have h0 : 0 ≤ (γ + C) / (δ / 2) := div_nonneg (by linarith [hγ.1]) hδ'.le
  have h1 : t * (δ / 2) ≤ γ + C := (le_div_iff₀ hδ').1 (Nat.floor_le h0)
  have h2 : γ + C ≤ (t + 1) * (δ / 2) := (div_le_iff₀ hδ').1 (Nat.lt_floor_add_one _).le
  have ht : t ≤ B := by
    have h3 : (t : ℝ) ≤ 2 * C / (δ / 2) := (le_div_iff₀ hδ').2 (by linarith [hγ.2])
    exact_mod_cast h3.trans hB
  have hNk : N t ≤ k :=
    (Finset.le_sup (f := N) (Finset.mem_range.2 (Nat.lt_succ_of_le ht))).trans (le_max_right _ _)
  obtain ⟨a, b, ha, hb, hab⟩ := hp.mono hNk
  refine hN t M hM ⟨a, b, ha, hb, fun i j => ⟨fun hij => ?_, fun hji => ?_⟩⟩
  · exact ((hab i j).1 hij).trans (by linarith)
  · exact le_trans (by nlinarith) ((hab i j).2 hji)

/-- **Theorem 1.1, ordered tables.** In every existentially closed globally valued field, all
formulas, including those with quantifiers, satisfy the same bound for fixed `φ`, `R` and `δ`. -/
theorem stable_ec {e : ℝ} (he : 0 ≤ e) {m n : ℕ} (φ : Formula gvf (Fin m ⊕ Fin n))
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (K : Type w) [Field K] (H : GVFHeight e K),
      IsExistentiallyClosedModel (GVFAx e) H.toStr → ∀ γ : ℝ,
        ¬ HasOrderPattern φ H.toStr R γ (γ + δ) N := by
  obtain ⟨N, hN⟩ := (isStable_axB.{w} he m n φ).uniform_gap R hδ
  exact ⟨N, fun _ _ H hH => hN H.toStr
    ((BigLift.isExistentiallyClosedModel_iff_models_axB he H.toStr).1 hH)⟩

end P0160
