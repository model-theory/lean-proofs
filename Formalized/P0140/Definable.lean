module

public import Formalized.Common.ContinuousLogic.Invariant
public import Formalized.P0140.Cells
public import Formalized.P0140.Defs

/-!
# Randomly generically stable measures are definable

Let `μ` be a global Keisler measure, and let `p` be a global type of the randomization that extends
`μ` and is generically stable over `M^Ω`. For every formula `φ(x, y)`, the function
`b ↦ μ(φ(x, b))` is approximated uniformly by formulas with parameters from `U`, since `μ` is a
convex combination of means that are approximated by averages over finitely many points. Moreover,
the number `μ(φ(x, b))` depends only on the type of `b` over `M`, since every automorphism of `U`
acts on the random elements. By compactness, `μ` is definable over `M`.
-/

public section

open FirstOrder Set MeasureTheory Cardinal ContinuousLogic

universe u v w w₁ w₂

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] [Nonempty U] {x : Type} [Finite x]
  {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω} {𝒞 : Type w₂} [Structure (randomization L) 𝒞]
  {j : RandomElement P U → 𝒞} {p : GlobalType (randomization L) 𝒞 x} {e : ℕ}

omit [Nonempty U] in
/-- The expected values given by `p` are approximated uniformly by formulas over `U`. -/
theorem exists_formula_approx {size : ∀ η : Type, Formula L (x ⊕ η) → ℝ → ℕ}
    (hsize : ∀ {α T : Type} [Finite α] [Finite T] {η : T → Type} [∀ t, Finite (η t)]
      (G : ∀ t, Formula L (x ⊕ η t)) (I : T → Finset α) (ε : T → ℝ), (∀ t, 0 < ε t) →
      (∀ t, size _ (G t) (ε t) ≤ (I t).card) → HasCells j p G I ε)
    (φ : Formula L (x ⊕ Fin e)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : Type) (_ : Finite γ) (ψ : Formula L (Fin e ⊕ γ)) (d : γ → U), ∀ b : Fin e → U,
      |p.eval φ.expect (fun i => j (.const P (b i))) - ψ.realize (Sum.elim b d)| ≤ ε := by
  let n : ℕ := size _ φ ε + 1
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_pos _)
  obtain ⟨J, _, c, ν, ξ, hc, -, hev, happ⟩ := hsize (α := Fin n) (T := Unit) (fun _ => φ)
    (fun _ => Finset.univ) (fun _ => ε) (fun _ => hε) fun _ => by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.le_succ _
  let f := Fintype.equivFin J
  refine ⟨Fin (Fintype.card J) × (Fin n × x), inferInstance,
    .const (n : ℝ)⁻¹ * .sum fun s => .const (c (f.symm s)) * .sum fun i : Fin n =>
      φ.relabel (Sum.elim (fun k => Sum.inr (s, (i, k))) Sum.inl),
    fun z => ξ (f.symm z.1) z.2.1 z.2.2, fun b => ?_⟩
  have h1 := happ () fun _ => b
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : Formula.realize (Formula.const (n : ℝ)⁻¹ * .sum fun s => .const (c (f.symm s)) *
      .sum fun i : Fin n => φ.relabel (Sum.elim (fun k => Sum.inr (s, (i, k))) Sum.inl))
        (Sum.elim b fun z : Fin (Fintype.card J) × (Fin n × x) => ξ (f.symm z.1) z.2.1 z.2.2) =
      (n : ℝ)⁻¹ * ∑ s, c s * ∑ i, φ.realize (Sum.elim (ξ s i) b) := by
    simp only [Formula.realize_mul, Formula.realize_const, Formula.realize_sum,
      Formula.realize_relabel, Sum.comp_elim]
    rw [← f.symm.sum_comp]
    rfl
  rw [hev, h2, abs_sub_comm]
  have h3 : (n : ℝ)⁻¹ * ∑ s, c s * ∑ i, φ.realize (Sum.elim (ξ s i) b) -
      ∑ s, c s * ν s (fun a => φ.realize (Sum.elim a b)) =
        (n : ℝ)⁻¹ * ∑ s, c s * (∑ i, φ.realize (Sum.elim (ξ s i) b) -
          n * ν s fun a => φ.realize (Sum.elim a b)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (n : ℝ)]
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ hn.ne']
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
  refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) h1
  exact Finset.sum_congr rfl fun s _ => by rw [abs_mul, abs_of_nonneg (hc s)]

variable [IsProbabilityMeasure P] {M : Set U} {κ : Cardinal.{w}}

/-- Tuples from `U` with the same type over `M` have the same type over `M^Ω`, if they are regarded
as tuples of constant random elements. -/
theorem sameType_const (hU : IsStronglyHomogeneous L κ U) (hM : #M < κ)
    (hj : IsElementary (randomization L) j) {b b' : Fin e → U} (h : SameType L M b b') :
    SameType (randomization L) (j '' randomElements P M) (fun i => j (.const P (b i)))
      fun i => j (.const P (b' i)) := by
  obtain ⟨g, hg, hgM, rfl⟩ := hU M hM e b b' h
  intro Ψ
  choose s hs hs' using fun y : (j '' randomElements P M : Set 𝒞) => y.2
  have h1 : ∀ b : Fin e → U, Sum.elim (fun i => j (.const P (b i))) (↑) =
      j ∘ Sum.elim (fun i => RandomElement.const P (b i)) s := by
    intro b
    rw [Sum.comp_elim]
    exact congrArg _ (funext fun y => (hs' y).symm)
  have h2 : Sum.elim (fun i => RandomElement.const P ((g ∘ b) i)) s =
      RandomElement.map (P := P) g ∘ Sum.elim (fun i => RandomElement.const P (b i)) s := by
    rw [Sum.comp_elim]
    congr 1
    funext y
    ext ω
    exact (hgM _ (hs y ω)).symm
  rw [h1, h1, hj.realize, hj.realize, h2, (RandomElement.isAutomorphism_map hg).realize]

/-- If a global type of the randomization extends `μ` and is generically stable over `M^Ω`, then `μ`
is definable over `M`. -/
theorem isDefinable {μ : KeislerMeasure L U x} (hU : IsMonster L κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (hj : IsElementary (randomization L) j) (hext : Extends j p μ)
    (hp : p.IsInvariant (j '' randomElements P M))
    {size : ∀ η : Type, Formula L (x ⊕ η) → ℝ → ℕ}
    (hsize : ∀ {α T : Type} [Finite α] [Finite T] {η : T → Type} [∀ t, Finite (η t)]
      (G : ∀ t, Formula L (x ⊕ η t)) (I : T → Finset α) (ε : T → ℝ), (∀ t, 0 < ε t) →
      (∀ t, size _ (G t) (ε t) ≤ (I t).card) → HasCells j p G I ε) : μ.IsDefinable M := by
  intro e φ ε hε
  obtain ⟨γ, _, ψ, d, hψ⟩ := exists_formula_approx hsize φ (ε := ε / 5) (by positivity)
  obtain ⟨θ, hθ⟩ := hU.isSaturated.exists_formula_of_invariant hκ hM (g := μ.eval φ)
    (fun b b' h => by
      have h1 := hp.eval_eq (φ.expect.relabel (Sum.map id Sum.inl))
        (sameType_const hU.isStronglyHomogeneous hM hj h)
      simp only [GlobalType.eval_relabel, Sum.elim_comp_inl] at h1
      rwa [hext, hext] at h1)
    ψ d (ε := ε / 5) (by positivity) fun b => by
      have h1 := hψ b
      rwa [hext] at h1
  exact ⟨θ, fun b => (hθ b).trans (by linarith)⟩

end P0140
