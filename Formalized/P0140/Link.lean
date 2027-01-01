module

public import Formalized.Common.ContinuousLogic.KeislerMeasure
public import Formalized.P0140.Mean

/-!
# Morley powers of definable measures and powers of means

Let `μ` be a global Keisler measure, and let `m` be a mean on the set of the `x`-tuples from the
model that has the same values as `μ` at all formulas. If `μ` is definable, then the Morley powers
of `μ` have the same values as the powers of `m` at all uniform limits of formulas
(`P0140.morleyPow_eq_pow`). The error of a random sample is such a limit
(`P0140.isPredicate_sampleError`). So its expected value can be computed with the powers of `m`.
-/

public section

open FirstOrder Set Filter Topology ContinuousLogic

universe u v w w'

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] [Nonempty U] {x : Type}

/-- The function `F` on the `n`-tuples of `x`-tuples is a uniform limit of formulas over `U`. -/
@[expose] def IsPredicate (L : Language.{u, v}) {U : Type w} [Structure L U] {x : Type} {n : ℕ}
    (F : (Fin n → x → U) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ψ : Formula L ((Fin n × x) ⊕ U),
    ∀ a, |F a - ψ.realize (Sum.elim (fun z => a z.1 z.2) id)| ≤ ε

theorem IsPredicate.exists_abs_le {n : ℕ} {F : (Fin n → x → U) → ℝ} (hF : IsPredicate L F) :
    ∃ C, ∀ a, |F a| ≤ C := by
  obtain ⟨ψ, hψ⟩ := hF 1 one_pos
  obtain ⟨C, hC⟩ := ψ.exists_abs_realize_le (N := U)
  refine ⟨1 + C, fun a => ?_⟩
  have := abs_add_le (F a - ψ.realize (Sum.elim (fun z => a z.1 z.2) id))
    (ψ.realize (Sum.elim (fun z => a z.1 z.2) id))
  rw [sub_add_cancel] at this
  exact this.trans (add_le_add (hψ a) (hC _))

/-- A formula over `U` in the variables `(x₀, …, xₙ)`, regarded as a formula in `x₀` whose
parameters are the other variables and a finite tuple from `U`. -/
theorem exists_split {n : ℕ} (ψ : Formula L ((Fin (n + 1) × x) ⊕ U)) :
    ∃ (β : Type) (_ : Finite β) (ψ' : Formula L (x ⊕ ((Fin n × x) ⊕ β))) (d : β → U),
      ∀ (a : x → U) (c : Fin n → x → U),
        ψ'.realize (Sum.elim a (Sum.elim (fun z => c z.1 z.2) d)) =
          ψ.realize (Sum.elim (fun z => (Fin.cons a c : Fin (n + 1) → x → U) z.1 z.2) id) := by
  obtain ⟨β, hβ, φ, g, rfl⟩ := ψ.exists_finite_relabel
  let h : β → x ⊕ ((Fin n × x) ⊕ β) := fun i =>
    (g i).elim (fun z => Fin.cases (.inl z.2) (fun l => .inr (.inl (l, z.2))) z.1)
      fun _ => .inr (.inr i)
  refine ⟨β, hβ, φ.relabel h, fun i => (g i).elim (fun _ => Classical.arbitrary U) id,
    fun a c => ?_⟩
  rw [Formula.realize_relabel, Formula.realize_relabel]
  congr 1
  funext i
  simp only [Function.comp_apply, h]
  rcases hi : g i with ⟨l, k⟩ | y
  · refine Fin.cases ?_ (fun l => ?_) l <;> simp
  · simp [hi]

variable {μ : KeislerMeasure L U x} {M : Set U} {m : Mean (x → U)}

omit [Nonempty U] in
/-- Definability for formulas whose parameters are indexed by an arbitrary finite type. -/
theorem _root_.ContinuousLogic.KeislerMeasure.IsDefinable.exists_formula (hμ : μ.IsDefinable M)
    {η : Type} [Finite η] (φ : Formula L (x ⊕ η)) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : Formula L (η ⊕ M), ∀ b : η → U,
      |μ.eval φ b - θ.realize (Sum.elim b (↑))| ≤ ε := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin η
  obtain ⟨θ, hθ⟩ := hμ n (φ.relabel (Sum.map id e)) ε hε
  refine ⟨θ.relabel (Sum.map e.symm id), fun b => ?_⟩
  have := hθ (b ∘ e.symm)
  rw [μ.eval_relabel, Function.comp_assoc, e.symm_comp_self, Function.comp_id] at this
  rwa [Formula.realize_relabel, Sum.elim_comp_map]

variable (hm : ∀ {η : Type} [Finite η] (φ : Formula L (x ⊕ η)) (b : η → U),
  μ.eval φ b = m fun a => φ.realize (Sum.elim a b))

include hm

theorem integral_eq {n : ℕ} [Finite x] {F : (Fin (n + 1) → x → U) → ℝ} (hF : IsPredicate L F)
    (c : Fin n → x → U) :
    (μ.integral fun a => F (Fin.cons a c)) = m fun a => F (Fin.cons a c) := by
  obtain ⟨C, hC⟩ := hF.exists_abs_le
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨ψ, hψ⟩ := hF (ε / 2) (half_pos hε)
  obtain ⟨β, _, ψ', d, h⟩ := exists_split ψ
  have h1 := μ.abs_integral_sub_eval_le (F := fun a => F (Fin.cons a c)) (φ := ψ')
    (c := Sum.elim (fun z => c z.1 z.2) d) fun a => by
      rw [h]
      exact hψ (Fin.cons a c)
  rw [hm] at h1
  have h2 := m.abs_map_le (F := fun a => F (Fin.cons a c) -
    ψ'.realize (Sum.elim a (Sum.elim (fun z => c z.1 z.2) d))) fun a => by
      rw [h]
      exact hψ (Fin.cons a c)
  rw [Mean.map_fun_sub, abs_sub_comm] at h2
  rw [Real.dist_eq]
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by linarith))

theorem isPredicate_map [Finite x] (hμ : μ.IsDefinable M) {n : ℕ}
    {F : (Fin (n + 1) → x → U) → ℝ} (hF : IsPredicate L F) :
    IsPredicate L fun c : Fin n → x → U => m fun a => F (Fin.cons a c) := by
  intro ε hε
  obtain ⟨ψ, hψ⟩ := hF (ε / 2) (half_pos hε)
  obtain ⟨β, _, ψ', d, h⟩ := exists_split ψ
  obtain ⟨θ, hθ⟩ := hμ.exists_formula ψ' (half_pos hε)
  refine ⟨θ.relabel (Sum.elim (Sum.elim .inl fun i => .inr (d i)) fun y => .inr y), fun c => ?_⟩
  have h1 := hθ (Sum.elim (fun z => c z.1 z.2) d)
  rw [hm] at h1
  have h2 := m.abs_map_le (F := fun a => F (Fin.cons a c) -
    ψ'.realize (Sum.elim a (Sum.elim (fun z => c z.1 z.2) d))) fun a => by
      rw [h]
      exact hψ (Fin.cons a c)
  rw [Mean.map_fun_sub] at h2
  rw [Formula.realize_relabel]
  simp only [Sum.comp_elim]
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 h1).trans (by linarith))

/-- The Morley powers of a definable measure `μ` agree with the powers of a mean that has the same
values as `μ` at all formulas. -/
theorem morleyPow_eq_pow [Finite x] (hμ : μ.IsDefinable M) {n : ℕ}
    {F : (Fin n → x → U) → ℝ} (hF : IsPredicate L F) : μ.morleyPow n F = m.pow n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [KeislerMeasure.morleyPow, Mean.pow_succ_apply]
    simp only [integral_eq hm hF]
    exact ih (isPredicate_map hm hμ hF)

omit hm

theorem abs_iSup_sub_iSup_le {β : Type*} [Nonempty β] {f g : β → ℝ} {C D ε : ℝ}
    (hf : ∀ b, |f b| ≤ C) (hg : ∀ b, |g b| ≤ D) (h : ∀ b, |f b - g b| ≤ ε) :
    |(⨆ b, f b) - ⨆ b, g b| ≤ ε := by
  have hf' : BddAbove (range f) := ⟨C, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hf b)).2⟩
  have hg' : BddAbove (range g) := ⟨D, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hg b)).2⟩
  have h1 : ⨆ b, f b ≤ (⨆ b, g b) + ε := ciSup_le fun b => by
    linarith [le_ciSup hg' b, (abs_le.1 (h b)).2]
  have h2 : ⨆ b, g b ≤ (⨆ b, f b) + ε := ciSup_le fun b => by
    linarith [le_ciSup hf' b, (abs_le.1 (h b)).1]
  rw [abs_le]
  constructor <;> linarith

/-- The error of a sample is a uniform limit of formulas with parameters from `M`. -/
theorem exists_formula_sampleError (hμ : μ.IsDefinable M) {e : ℕ} (φ : Formula L (x ⊕ Fin e))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ ψ : Formula L ((Fin n × x) ⊕ M), ∀ a : Fin n → x → U,
      |μ.sampleError φ n a - ψ.realize (Sum.elim (fun z => a z.1 z.2) (↑))| ≤ ε := by
  obtain ⟨θ, hθ⟩ := hμ e φ ε hε
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := U)
  let ψ : Formula L (((Fin n × x) ⊕ M) ⊕ Fin e) :=
    (Formula.const (n : ℝ)⁻¹ * Formula.sum (fun i : Fin n =>
      φ.relabel (Sum.elim (fun k => Sum.inl (Sum.inl (i, k))) Sum.inr)) -
        θ.relabel (Sum.elim Sum.inr fun y => Sum.inl (Sum.inr y))).abs
  obtain ⟨D, hD⟩ := ψ.exists_abs_realize_le (N := U)
  have hψ : ∀ (a : Fin n → x → U) (b : Fin e → U),
      ψ.realize (Sum.elim (Sum.elim (fun z => a z.1 z.2) (↑)) b) =
        |(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - θ.realize (Sum.elim b (↑))| := by
    intro a b
    simp only [ψ, Formula.realize_abs, Formula.realize_sub, Formula.realize_mul,
      Formula.realize_const, Formula.realize_sum, Formula.realize_relabel, Sum.comp_elim]
    rfl
  refine ⟨.sup ψ, fun a => ?_⟩
  rw [Formula.realize_sup, KeislerMeasure.sampleError]
  have h1 : ∀ b, |(|(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b|) -
      ψ.realize (Sum.elim (Sum.elim (fun z => a z.1 z.2) (↑)) b)| ≤ ε := by
    intro b
    rw [hψ]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hθ b
  refine abs_iSup_sub_iSup_le (C := ε + D) (fun b => ?_) (fun b => hD _) h1
  have h2 := abs_add_le (|(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b| -
    ψ.realize (Sum.elim (Sum.elim (fun z => a z.1 z.2) (↑)) b))
      (ψ.realize (Sum.elim (Sum.elim (fun z => a z.1 z.2) (↑)) b))
  rw [sub_add_cancel] at h2
  exact h2.trans (add_le_add (h1 b) (hD _))

theorem isPredicate_sampleError (hμ : μ.IsDefinable M) {e : ℕ} (φ : Formula L (x ⊕ Fin e)) (n : ℕ) :
    IsPredicate L (μ.sampleError φ n) := by
  intro ε hε
  obtain ⟨ψ, hψ⟩ := exists_formula_sampleError hμ φ n hε
  refine ⟨ψ.relabel (Sum.map id (↑)), fun a => ?_⟩
  have := hψ a
  rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Function.id_comp]

end P0140
