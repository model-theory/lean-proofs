module

public import Formalized.Common.IctPattern
public import Formalized.P0055.Distal
import Formalized.Common.ElementarilyEquivalentTuples
import Formalized.Common.Monster

/-!
# P0055: the theory has dp-rank 2

Let `L` be a language with a structure on `ℚ²` whose sets that are definable without parameters are
the Boolean combinations of comparisons (`P0055.IsLineCircle`). Then the complete theory of this
structure has dp-rank `2` (`P0055.IsLineCircle.hasDpRank`). This is Proposition 4.8 of the paper.

The dp-rank is at least `2`, because intervals on the line and intervals on the circle can be
prescribed independently of each other: the pairs of `λ(v)` and `μ(v)` are dense in the plane. It is
not at least `3`. For suppose that there is a pattern of depth `3`. If its rows are cut off after
`n` places, then there are `n ^ 3` different patterns of truth values. But the truth values of the
`3 n` formulas at `x = N w` are determined by the signs of numbers `λ(w) - b` and `θ(w) - d`, where
`N` is fixed and the number of the `b` and `d` is at most `K n` for a constant `K`. All these signs
are determined by two integers, the sum of the signs of the numbers `λ(w) - b` and that of the signs
of the numbers `θ(w) - d`, because each sign is a monotone function of `λ(w)` or of `θ(w)`. So there
are at most `(2 K n + 1) ^ 2` patterns of truth values.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Set

namespace P0055

/-! ### Sums of monotone functions -/

/-- If monotone functions `f p` have the same sum at two places, then they have the same values at
these two places. -/
theorem eq_of_sum_eq {J : Type*} [Fintype J] {f : J → ℝ → ℤ} (hf : ∀ p, Monotone (f p)) {r r' : ℝ}
    (h : ∑ p, f p r = ∑ p, f p r') (p : J) : f p r = f p r' := by
  rcases le_total r r' with hle | hle
  · exact (Finset.sum_eq_sum_iff_of_le fun p _ => hf p hle).1 h p (Finset.mem_univ p)
  · exact ((Finset.sum_eq_sum_iff_of_le fun p _ => hf p hle).1 h.symm p (Finset.mem_univ p)).symm

theorem sum_mem_Icc {J : Type*} [Fintype J] {f : J → ℤ} (hf : ∀ p, |f p| ≤ 1) :
    ∑ p, f p ∈ Finset.Icc (-(Fintype.card J : ℤ)) (Fintype.card J) := by
  rw [Finset.mem_Icc, ← abs_le]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun p => |f p|) 1 fun p _ => hf p

/-- The sign of one of the functions `e(y)`, `λ(w) - b(y)` and `θ(w) - d(y)` is determined by the
value of one monotone function at `λ(w)` and the value of another one at `θ(w)`. -/
theorem exists_monotone_of_mem_Lits {ι : Type} {f : (ι → V) × V → ℝ} (hf : f ∈ Lits ι) :
    ∃ G G' : (ι → V) → ℝ → ℤ, (∀ y, Monotone (G y)) ∧ (∀ y, Monotone (G' y)) ∧
      (∀ y r, |G y r| ≤ 1) ∧ (∀ y r, |G' y r| ≤ 1) ∧
        ∀ y w w', G y (lam w) = G y (lam w') → G' y (th w) = G' y (th w') →
          SignType.sign (f (y, w)) = SignType.sign (f (y, w')) := by
  have hcast : ∀ σ τ : SignType, σ ≤ τ → (σ : ℤ) ≤ τ := by decide
  have hinj : ∀ σ τ : SignType, (σ : ℤ) = τ → σ = τ := by decide
  have habs : ∀ σ : SignType, |(σ : ℤ)| ≤ 1 := by decide
  have hmono (c : ℝ) : Monotone fun r => (SignType.sign (r - c) : ℤ) := fun r r' h =>
    hcast _ _ (SignType.sign.monotone (by linarith))
  rcases hf with ⟨e, -, rfl⟩ | ⟨b, -, rfl⟩ | ⟨d, -, rfl⟩
  · exact ⟨0, 0, fun _ => monotone_const, fun _ => monotone_const, by simp, by simp,
      fun _ _ _ _ _ => rfl⟩
  · exact ⟨fun y r => SignType.sign (r - b y), 0, fun y => hmono _, fun _ => monotone_const,
      fun _ _ => habs _, by simp, fun y w w' h _ => hinj _ _ h⟩
  · exact ⟨0, fun y r => SignType.sign (r - d y), fun _ => monotone_const, fun y => hmono _,
      by simp, fun _ _ => habs _, fun y w w' _ h => hinj _ _ h⟩

namespace IsLineCircle

variable {L : Language.{u, v}} [L.Structure V] (h : IsLineCircle L)

include h

/-! ### There is no pattern of depth 3 -/

/-- Let `φ₁(x; y₁)`, `φ₂(x; y₂)` and `φ₃(x; y₃)` be formulas, where `x` is a single variable. For
large `n` there are no tuples `b i j`, for `i ≤ 3` and `j < n`, such that for each `η` some element
`a` satisfies `φᵢ(x; b i j)` exactly for `j = η i`. For there would be `n ^ 3` different patterns of
truth values. But after the substitution `x = N w` these truth values depend only on the position of
`λ(w)` with respect to at most `K n` real numbers, and on the position of `θ(w)` with respect to at
most `K n` real numbers, where `N` and `K` do not depend on `n`. -/
theorem exists_not_pattern {m : Fin 3 → ℕ} (φ : ∀ i, L.Formula (Fin 1 ⊕ Fin (m i))) :
    ∃ n : ℕ, ¬ ∃ b : ∀ i, Fin n → Fin (m i) → V, ∀ η : Fin 3 → Fin n, ∃ a : Fin 1 → V,
      ∀ i j, (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i := by
  classical
  have hP (i : Fin 3) : Cmp fun v : Fin (m i) ⊕ Unit → V =>
      (φ i).Realize (Sum.elim (fun _ => v (Sum.inr ())) (v ∘ Sum.inl)) :=
    (h.cmp (φ i)).comp (σ := fun v => Sum.elim (fun _ => v (Sum.inr ())) (v ∘ Sum.inl)) fun k => by
      rcases k with k | k
      · exact coord_mem_Fm (Sum.inr ())
      · exact coord_mem_Fm (Sum.inl k)
  -- a common substitution `x = N w`
  choose N₀ hN₀ hSD using fun i => exists_sd_lits_of_dvd (hP i)
  let N : ℕ := ∏ i, N₀ i
  have hN : (N : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun i _ => hN₀ i : 0 < N).ne'
  choose κ hκ g B hg hB using fun i => hSD i N (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  choose G G' hG hG' hG₁ hG₁' hGG' using fun (i : Fin 3) (k : κ i) =>
    exists_monotone_of_mem_Lits (hg i k)
  have (i : Fin 3) : Fintype (κ i) := Fintype.ofFinite _
  let K : ℕ := ∑ i, Fintype.card (κ i)
  let n : ℕ := (2 * K + 1) ^ 2 + 1
  refine ⟨n, fun ⟨b, hb⟩ => ?_⟩
  choose a ha using hb
  let w (η : Fin 3 → Fin n) : V := (N : ℚ)⁻¹ • a η 0
  have hw (η : Fin 3 → Fin n) (i : Fin 3) (j : Fin n) :
      B i (fun k => SignType.sign (g i k (b i j, w η))) ↔ j = η i := by
    rw [← ha η i j, ← hB i (b i j, w η)]
    simp only [w, smul_inv_smul₀ hN, Sum.elim_inr, Sum.elim_comp_inl]
    have : (fun _ : Fin 1 => a η 0) = a η := funext fun l => congrArg _ (Subsingleton.elim _ _)
    rw [this]
  -- the two sums of signs determine `η`
  let J : Type := (Σ i, κ i) × Fin n
  have hJ : Fintype.card J = n * K := by
    rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, mul_comm]
  let code (η : Fin 3 → Fin n) : Finset.Icc (-(Fintype.card J : ℤ)) (Fintype.card J) ×
      Finset.Icc (-(Fintype.card J : ℤ)) (Fintype.card J) :=
    (⟨∑ p : J, G p.1.1 p.1.2 (b p.1.1 p.2) (lam (w η)), sum_mem_Icc fun p => hG₁ _ _ _ _⟩,
      ⟨∑ p : J, G' p.1.1 p.1.2 (b p.1.1 p.2) (th (w η)), sum_mem_Icc fun p => hG₁' _ _ _ _⟩)
  have hcode : Function.Injective code := by
    intro η η' hη
    have h₁ := eq_of_sum_eq (fun p : J => hG p.1.1 p.1.2 (b p.1.1 p.2))
      (congrArg (fun c => (c.1 : ℤ)) hη)
    have h₂ := eq_of_sum_eq (fun p : J => hG' p.1.1 p.1.2 (b p.1.1 p.2))
      (congrArg (fun c => (c.2 : ℤ)) hη)
    funext i
    have h₃ : (fun k => SignType.sign (g i k (b i (η i), w η))) =
        fun k => SignType.sign (g i k (b i (η i), w η')) :=
      funext fun k => hGG' i k _ _ _ (h₁ (⟨i, k⟩, η i)) (h₂ (⟨i, k⟩, η i))
    rw [← hw η' i (η i), ← h₃]
    exact (hw η i (η i)).2 rfl
  have hcard := Fintype.card_le_of_injective code hcode
  have hIcc : Fintype.card (Finset.Icc (-(Fintype.card J : ℤ)) (Fintype.card J)) =
      2 * (n * K) + 1 := by
    rw [Fintype.card_coe, Int.card_Icc, hJ]
    omega
  rw [Fintype.card_prod, hIcc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  have hn : 0 < n := Nat.succ_pos _
  have h₁ : 2 * (n * K) + 1 ≤ n * (2 * K + 1) := by nlinarith
  have h₂ : n ^ 3 ≤ n ^ 2 * (2 * K + 1) ^ 2 := by
    calc n ^ 3 ≤ (2 * (n * K) + 1) * (2 * (n * K) + 1) := hcard
      _ ≤ (n * (2 * K + 1)) * (n * (2 * K + 1)) := Nat.mul_le_mul h₁ h₁
      _ = n ^ 2 * (2 * K + 1) ^ 2 := by ring
  have h₃ : n ≤ (2 * K + 1) ^ 2 := by
    have : n ^ 2 * n ≤ n ^ 2 * (2 * K + 1) ^ 2 := by rwa [← pow_succ]
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  exact absurd h₃ (by simp [n])

/-- The theory does not have dp-rank at least `3`. -/
theorem not_dpRankGE : ¬ (L.completeTheory V).DpRankGE 3 := by
  rintro ⟨M, _, _, _, m, φ, b, hb⟩
  obtain ⟨n, hn⟩ := h.exists_not_pattern φ
  refine hn ?_
  choose a ha using fun η : Fin 3 → Fin n => hb fun i => η i
  -- finitely many truth values in `M` are also taken in `ℚ²`
  have hVM : V ≅[L] M := ((completeTheory.isComplete L V).models_elementarily_equivalent M V).symm
  obtain ⟨d, hd⟩ := hVM.exists_forall_realize_iff
    (ι := (Σ i : Fin 3, Fin n × Fin (m i)) ⊕ ((Fin 3 → Fin n) × Fin 1))
    (fun p : (Fin 3 → Fin n) × Fin 3 × Fin n => (φ p.2.1).relabel
      (Sum.elim (fun l => .inr (p.1, l)) fun l => .inl ⟨p.2.1, p.2.2, l⟩))
    (Sum.elim (fun p => b p.1 p.2.1 p.2.2) fun p => a p.1 p.2)
  refine ⟨fun i j l => d (.inl ⟨i, j, l⟩), fun η => ⟨fun l => d (.inr (η, l)), fun i j => ?_⟩⟩
  have h₁ := hd (η, i, j)
  simp only [Formula.realize_relabel, Sum.comp_elim] at h₁
  refine h₁.trans ((ha η i j).trans ?_)
  rw [Fin.ext_iff]

/-! ### There is a pattern of depth 2 -/

/-- The structure on `ℚ²` contains an ICT-pattern of depth `2`. The formulas are
`λ(y) < λ(x) < λ(y')` and `θ(y) < θ(x) < θ(y')`. In the first row the intervals are contained in
`(j, j + 1)`, and in the second row they are contained in `(1 / (j + 2), 1 / (j + 1))`. -/
theorem hasIctPattern_two : L.HasIctPattern V 2 := by
  have hl : (fun v : Fin 1 ⊕ Fin 2 → V => v (.inl 0)) ∈ Fm (Fin 1 ⊕ Fin 2) := coord_mem_Fm _
  have hr (i : Fin 2) : (fun v : Fin 1 ⊕ Fin 2 → V => v (.inr i)) ∈ Fm (Fin 1 ⊕ Fin 2) :=
    coord_mem_Fm _
  obtain ⟨φ, hφ⟩ := h.exists_formula (α := Fin 1 ⊕ Fin 2)
    (P := fun v => lam (v (.inr 0)) < lam (v (.inl 0)) ∧ lam (v (.inl 0)) < lam (v (.inr 1)))
    ((cmp_lt_of_mem_La (lam_mem_La (hr 0)) (lam_mem_La hl)).and
      (cmp_lt_of_mem_La (lam_mem_La hl) (lam_mem_La (hr 1))))
  obtain ⟨ψ, hψ⟩ := h.exists_formula (α := Fin 1 ⊕ Fin 2)
    (P := fun v => th (v (.inr 0)) < th (v (.inl 0)) ∧ th (v (.inl 0)) < th (v (.inr 1)))
    ((cmp_lt_of_mem_Th (th_mem_Th (hr 0)) (th_mem_Th hl)).and
      (cmp_lt_of_mem_Th (th_mem_Th hl) (th_mem_Th (hr 1))))
  -- the parameters of the first row
  have hu (j : ℕ) : ∃ u u' : V, (j : ℝ) < lam u ∧ lam u < lam u' ∧ lam u' < j + 1 := by
    obtain ⟨u, ⟨h₁, h₂⟩, -⟩ := exists_lam_th (a := j) (b := j + 1 / 2) (c := 0) (d := 1)
      (by linarith) le_rfl one_pos le_rfl
    obtain ⟨u', ⟨h₃, h₄⟩, -⟩ := exists_lam_th (a := j + 1 / 2) (b := j + 1) (c := 0) (d := 1)
      (by linarith) le_rfl one_pos le_rfl
    exact ⟨u, u', h₁, h₂.trans h₃, h₄⟩
  -- the parameters of the second row
  have ht (j : ℕ) : ∃ t t' : V, (1 / (j + 2) : ℝ) < th t ∧ th t < th t' ∧
      th t' < (1 / (j + 1) : ℝ) := by
    have h₀ : (1 / (j + 2) : ℝ) < 1 / (j + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h₁ : (0 : ℝ) < 1 / (j + 2) := by positivity
    have h₂ : (1 / (j + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨c, hc, hc'⟩ := exists_between h₀
    obtain ⟨t, -, h₃, h₄⟩ := exists_lam_th (a := 0) (b := 1) one_pos h₁.le hc (hc'.le.trans h₂)
    obtain ⟨t', -, h₅, h₆⟩ := exists_lam_th (a := 0) (b := 1) one_pos (h₁.trans hc).le hc' h₂
    exact ⟨t, t', h₃, h₄.trans h₅, h₆⟩
  choose u u' hu₁ hu₂ hu₃ using hu
  choose t t' ht₁ ht₂ ht₃ using ht
  let b₀ (j : ℕ) : Fin 2 → V := ![u j, u' j]
  let b₁ (j : ℕ) : Fin 2 → V := ![t j, t' j]
  refine ⟨fun _ => 2, ![φ, ψ], ![b₀, b₁], fun η => ?_⟩
  obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃, hx₄⟩ := exists_lam_th (hu₂ (η 0)) (th_nonneg _) (ht₂ (η 1))
    (th_lt_one _).le
  refine ⟨fun _ => x, fun i j => ?_⟩
  match i with
  | 0 =>
    refine (hφ _).trans ⟨fun ⟨h₁, h₂⟩ => ?_, fun hj => by subst hj; exact ⟨hx₁, hx₂⟩⟩
    have h₁ : lam (u j) < lam x := h₁
    have h₂ : lam x < lam (u' j) := h₂
    have h₃ : (j : ℝ) < η 0 + 1 := ((hu₁ j).trans h₁).trans (hx₂.trans (hu₃ _))
    have h₄ : (η 0 : ℝ) < j + 1 := ((hu₁ _).trans hx₁).trans (h₂.trans (hu₃ j))
    have h₃ : j < η 0 + 1 := by exact_mod_cast h₃
    have h₄ : η 0 < j + 1 := by exact_mod_cast h₄
    omega
  | 1 =>
    refine (hψ _).trans ⟨fun ⟨h₁, h₂⟩ => ?_, fun hj => by subst hj; exact ⟨hx₃, hx₄⟩⟩
    have h₁ : th (t j) < th x := h₁
    have h₂ : th x < th (t' j) := h₂
    have h₃ : (1 / (j + 2) : ℝ) < 1 / (η 1 + 1) :=
      ((ht₁ j).trans h₁).trans (hx₄.trans (ht₃ _))
    have h₄ : (1 / (η 1 + 2) : ℝ) < 1 / (j + 1) :=
      ((ht₁ _).trans hx₃).trans (h₂.trans (ht₃ j))
    rw [one_div_lt_one_div (by positivity) (by positivity)] at h₃ h₄
    have h₃ : η 1 + 1 < j + 2 := by exact_mod_cast h₃
    have h₄ : j + 1 < η 1 + 2 := by exact_mod_cast h₄
    omega

/-- The theory has dp-rank at least `2`. -/
theorem dpRankGE_two : (L.completeTheory V).DpRankGE 2 := by
  obtain ⟨M, _, ⟨f⟩, hM⟩ := exists_isMonster.{u, v, 0, 0} (L := L) V (Order.succ Cardinal.aleph0)
  have : Nonempty M := ⟨f 0⟩
  exact ⟨M, _, this, f.elementarilyEquivalent.theory_model, h.hasIctPattern_two.of_isSaturated
    (Order.lt_succ _) hM.isSaturated f.elementarilyEquivalent⟩

/-- **The theory has dp-rank 2.** -/
theorem hasDpRank : (L.completeTheory V).HasDpRank 2 := ⟨h.dpRankGE_two, h.not_dpRankGE⟩

end IsLineCircle

end P0055
