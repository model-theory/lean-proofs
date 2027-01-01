module

public import Formalized.Common.IndependenceSentence
public import Formalized.P0055.QE
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# P0055: the theory is NIP

By quantifier elimination, the truth value of a formula `φ(x; y)` in `ℚ²` is determined by the signs
of finitely many functions of the form `F(x) + E(y)` (`P0055.sd_sep`). Given `n` tuples `y₁, …, yₙ`,
the signs of `F(x) + E(yᵢ)` can only increase if the value `F(x)` increases. So for each function
there are at most `2 n + 1` vectors of such signs, and the number of the sets `{i | φ(a; yᵢ)}` is
bounded by a polynomial in `n` (`P0055.two_pow_le`). Hence `φ` does not have the independence
property. This is Proposition 4.5 of the paper. The main result is `P0055.isNIP_theory`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0055

variable {α β : Type}

/-! ### Separation of the variables -/

variable (α β) in
/-- The functions of the form `g(x, y) = F(x) + E(y)`. -/
def Sep : Submodule ℚ ((α ⊕ β → V) → ℝ) where
  carrier := {g | ∃ (F : (α → V) → ℝ) (E : (β → V) → ℝ), ∀ x y, g (Sum.elim x y) = F x + E y}
  zero_mem' := ⟨0, 0, fun x y => by simp⟩
  add_mem' := by
    rintro f g ⟨F, E, hf⟩ ⟨F', E', hg⟩
    exact ⟨F + F', E + E', fun x y => by simp only [Pi.add_apply, hf, hg]; ring⟩
  smul_mem' := by
    rintro c f ⟨F, E, hf⟩
    exact ⟨c • F, c • E, fun x y => by simp only [Pi.smul_apply, hf, smul_add]⟩

theorem one_mem_Sep : (1 : (α ⊕ β → V) → ℝ) ∈ Sep α β := ⟨1, 0, fun x y => by simp⟩

theorem La_le_Sep : La (α ⊕ β) ≤ Sep α β := by
  rintro _ ⟨ℓ, hℓ, rfl⟩
  obtain ⟨u, _, v, _, h⟩ := exists_split hℓ
  exact ⟨fun x => lam (u x), fun y => lam (v y), fun x y => by simp [h]⟩

theorem pw_sep_th {ℓ : (α ⊕ β → V) → V} (hℓ : ℓ ∈ Fm (α ⊕ β)) :
    PW (Sep α β : Set ((α ⊕ β → V) → ℝ)) fun x => th (ℓ x) := by
  obtain ⟨u, _, v, _, h⟩ := exists_split hℓ
  have hval (x : α ⊕ β → V) :
      th (ℓ x) = Int.fract (th (u (x ∘ Sum.inl)) + th (v (x ∘ Sum.inr))) := by
    rw [← th_add, ← h, Sum.elim_comp_inl_inr]
  simp only [hval]
  refine PW.fract one_mem_Sep (f := fun x => th (u (x ∘ Sum.inl)) + th (v (x ∘ Sum.inr)))
    ⟨fun x => th (u x), fun y => th (v y), fun x y => rfl⟩ 2 fun x => ?_
  have h₁ := th_nonneg (u (x ∘ Sum.inl))
  have h₂ := th_lt_one (u (x ∘ Sum.inl))
  have h₃ := th_nonneg (v (x ∘ Sum.inr))
  have h₄ := th_lt_one (v (x ∘ Sum.inr))
  rw [abs_of_nonneg (by linarith)]
  push_cast
  linarith

theorem pw_sep {g : (α ⊕ β → V) → ℝ} (h : g ∈ Th (α ⊕ β)) :
    PW (Sep α β : Set ((α ⊕ β → V) → ℝ)) g := by
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain rfl | ⟨ℓ, hℓ, rfl⟩ := hg
    · exact PW.of_mem one_mem_Sep
    · exact pw_sep_th hℓ
  | zero => exact PW.of_mem (zero_mem _)
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.smul c

/-- A Boolean combination of comparisons in the variables `x` and `y` is a Boolean combination of
conditions on the signs of functions of the form `F(x) + E(y)`. -/
theorem sd_sep {P : (α ⊕ β → V) → Prop} (h : Cmp P) :
    SD (Sep α β : Set ((α ⊕ β → V) → ℝ)) P := by
  refine SD.trans h fun g hg τ => ?_
  rcases hg with hg | hg
  · exact SD.of_sign (La_le_Sep hg) fun σ => σ = τ
  · exact (pw_sep hg).sign τ

/-! ### Counting -/

/-- Let the truth value of a condition on `a` and `y` be determined by the signs of the numbers
`F k a + E k y`, where `k` ranges over a finite set with `d` elements. If all subsets of the set of
the elements `y₁, …, yₙ` are given by this condition for suitable elements `a`, then
`2 ^ n ≤ (2 n + 1) ^ d`. -/
theorem two_pow_le {κ A Y : Type} [Fintype κ] {F : κ → A → ℝ} {E : κ → Y → ℝ}
    {B : (κ → SignType) → Prop} {n : ℕ} {y : Fin n → Y}
    (h : ∀ I : Set (Fin n), ∃ a, ∀ i, B (fun k => SignType.sign (F k a + E k (y i))) ↔ i ∈ I) :
    2 ^ n ≤ (2 * n + 1) ^ Fintype.card κ := by
  classical
  choose a ha using h
  -- the sum of the signs determines the signs
  let s (k : κ) (r : ℝ) (i : Fin n) : ℤ := (SignType.sign (r + E k (y i)) : ℤ)
  have hcast : ∀ σ τ : SignType, σ ≤ τ → (σ : ℤ) ≤ τ := by decide
  have hinj : ∀ σ τ : SignType, (σ : ℤ) = τ → σ = τ := by decide
  have hbound : ∀ σ : SignType, -1 ≤ (σ : ℤ) ∧ (σ : ℤ) ≤ 1 := by decide
  have hmono (k : κ) {r r' : ℝ} (hr : r ≤ r') (i : Fin n) : s k r i ≤ s k r' i :=
    hcast _ _ (SignType.sign.monotone (by linarith))
  have hsum (k : κ) {r r' : ℝ} (hr : ∑ i, s k r i = ∑ i, s k r' i) : s k r = s k r' := by
    funext i
    rcases le_total r r' with hle | hle
    · exact (Finset.sum_eq_sum_iff_of_le fun i _ => hmono k hle i).1 hr i (Finset.mem_univ i)
    · exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hmono k hle i).1 hr.symm i
        (Finset.mem_univ i)).symm
  have hmem (k : κ) (r : ℝ) : ∑ i, s k r i ∈ Finset.Icc (-(n : ℤ)) n := by
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · simpa using Finset.card_nsmul_le_sum Finset.univ (s k r) (-1) fun i _ => (hbound _).1
    · simpa using Finset.sum_le_card_nsmul Finset.univ (s k r) 1 fun i _ => (hbound _).2
  let code : Set (Fin n) → κ → Finset.Icc (-(n : ℤ)) n := fun I k => ⟨_, hmem k (F k (a I))⟩
  have hcode : Function.Injective code := by
    intro I J hIJ
    ext i
    rw [← ha I i, ← ha J i]
    refine iff_of_eq (congrArg B (funext fun k => hinj _ _ ?_))
    exact congrFun (hsum k (congrArg Subtype.val (congrFun hIJ k))) i
  have := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_set, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at this
  convert this using 2
  omega

/-- Exponential growth is faster than polynomial growth. -/
theorem exists_lt_two_pow (d : ℕ) : ∃ n : ℕ, (2 * n + 1) ^ d < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨n, hn, hn₁⟩ := ((h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 ^ d by positivity))).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨n, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow] at hn
  have h₁ : (2 * n + 1) ^ d ≤ (n * 3) ^ d := Nat.pow_le_pow_left (by omega) d
  exact h₁.trans_lt (by exact_mod_cast hn)

/-! ### The theory is NIP -/

theorem exists_not_hasIndependencePropertyAt (φ : lang.Formula (α ⊕ β)) :
    ∃ k, ¬ φ.HasIndependencePropertyAt V k := by
  obtain ⟨κ, hκ, g, B, hg, hB⟩ := sd_sep (cmp_formula φ)
  choose F E hFE using hg
  cases nonempty_fintype κ
  obtain ⟨n, hn⟩ := exists_lt_two_pow (Fintype.card κ)
  refine ⟨n, fun ⟨b, hb⟩ => hn.not_ge (two_pow_le (F := F) (E := E) (B := B) (y := b) fun I => ?_)⟩
  obtain ⟨a, ha⟩ := hb I
  refine ⟨a, fun i => Iff.trans ?_ (ha i)⟩
  simpa only [hFE] using (hB (Sum.elim a (b i))).symm

/-- **The theory of the structure on `ℚ²` is NIP.** -/
theorem isNIP_theory : theory.IsNIP :=
  Theory.isNIP_completeTheory fun _ _ φ => exists_not_hasIndependencePropertyAt φ

end P0055
