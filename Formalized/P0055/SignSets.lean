module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

/-!
# P0055: Boolean combinations of sign conditions

Let `X` be a set, and let `𝒢` be a set of functions `X → ℝ`.

* `P0055.SD 𝒢 P` says that the condition `P` on elements of `X` is a Boolean combination of
  conditions on the signs of finitely many functions from `𝒢`. Every such condition says that the
  vector of the signs of these functions belongs to a certain set `B`, and this is the definition.
* `P0055.PW 𝒢 f` says that the function `f` agrees piecewise with functions from `𝒢`: the set `X` is
  covered by finitely many pieces that are given by such conditions, and on each piece `f` is equal
  to a function from `𝒢`.

If `f` agrees piecewise with functions from `𝒢`, then conditions on the sign of `f` are Boolean
combinations of conditions on the signs of functions from `𝒢` (`P0055.PW.sign`). If `𝒢` is a
`ℚ`-linear space of functions that contains the constant function `1`, then this holds for the
fractional part of every bounded function from `𝒢` (`P0055.PW.fract`).
-/

@[expose] public section

namespace P0055

variable {X Y : Type}

/-- The condition `P` is a Boolean combination of conditions on the signs of finitely many functions
from `𝒢`. -/
def SD (𝒢 : Set (X → ℝ)) (P : X → Prop) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (g : κ → X → ℝ) (B : (κ → SignType) → Prop),
    (∀ k, g k ∈ 𝒢) ∧ ∀ x, P x ↔ B fun k => SignType.sign (g k x)

namespace SD

variable {𝒢 ℋ : Set (X → ℝ)} {P Q : X → Prop}

theorem congr (h : SD 𝒢 P) (hPQ : ∀ x, P x ↔ Q x) : SD 𝒢 Q :=
  let ⟨κ, hκ, g, B, hg, hB⟩ := h
  ⟨κ, hκ, g, B, hg, fun x => (hPQ x).symm.trans (hB x)⟩

theorem of_sign {g : X → ℝ} (hg : g ∈ 𝒢) (B : SignType → Prop) :
    SD 𝒢 fun x => B (SignType.sign (g x)) :=
  ⟨Unit, inferInstance, fun _ => g, fun τ => B (τ ()), fun _ => hg, fun _ => Iff.rfl⟩

theorem const (p : Prop) : SD 𝒢 fun _ => p :=
  ⟨Empty, inferInstance, Empty.elim, fun _ => p, fun k => k.elim, fun _ => Iff.rfl⟩

theorem not (h : SD 𝒢 P) : SD 𝒢 fun x => ¬ P x :=
  let ⟨κ, hκ, g, B, hg, hB⟩ := h
  ⟨κ, hκ, g, fun τ => ¬ B τ, hg, fun x => not_congr (hB x)⟩

theorem all {ι : Type} [Finite ι] {P : ι → X → Prop} (h : ∀ i, SD 𝒢 (P i)) :
    SD 𝒢 fun x => ∀ i, P i x := by
  choose κ hκ g B hg hB using h
  exact ⟨Σ i, κ i, inferInstance, fun k => g k.1 k.2, fun τ => ∀ i, B i fun k => τ ⟨i, k⟩,
    fun k => hg k.1 k.2, fun x => forall_congr' fun i => hB i x⟩

theorem ex {ι : Type} [Finite ι] {P : ι → X → Prop} (h : ∀ i, SD 𝒢 (P i)) :
    SD 𝒢 fun x => ∃ i, P i x :=
  (all fun i => (h i).not).not.congr fun x => by simp

theorem and (h : SD 𝒢 P) (h' : SD 𝒢 Q) : SD 𝒢 fun x => P x ∧ Q x :=
  (all (P := fun b x => cond b (P x) (Q x)) fun b => by cases b <;> assumption).congr fun x => by
    simp [and_comm]

theorem imp (h : SD 𝒢 P) (h' : SD 𝒢 Q) : SD 𝒢 fun x => P x → Q x :=
  (h.and h'.not).not.congr fun x => by tauto

theorem comap {𝒢' : Set (Y → ℝ)} (h : SD 𝒢 P) (f : Y → X) (hf : ∀ g ∈ 𝒢, g ∘ f ∈ 𝒢') :
    SD 𝒢' fun y => P (f y) :=
  let ⟨κ, hκ, g, B, hg, hB⟩ := h
  ⟨κ, hκ, fun k => g k ∘ f, B, fun k => hf _ (hg k), fun y => hB (f y)⟩

/-- If the conditions on the signs of finitely many functions are Boolean combinations of conditions
on the signs of functions from `𝒢`, then so is every condition on the vector of these signs. -/
theorem of_signs {κ : Type} [Finite κ] {g : κ → X → ℝ}
    (h : ∀ k, ∀ τ : SignType, SD 𝒢 fun x => SignType.sign (g k x) = τ)
    (B : (κ → SignType) → Prop) : SD 𝒢 fun x => B fun k => SignType.sign (g k x) := by
  refine (ex fun τ : κ → SignType => (const (B τ)).and (all fun k => h k (τ k))).congr fun x => ?_
  constructor
  · rintro ⟨τ, h, h'⟩
    rwa [← funext h'] at h
  · exact fun h => ⟨_, h, fun _ => rfl⟩

/-- If the conditions on the signs of the functions from `𝒢` are Boolean combinations of conditions
on the signs of functions from `ℋ`, then `𝒢` can be replaced by `ℋ`. -/
theorem trans (h : SD 𝒢 P)
    (H : ∀ g ∈ 𝒢, ∀ τ : SignType, SD ℋ fun x => SignType.sign (g x) = τ) : SD ℋ P :=
  let ⟨_, _, g, B, hg, hB⟩ := h
  (of_signs (fun k => H (g k) (hg k)) B).congr fun x => (hB x).symm

end SD

/-- The function `f` agrees piecewise with functions from `𝒢`: finitely many pieces that are given
by Boolean combinations of sign conditions on functions from `𝒢` cover `X`, and on each piece `f` is
equal to a function from `𝒢`. -/
def PW (𝒢 : Set (X → ℝ)) (f : X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (P : ι → X → Prop) (g : ι → X → ℝ),
    (∀ i, SD 𝒢 (P i)) ∧ (∀ i, g i ∈ 𝒢) ∧ (∀ x, ∃ i, P i x) ∧ ∀ i x, P i x → f x = g i x

namespace PW

variable {f f' : X → ℝ}

theorem sign {𝒢 : Set (X → ℝ)} (h : PW 𝒢 f) (τ : SignType) :
    SD 𝒢 fun x => SignType.sign (f x) = τ := by
  obtain ⟨ι, hι, P, g, hP, hg, hcov, hfg⟩ := h
  refine (SD.ex fun i => (hP i).and (SD.of_sign (hg i) fun σ => σ = τ)).congr fun x => ?_
  constructor
  · rintro ⟨i, hi, h⟩
    rwa [hfg i x hi]
  · intro h
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, hi, by rwa [← hfg i x hi]⟩

theorem of_mem {𝒢 : Set (X → ℝ)} (h : f ∈ 𝒢) : PW 𝒢 f :=
  ⟨Unit, inferInstance, fun _ _ => True, fun _ => f, fun _ => SD.const True, fun _ => h,
    fun _ => ⟨(), trivial⟩, fun _ _ _ => rfl⟩

variable {W : Submodule ℚ (X → ℝ)}

theorem add (h : PW (W : Set (X → ℝ)) f) (h' : PW (W : Set (X → ℝ)) f') :
    PW (W : Set (X → ℝ)) (f + f') := by
  obtain ⟨ι, hι, P, g, hP, hg, hcov, hfg⟩ := h
  obtain ⟨ι', hι', P', g', hP', hg', hcov', hfg'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun i x => P i.1 x ∧ P' i.2 x, fun i => g i.1 + g' i.2,
    fun i => (hP i.1).and (hP' i.2), fun i => W.add_mem (hg i.1) (hg' i.2), fun x => ?_,
    fun i x hi => ?_⟩
  · obtain ⟨i, hi⟩ := hcov x
    obtain ⟨i', hi'⟩ := hcov' x
    exact ⟨(i, i'), hi, hi'⟩
  · simp only [Pi.add_apply, hfg _ _ hi.1, hfg' _ _ hi.2]

theorem smul (c : ℚ) (h : PW (W : Set (X → ℝ)) f) : PW (W : Set (X → ℝ)) (c • f) := by
  obtain ⟨ι, hι, P, g, hP, hg, hcov, hfg⟩ := h
  exact ⟨ι, hι, P, fun i => c • g i, hP, fun i => W.smul_mem c (hg i), hcov,
    fun i x hi => by simp only [Pi.smul_apply, hfg _ _ hi]⟩

theorem fract (h1 : (1 : X → ℝ) ∈ W) (hf : f ∈ W) (C : ℕ) (hC : ∀ x, |f x| ≤ C) :
    PW (W : Set (X → ℝ)) fun x => Int.fract (f x) := by
  have hmem (q : ℚ) : f - q • (1 : X → ℝ) ∈ W := W.sub_mem hf (W.smul_mem q h1)
  have hval (q : ℚ) (x : X) : (f - q • (1 : X → ℝ)) x = f x - q := by
    simp [Rat.smul_def]
  refine ⟨Set.Icc (-(C : ℤ)) C, inferInstance, fun i x => ((i : ℤ) : ℝ) ≤ f x ∧ f x < (i : ℤ) + 1,
    fun i => f - ((i : ℤ) : ℚ) • (1 : X → ℝ), fun i => ?_, fun i => hmem _, fun x => ?_,
    fun i x hi => ?_⟩
  · refine ((SD.of_sign (hmem (i : ℤ)) fun σ => σ ≠ -1).and
      (SD.of_sign (hmem ((i : ℤ) + 1)) fun σ => σ = -1)).congr fun x => ?_
    rw [hval, hval, ne_eq, sign_eq_neg_one_iff, sign_eq_neg_one_iff, not_lt, sub_nonneg, sub_neg]
    push_cast
    rfl
  · have h := abs_le.1 (hC x)
    refine ⟨⟨⌊f x⌋, ?_, ?_⟩, Int.floor_le _, Int.lt_floor_add_one _⟩
    · exact Int.le_floor.2 (by push_cast; exact h.1)
    · exact Int.floor_le_iff.2 (by push_cast; linarith [h.2])
  · simp only [hval, Int.fract, Int.floor_eq_iff.2 hi, Rat.cast_intCast]

end PW

end P0055
