module

public import Formalized.Common.Distal
public import Formalized.P0055.Definable
public import Formalized.P0055.NIP

/-!
# P0055: the theory is distal

Let `L` be a language with a structure on `ℚ²` whose sets that are definable without parameters are
the Boolean combinations of comparisons (`P0055.IsLineCircle`). Then the complete theory of this
structure is distal (`P0055.IsLineCircle.isDistal`). This is Proposition 4.7 of the paper.

By `P0055.exists_separation`, the truth value of a formula `φ(x; y)` is determined by the signs of
finitely many numbers `F(x) + E(y)`, where `F` and `E` are functions of the same kind as in the
comparisons. The relations `F(x) < F(x')` are definable. So we can apply the criterion for distal
theories `FirstOrder.Language.Theory.isDistal_completeTheory`: if the values `F(x)`, `F(x')` and
`F(x'')` are strictly increasing, strictly decreasing or all equal, and if `F(x) + E(y)` and
`F(x'') + E(y)` have the same sign, then `F(x') + E(y)` has this sign as well.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Set

namespace P0055

variable {α β : Type}

/-! ### Separation of the variables -/

/-- The functions of the form `g(x, y) = F(x) + E(y)` with `F ∈ A` and `E ∈ B`. -/
def SepIn (A : Submodule ℚ ((α → V) → ℝ)) (B : Submodule ℚ ((β → V) → ℝ)) :
    Submodule ℚ ((α ⊕ β → V) → ℝ) where
  carrier := {g | ∃ F ∈ A, ∃ E ∈ B, ∀ x y, g (Sum.elim x y) = F x + E y}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun x y => by simp⟩
  add_mem' := by
    rintro f g ⟨F, hF, E, hE, hf⟩ ⟨F', hF', E', hE', hg⟩
    exact ⟨F + F', add_mem hF hF', E + E', add_mem hE hE', fun x y => by
      simp only [Pi.add_apply, hf, hg]; ring⟩
  smul_mem' := by
    rintro c f ⟨F, hF, E, hE, hf⟩
    exact ⟨c • F, Submodule.smul_mem _ c hF, c • E, Submodule.smul_mem _ c hE, fun x y => by
      simp only [Pi.smul_apply, hf, smul_add]⟩

theorem pw_sepIn {g : (α ⊕ β → V) → ℝ} (h : g ∈ Th (α ⊕ β)) :
    PW (SepIn (Th α) (Th β) : Set ((α ⊕ β → V) → ℝ)) g := by
  have h1 : (1 : (α ⊕ β → V) → ℝ) ∈ SepIn (Th α) (Th β) :=
    ⟨1, one_mem_Th, 0, zero_mem _, fun x y => by simp⟩
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain rfl | ⟨ℓ, hℓ, rfl⟩ := hg
    · exact PW.of_mem h1
    · obtain ⟨u, hu, v, hv, h⟩ := exists_split hℓ
      have hval (x : α ⊕ β → V) :
          th (ℓ x) = Int.fract (th (u (x ∘ Sum.inl)) + th (v (x ∘ Sum.inr))) := by
        rw [← th_add, ← h, Sum.elim_comp_inl_inr]
      simp only [hval]
      refine PW.fract h1 (f := fun x => th (u (x ∘ Sum.inl)) + th (v (x ∘ Sum.inr)))
        ⟨fun x => th (u x), th_mem_Th hu, fun y => th (v y), th_mem_Th hv, fun x y => rfl⟩ 2
        fun x => ?_
      have h₁ := th_nonneg (u (x ∘ Sum.inl))
      have h₂ := th_lt_one (u (x ∘ Sum.inl))
      have h₃ := th_nonneg (v (x ∘ Sum.inr))
      have h₄ := th_lt_one (v (x ∘ Sum.inr))
      rw [abs_of_nonneg (by linarith)]
      push_cast
      linarith
  | zero => exact PW.of_mem (zero_mem _)
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.smul c

/-- **Separation of the variables.** A Boolean combination of comparisons in the variables `x` and
`y` is a condition on the signs of finitely many numbers `F(x) + E(y)`, where the functions `F` and
`E` are of the same kind as in the comparisons. -/
theorem exists_separation {P : (α ⊕ β → V) → Prop} (h : Cmp P) :
    ∃ (κ : Type) (_ : Finite κ) (F : κ → (α → V) → ℝ) (E : κ → (β → V) → ℝ)
      (B : (κ → SignType) → Prop),
      (∀ k, F k ∈ La α ∧ E k ∈ La β ∨ F k ∈ Th α ∧ E k ∈ Th β) ∧
        ∀ x y, P (Sum.elim x y) ↔ B fun k => SignType.sign (F k x + E k y) := by
  have key : SD ((SepIn (La α) (La β) : Set ((α ⊕ β → V) → ℝ)) ∪
      (SepIn (Th α) (Th β) : Set ((α ⊕ β → V) → ℝ))) P := by
    refine SD.trans h fun g hg τ => ?_
    rcases hg with ⟨ℓ, hℓ, rfl⟩ | hg
    · obtain ⟨u, hu, v, hv, h⟩ := exists_split hℓ
      refine SD.of_sign (Or.inl ?_) fun σ => σ = τ
      exact ⟨_, lam_mem_La hu, _, lam_mem_La hv, fun x y => by simp [h]⟩
    · obtain ⟨κ, hκ, f, B, hf, hB⟩ := (pw_sepIn hg).sign τ
      exact ⟨κ, hκ, f, B, fun k => Or.inr (hf k), hB⟩
  obtain ⟨κ, hκ, g, B, hg, hB⟩ := key
  have hg' (k : κ) : ∃ (F : (α → V) → ℝ) (E : (β → V) → ℝ),
      (F ∈ La α ∧ E ∈ La β ∨ F ∈ Th α ∧ E ∈ Th β) ∧ ∀ x y, g k (Sum.elim x y) = F x + E y := by
    rcases hg k with ⟨F, hF, E, hE, h⟩ | ⟨F, hF, E, hE, h⟩
    · exact ⟨F, E, Or.inl ⟨hF, hE⟩, h⟩
    · exact ⟨F, E, Or.inr ⟨hF, hE⟩, h⟩
  choose F E hFE hgFE using hg'
  exact ⟨κ, hκ, F, E, B, hFE, fun x y => by simp only [hB, hgFE]⟩

/-! ### The structures with the same definable sets -/

/-- The structure for the language `L` on `ℚ²` **has the same definable sets** as the structure
`P0055.V`: the addition, the order and the half of the circle are definable without parameters, and
every formula defines a Boolean combination of comparisons. -/
structure IsLineCircle (L : Language.{u, v}) [L.Structure V] : Prop extends IsExpansion L where
  /-- Every formula defines a Boolean combination of comparisons. -/
  cmp {α : Type} (φ : L.Formula α) : Cmp fun v : α → V => φ.Realize v

namespace IsLineCircle

variable {L : Language.{u, v}} [L.Structure V] (h : IsLineCircle L)

include h

/-- Every Boolean combination of comparisons is defined by a formula. -/
theorem exists_formula {P : (α → V) → Prop} (hP : Cmp P) :
    ∃ φ : L.Formula α, ∀ v, φ.Realize v ↔ P v := by
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 (hP.definable h.toIsExpansion)
  exact ⟨φ, fun v => (Set.ext_iff.1 hφ v).symm⟩

/-- **The theory is NIP.** -/
theorem isNIP : (L.completeTheory V).IsNIP :=
  Theory.isNIP_completeTheory fun m n φ => by
    obtain ⟨κ, _, F, E, B, -, hB⟩ := exists_separation (h.cmp φ)
    cases nonempty_fintype κ
    obtain ⟨n, hn⟩ := exists_lt_two_pow (Fintype.card κ)
    refine ⟨n, fun ⟨b, hb⟩ =>
      hn.not_ge (two_pow_le (F := F) (E := E) (B := B) (y := b) fun I => ?_)⟩
    obtain ⟨a, ha⟩ := hb I
    exact ⟨a, fun i => (hB a (b i)).symm.trans (ha i)⟩

/-- **The theory is distal.** -/
theorem isDistal : (L.completeTheory V).IsDistal := by
  refine Theory.isDistal_completeTheory h.isNIP fun n m φ => ?_
  obtain ⟨κ, _, F, E, B, hFE, hB⟩ := exists_separation (h.cmp φ)
  -- the coordinates of the pairs `(x, x')` and `(x, y)` are linear forms
  have hl {γ δ : Type} (i : γ) : (fun v : γ ⊕ δ → V => (v ∘ Sum.inl) i) ∈ Fm (γ ⊕ δ) :=
    coord_mem_Fm (Sum.inl i)
  have hr {γ δ : Type} (i : δ) : (fun v : γ ⊕ δ → V => (v ∘ Sum.inr) i) ∈ Fm (γ ⊕ δ) :=
    coord_mem_Fm (Sum.inr i)
  -- the formulas `F(x) < F(x')` and `F(x') < F(x)`
  have hχ (k : κ × Bool) : ∃ χ : L.Formula (Fin n ⊕ Fin n), ∀ x x' : Fin n → V,
      χ.Realize (Sum.elim x x') ↔ bif k.2 then F k.1 x < F k.1 x' else F k.1 x' < F k.1 x := by
    obtain ⟨k, b⟩ := k
    obtain ⟨χ, hχ⟩ := h.exists_formula (α := Fin n ⊕ Fin n)
      (P := fun v => bif b then F k (v ∘ Sum.inl) < F k (v ∘ Sum.inr)
        else F k (v ∘ Sum.inr) < F k (v ∘ Sum.inl)) (by
        rcases hFE k with ⟨hF, -⟩ | ⟨hF, -⟩ <;> cases b
        · exact cmp_lt_of_mem_La (comp_mem_La hr hF) (comp_mem_La hl hF)
        · exact cmp_lt_of_mem_La (comp_mem_La hl hF) (comp_mem_La hr hF)
        · exact cmp_lt_of_mem_Th (comp_mem_Th hr hF) (comp_mem_Th hl hF)
        · exact cmp_lt_of_mem_Th (comp_mem_Th hl hF) (comp_mem_Th hr hF))
    exact ⟨χ, fun x x' => hχ _⟩
  -- the formulas that say that the sign of `F(x) + E(y)` is `σ`
  have hρ (k : κ × SignType) : ∃ ρ : L.Formula (Fin n ⊕ Fin m), ∀ x y,
      ρ.Realize (Sum.elim x y) ↔ SignType.sign (F k.1 x + E k.1 y) = k.2 := by
    obtain ⟨k, σ⟩ := k
    obtain ⟨ρ, hρ⟩ := h.exists_formula (α := Fin n ⊕ Fin m)
      (P := fun v => SignType.sign (F k (v ∘ Sum.inl) + E k (v ∘ Sum.inr)) = σ) (by
        rcases hFE k with ⟨hF, hE⟩ | ⟨hF, hE⟩
        · exact SD.of_sign (Or.inl (add_mem (comp_mem_La hl hF) (comp_mem_La hr hE)))
            fun τ => τ = σ
        · exact SD.of_sign (Or.inr (add_mem (comp_mem_Th hl hF) (comp_mem_Th hr hE)))
            fun τ => τ = σ)
    exact ⟨ρ, fun x y => hρ _⟩
  choose χ hχ using hχ
  choose ρ hρ using hρ
  refine ⟨κ × Bool, κ × SignType, inferInstance, inferInstance, χ, ρ, fun x x' x'' y h₁ h₂ => ?_⟩
  rw [hB, hB]
  refine iff_of_eq (congrArg B (funext fun k => ?_))
  have hlt : F k x < F k x' ↔ F k x' < F k x'' := by simpa [hχ] using h₁ (k, true)
  have hgt : F k x' < F k x ↔ F k x'' < F k x' := by simpa [hχ] using h₁ (k, false)
  have hsign : SignType.sign (F k x'' + E k y) = SignType.sign (F k x + E k y) := by
    have := h₂ (k, SignType.sign (F k x + E k y))
    rw [hρ, hρ] at this
    exact this.1 rfl
  have hmono {r r' : ℝ} (hr : r < r') :
      SignType.sign (r + E k y) ≤ SignType.sign (r' + E k y) :=
    SignType.sign.monotone (by linarith)
  rcases lt_trichotomy (F k x) (F k x') with h₀ | h₀ | h₀
  · exact le_antisymm (hmono h₀) ((hmono (hlt.1 h₀)).trans_eq hsign)
  · rw [h₀]
  · exact le_antisymm (hsign.symm.trans_le (hmono (hgt.1 h₀))) (hmono h₀)

end IsLineCircle

end P0055
