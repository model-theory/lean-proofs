module

public import Formalized.P0158.Dependence

/-!
# Dp-rank at most one: whole sequences, and four sequences for two realizations

Let `p` be a partial type of dp-rank at most one and `𝕄` a saturated model.

* `P0158.isIndiscernibleSeq_or`: of two sequences that are mutually indiscernible over `B`, one is
  indiscernible over `B` and a given realization of `p`.
* `P0158.exists_isIndiscernibleSeq_of_four`: of four sequences that are mutually indiscernible over
  `B`, one is indiscernible over `B` and two given realizations of `p`.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

section General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {C : Set M}

/-- Tuples of members of an indiscernible sequence, taken at increasing places, form an
indiscernible sequence. -/
theorem IsIndiscernibleSeq.tuples {β : Type*} {s : ℕ → β → M} (hs : L.IsIndiscernibleSeq C s)
    {n : ℕ} {F : ℕ → Fin n → ℕ}
    (hF : ∀ k i k' i', F k i < F k' i' ↔ k < k' ∨ k = k' ∧ i < i') :
    L.IsIndiscernibleSeq C fun k (x : Fin n × β) => s (F k x.1) x.2 := by
  rw [isIndiscernibleSeq_iff_sameTypeOver]
  intro r f f' hf hf'
  have := hs.sameTypeOver (J := Fin r × Fin n) (e := fun j => F (f j.1) j.2)
    (e' := fun j => F (f' j.1) j.2) (fun j j' => by
      rw [hF, hF, hf.lt_iff_lt, hf'.lt_iff_lt, hf.injective.eq_iff, hf'.injective.eq_iff])
  exact sameTypeOver_comp this fun x : Fin r × (Fin n × β) => ((x.1, x.2.1), x.2.2)

end General

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

omit [Nonempty 𝕄] in
/-- A sequence that is not indiscernible over `C'` has two tuples of members with
different types over `C'`, the first of which lies before the second one, and that begin a
sequence of such tuples. -/
theorem exists_tuples_of_not_isIndiscernibleSeq {β : Type} {C' : Set 𝕄} {s : ℕ → β → 𝕄}
    (h : ¬ L.IsIndiscernibleSeq C' s) :
    ∃ (n : ℕ) (F : ℕ → Fin n → ℕ), (∀ k i k' i', F k i < F k' i' ↔ k < k' ∨ k = k' ∧ i < i') ∧
      ¬ L.SameTypeOver C' (fun x : Fin n × β => s (F 0 x.1) x.2)
        fun x => s (F 1 x.1) x.2 := by
  classical
  rw [isIndiscernibleSeq_iff_sameTypeOver] at h
  push Not at h
  obtain ⟨n, f, f', hf, hf', hne⟩ := h
  -- a bound for the indices
  let D : ℕ := (Finset.univ.sup f) + (Finset.univ.sup f') + n + 1
  have hfD : ∀ i, f i < D := fun i => by
    have := Finset.le_sup (f := f) (Finset.mem_univ i)
    omega
  have hf'D : ∀ i, f' i < D := fun i => by
    have := Finset.le_sup (f := f') (Finset.mem_univ i)
    omega
  have hnD : n ≤ D := by omega
  -- one of the two tuples differs from the tuple at the places `D, D + 1, …`
  have key : ∀ f₀ : Fin n → ℕ, StrictMono f₀ → (∀ i, f₀ i < D) →
      ¬ L.SameTypeOver C' (fun x : Fin n × β => s (f₀ x.1) x.2)
        (fun x => s (D + x.1) x.2) →
      ∃ F : ℕ → Fin n → ℕ, (∀ k i k' i', F k i < F k' i' ↔ k < k' ∨ k = k' ∧ i < i') ∧
        ¬ L.SameTypeOver C' (fun x : Fin n × β => s (F 0 x.1) x.2)
          fun x => s (F 1 x.1) x.2 := by
    intro f₀ hf₀ hf₀D hne₀
    refine ⟨fun k i => if k = 0 then f₀ i else k * D + i, fun k i k' i' => ?_, ?_⟩
    · have hi := i.2
      have hi' := i'.2
      have h0 := hf₀D i
      have h0' := hf₀D i'
      by_cases hk : k = 0 <;> by_cases hk' : k' = 0
      · subst hk hk'
        simp [hf₀.lt_iff_lt]
      · subst hk
        simp only [hk', ite_true, ite_false]
        have : D ≤ k' * D := Nat.le_mul_of_pos_left D (Nat.pos_of_ne_zero hk')
        constructor
        · intro _
          exact Or.inl (Nat.pos_of_ne_zero hk')
        · intro _
          omega
      · subst hk'
        simp only [hk, ite_true, ite_false]
        have : D ≤ k * D := Nat.le_mul_of_pos_left D (Nat.pos_of_ne_zero hk)
        constructor
        · intro h'
          omega
        · rintro (h' | ⟨h', -⟩)
          · omega
          · exact h'.elim
      · simp only [hk, hk', ite_false]
        constructor
        · intro h'
          rcases lt_trichotomy k k' with hlt | heq | hgt
          · exact Or.inl hlt
          · subst heq
            exact Or.inr ⟨rfl, by omega⟩
          · have : (k' + 1) * D ≤ k * D := Nat.mul_le_mul_right D hgt
            rw [Nat.succ_mul] at this
            omega
        · rintro (hlt | ⟨rfl, hlt⟩)
          · have : (k + 1) * D ≤ k' * D := Nat.mul_le_mul_right D hlt
            rw [Nat.succ_mul] at this
            omega
          · have : (i : ℕ) < i' := hlt
            omega
    · simpa using hne₀
  by_cases h1 : L.SameTypeOver C' (fun x : Fin n × β => s (f x.1) x.2)
      (fun x => s (D + x.1) x.2)
  · exact ⟨n, key f' hf' hf'D fun h2 => hne (h1.trans h2.symm)⟩
  · exact ⟨n, key f hf hfD h1⟩

/-- **Dp-rank at most one, for whole sequences.** Let two sequences each be indiscernible over `B`
and the other one, and let `e` realize `p`. Then one of them is indiscernible over `B` and `e`. -/
theorem isIndiscernibleSeq_or (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {e : Fin l → 𝕄} (he : ∀ χ ∈ p, χ.Realize e) {β₁ β₂ : Type} [Finite β₁] [Finite β₂]
    {B : Set 𝕄} {s : ℕ → β₁ → 𝕄} {t : ℕ → β₂ → 𝕄}
    (hs : L.IsIndiscernibleSeq (B ∪ Set.range (Function.uncurry t)) s)
    (ht : L.IsIndiscernibleSeq (B ∪ Set.range (Function.uncurry s)) t) :
    L.IsIndiscernibleSeq (B ∪ Set.range e) s ∨ L.IsIndiscernibleSeq (B ∪ Set.range e) t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n₁, F₁, hF₁, hne₁⟩ := exists_tuples_of_not_isIndiscernibleSeq hcon.1
  obtain ⟨n₂, F₂, hF₂, hne₂⟩ := exists_tuples_of_not_isIndiscernibleSeq hcon.2
  have hs' : L.IsIndiscernibleSeq
      (B ∪ Set.range (Function.uncurry fun k (x : Fin n₂ × β₂) => t (F₂ k x.1) x.2))
      fun k (x : Fin n₁ × β₁) => s (F₁ k x.1) x.2 := by
    refine (IsIndiscernibleSeq.tuples hs hF₁).mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨⟨k, x⟩, rfl⟩
    exact ⟨(F₂ k x.1, x.2), rfl⟩
  have ht' : L.IsIndiscernibleSeq
      (B ∪ Set.range (Function.uncurry fun k (x : Fin n₁ × β₁) => s (F₁ k x.1) x.2))
      fun k (x : Fin n₂ × β₂) => t (F₂ k x.1) x.2 := by
    refine (IsIndiscernibleSeq.tuples ht hF₂).mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨⟨k, x⟩, rfl⟩
    exact ⟨(F₁ k x.1, x.2), rfl⟩
  rcases sameTypeOver_or_of_indiscernible hκ h𝕄 h he (lift_mk_lt_of_finite hκ.le)
    (lift_mk_lt_of_finite hκ.le) hs' ht' with h0 | h0
  · exact hne₁ h0
  · exact hne₂ h0

/-- Among four things, if of any two of them one is good for any third one, then two of them are
good for each other. -/
theorem exists_pair_of_forall_or {g : Fin 4 → Fin 4 → Prop}
    (h : ∀ i i' k, i ≠ i' → i ≠ k → i' ≠ k → g i k ∨ g i' k) :
    ∃ i i', i ≠ i' ∧ g i i' ∧ g i' i := by
  by_cases h01 : g 0 1
  · by_cases h10 : g 1 0
    · exact ⟨0, 1, by decide, h01, h10⟩
    · have h20 : g 2 0 := (h 1 2 0 (by decide) (by decide) (by decide)).resolve_left h10
      have h30 : g 3 0 := (h 1 3 0 (by decide) (by decide) (by decide)).resolve_left h10
      by_cases h02 : g 0 2
      · exact ⟨0, 2, by decide, h02, h20⟩
      · have h32 : g 3 2 := (h 0 3 2 (by decide) (by decide) (by decide)).resolve_left h02
        by_cases h03 : g 0 3
        · exact ⟨0, 3, by decide, h03, h30⟩
        · exact ⟨2, 3, by decide,
            (h 0 2 3 (by decide) (by decide) (by decide)).resolve_left h03, h32⟩
  · have h21 : g 2 1 := (h 0 2 1 (by decide) (by decide) (by decide)).resolve_left h01
    have h31 : g 3 1 := (h 0 3 1 (by decide) (by decide) (by decide)).resolve_left h01
    by_cases h12 : g 1 2
    · exact ⟨1, 2, by decide, h12, h21⟩
    · have h32 : g 3 2 := (h 1 3 2 (by decide) (by decide) (by decide)).resolve_left h12
      by_cases h13 : g 1 3
      · exact ⟨1, 3, by decide, h13, h31⟩
      · exact ⟨2, 3, by decide,
          (h 1 2 3 (by decide) (by decide) (by decide)).resolve_left h13, h32⟩

/-- **Four sequences and two realizations.** Of four sequences that are mutually indiscernible
over `B`, one is indiscernible over `B` and two given realizations of `p`. -/
theorem exists_isIndiscernibleSeq_of_four (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : T.DpRankLE p 1) {e₀ e₁ : Fin l → 𝕄} (he₀ : ∀ χ ∈ p, χ.Realize e₀)
    (he₁ : ∀ χ ∈ p, χ.Realize e₁) {β : Type} [Finite β] {B : Set 𝕄} {a : Fin 4 → ℕ → β → 𝕄}
    (ha : L.MutuallyIndiscernible B a) :
    ∃ i, L.IsIndiscernibleSeq (B ∪ Set.range e₀ ∪ Set.range e₁) (a i) := by
  have key : ∀ i i' k, i ≠ i' → i ≠ k → i' ≠ k →
      L.IsIndiscernibleSeq (B ∪ Set.range (Function.uncurry (a k)) ∪ Set.range e₀) (a i) ∨
      L.IsIndiscernibleSeq (B ∪ Set.range (Function.uncurry (a k)) ∪ Set.range e₀) (a i') := by
    intro i i' k hii' hik hi'k
    refine isIndiscernibleSeq_or hκ h𝕄 h he₀ ((ha i).mono ?_) ((ha i').mono ?_)
    · rintro x ((hx | ⟨⟨j, y⟩, rfl⟩) | ⟨⟨j, y⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨k, hik.symm, j, y, rfl⟩
      · exact Or.inr ⟨i', hii'.symm, j, y, rfl⟩
    · rintro x ((hx | ⟨⟨j, y⟩, rfl⟩) | ⟨⟨j, y⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨k, hi'k.symm, j, y, rfl⟩
      · exact Or.inr ⟨i, hii', j, y, rfl⟩
  obtain ⟨i, i', -, h1, h2⟩ := exists_pair_of_forall_or key
  have hs : L.IsIndiscernibleSeq (B ∪ Set.range e₀ ∪ Set.range (Function.uncurry (a i'))) (a i) :=
    h1.mono (by
      rintro x ((hx | hx) | hx)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
      · exact Or.inl (Or.inr hx))
  have ht : L.IsIndiscernibleSeq (B ∪ Set.range e₀ ∪ Set.range (Function.uncurry (a i))) (a i') :=
    h2.mono (by
      rintro x ((hx | hx) | hx)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
      · exact Or.inl (Or.inr hx))
  rcases isIndiscernibleSeq_or hκ h𝕄 h he₁ hs ht with h3 | h3
  · exact ⟨i, h3⟩
  · exact ⟨i', h3⟩

end P0158
