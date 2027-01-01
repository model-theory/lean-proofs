module

public import Formalized.P0160.TrivialPlaces

/-!
# Recurrence when one of two positions is moved out of the interval

Let `p` and `q` be two positions in the interval `(a, b)`. For almost every place `w` the following
holds: if `w` is not trivial on the field of the position `q`, then finitely many elements with
support in `{p, q}` and outside of the interval can be approximated by their images under shifts
that fix `q` and a given finite set of positions outside of the interval and move `p` out of the
interval. The approximation concerns the logarithms of the absolute values
(`P0160.System.ae_exists_shift_out`).
-/

@[expose] public section

open P0102 MeasureTheory Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} [Countable S.L] (R : S.H.Repr)

theorem ae_exists_shift_out_aux {p q : ℚ} (hp : a < p ∧ p < b) (hq : a < q ∧ q < b) (hpq : p ≠ q)
    {F : Finset ℚ} (hF : IsOuter a b F) {c : S.L} (hc : c ∈ S.supp (insert q F)) {n : ℕ}
    {z : Fin n → S.L} (hz : ∀ k, z k ∈ S.supp (insert p (insert q F))) :
    ∀ᵐ w ∂R.ν, lg R w c ≠ 0 → ∀ ε > 0, ∃ ρ : ℚ ↪o ℚ, ρ q = q ∧ (∀ f ∈ F, ρ f = f) ∧
      (ρ p < a ∨ b < ρ p) ∧ ∀ k, |lg R w (S.shift ρ (z k)) - lg R w (z k)| < ε := by
  rcases hpq.lt_or_gt with h | h
  · obtain ⟨v, hv, hvF⟩ := exists_left_gap F a
    obtain ⟨t, ht0, ht, htv⟩ := exists_strictAnti_seq hp.1.le hv
    refine (ae_exists_shift_near R (F := insert q F) (a := v) (b := p) (t := t) (fun f hf => ?_)
      (fun l => ?_) (.inr ht) hc (z := z) (by simpa only [ht0] using hz)).mono
        fun w hw h0 ε hε => ?_
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact .inr h
      · rcases hF f hf with h1 | h1
        · exact .inl ((hvF f hf).resolve_left h1.not_ge)
        · exact .inr (hp.2.trans h1)
    · rcases l with _ | l
      · rw [ht0]
        exact ⟨(hv.trans hp.1).le, le_rfl⟩
      · exact ⟨(htv l).1.le, ((htv l).2.trans hp.1).le⟩
    · obtain ⟨l, ρ, hρ, hρp, h1⟩ := hw h0 ε hε
      refine ⟨ρ, hρ q (by simp), fun f hf => hρ f (by simp [hf]), .inl ?_, h1⟩
      rw [← ht0, hρp]
      exact (htv l).2
  · obtain ⟨v, hv, hvF⟩ := exists_right_gap F b
    obtain ⟨t, ht0, ht, htv⟩ := exists_strictMono_seq hp.2.le hv
    refine (ae_exists_shift_near R (F := insert q F) (a := p) (b := v) (t := t) (fun f hf => ?_)
      (fun l => ?_) (.inl ht) hc (z := z) (by simpa only [ht0] using hz)).mono
        fun w hw h0 ε hε => ?_
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact .inl h
      · rcases hF f hf with h1 | h1
        · exact .inl (h1.trans hp.1)
        · exact .inr ((hvF f hf).resolve_left h1.not_ge)
    · rcases l with _ | l
      · rw [ht0]
        exact ⟨le_rfl, (hp.2.trans hv).le⟩
      · exact ⟨(hp.2.trans (htv l).1).le, (htv l).2.le⟩
    · obtain ⟨l, ρ, hρ, hρp, h1⟩ := hw h0 ε hε
      refine ⟨ρ, hρ q (by simp), fun f hf => hρ f (by simp [hf]), .inr ?_, h1⟩
      rw [← ht0, hρp]
      exact (htv l).1

/-- **Recurrence.** Almost every place `w` that is not trivial on the field of the position `q` has
the following property: finitely many elements with support in `{p, q}` and outside of the interval
are approximated by their images under shifts that fix `q` and a given finite set outside of the
interval and move `p` out of the interval. -/
theorem ae_exists_shift_out {p q : ℚ} (hp : a < p ∧ p < b) (hq : a < q ∧ q < b) (hpq : p ≠ q) :
    ∀ᵐ w ∂R.ν, ¬ IsTrivial R a b {q} w → ∀ F : Finset ℚ, IsOuter a b F → ∀ (n : ℕ)
      (z : Fin n → S.L), (∀ k, z k ∈ S.sector a b {p, q}) → ∀ ε > 0, ∃ ρ : ℚ ↪o ℚ, ρ q = q ∧
        (∀ f ∈ F, ρ f = f) ∧ (ρ p < a ∨ b < ρ p) ∧
          ∀ k, |lg R w (S.shift ρ (z k)) - lg R w (z k)| < ε := by
  have h1 : ∀ᵐ w ∂R.ν, ∀ (c : S.L) (F : Finset ℚ) (n : ℕ) (z : Fin n → S.L), IsOuter a b F →
      c ∈ S.supp (insert q F) → (∀ k, z k ∈ S.supp (insert p (insert q F))) → lg R w c ≠ 0 →
        ∀ ε > 0, ∃ ρ : ℚ ↪o ℚ, ρ q = q ∧ (∀ f ∈ F, ρ f = f) ∧ (ρ p < a ∨ b < ρ p) ∧
          ∀ k, |lg R w (S.shift ρ (z k)) - lg R w (z k)| < ε := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun F => ae_all_iff.2 fun n =>
      ae_all_iff.2 fun z => ?_
    by_cases hF : IsOuter a b F
    swap
    · exact .of_forall fun w h => absurd h hF
    by_cases hc : c ∈ S.supp (insert q F)
    swap
    · exact .of_forall fun w _ h => absurd h hc
    by_cases hz : ∀ k, z k ∈ S.supp (insert p (insert q F))
    swap
    · exact .of_forall fun w _ _ h => absurd h hz
    exact (ae_exists_shift_out_aux R hp hq hpq hF hc hz).mono fun w hw _ _ _ => hw
  refine h1.mono fun w hw hact F hF n z hz ε hε => ?_
  simp only [IsTrivial, not_forall] at hact
  obtain ⟨c, ⟨F₁, hF₁, hc⟩, hcw⟩ := hact
  obtain ⟨F₂, hF₂, hzF⟩ := exists_forall_mem_sector Finset.univ fun k _ => hz k
  obtain ⟨ρ, h2, h3, h4⟩ := hw c (F ∪ (F₁ ∪ F₂)) n z (hF.union (hF₁.union hF₂))
    (mem_supp_of_subset (fun f hf => by
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hf ⊢
      tauto) hc)
    (fun k => mem_supp_of_subset (fun f hf => by
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hf ⊢
      tauto) (hzF k (Finset.mem_univ k))) hcw ε hε
  exact ⟨ρ, h2, fun f hf => h3 f (by simp [hf]), h4⟩

end P0160.System
