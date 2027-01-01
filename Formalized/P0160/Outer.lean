module

public import Formalized.P0160.SystemPlaces
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Complex

/-!
# Approximation by elements with support outside an interval

Let `a < 0 < b` be rational numbers. We consider the elements `κ` of a system whose support does not
meet the interval `[a, b]`. Let `x` have support in `{0}` and let `β` have support in `{s}`, where
`s` is `a` or `b`. At almost every place `w` that is Archimedean, or that is not trivial on the
elements with support in `F ∪ {0}` or in `F ∪ {s}` for some finite set `F` outside of `[a, b]`, the
absolute value `|x - β|_w` is the infimum of `max(|x - κ|_w, |κ - β|_w)`, up to a factor that is
arbitrarily near to `1`. This is Lemma 4.6 (c) of the paper on P0160 for a difference `x - β`.

## Main definitions and results

* `P0160.System.outer S a b`: the set of these elements `κ`.
* `P0160.System.ae_exists_outer_near`: the approximation at the places that are not trivial on the
  elements with support in `F ∪ {0}` or in `F ∪ {s}`.
* `P0160.System.exists_outer_near_of_archimedean`: the approximation at the Archimedean places.
-/

@[expose] public section

open P0102 MeasureTheory Set ConeLaw Function Filter Topology

universe w

namespace P0160

/-! ### Sequences of positions -/

theorem exists_right_gap (F : Finset ℚ) (u : ℚ) : ∃ v, u < v ∧ ∀ f ∈ F, f ≤ u ∨ v < f := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨u + 1, by linarith, by simp⟩
  | insert f F _ ih =>
    obtain ⟨v, hv, h⟩ := ih
    rcases le_or_gt f u with hf | hf
    · exact ⟨v, hv, fun g hg => (Finset.mem_insert.1 hg).elim (fun h1 => .inl (h1 ▸ hf)) (h g)⟩
    · refine ⟨min v ((u + f) / 2), lt_min hv (by linarith), fun g hg => ?_⟩
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact .inr ((min_le_right _ _).trans_lt (by linarith))
      · exact (h g hg).imp_right fun h1 => (min_le_left _ _).trans_lt h1

theorem exists_left_gap (F : Finset ℚ) (u : ℚ) : ∃ v, v < u ∧ ∀ f ∈ F, u ≤ f ∨ f < v := by
  classical
  obtain ⟨v, hv, h⟩ := exists_right_gap (F.image fun f => -f) (-u)
  refine ⟨-v, by linarith, fun f hf => ?_⟩
  rcases h (-f) (Finset.mem_image_of_mem _ hf) with h1 | h1
  · exact .inl (by linarith)
  · exact .inr (by linarith)

theorem exists_strictMono_seq {i u v : ℚ} (hi : i ≤ u) (huv : u < v) :
    ∃ t : ℕ → ℚ, t 0 = i ∧ StrictMono t ∧ ∀ l, u < t (l + 1) ∧ t (l + 1) < v := by
  let t (l : ℕ) : ℚ := if l = 0 then i else v - (v - u) / (l + 1)
  have ht (l : ℕ) : t (l + 1) = v - (v - u) / (l + 2) := by
    simp only [t, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    push_cast
    ring
  have h1 (l : ℕ) : u < t (l + 1) := by
    rw [ht, lt_sub_comm]
    exact div_lt_self (by linarith) (by linarith [(Nat.cast_nonneg l : (0 : ℚ) ≤ l)])
  refine ⟨t, by simp [t], strictMono_nat_of_lt_succ fun l => ?_, fun l => ⟨h1 l, ?_⟩⟩
  · rcases l with _ | l
    · exact (le_of_eq (by simp [t])).trans_lt (hi.trans_lt (h1 0))
    · rw [ht, ht]
      push_cast
      have : 0 < v - u := by linarith
      gcongr
      linarith
  · rw [ht]
    have : 0 < (v - u) / (l + 2) := div_pos (by linarith) (by positivity)
    linarith

theorem exists_strictAnti_seq {i u v : ℚ} (hi : u ≤ i) (huv : v < u) :
    ∃ t : ℕ → ℚ, t 0 = i ∧ StrictAnti t ∧ ∀ l, v < t (l + 1) ∧ t (l + 1) < u := by
  obtain ⟨t, h0, h1, h2⟩ := exists_strictMono_seq (neg_le_neg hi) (neg_lt_neg huv)
  refine ⟨fun l => -t l, by simp [h0], fun l k h => neg_lt_neg (h1 h), fun l => ?_⟩
  have := h2 l
  exact ⟨by linarith, by linarith⟩

namespace System

variable {e : ℝ} {S : System.{w} e}

/-! ### Moving one index out of the interval -/

section Move

variable [Countable S.L] (R : S.H.Repr) {F : Finset ℚ} {i u : ℚ} {c z : S.L}

theorem ae_exists_shift_right (hi : i ≤ u) (hF : ∀ f ∈ F, f < i ∨ u < f) (hc : c ∈ S.supp F)
    (hz : z ∈ S.supp (insert i F)) : ∀ᵐ w ∂R.ν, lg R w c ≠ 0 → ∀ ε > 0, ∃ ρ : ℚ ↪o ℚ,
      (∀ f ∈ F, ρ f = f) ∧ u < ρ i ∧ |lg R w (S.shift ρ z) - lg R w z| < ε := by
  obtain ⟨v, huv, hv⟩ := exists_right_gap F u
  obtain ⟨t, h0, h1, h2⟩ := exists_strictMono_seq hi huv
  have h3 := ae_exists_shift_near R (F := F) (a := i) (b := v) (t := t) (c := c) (κ := Unit)
    (z := fun _ => z) (fun f hf => (hF f hf).imp_right fun h => (hv f hf).resolve_left (not_le.2 h))
    (fun l => ?_) (.inl h1) hc (fun _ => by rwa [h0])
  · refine h3.mono fun w hw hcw ε hε => ?_
    obtain ⟨l, ρ, hρ, hρi, h⟩ := hw hcw ε hε
    rw [h0] at hρi
    exact ⟨ρ, hρ, hρi ▸ (h2 l).1, h ()⟩
  · rcases l with _ | l
    · rw [h0]
      exact ⟨le_rfl, (hi.trans_lt huv).le⟩
    · exact ⟨hi.trans (h2 l).1.le, (h2 l).2.le⟩

theorem ae_exists_shift_left (hi : u ≤ i) (hF : ∀ f ∈ F, f < u ∨ i < f) (hc : c ∈ S.supp F)
    (hz : z ∈ S.supp (insert i F)) : ∀ᵐ w ∂R.ν, lg R w c ≠ 0 → ∀ ε > 0, ∃ ρ : ℚ ↪o ℚ,
      (∀ f ∈ F, ρ f = f) ∧ ρ i < u ∧ |lg R w (S.shift ρ z) - lg R w z| < ε := by
  obtain ⟨v, huv, hv⟩ := exists_left_gap F u
  obtain ⟨t, h0, h1, h2⟩ := exists_strictAnti_seq hi huv
  have h3 := ae_exists_shift_near R (F := F) (a := v) (b := i) (t := t) (c := c) (κ := Unit)
    (z := fun _ => z) (fun f hf => (hF f hf).imp_left fun h => (hv f hf).resolve_left (not_le.2 h))
    (fun l => ?_) (.inr h1) hc (fun _ => by rwa [h0])
  · refine h3.mono fun w hw hcw ε hε => ?_
    obtain ⟨l, ρ, hρ, hρi, h⟩ := hw hcw ε hε
    rw [h0] at hρi
    exact ⟨ρ, hρ, hρi ▸ (h2 l).2, h ()⟩
  · rcases l with _ | l
    · rw [h0]
      exact ⟨(huv.trans_le hi).le, le_rfl⟩
    · exact ⟨(h2 l).1.le, (h2 l).2.le.trans hi⟩

end Move

/-! ### Elements with support outside the interval -/

/-- A finite set of rational numbers outside the interval `[a, b]`. -/
def IsOuter (a b : ℚ) (F : Finset ℚ) : Prop := ∀ f ∈ F, f < a ∨ b < f

variable (S) in
/-- The elements with a support outside the interval `[a, b]`. -/
def outer (a b : ℚ) : Set S.L := {κ | ∃ F, IsOuter a b F ∧ κ ∈ S.supp F}

theorem zero_mem_outer (a b : ℚ) : (0 : S.L) ∈ S.outer a b := ⟨∅, by simp [IsOuter], zero_mem _⟩

/-- The place `w` is not trivial on the elements with support in `F ∪ {i}`, for some finite set `F`
outside the interval. -/
def IsActive (R : S.H.Repr) (a b i : ℚ) (w : R.Ω) : Prop :=
  ∃ F, IsOuter a b F ∧ ∃ c ∈ S.supp (insert i F), lg R w c ≠ 0

section Near

variable [Countable S.L] (R : S.H.Repr) {a b s : ℚ} {x β : S.L}

/-- Let `x` have support in `{0}` and let `β` have support in `{s}`, where `s` is one of the ends of
the interval `[a, b]`. At almost every place that is not trivial on the elements with support in
`F ∪ {0}` or in `F ∪ {s}`, for some `F` outside of the interval, the number `log |x - β|` is a limit
of numbers `log |x - κ|` or of numbers `log |κ - β|`, where the support of `κ` lies outside of the
interval. -/
theorem ae_exists_outer_near (ha : a < 0) (hb : 0 < b) (hs : s = a ∨ s = b) (hx : x ∈ S.supp {0})
    (hβ : β ∈ S.supp {s}) : ∀ᵐ w ∂R.ν, (IsActive R a b 0 w ∨ IsActive R a b s w) →
      ∀ ε > 0, ∃ κ ∈ S.outer a b,
        |lg R w (x - κ) - lg R w (x - β)| < ε ∨ |lg R w (κ - β) - lg R w (x - β)| < ε := by
  -- for a shift `ρ` of one index, `ρ(x - β)` is `x - κ` or `κ - β`
  have key (F : Finset ℚ) (c : S.L) : ∀ᵐ w ∂R.ν, IsOuter a b F →
      (c ∈ S.supp (insert 0 F) ∨ c ∈ S.supp (insert s F)) → lg R w c ≠ 0 →
        ∀ ε > 0, ∃ κ ∈ S.outer a b,
          |lg R w (x - κ) - lg R w (x - β)| < ε ∨ |lg R w (κ - β) - lg R w (x - β)| < ε := by
    by_cases hF : IsOuter a b F
    swap
    · exact .of_forall fun w h => absurd h hF
    have hz : x - β ∈ S.supp (insert s (insert 0 F)) :=
      sub_mem (mem_supp_of_subset (by simp) hx) (mem_supp_of_subset (by simp) hβ)
    have hz' : x - β ∈ S.supp (insert 0 (insert s F)) :=
      sub_mem (mem_supp_of_subset (by simp) hx) (mem_supp_of_subset (by simp) hβ)
    -- the two ways to conclude
    have h1 {ρ : ℚ ↪o ℚ} (hρ : ρ 0 = 0) (hρs : ρ s < a ∨ b < ρ s) {w : R.Ω} {ε : ℝ}
        (h : |lg R w (S.shift ρ (x - β)) - lg R w (x - β)| < ε) : ∃ κ ∈ S.outer a b,
          |lg R w (x - κ) - lg R w (x - β)| < ε ∨ |lg R w (κ - β) - lg R w (x - β)| < ε := by
      refine ⟨S.shift ρ β, ⟨_, ?_, S.shift_mem_supp ρ hβ⟩, .inl ?_⟩
      · simpa [IsOuter] using hρs
      · rwa [map_sub, shift_eq_self hx (by simpa using hρ)] at h
    have h2 {ρ : ℚ ↪o ℚ} (hρ : ρ s = s) (hρs : ρ 0 < a ∨ b < ρ 0) {w : R.Ω} {ε : ℝ}
        (h : |lg R w (S.shift ρ (x - β)) - lg R w (x - β)| < ε) : ∃ κ ∈ S.outer a b,
          |lg R w (x - κ) - lg R w (x - β)| < ε ∨ |lg R w (κ - β) - lg R w (x - β)| < ε := by
      refine ⟨S.shift ρ x, ⟨_, ?_, S.shift_mem_supp ρ hx⟩, .inr ?_⟩
      · simpa [IsOuter] using hρs
      · rwa [map_sub, shift_eq_self hβ (by simpa using hρ)] at h
    have h3 : ∀ᵐ w ∂R.ν, c ∈ S.supp (insert 0 F) → lg R w c ≠ 0 → ∀ ε > 0, ∃ κ ∈ S.outer a b,
        |lg R w (x - κ) - lg R w (x - β)| < ε ∨ |lg R w (κ - β) - lg R w (x - β)| < ε := by
      by_cases hc : c ∈ S.supp (insert 0 F)
      swap
      · exact .of_forall fun w h => absurd h hc
      rcases hs with rfl | rfl
      · have h4 := ae_exists_shift_left R (i := s) (u := s) le_rfl (fun f hf => by
          rcases Finset.mem_insert.1 hf with rfl | hf
          · exact .inr ha
          · exact (hF f hf).imp_right fun h => (ha.trans hb).trans h) hc hz
        refine h4.mono fun w hw _ hcw ε hε => ?_
        obtain ⟨ρ, hρ, hρs, h⟩ := hw hcw ε hε
        exact h1 (hρ 0 (by simp)) (.inl hρs) h
      · have h4 := ae_exists_shift_right R (i := s) (u := s) le_rfl (fun f hf => by
          rcases Finset.mem_insert.1 hf with rfl | hf
          · exact .inl hb
          · exact (hF f hf).imp_left fun h => h.trans (ha.trans hb)) hc hz
        refine h4.mono fun w hw _ hcw ε hε => ?_
        obtain ⟨ρ, hρ, hρs, h⟩ := hw hcw ε hε
        exact h1 (hρ 0 (by simp)) (.inr hρs) h
    have h3' : ∀ᵐ w ∂R.ν, c ∈ S.supp (insert s F) → lg R w c ≠ 0 → ∀ ε > 0, ∃ κ ∈ S.outer a b,
        |lg R w (x - κ) - lg R w (x - β)| < ε ∨ |lg R w (κ - β) - lg R w (x - β)| < ε := by
      by_cases hc : c ∈ S.supp (insert s F)
      swap
      · exact .of_forall fun w h => absurd h hc
      rcases hs with rfl | rfl
      · have h4 := ae_exists_shift_right R (i := 0) (u := b) hb.le (fun f hf => by
          rcases Finset.mem_insert.1 hf with rfl | hf
          · exact .inl ha
          · exact (hF f hf).imp_left fun h => h.trans ha) hc hz'
        refine h4.mono fun w hw _ hcw ε hε => ?_
        obtain ⟨ρ, hρ, hρs, h⟩ := hw hcw ε hε
        exact h2 (hρ s (by simp)) (.inr hρs) h
      · have h4 := ae_exists_shift_left R (i := 0) (u := a) ha.le (fun f hf => by
          rcases Finset.mem_insert.1 hf with rfl | hf
          · exact .inr hb
          · exact (hF f hf).imp_right fun h => hb.trans h) hc hz'
        refine h4.mono fun w hw _ hcw ε hε => ?_
        obtain ⟨ρ, hρ, hρs, h⟩ := hw hcw ε hε
        exact h2 (hρ s (by simp)) (.inl hρs) h
    filter_upwards [h3, h3'] with w h5 h6 _ h7
    exact h7.elim h5 h6
  have hall := ae_all_iff.2 fun F => ae_all_iff.2 fun c => key F c
  refine hall.mono fun w hw => ?_
  rintro (⟨F, hF, c, hc, hcw⟩ | ⟨F, hF, c, hc, hcw⟩)
  exacts [hw F c hF (.inl hc) hcw, hw F c hF (.inr hc) hcw]

end Near

/-- At an Archimedean place every element is a limit of elements with empty support. -/
theorem exists_outer_near_of_archimedean (hS : S.IsClosed) (R : S.H.Repr) {w : R.Ω}
    (hw : ¬ IsNonarchimedean (R.abv w)) (a b : ℚ) (x : S.L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ ∈ S.outer a b, R.abv w (x - κ) < δ := by
  obtain ⟨φ, hφ⟩ := R.exists_ringHom w hw
  have := hS ∅
  let ψ : S.supp ∅ →+* ℂ := φ.comp (S.supp ∅).subtype
  have htop : ψ.fieldRange.topologicalClosure = ⊤ := by
    refine (Complex.subfield_eq_of_closed
      ψ.fieldRange.isClosed_topologicalClosure).resolve_left fun h => ?_
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : S.supp ∅) two_pos
    have h1 : ψ r ∈ Complex.ofRealHom.fieldRange :=
      h ▸ ψ.fieldRange.le_topologicalClosure ⟨r, rfl⟩
    obtain ⟨t, ht⟩ := h1
    have h2 : ((t : ℂ)) ^ 2 = -1 := by
      rw [show (t : ℂ) = ψ r from ht, ← map_pow, hr, map_neg, map_one]
    have h3 : t ^ 2 = -1 := by exact_mod_cast h2
    nlinarith [sq_nonneg t]
  have hmem : φ x ∈ closure (ψ.fieldRange : Set ℂ) := by
    have h1 : φ x ∈ ψ.fieldRange.topologicalClosure := htop ▸ Subfield.mem_top _
    exact h1
  obtain ⟨_, ⟨κ, rfl⟩, hκ⟩ := Metric.mem_closure_iff.1 hmem δ hδ
  refine ⟨κ, ⟨∅, by simp [IsOuter], κ.2⟩, ?_⟩
  rw [hφ, map_sub, ← dist_eq_norm]
  exact hκ

end System

end P0160
