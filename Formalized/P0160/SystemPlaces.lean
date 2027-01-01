module

public import Formalized.P0160.Symmetry
public import Formalized.P0160.System

/-!
# Approximation and symmetry in a system

The statements of `Formalized.P0160.Symmetry` for the shifts of a system in the sense of
`P0160.System`. Here `F` is a finite set of rational numbers, and the shifts move one number in an
interval `[a, b]` that contains no element of `F`, and fix all elements of `F`.

## Main results

* `P0160.exists_shift_of_gap`: the shifts that are needed exist.
* `P0160.System.ae_exists_shift_near`: let `c` have support in `F` and let the `z_k` have support in
  `F ∪ {i}`. For almost every `w` with `|c|_w ≠ 1` the numbers `log |z_k|_w` are approximated by
  `log |ρ(z_k)|_w`, where `ρ` is a shift that fixes `F` and moves `i` to one of the positions of a
  given monotone sequence in the interval.
* `P0160.System.integral_symm`: the integral of a homogeneous function of the logarithms of the
  absolute values of two tuples with support in `F ∪ {0}` is the same if the second tuple is shifted
  to the right of `0` or to the left of `0`.
-/

@[expose] public section

open P0102 MeasureTheory Set ConeLaw Function

universe w

namespace P0160

/-- Let the interval `[a, b]` contain no element of the finite set `F`, and let `g` be a strictly
increasing map from a finite subset `T` of the interval to the interval. Then some embedding of the
order `ℚ` into itself fixes all elements of `F` and agrees with `g` on `T`. -/
theorem exists_shift_of_gap {F T : Finset ℚ} {a b : ℚ} (hF : ∀ f ∈ F, f < a ∨ b < f)
    (hT : ∀ t ∈ T, a ≤ t ∧ t ≤ b) {g : ℚ → ℚ} (hg : StrictMonoOn g T)
    (hgT : ∀ t ∈ T, a ≤ g t ∧ g t ≤ b) :
    ∃ σ : ℚ ↪o ℚ, (∀ f ∈ F, σ f = f) ∧ ∀ t ∈ T, σ t = g t := by
  classical
  have hFT (f) (hf : f ∈ F) : f ∉ T := fun h => by
    rcases hF f hf with h1 | h1
    · exact absurd (hT f h).1 (not_le.2 h1)
    · exact absurd (hT f h).2 (not_le.2 h1)
  have h1 : StrictMonoOn (fun x => if x ∈ T then g x else x) (F ∪ T : Finset ℚ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_union] at hx hy
    by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T <;> simp only [hxT, hyT, ite_true, ite_false]
    · exact hg hxT hyT hxy
    · rcases hF y (hy.resolve_right hyT) with h2 | h2
      · linarith [(hT x hxT).1]
      · linarith [(hgT x hxT).2]
    · rcases hF x (hx.resolve_right hxT) with h2 | h2
      · linarith [(hgT y hyT).1]
      · linarith [(hT y hyT).2]
    · exact hxy
  obtain ⟨σ, hσ⟩ := exists_orderEmbedding_eqOn h1
  refine ⟨σ, fun f hf => ?_, fun t ht => ?_⟩
  · rw [hσ f (Finset.mem_union_left _ hf)]
    simp only [hFT f hf, ite_false]
  · rw [hσ t (Finset.mem_union_right _ ht)]
    simp only [ht, ite_true]

/-- The case of one element. -/
theorem exists_shift_one {F : Finset ℚ} {a b : ℚ} (hF : ∀ f ∈ F, f < a ∨ b < f) {i j : ℚ}
    (hi : a ≤ i ∧ i ≤ b) (hj : a ≤ j ∧ j ≤ b) :
    ∃ σ : ℚ ↪o ℚ, (∀ f ∈ F, σ f = f) ∧ σ i = j := by
  obtain ⟨σ, h1, h2⟩ := exists_shift_of_gap (T := {i}) (g := fun _ => j) hF (by simpa using hi)
    (by simp) (by simpa using hj)
  exact ⟨σ, h1, h2 i (by simp)⟩

/-- The case of two elements. -/
theorem exists_shift_two {F : Finset ℚ} {a b : ℚ} (hF : ∀ f ∈ F, f < a ∨ b < f) {i i' j j' : ℚ}
    (hi : a ≤ i ∧ i ≤ b) (hi' : a ≤ i' ∧ i' ≤ b) (hj : a ≤ j ∧ j ≤ b) (hj' : a ≤ j' ∧ j' ≤ b)
    (h : i < i') (h' : j < j') :
    ∃ σ : ℚ ↪o ℚ, (∀ f ∈ F, σ f = f) ∧ σ i = j ∧ σ i' = j' := by
  have hg : StrictMonoOn (fun x => if x = i then j else j') ({i, i'} : Finset ℚ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd hxy (lt_irrefl _)
    · simpa [h.ne'] using h'
    · exact absurd hxy (not_lt.2 h.le)
    · exact absurd hxy (lt_irrefl _)
  obtain ⟨σ, h1, h2⟩ := exists_shift_of_gap hF (T := {i, i'}) (by simp [hi, hi']) hg fun t _ => by
    split_ifs
    exacts [hj, hj']
  refine ⟨σ, h1, ?_, ?_⟩
  · rw [h2 i (by simp)]
    simp
  · rw [h2 i' (by simp)]
    simp [h.ne']

namespace System

variable {e : ℝ} {S : System.{w} e}

theorem preserves_shift (σ : ℚ ↪o ℚ) : Preserves S.H (S.shift σ) := S.toFun_shift σ

theorem shift_shift_eq {σ τ ρ : ℚ ↪o ℚ} {F : Finset ℚ} {c : S.L} (hc : c ∈ S.supp F)
    (h : ∀ i ∈ F, τ (σ i) = ρ i) : S.shift τ (S.shift σ c) = S.shift ρ c := by
  rw [S.shift_shift]
  exact S.shift_congr hc h

variable [Countable S.L] (R : S.H.Repr)

/-- **Approximation by shifts.** Let the interval `[a, b]` contain no element of `F`, and let
`t 0 = i, t 1, …` be a strictly monotone sequence in it. Let `c` have support in `F`, and let the
`z_k` have support in `F ∪ {i}`. Then for almost every place `w` with `|c|_w ≠ 1` and every `ε > 0`
there is a shift `ρ` that fixes `F` and moves `i` to some `t (l + 1)` such that `log |ρ(z_k)|_w` and
`log |z_k|_w` differ by less than `ε`, for all `k`. -/
theorem ae_exists_shift_near {F : Finset ℚ} {a b : ℚ} (hF : ∀ f ∈ F, f < a ∨ b < f) {t : ℕ → ℚ}
    (htab : ∀ l, a ≤ t l ∧ t l ≤ b) (ht : StrictMono t ∨ StrictAnti t) {c : S.L}
    (hc : c ∈ S.supp F) {κ : Type*} [Finite κ] {z : κ → S.L}
    (hz : ∀ k, z k ∈ S.supp (insert (t 0) F)) :
    ∀ᵐ w ∂R.ν, lg R w c ≠ 0 → ∀ ε > 0, ∃ (l : ℕ) (ρ : ℚ ↪o ℚ), (∀ f ∈ F, ρ f = f) ∧
      ρ (t 0) = t (l + 1) ∧ ∀ k, |lg R w (S.shift ρ (z k)) - lg R w (z k)| < ε := by
  have htinj : Injective t := by
    rcases ht with ht | ht
    exacts [ht.injective, ht.injective]
  have hadd (l k j : ℕ) (h : t l < t k) : t (j + l) < t (j + k) := by
    rcases ht with ht | ht
    · rw [ht.lt_iff_lt] at h ⊢
      lia
    · rw [ht.lt_iff_gt] at h ⊢
      lia
  choose ρ hρF hρt using fun l => exists_shift_one hF (htab 0) (htab l)
  have h0 (k) : S.shift (ρ 0) (z k) = z k := shift_eq_self (hz k) fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hρt 0, hρF 0 i hi]
  have h1 := ae_exists_near R c (fun l k => S.shift (ρ l) (z k)) fun j n => by
    -- a shift that moves `t l` to `t (j + l)` for `l ≤ n`
    let g (x : ℚ) : ℚ := t (j + invFun t x)
    have hg (l : ℕ) : g (t l) = t (j + l) := by
      change t (j + invFun t (t l)) = _
      rw [leftInverse_invFun htinj]
    obtain ⟨σ, hσF, hσ⟩ := exists_shift_of_gap hF (T := (Finset.range (n + 1)).image t) (g := g)
      (by simp [htab]) (by
        intro x hx y hy hxy
        simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx hy
        obtain ⟨l, -, rfl⟩ := hx
        obtain ⟨k, -, rfl⟩ := hy
        rw [hg, hg]
        exact hadd l k j hxy) fun x _ => htab _
    refine ⟨S.shift σ, preserves_shift σ, shift_eq_self hc hσF, fun l hl k =>
      shift_shift_eq (hz k) fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [hρt, hρt, hσ _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by lia))), hg]
    · rw [hρF l i hi, hρF _ i hi, hσF i hi]
  refine h1.mono fun w hw hcw ε hε => ?_
  obtain ⟨l, hl⟩ := hw hcw ε hε
  refine ⟨l, ρ (l + 1), hρF _, hρt _, fun k => ?_⟩
  have := hl k
  rwa [h0] at this

/-- **Symmetry.** Let `c` and `d` be tuples of elements with support in `F ∪ {0}`, and let `σ` and
`τ` be shifts that fix `F`, such that `σ` moves `0` to the right and `τ` moves `0` to the left. Then
the integral of a homogeneous function of the logarithms of the absolute values of `c` and of
`σ(d)` does not change if `σ` is replaced by `τ`. -/
theorem integral_symm {F : Finset ℚ} {σ τ : ℚ ↪o ℚ} (hσF : ∀ f ∈ F, σ f = f)
    (hτF : ∀ f ∈ F, τ f = f) (hσ : 0 < σ 0) (hτ : τ 0 < 0) {ι κ : Type*} [Finite ι] [Finite κ]
    {c : ι → S.L} (hc : ∀ i, c i ∈ S.supp (insert 0 F)) {d : κ → S.L}
    (hd : ∀ k, d k ∈ S.supp (insert 0 F)) {Φ : (ι ⊕ κ → ℝ) → ℝ} (hΦ : Measurable Φ)
    (hhom : IsHomogeneous Φ)
    (hint : ∀ ρ : ℚ ↪o ℚ,
      Integrable (fun w => Φ fun i => lg R w (Sum.elim c (fun k => S.shift ρ (d k)) i)) R.ν) :
    ∫ w, Φ (fun i => lg R w (Sum.elim c (fun k => S.shift σ (d k)) i)) ∂R.ν =
      ∫ w, Φ (fun i => lg R w (Sum.elim c (fun k => S.shift τ (d k)) i)) ∂R.ν := by
  -- the interval between the two positions contains no element of `F`
  have hF : ∀ f ∈ F, f < τ 0 ∨ σ 0 < f := fun f hf => by
    rcases lt_trichotomy f 0 with h | rfl | h
    · left
      rw [← hτF f hf]
      exact τ.lt_iff_lt.2 h
    · rw [hσF _ hf] at hσ
      exact absurd hσ (lt_irrefl _)
    · right
      rw [← hσF f hf]
      exact σ.lt_iff_lt.2 h
  -- the positions
  let t (i : ℕ × Bool) : ℚ := (bif i.2 then σ 0 else τ 0) / (i.1 + 1)
  have ht1 (n : ℕ) : 0 < t (n, true) := div_pos hσ (by positivity)
  have ht2 (n : ℕ) : t (n, false) < 0 := div_neg_of_neg_of_pos hτ (by positivity)
  have ht3 (i) : τ 0 ≤ t i ∧ t i ≤ σ 0 := by
    rcases i with ⟨n, _ | _⟩
    · refine ⟨?_, (ht2 n).le.trans hσ.le⟩
      rw [le_div_iff₀ (by positivity)]
      change τ 0 * (n + 1) ≤ τ 0
      have : (0 : ℚ) ≤ n := by positivity
      nlinarith
    · refine ⟨hτ.le.trans (ht1 n).le, ?_⟩
      exact div_le_self hσ.le (by simp)
  have ht4 : Injective t := by
    have h1 {x : ℚ} (hx : x ≠ 0) {n k : ℕ} (h : x / (n + 1) = x / (k + 1)) : n = k := by
      rw [div_eq_div_iff (by positivity) (by positivity)] at h
      have h2 := mul_left_cancel₀ hx h
      have h3 : (k : ℚ) = n := by linarith
      exact_mod_cast h3.symm
    rintro ⟨n, _ | _⟩ ⟨k, _ | _⟩ h
    · exact congrArg (·, false) (h1 hτ.ne h)
    · exact absurd h ((ht2 n).trans (ht1 k)).ne
    · exact absurd h ((ht2 k).trans (ht1 n)).ne'
    · exact congrArg (·, true) (h1 hσ.ne' h)
  have h0 : τ 0 ≤ 0 ∧ 0 ≤ σ 0 := ⟨hτ.le, hσ.le⟩
  choose ρ hρF hρt using fun i => exists_shift_one hF h0 (ht3 i)
  have hρd (i) {π : ℚ ↪o ℚ} (hπF : ∀ f ∈ F, π f = f) {j} (hπ : π (t i) = t j) (k) :
      S.shift π (S.shift (ρ i) (d k)) = S.shift (ρ j) (d k) :=
    shift_shift_eq (hd k) fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [hρt, hρt, hπ]
      · rw [hρF i x hx, hρF j x hx, hπF x hx]
  have h1 := integral_symmetric R c (fun i k => S.shift (ρ i) (d k)) (fun i => ?_)
    (fun i j hij => ?_) (fun n s => ?_) hΦ hhom fun s => hint _
  · have h2 {π π' : ℚ ↪o ℚ} (hπF : ∀ f ∈ F, π f = f) (hπF' : ∀ f ∈ F, π' f = f)
        (h : π 0 = π' 0) : (fun k => S.shift π (d k)) = fun k => S.shift π' (d k) :=
      funext fun k => S.shift_congr (hd k) fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h
        · rw [hπF x hx, hπF' x hx]
    rw [h2 (hρF (0, true)) hσF (by rw [hρt]; simp [t]),
      h2 (hρF (0, false)) hτF (by rw [hρt]; simp [t])] at h1
    exact h1
  · obtain ⟨π, hπF, hπ⟩ := exists_shift_one hF (ht3 (0, true)) (ht3 i)
    exact ⟨S.shift π, preserves_shift π, hρd _ hπF hπ⟩
  · have hlt : t (1, true) < t (0, true) := by
      simp only [t, Bool.cond_true]
      norm_num
      linarith
    rcases lt_or_gt_of_ne (ht4.ne hij) with h | h
    · obtain ⟨π, hπF, hπ, hπ'⟩ := exists_shift_two hF (ht3 _) (ht3 _) (ht3 i) (ht3 j) hlt h
      exact ⟨S.shift π, preserves_shift π, .inr ⟨hρd _ hπF hπ', hρd _ hπF hπ⟩⟩
    · obtain ⟨π, hπF, hπ, hπ'⟩ := exists_shift_two hF (ht3 _) (ht3 _) (ht3 j) (ht3 i) hlt h
      exact ⟨S.shift π, preserves_shift π, .inl ⟨hρd _ hπF hπ', hρd _ hπF hπ⟩⟩
  · obtain ⟨π, hπF, hπ0, hπ⟩ : ∃ π : ℚ ↪o ℚ, (∀ f ∈ F, π f = f) ∧ π 0 = 0 ∧
        π (t (0, s)) = t (n, s) := by
      cases s
      · obtain ⟨π, h1, h2, h3⟩ := exists_shift_two hF (ht3 _) h0 (ht3 _) h0 (ht2 0) (ht2 n)
        exact ⟨π, h1, h3, h2⟩
      · exact exists_shift_two hF h0 (ht3 _) h0 (ht3 _) (ht1 0) (ht1 n)
    refine ⟨S.shift π, preserves_shift π, fun i => shift_eq_self (hc i) fun x hx => ?_,
      hρd _ hπF hπ⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [hπ0, hπF x hx]

end System

end P0160
