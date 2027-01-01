module

public import Formalized.P0055.Comparison

/-!
# P0055: the elimination of one variable

The main result of this file is `P0055.Cmp.exists_elem`: if the condition `P(x, z)` on tuples from
`ℚ²` is a Boolean combination of comparisons, then so is `∃ z, P(x, z)`.
-/

@[expose] public section

namespace P0055

variable {ι : Type}

/-! ### The condition that a certain cell is not empty -/

/-- Finitely many lower bounds and finitely many upper bounds leave room for an interval. -/
theorem exists_gap {lo hi : Set ℝ} (hlo : lo.Finite) (hhi : hi.Finite)
    (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) : ∃ s s', s < s' ∧ (∀ a ∈ lo, a < s) ∧ ∀ b ∈ hi, s' < b := by
  obtain ⟨s, hs, hs'⟩ := Order.exists_between_finsets (lo := hlo.toFinset) (hi := hhi.toFinset)
    (by simpa using h)
  obtain ⟨s', h₁, h₂⟩ := Order.exists_between_finsets (lo := {s}) (hi := hhi.toFinset)
    (by simpa using hs')
  exact ⟨s, s', by simpa using h₁, by simpa using hs, by simpa using h₂⟩

theorem cmp_lt_of_mem_La {f g : (ι → V) → ℝ} (hf : f ∈ La ι) (hg : g ∈ La ι) :
    Cmp fun x => f x < g x :=
  (SD.of_sign (Or.inl (sub_mem hg hf)) fun σ => σ = 1).congr fun x => by
    rw [sign_eq_one_iff, Pi.sub_apply, sub_pos]

theorem cmp_lt_of_mem_Th {f g : (ι → V) → ℝ} (hf : f ∈ Th ι) (hg : g ∈ Th ι) :
    Cmp fun x => f x < g x :=
  (SD.of_sign (Or.inr (sub_mem hg hf)) fun σ => σ = 1).congr fun x => by
    rw [sign_eq_one_iff, Pi.sub_apply, sub_pos]

section Cell

variable {κ₀ κ₁ κ₂ : Type} [Finite κ₀] [Finite κ₁] [Finite κ₂]
  {e : κ₀ → (ι → V) → ℝ} (he : ∀ k, e k ∈ La ι ∨ e k ∈ Th ι)
  {b : κ₁ → (ι → V) → ℝ} (hb : ∀ k, b k ∈ La ι)
  {d : κ₂ → (ι → V) → ℝ} (hd : ∀ k, d k ∈ Th ι)
  (τ₀ : κ₀ → SignType) (τ₁ : κ₁ → SignType) (τ₂ : κ₂ → SignType)

include he hb hd

/-- The condition that the value of a linear form lies in a cell. -/
theorem cmp_cell_at {ℓ : (ι → V) → V} (hℓ : ℓ ∈ Fm ι) :
    Cmp fun x => (∀ k, SignType.sign (e k x) = τ₀ k) ∧
      (∀ k, SignType.sign (lam (ℓ x) - b k x) = τ₁ k) ∧
        ∀ k, SignType.sign (th (ℓ x) - d k x) = τ₂ k :=
  (SD.all fun k => SD.of_sign (he k) fun σ => σ = τ₀ k).and
    ((SD.all fun k => SD.of_sign (Or.inl (sub_mem (lam_mem_La hℓ) (hb k))) fun σ => σ = τ₁ k).and
      (SD.all fun k => SD.of_sign (Or.inr (sub_mem (th_mem_Th hℓ) (hd k))) fun σ => σ = τ₂ k))

/-- The case of a cell that is given by strict inequalities. -/
theorem cmp_cell_open (h₁ : ∀ k, τ₁ k ≠ 0) (h₂ : ∀ k, τ₂ k ≠ 0) :
    Cmp fun x => ∃ w : V, (∀ k, SignType.sign (e k x) = τ₀ k) ∧
      (∀ k, SignType.sign (lam w - b k x) = τ₁ k) ∧
        ∀ k, SignType.sign (th w - d k x) = τ₂ k := by
  have hc₀ : Cmp fun x => ∀ k, SignType.sign (e k x) = τ₀ k :=
    SD.all fun k => SD.of_sign (he k) fun σ => σ = τ₀ k
  have hc₁ : Cmp fun x => ∀ i j, τ₁ i = 1 → τ₁ j = -1 → b i x < b j x :=
    SD.all fun i => SD.all fun j => (SD.const _).imp ((SD.const _).imp
      (cmp_lt_of_mem_La (hb i) (hb j)))
  have hc₂ : Cmp fun x => ∀ i j, τ₂ i = 1 → τ₂ j = -1 → d i x < d j x :=
    SD.all fun i => SD.all fun j => (SD.const _).imp ((SD.const _).imp
      (cmp_lt_of_mem_Th (hd i) (hd j)))
  have hc₃ : Cmp fun x => ∀ i, τ₂ i = 1 → d i x < 1 :=
    SD.all fun i => (SD.const _).imp (cmp_lt_of_mem_Th (hd i) one_mem_Th)
  have hc₄ : Cmp fun x => ∀ j, τ₂ j = -1 → 0 < d j x :=
    SD.all fun j => (SD.const _).imp (cmp_lt_of_mem_Th (zero_mem _) (hd j))
  refine (hc₀.and (hc₁.and (hc₂.and (hc₃.and hc₄)))).congr fun x => ⟨?_, ?_⟩
  · rintro ⟨h₀, h₁', h₂', h₃, h₄⟩
    obtain ⟨s, s', hs, hlo, hhi⟩ := exists_gap (lo := (fun k => b k x) '' {k | τ₁ k = 1})
      (hi := (fun k => b k x) '' {k | τ₁ k = -1}) (Set.toFinite _) (Set.toFinite _) (by
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
        exact h₁' i j hi hj)
    obtain ⟨r, r', hr, hlo', hhi'⟩ := exists_gap
      (lo := insert 0 ((fun k => d k x) '' {k | τ₂ k = 1}))
      (hi := insert 1 ((fun k => d k x) '' {k | τ₂ k = -1})) (Set.toFinite _) (Set.toFinite _) (by
        rintro _ (rfl | ⟨i, hi, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩)
        · exact one_pos
        · exact h₄ j hj
        · exact h₃ i hi
        · exact h₂' i j hi hj)
    obtain ⟨w, ⟨hw₁, hw₂⟩, hw₃, hw₄⟩ := exists_lam_th hs (hlo' 0 (Set.mem_insert _ _)).le hr
      (hhi' 1 (Set.mem_insert _ _)).le
    refine ⟨w, h₀, fun k => ?_, fun k => ?_⟩
    · rcases h : τ₁ k with _ | _ | _
      · exact absurd h (h₁ k)
      · exact sign_eq_neg_one_iff.2 (by linarith [hhi _ ⟨k, h, rfl⟩])
      · exact sign_eq_one_iff.2 (by linarith [hlo _ ⟨k, h, rfl⟩])
    · rcases h : τ₂ k with _ | _ | _
      · exact absurd h (h₂ k)
      · exact sign_eq_neg_one_iff.2 (by linarith [hhi' _ (Set.mem_insert_of_mem _ ⟨k, h, rfl⟩)])
      · exact sign_eq_one_iff.2 (by linarith [hlo' _ (Set.mem_insert_of_mem _ ⟨k, h, rfl⟩)])
  · rintro ⟨w, h₀, h₁', h₂'⟩
    have hlo {i} (hi : τ₁ i = 1) : b i x < lam w := by
      have := h₁' i
      rw [hi, sign_eq_one_iff] at this
      linarith
    have hhi {j} (hj : τ₁ j = -1) : lam w < b j x := by
      have := h₁' j
      rw [hj, sign_eq_neg_one_iff] at this
      linarith
    have hlo' {i} (hi : τ₂ i = 1) : d i x < th w := by
      have := h₂' i
      rw [hi, sign_eq_one_iff] at this
      linarith
    have hhi' {j} (hj : τ₂ j = -1) : th w < d j x := by
      have := h₂' j
      rw [hj, sign_eq_neg_one_iff] at this
      linarith
    exact ⟨h₀, fun i j hi hj => (hlo hi).trans (hhi hj), fun i j hi hj => (hlo' hi).trans (hhi' hj),
      fun i hi => (hlo' hi).trans (th_lt_one w), fun j hj => (th_nonneg w).trans_lt (hhi' hj)⟩

/-- The set of all `x` for which some `w` satisfies prescribed conditions on the signs of functions
`e(x)`, `λ(w) - b(x)` and `θ(w) - d(x)` is given by comparisons. -/
theorem cmp_cell :
    Cmp fun x => ∃ w : V, (∀ k, SignType.sign (e k x) = τ₀ k) ∧
      (∀ k, SignType.sign (lam w - b k x) = τ₁ k) ∧
        ∀ k, SignType.sign (th w - d k x) = τ₂ k := by
  -- If the conditions imply `w = ℓ(x)` for a linear form `ℓ`, then `w` can be replaced by `ℓ(x)`.
  have key {ℓ : (ι → V) → V} (hℓ : ℓ ∈ Fm ι)
      (h : ∀ x w, (∀ k, SignType.sign (lam w - b k x) = τ₁ k) →
        (∀ k, SignType.sign (th w - d k x) = τ₂ k) → w = ℓ x) :
      Cmp fun x => ∃ w : V, (∀ k, SignType.sign (e k x) = τ₀ k) ∧
        (∀ k, SignType.sign (lam w - b k x) = τ₁ k) ∧
          ∀ k, SignType.sign (th w - d k x) = τ₂ k := by
    refine (cmp_cell_at he hb hd τ₀ τ₁ τ₂ hℓ).congr fun x => ⟨fun hx => ⟨_, hx⟩, ?_⟩
    rintro ⟨w, h₀, h₁, h₂⟩
    obtain rfl := h x w h₁ h₂
    exact ⟨h₀, h₁, h₂⟩
  by_cases h₁ : ∃ k, τ₁ k = 0
  · obtain ⟨k, hk⟩ := h₁
    obtain ⟨ℓ, hℓ, hℓb⟩ := hb k
    refine key hℓ fun x w h₁ _ => lam_injective ?_
    have := h₁ k
    rw [hk, sign_eq_zero_iff, sub_eq_zero, ← hℓb] at this
    exact this
  by_cases h₂ : ∃ k, τ₂ k = 0
  · obtain ⟨k, hk⟩ := h₂
    obtain ⟨ℓ, hℓ, hℓd⟩ := exists_eq_mu_add (hd k)
    refine key hℓ fun x w _ h₂ => ?_
    obtain ⟨q, hq⟩ := hℓd x
    have := h₂ k
    rw [hk, sign_eq_zero_iff, sub_eq_zero, hq, th, Int.fract] at this
    refine sub_eq_zero.1 (eq_zero_of_mu_eq_ratCast (q := q + ⌊mu w⌋) ?_)
    rw [map_sub]
    push_cast
    linarith
  · push Not at h₁ h₂
    exact cmp_cell_open he hb hd τ₀ τ₁ τ₂ h₁ h₂

end Cell

/-! ### Normalized literals -/

variable (ι) in
/-- The functions `e(x)`, `λ(w) - b(x)` and `θ(w) - d(x)`. -/
def Lits : Set ((ι → V) × V → ℝ) :=
  {f | (∃ e, (e ∈ La ι ∨ e ∈ Th ι) ∧ f = fun p => e p.1) ∨
    (∃ b ∈ La ι, f = fun p => lam p.2 - b p.1) ∨ ∃ d ∈ Th ι, f = fun p => th p.2 - d p.1}

/-- A condition on the sign of `a(x) + c h(w)` can be solved for `h(w)`. -/
theorem sd_of_mem_Ext {A : Submodule ℚ ((ι → V) → ℝ)} {h : V → ℝ} {𝒢 : Set ((ι → V) × V → ℝ)}
    (h₀ : ∀ a ∈ A, (fun p => a p.1) ∈ 𝒢) (h₁ : ∀ a ∈ A, (fun p => h p.2 - a p.1) ∈ 𝒢)
    {f : (ι → V) × V → ℝ} (hf : f ∈ Ext A h) (τ : SignType) :
    SD 𝒢 fun p => SignType.sign (f p) = τ := by
  obtain ⟨a, ha, c, hf⟩ := hf
  by_cases hc : c = 0
  · exact (SD.of_sign (h₀ a ha) fun σ => σ = τ).congr fun p => by simp [hf, hc]
  · refine (SD.of_sign (h₁ _ (A.smul_mem (-c⁻¹) ha))
      fun σ => SignType.sign (c : ℝ) * σ = τ).congr fun p => ?_
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have : (c : ℝ) * (h p.2 - ((-c⁻¹) • a) p.1) = f p := by
      rw [hf, Pi.smul_apply, Rat.smul_def]
      push_cast
      field_simp
      ring
    rw [← sign_mul, this]

theorem sd_lits_of_mem_Ext_lam {f : (ι → V) × V → ℝ} (hf : f ∈ Ext (La ι) lam) (τ : SignType) :
    SD (Lits ι) fun p => SignType.sign (f p) = τ :=
  sd_of_mem_Ext (fun a ha => Or.inl ⟨a, Or.inl ha, rfl⟩)
    (fun a ha => Or.inr (Or.inl ⟨a, ha, rfl⟩)) hf τ

theorem sd_lits_of_mem_Ext_th {f : (ι → V) × V → ℝ} (hf : f ∈ Ext (Th ι) th) (τ : SignType) :
    SD (Lits ι) fun p => SignType.sign (f p) = τ :=
  sd_of_mem_Ext (fun a ha => Or.inl ⟨a, Or.inr ha, rfl⟩)
    (fun a ha => Or.inr (Or.inr ⟨a, ha, rfl⟩)) hf τ

/-- There is `N₀ > 0` such that for all multiples `N` of `N₀`, after the substitution `z = N w` a
Boolean combination of comparisons in the variables `x` and `z` is a Boolean combination of
conditions on the signs of functions `e(x)`, `λ(w) - b(x)` and `θ(w) - d(x)`. -/
theorem exists_sd_lits_of_dvd {P : (ι ⊕ Unit → V) → Prop} (h : Cmp P) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → SD (Lits ι) fun p : (ι → V) × V =>
      P (Sum.elim p.1 fun _ => (N : ℚ) • p.2) := by
  obtain ⟨κ, hκ, g, B, hg, hB⟩ := h
  have (k : κ) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → ∀ τ : SignType,
      SD (Lits ι) fun p : (ι → V) × V =>
        SignType.sign (g k (Sum.elim p.1 fun _ => (N : ℚ) • p.2)) = τ := by
    rcases hg k with h | h
    · exact ⟨1, one_pos, fun N _ => sd_lits_of_mem_Ext_lam (comp_mem_ext h N)⟩
    · obtain ⟨N₀, h₀, h⟩ := exists_pw_ext h
      exact ⟨N₀, h₀, fun N hN τ => ((h N hN).sign τ).trans fun f hf => sd_lits_of_mem_Ext_th hf⟩
  choose N₀ h₀ h using this
  cases nonempty_fintype κ
  refine ⟨∏ k, N₀ k, Finset.prod_pos fun k _ => h₀ k, fun N hN => ?_⟩
  exact (SD.of_signs (fun k => h k _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).trans hN))
    B).congr fun p => (hB _).symm

/-- After the substitution `z = N w` for a suitable `N > 0`, a Boolean combination of comparisons in
the variables `x` and `z` is a Boolean combination of conditions on the signs of functions `e(x)`,
`λ(w) - b(x)` and `θ(w) - d(x)`. -/
theorem exists_sd_lits {P : (ι ⊕ Unit → V) → Prop} (h : Cmp P) :
    ∃ N : ℕ, 0 < N ∧ SD (Lits ι) fun p : (ι → V) × V =>
      P (Sum.elim p.1 fun _ => (N : ℚ) • p.2) :=
  let ⟨N₀, h₀, h⟩ := exists_sd_lits_of_dvd h
  ⟨N₀, h₀, h N₀ dvd_rfl⟩

/-! ### Elimination -/

/-- **Elimination of one variable.** If `P(x, z)` is a Boolean combination of comparisons, then so
is `∃ z, P(x, z)`. -/
theorem Cmp.exists_elem {P : (ι ⊕ Unit → V) → Prop} (h : Cmp P) :
    Cmp fun x : ι → V => ∃ z : V, P (Sum.elim x fun _ => z) := by
  obtain ⟨N, hN, κ, hκ, g, B, hg, hB⟩ := exists_sd_lits h
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  -- the functions of the three kinds
  choose e he hge using fun k : {k // ∃ e, (e ∈ La ι ∨ e ∈ Th ι) ∧ g k = fun p => e p.1} => k.2
  choose b hb hgb using fun k : {k // ∃ b ∈ La ι, g k = fun p => lam p.2 - b p.1} => k.2
  choose d hd hgd using fun k : {k // ∃ d ∈ Th ι, g k = fun p => th p.2 - d p.1} => k.2
  refine (SD.ex fun τ : κ → SignType => (SD.const (B τ)).and
    (cmp_cell he hb hd (fun k => τ k) (fun k => τ k) fun k => τ k)).congr fun x => ?_
  constructor
  · rintro ⟨τ, hτ, w, h₀, h₁, h₂⟩
    refine ⟨(N : ℚ) • w, (hB (x, w)).2 ?_⟩
    have : (fun k => SignType.sign (g k (x, w))) = τ := by
      funext k
      rcases hg k with h | h | h
      · rw [hge ⟨k, h⟩]
        exact h₀ ⟨k, h⟩
      · rw [hgb ⟨k, h⟩]
        exact h₁ ⟨k, h⟩
      · rw [hgd ⟨k, h⟩]
        exact h₂ ⟨k, h⟩
    rwa [this]
  · rintro ⟨z, hz⟩
    refine ⟨fun k => SignType.sign (g k (x, (N : ℚ)⁻¹ • z)), (hB (x, _)).1 ?_, (N : ℚ)⁻¹ • z,
      fun k => ?_, fun k => ?_, fun k => ?_⟩
    · simpa only [smul_inv_smul₀ hN'] using hz
    · simp only [hge k]
    · simp only [hgb k]
    · simp only [hgd k]

end P0055
