module

public import Formalized.P0027.Split

/-!
# P0027: small sets

Let `t` be a code of a function on the tables, and let `ℓ` be below the submodel `H ∈ 𝓗`. For every
table `f` we have the small set of all entries `znth (znth t f) l` with `l < ℓ`. This file contains
Lemmas 6.5 and 6.6 of the paper.

* `P0027.IsCond.exists_family`: there is a number `w` below `H` and a sequence `W`, such that all
  elements of these sets outside of `{znth W j | j < w}` have a very small probability. The proof
  uses property (P1) of the protected submodel `H`: it gives a large gap for these probabilities.
* `P0027.IsCond.exists_avoid`: therefore we can avoid all elements of a given small set of `H`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {𝓗 : Set (Submodel V)}
  {c N : V} {r : Set ℕ} {p : Cond V}

/-! ### Tools -/

/-- Lemma 6.4 (d): a smaller set of tables, if the probability of the difference is small. -/
theorem Main.of_le {m q lam σ X X' G : V} (h : Main N m q lam σ X G) (h' : ∀ i < m,
    prob N X (row σ i) * (2 * lam : V) ≤ prob N X' (row σ i) * (2 * lam : V) + 1) :
    Main N m q (2 * lam) σ X' G := fun Δ ↦ by
  obtain ⟨i, hi, h₁, h₂⟩ := h Δ
  have h₃ := h' i hi
  refine ⟨i, hi, h₁, ?_⟩
  push_cast at h₃ ⊢
  linarith

/-- A bound for the probability of the tables that we remove. -/
theorem prob_le_add {S : V → V} {X X' b : V} {E : V → V → RatIn V}
    (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0))
    (hE : RatOver ⊤ fun v : Fin 2 → V ↦ E (v 0) (v 1)) (hE0 : ∀ y f, 0 ≤ E y f)
    (h : ∀ f < pw 2 N, f ∈ X → f ∉ X' → ∃ y < b, 1 ≤ E y f) :
    prob N X S ≤ prob N X' S + isum (fun y ↦ cav S N (E y)) b := by
  rw [← cav_isum hS hE, prob, prob, ← cav_add hS (by show_over) (by show_over)]
  refine cav_mono hS (by show_over) (by show_over) fun f hf _ ↦ ?_
  have h₁ : 0 ≤ isum (fun y ↦ E y f) b := isum_nonneg fun y _ ↦ hE0 y f
  have h₂ := ind_nonneg X' f
  by_cases hX : f ∈ X
  · rw [ind_of_mem hX]
    by_cases hX' : f ∈ X'
    · rw [ind_of_mem hX']
      linarith
    · obtain ⟨y, hy, h₃⟩ := h f hf hX hX'
      have h₄ := le_isum (F := fun y ↦ E y f) (fun y _ ↦ hE0 y f) hy
      linarith
  · rw [ind_of_notMem hX]
    linarith

/-- One more family of small sets. -/
theorem IsCond.add_family (h : IsCond K 𝓗 c N r p) {F : SmallFamily V} {z : V}
    (hF : IsFam K 𝓗 N p.m p.σ p.X F z) : ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧
      p.num < p'.num ∧ p'.fam p.num = F := by
  classical
  refine ⟨{ p with
    num := p.num + 1
    fam := fun φ ↦ if φ < p.num then p.fam φ else F
    z := fun φ ↦ if φ < p.num then p.z φ else z }, { h with isFam := fun φ hφ ↦ ?_ },
      ⟨le_rfl, fun _ h ↦ h, fun _ _ _ ↦ rfl, Nat.le_succ _, fun φ hφ ↦ ite_eq_left hφ⟩,
        Nat.lt_succ_self _, ite_eq_right (Nat.lt_irrefl _)⟩
  by_cases h₁ : φ < p.num
  · simp only [h₁, ite_true]
    exact h.isFam φ h₁
  · simp only [h₁, ite_false]
    exact hF

/-! ### The probabilities of the elements of the small sets -/

open Classical in
/-- The event that `y` belongs to the set of the table `f`. -/
noncomputable def hit (t ℓ y f : V) : RatIn V := if ∃ l < ℓ, znth (znth t f) l = y then 1 else 0

@[definable_rule]
protected theorem RatOver.hit {k : ℕ} {t ℓ y f : (Fin k → V) → V} (ht : FunOver K t)
    (hℓ : FunOver K ℓ) (hy : FunOver K y) (hf : FunOver K f) :
    RatOver K fun v ↦ hit (t v) (ℓ v) (y v) (f v) :=
  (show RatOver K fun v : Fin 4 → V ↦ hit (v 0) (v 1) (v 2) (v 3) by show_over [hit]).comp
    (G := fun v ↦ ![t v, ℓ v, y v, f v])
      (.vecCons ht (.vecCons hℓ (.vecCons hy (.vecCons hf .vecEmpty))))

theorem hit_nonneg (t ℓ y f : V) : 0 ≤ hit t ℓ y f := by rw [hit]; split_ifs <;> norm_num

/-- The set of the table `f` has at most `ℓ` elements. -/
theorem isum_hit_le (t ℓ f b : V) : isum (fun y ↦ hit t ℓ y f) b ≤ (ℓ : RatIn V) := by
  classical
  have h₁ (y : V) : hit t ℓ y f ≤ isum (fun l ↦ if znth (znth t f) l = y then 1 else 0) ℓ := by
    have h₀ : ∀ l < ℓ, (0 : RatIn V) ≤ if znth (znth t f) l = y then 1 else 0 := fun l _ ↦ by
      split_ifs <;> norm_num
    rw [hit]
    split_ifs with h
    · obtain ⟨l, hl, hly⟩ := h
      exact le_trans (by simp [hly]) (le_isum h₀ hl)
    · exact isum_nonneg h₀
  calc _ ≤ isum (fun y ↦ isum (fun l ↦ if znth (znth t f) l = y then 1 else 0) ℓ) b :=
        isum_le_isum fun y _ ↦ h₁ y
    _ = isum (fun l ↦ isum (fun y ↦ if znth (znth t f) l = y then 1 else 0) b) ℓ := isum_comm
    _ ≤ isum (fun _ ↦ 1) ℓ := by
        refine isum_le_isum (fun l _ ↦ ?_) (by show_over) (.const _)
        by_cases h : znth (znth t f) l < b
        · refine le_of_eq (Eq.trans (isum_congr fun y _ ↦ ?_) (isum_ite_eq 1 h))
          simp only [eq_comm]
        · rw [isum_eq_zero fun y hy ↦ ite_eq_right fun h' : znth (znth t f) l = y ↦ h (h' ▸ hy)]
          norm_num
    _ = ℓ := by rw [isum_const, _root_.mul_one]

/-- The sum of the probabilities of the event that `y` belongs to the small set, over all states. -/
noncomputable def freq (N m σ t ℓ y : V) : RatIn V :=
  isum (fun i ↦ cav (row σ i) N (hit t ℓ y)) m

@[definable_rule]
protected theorem RatOver.freq {k : ℕ} {N m σ t ℓ y : (Fin k → V) → V} (hN : FunOver K N)
    (hm : FunOver K m) (hσ : FunOver K σ) (ht : FunOver K t) (hℓ : FunOver K ℓ)
    (hy : FunOver K y) : RatOver K fun v ↦ freq (N v) (m v) (σ v) (t v) (ℓ v) (y v) :=
  (show RatOver K fun v : Fin 6 → V ↦ freq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) by
    show_over [freq]).comp (G := fun v ↦ ![N v, m v, σ v, t v, ℓ v, y v])
      (.vecCons hN (.vecCons hm (.vecCons hσ (.vecCons ht (.vecCons hℓ (.vecCons hy .vecEmpty))))))

theorem freq_nonneg (N m σ t ℓ y : V) : 0 ≤ freq N m σ t ℓ y :=
  isum_nonneg fun _ _ ↦ cav_nonneg (by show_over) (by show_over) fun _ _ _ ↦ hit_nonneg _ _ _ _

theorem cav_hit_le {i m : V} (hi : i < m) (σ t ℓ y : V) :
    cav (row σ i) N (hit t ℓ y) ≤ freq N m σ t ℓ y :=
  le_isum (F := fun i ↦ cav (row σ i) N (hit t ℓ y)) (fun _ _ ↦ cav_nonneg (by show_over)
    (by show_over) fun _ _ _ ↦ hit_nonneg _ _ _ _) hi

theorem isum_freq_le {m σ : V} (hσ : ∀ i < m, ∀ x < N, row σ i x ≤ 2) (t ℓ b : V) :
    isum (fun y ↦ freq N m σ t ℓ y) b ≤ ((m * ℓ : V) : RatIn V) := by
  simp only [freq]
  rw [isum_comm]
  calc _ ≤ isum (fun _ ↦ (ℓ : RatIn V)) m := by
        refine isum_le_isum (fun i hi ↦ ?_) (by show_over) (.const _)
        rw [← cav_isum (E := fun y f ↦ hit t ℓ y f) (by show_over) (by show_over)]
        rw [← cav_const (S := row σ i) (by show_over) (n := N) (hσ i hi) (ℓ : RatIn V)]
        exact cav_mono (by show_over) (by show_over) (.const _) fun f _ _ ↦ isum_hit_le t ℓ f b
    _ = _ := by rw [isum_const, RatIn.of_mul]

/-! ### A gap for the probabilities -/

open Classical in
/-- Let the numbers `ν y ≥ 0` with `y < b` have a sum below the protected submodel `H`. Then there
are a number `u` below `H` and a nonstandard element `d ∈ H`, such that the numbers `ν y` between
`1 / (d * 2 ^ (d * (d + 1)))` and `1 / u` have a small sum. -/
theorem IsProtected.exists_gap {H : Submodel V} (hp : IsProtected H K)
    (hns : ∃ t ∈ H, IsNonstandardElement t) {ν : V → RatIn V}
    (hν : RatOver K fun v : Fin 1 → V ↦ ν (v 0)) (hν0 : ∀ y, 0 ≤ ν y) {b s lam : V} (hb : b ∈ K)
    (hs : s ∈ K) (hsb : IsBelow H s) (hsum : isum ν b ≤ s) (hlam : lam ∈ K)
    (hlamb : IsBelow H lam) : ∃ u ∈ K, IsBelow H u ∧ ∃ d ∈ H, IsNonstandardElement d ∧
      isum (fun y ↦ if ν y * u < 1 ∧ ¬ν y * (d * pw 2 (d * (d + 1)) : V) < 1 then ν y else 0) b *
        lam ≤ 1 := by
  have hν' : RatOver ⊤ fun v : Fin 1 → V ↦ ν (v 0) := hν.mono le_top
  let Φ (v : V) : RatIn V := isum (fun y ↦ if ν y * v < 1 then ν y else 0) b
  have hΦ : RatOver K fun v : Fin 1 → V ↦ Φ (v 0) := by show_over
  have hlam0 : (0 : RatIn V) ≤ lam := RatIn.of_nonneg lam
  have hmono {v v' : V} (h : v ≤ v') : ∀ y, ν y * v' < 1 → ν y * v < 1 := fun y hy ↦
    (mul_le_mul_of_nonneg_left (RatIn.of_le.mpr h) (hν0 y)).trans_lt hy
  have hanti {v v' : V} (h : v ≤ v') : Φ v' ≤ Φ v := isum_le_isum fun y _ ↦ by
    have := hmono h y
    have := hν0 y
    split_ifs <;> simp_all
  have hΦs (v : V) : Φ v ≤ s := le_trans (isum_le_isum fun y _ ↦ by
    have := hν0 y
    split_ifs <;> simp_all) hsum
  have hΦ0 (v : V) : 0 ≤ Φ v := isum_nonneg fun y _ ↦ by
    have := hν0 y
    split_ifs <;> simp_all
  -- the least numbers for which the sum is small
  obtain ⟨g, hg, hg'⟩ := PredOver.exists_least (K := K) (k := 1)
    (P := fun v w ↦ Φ v * lam ≤ (w 0 : RatIn V)) (by show_over)
  have hLK : s * lam + 1 ∈ K := FunOver.mem (f := fun s ↦ s * lam + 1) (by show_over) hs
  obtain ⟨Y, hY, hY'⟩ := FunOver.exists_code (K := K) (f := fun a ↦ g ![a])
    (by show_over [hg.comp]) hLK
  obtain ⟨u, huK, hub, t₀, ht₀, ht₀n, hgap⟩ :=
    hp.gap Y hY (s * lam + 1) hLK ((hsb.mul hlamb).add .one)
  obtain ⟨d, hd, hdn, hdP⟩ := exists_nonstandard_mem (H := H)
    (P := fun d ↦ d * pw 2 (d * (d + 1)) < t₀) (by show_over) (fun n ↦ by
      have h₁ : pw (2 : V) (n * (n + 1)) = ((2 ^ (n * (n + 1)) : ℕ) : V) := by
        rw [← pw_natCast]; push_cast; rfl
      rw [h₁, ← Nat.cast_mul]
      exact ht₀n _) hns
  refine ⟨u, huK, hub, d, hd, hdn, ?_⟩
  set t' := d * pw 2 (d * (d + 1)) with ht'
  have hut' : u ≤ t' := (hub d hd hdn).le.trans
    (le_mul_of_one_le_right (by simp) (pos_iff_one_le.mp (pw_pos (by simp) _)))
  -- the least integer above the sum for `t'`
  obtain ⟨a, ha, hamin⟩ := PredOver.exists_min (P := fun a : V ↦ Φ t' * lam ≤ (a : RatIn V))
    (by show_over) ⟨s * lam, by rw [RatIn.of_mul]; gcongr; exact hΦs t'⟩
  have haL : a < s * lam + 1 := lt_succ_iff_le.mpr (not_lt.mp fun h ↦ hamin (s * lam) h (by
    rw [RatIn.of_mul]; gcongr; exact hΦs t'))
  have ha1 : (a : RatIn V) < Φ t' * lam + 1 := by
    rcases (zero_le (a := a)).eq_or_lt with rfl | ha0
    · have := mul_nonneg (hΦ0 t') hlam0
      push_cast
      linarith
    · obtain ⟨e, rfl⟩ := exists_add_of_le (pos_iff_one_le.mp ha0)
      have := not_le.mp (hamin e (by simp))
      push_cast
      linarith
  obtain ⟨h₁, h₂⟩ := hg' ![a] ⟨t', ha⟩
  have h₃ : g ![a] ≤ t' := not_lt.mp fun h ↦ h₂ t' h ha
  have h₄ : g ![a] ≤ u := not_lt.mp fun h ↦ hgap a haL (by
    rw [hY' a haL]; exact ⟨h, h₃.trans_lt (hdP d le_rfl)⟩)
  have h₅ : Φ u * lam ≤ a := (mul_le_mul_of_nonneg_right (hanti h₄) hlam0).trans h₁
  have h₆ : isum (fun y ↦ if ν y * u < 1 ∧ ¬ν y * t' < 1 then ν y else 0) b = Φ u - Φ t' := by
    simp only [Φ]
    rw [← isum_sub]
    refine isum_congr fun y _ ↦ ?_
    by_cases h₇ : ν y * t' < 1
    · rw [ite_eq_left h₇, ite_eq_left (hmono hut' y h₇), ite_eq_right fun h ↦ h.2 h₇,
        _root_.sub_self]
    · rw [ite_eq_right h₇, _root_.sub_zero]
      by_cases h₈ : ν y * u < 1
      · rw [ite_eq_left ⟨h₈, h₇⟩, ite_eq_left h₈]
      · rw [ite_eq_right fun h ↦ h₈ h.1, ite_eq_right h₈]
  rw [h₆]
  linarith

/-! ### Two steps of the construction -/

open Classical in
/-- Lemma 6.5: a new family of small sets. -/
theorem IsCond.exists_family (h : IsCond K 𝓗 c N r p) (hN : N ∈ K) {H : Submodel V} (hH : H ∈ 𝓗)
    (hHK : H ≤ K) (hns : ∃ t ∈ H, IsNonstandardElement t) (hp : IsProtected H K) {ℓ t : V}
    (hℓ : ℓ ∈ K) (hℓb : IsBelow H ℓ) (ht : t ∈ K) : ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧
      p.num < p'.num ∧ (p'.fam p.num).H = H ∧ (p'.fam p.num).ℓ = ℓ ∧ (p'.fam p.num).t = t := by
  have hm := h.m_mem
  have hlam := h.lam_mem
  have hσ := h.σ_mem
  have hX := h.X_mem
  have h2lam : 2 * p.lam ∈ K := FunOver.mem (f := fun x ↦ 2 * x) (by show_over) hlam
  have h2lamb : IsBelowAll 𝓗 (2 * p.lam) := fun H hH ↦ .mul .two (h.lam_below H hH)
  have hpw : pw 2 N ∈ K := FunOver.mem (f := fun x ↦ pw 2 x) (by show_over) hN
  have hb : t + 1 ∈ K := FunOver.mem (f := fun x ↦ x + 1) (by show_over) ht
  have hmℓ : p.m * ℓ ∈ K := FunOver.mem (f := fun x ↦ p.m * x) (by show_over) hℓ
  set b := t + 1 with hbdef
  set ν : V → RatIn V := freq N p.m p.σ t ℓ with hνdef
  have hν : RatOver K fun v : Fin 1 → V ↦ ν (v 0) := by show_over
  have hν0 (y : V) : 0 ≤ ν y := freq_nonneg _ _ _ _ _ _
  have hsum : isum ν b ≤ ((p.m * ℓ : V) : RatIn V) := isum_freq_le h.state_le t ℓ b
  have hentry (f l : V) : znth (znth t f) l < b :=
    lt_succ_iff_le.mpr ((znth_le _ _).trans (znth_le _ _))
  obtain ⟨u, hu, hub, d, hd, hdn, hgap⟩ := hp.exists_gap hns hν hν0 hb hmℓ
    ((h.m_below H hH).mul hℓb) hsum h2lam (h2lamb H hH)
  have hdK := hHK hd
  set z := d * (d + 1) with hz
  have hzK : z ∈ K := FunOver.mem (f := fun x ↦ x * (x + 1)) (by show_over) hdK
  -- the medium numbers are removed
  let Med (y : V) : Prop := ν y * u < 1 ∧ ¬ν y * (d * pw 2 z : V) < 1
  obtain ⟨X', hX', h₁⟩ := PredOver.exists_code (K := K) (b := pw 2 N)
    (P := fun f ↦ f ∈ p.X ∧ ∀ l < ℓ, ¬Med (znth (znth t f) l)) (by show_over) hpw
  have hsub : ∀ f ∈ X', f ∈ p.X := fun f hf ↦ ((h₁ f).mp hf).2.1
  have hmain : Main N p.m p.q (2 * p.lam) p.σ X' p.G := by
    refine h.main.of_le fun i hi ↦ ?_
    have h₂ := prob_le_add (N := N) (S := row p.σ i) (X := p.X) (X' := X') (b := b)
      (E := fun y f ↦ if Med y then hit t ℓ y f else 0) (by show_over) (by show_over)
      (fun y f ↦ by split_ifs; exacts [hit_nonneg _ _ _ _, le_rfl]) fun f hf hfX hfX' ↦ by
        have h₃ : ¬∀ l < ℓ, ¬Med (znth (znth t f) l) := fun h ↦ hfX' ((h₁ f).mpr ⟨hf, hfX, h⟩)
        push Not at h₃
        obtain ⟨l, hl, h₄⟩ := h₃
        refine ⟨_, hentry f l, ?_⟩
        rw [ite_eq_left h₄, hit, ite_eq_left ⟨l, hl, rfl⟩]
    have h₃ : isum (fun y ↦ cav (row p.σ i) N fun f ↦ if Med y then hit t ℓ y f else 0) b ≤
        isum (fun y ↦ if Med y then ν y else 0) b := by
      refine isum_le_isum fun y _ ↦ ?_
      by_cases hy : Med y
      · simp only [hy, ite_true]
        exact cav_hit_le hi p.σ t ℓ y
      · simp only [hy, ite_false]
        exact (cav_eq_zero fun _ _ ↦ rfl).le
    have h₄ := RatIn.of_nonneg (2 * p.lam)
    calc _ ≤ (prob N X' (row p.σ i) + isum (fun y ↦ if Med y then ν y else 0) b) *
          ((2 * p.lam : V) : RatIn V) := by gcongr; exact h₂.trans (by gcongr)
      _ ≤ _ := by rw [add_mul]; gcongr
  have key := h.shrink hX' h.q_mem h2lam le_rfl h2lamb h.q_large hsub hmain
  -- the family
  obtain ⟨W, hW, hW'⟩ : ∃ W ∈ K, ∀ y < b, ¬ν y * u < 1 → ∃ j < p.m * ℓ * u, znth W j = y := by
    refine PredOver.exists_mem (P := fun W ↦ ∀ y < b, ¬ν y * u < 1 → ∃ j < p.m * ℓ * u,
      znth W j = y) (by show_over) ?_
    refine exists_listing (P := fun y ↦ ¬ν y * u < 1) (by show_over) ?_
    have hu0 := RatIn.of_nonneg u
    calc _ ≤ isum (fun y ↦ ν y * u) b := isum_le_isum fun y _ ↦ by
          have := mul_nonneg (hν0 y) hu0
          split_ifs with h
          exacts [this, not_lt.mp h]
      _ = isum ν b * u := isum_mul_right _
      _ ≤ ((p.m * ℓ : V) : RatIn V) * u := by gcongr
      _ = _ := (RatIn.of_mul _ _).symm
  obtain ⟨D, hD, hD'⟩ := PredOver.exists_code (K := K) (b := ⟪b, pw 2 N⟫) (P := fun x ↦
    ν (π₁ x) * (d * pw 2 z : V) < 1 ∧ ∃ l < ℓ, znth (znth t (π₂ x)) l = π₁ x) (by show_over)
      (FunOver.mem (f := fun x ↦ ⟪x, pw 2 N⟫) (by show_over) hb)
  have hDE (y f : V) : ind D ⟪y, f⟫ ≤ hit t ℓ y f := by
    by_cases h₂ : ⟪y, f⟫ ∈ D
    · have h₃ := ((hD' _).mp h₂).2.2
      simp only [pi₁_pair, pi₂_pair] at h₃
      rw [ind_of_mem h₂, hit, ite_eq_left h₃]
    · rw [ind_of_notMem h₂]
      exact hit_nonneg _ _ _ _
  have hF : IsFam K 𝓗 N p.m p.σ X' ⟨H, ℓ, t, W, p.m * ℓ * u, d, D, b⟩ z :=
    { H_mem := hH
      ℓ_mem := hℓ
      t_mem := ht
      W_mem := hW
      w_mem := FunOver.mem (f := fun x ↦ p.m * x * u) (by show_over) hℓ
      D_mem := hD
      b_mem := hb
      z_mem := hzK
      d_mem := hd
      d_nonstandard := hdn
      ℓ_below := hℓb
      w_below := ((h.m_below H hH).mul hℓb).mul hub
      count := fun f _ ↦ (isum_le_isum fun y _ ↦ hDE y f).trans (isum_hit_le t ℓ f b)
      cover := fun f hf l hl ↦ ?_
      small := fun i hi ↦ ?_
      large := fun j _ hjb ↦ mul_le_mul_of_nonneg_right (hjb d hd hdn).le (by simp) }
  · obtain ⟨p', hp', hpp', hnum, hfam⟩ := key.1.add_family hF
    exact ⟨p', hp', hpp'.trans key.2, hnum, by rw [hfam], by rw [hfam], by rw [hfam]⟩
  · -- the elements that are not listed have small probabilities
    obtain ⟨hfN, hfX, hfM⟩ := (h₁ f).mp hf
    by_cases h₂ : ν (znth (znth t f) l) * u < 1
    · refine .inr ⟨hentry f l, (hD' _).mpr ⟨pair_lt_pair (hentry f l) hfN, ?_, l, hl, ?_⟩⟩
      · rw [pi₁_pair]
        exact not_not.mp fun h₃ ↦ hfM l hl ⟨h₂, h₃⟩
      · rw [pi₁_pair, pi₂_pair]
    · exact .inl (hW' _ (hentry f l) h₂)
  · -- the potential
    have hd0 : (0 : RatIn V) < d := by
      have : (0 : V) < d := by simpa using hdn 0
      exact_mod_cast this
    have h₂ (y : V) : cav (row p.σ i) N (fun f ↦ ind D ⟪y, f⟫) ^ 2 * (d * pw 2 z : V) ≤ ν y := by
      have h₃ : 0 ≤ cav (row p.σ i) N fun f ↦ ind D ⟪y, f⟫ :=
        cav_nonneg (by show_over) (by show_over) fun _ _ _ ↦ ind_nonneg _ _
      have h₄ : cav (row p.σ i) N (fun f ↦ ind D ⟪y, f⟫) ≤ ν y :=
        (cav_mono (by show_over) (by show_over) (by show_over) fun f _ _ ↦ hDE y f).trans
          (cav_hit_le hi p.σ t ℓ y)
      have h₅ := RatIn.of_nonneg (d * pw 2 z)
      by_cases h₆ : ν y * (d * pw 2 z : V) < 1
      · calc _ = cav (row p.σ i) N (fun f ↦ ind D ⟪y, f⟫) *
              (cav (row p.σ i) N (fun f ↦ ind D ⟪y, f⟫) * (d * pw 2 z : V)) := by ring
          _ ≤ cav (row p.σ i) N (fun f ↦ ind D ⟪y, f⟫) * (ν y * (d * pw 2 z : V)) := by gcongr
          _ ≤ cav (row p.σ i) N (fun f ↦ ind D ⟪y, f⟫) * 1 := by gcongr
          _ ≤ ν y := by rwa [_root_.mul_one]
      · rw [cav_eq_zero fun f _ ↦ ind_of_notMem fun h ↦ h₆ ?_]
        · simpa using hν0 y
        · have := ((hD' _).mp h).2.1
          rwa [pi₁_pair] at this
    have h₃ : pot₁ N b D (row p.σ i) * (d * pw 2 z : V) ≤ d := by
      rw [pot₁, ← isum_mul_right]
      refine (isum_le_isum fun y _ ↦ h₂ y).trans (hsum.trans (RatIn.of_le.mpr ?_))
      exact ((h.m_below H hH).mul hℓb d hd hdn).le
    change pot₁ N b D (row p.σ i) * tw z ≤ 1
    rw [RatIn.of_mul] at h₃
    refine le_of_mul_le_mul_left ?_ hd0
    calc (d : RatIn V) * (pot₁ N b D (row p.σ i) * tw z) =
          pot₁ N b D (row p.σ i) * (d * ((pw 2 z : V) : RatIn V)) := by rw [tw]; ring
      _ ≤ d := h₃
      _ = d * 1 := (_root_.mul_one _).symm

open Classical in
/-- Lemma 6.6: for every sequence `B ∈ H` we can avoid that its first `d` entries belong to the
small sets, with the exception of the entries of `W`. -/
theorem IsCond.exists_avoid (h : IsCond K 𝓗 c N r p) (hN : N ∈ K) (hle : ∀ H ∈ 𝓗, H ≤ K) {φ : ℕ}
    (hφ : φ < p.num) {B : V} (hB : B ∈ (p.fam φ).H) :
    ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧ ∀ f ∈ p'.X, ∀ l < (p.fam φ).ℓ,
      (∃ i < (p.fam φ).d, znth B i = znth (znth (p.fam φ).t f) l) →
        ∃ j < (p.fam φ).w, znth (p.fam φ).W j = znth (znth (p.fam φ).t f) l := by
  have hF := h.isFam φ hφ
  set F := p.fam φ
  have hHK := hle _ hF.H_mem
  have hlam := h.lam_mem
  have hX := h.X_mem
  have hℓ := hF.ℓ_mem
  have ht := hF.t_mem
  have hW := hF.W_mem
  have hw := hF.w_mem
  have hd := hHK hF.d_mem
  have hBK := hHK hB
  have h2lam : 2 * p.lam ∈ K := FunOver.mem (f := fun x ↦ 2 * x) (by show_over) hlam
  have h2lamb : IsBelowAll 𝓗 (2 * p.lam) := fun H hH ↦ .mul .two (h.lam_below H hH)
  have hpw : pw 2 N ∈ K := FunOver.mem (f := fun x ↦ pw 2 x) (by show_over) hN
  obtain ⟨X', hX', h₁⟩ := PredOver.exists_code (K := K) (b := pw 2 N) (P := fun f ↦ f ∈ p.X ∧
    ∀ l < F.ℓ, (∃ i < F.d, znth B i = znth (znth F.t f) l) →
      ∃ j < F.w, znth F.W j = znth (znth F.t f) l) (by show_over) hpw
  have hsub : ∀ f ∈ X', f ∈ p.X := fun f hf ↦ ((h₁ f).mp hf).2.1
  have hmain : Main N p.m p.q (2 * p.lam) p.σ X' p.G := by
    refine h.main.of_le fun i hi ↦ ?_
    have hS : FunOver ⊤ fun v : Fin 1 → V ↦ row p.σ i (v 0) := by show_over
    let E (y f : V) : RatIn V := if znth B y < F.b then ind F.D ⟪znth B y, f⟫ else 0
    have h₂ := prob_le_add (N := N) (S := row p.σ i) (X := p.X) (X' := X') (b := F.d)
      (E := E) hS (by show_over) (fun y f ↦ by
        simp only [E]; split_ifs; exacts [ind_nonneg _ _, le_rfl]) fun f hf hfX hfX' ↦ by
        have h₃ : ¬∀ l < F.ℓ, (∃ i < F.d, znth B i = znth (znth F.t f) l) →
          ∃ j < F.w, znth F.W j = znth (znth F.t f) l := fun h ↦ hfX' ((h₁ f).mpr ⟨hf, hfX, h⟩)
        push Not at h₃
        obtain ⟨l, hl, ⟨i', hi', h₄⟩, h₅⟩ := h₃
        rcases hF.cover f hfX l hl with ⟨j, hj, h₆⟩ | ⟨h₆, h₇⟩
        · exact absurd h₆ (h₅ j hj)
        · refine ⟨i', hi', ?_⟩
          simp only [E, h₄, h₆, ite_true]
          rw [ind_of_mem h₇]
    -- the probability of one entry of `B`
    set κ : V := 2 * p.lam * (F.d + 1) with hκ
    have hκ0 : (0 : RatIn V) ≤ κ := RatIn.of_nonneg κ
    have hκz : (κ : RatIn V) ^ 2 ≤ tw (p.z φ) := by
      have h₃ : κ + κ ≤ p.z φ := by
        have := hF.large (2 * (2 * p.lam)) (FunOver.mem (f := fun x ↦ 2 * (2 * x)) (by show_over)
          hlam) (.mul .two (h2lamb _ hF.H_mem))
        calc κ + κ = 2 * (2 * p.lam) * (F.d + 1) := by rw [hκ]; ring
          _ ≤ _ := this
      calc (κ : RatIn V) ^ 2 = κ * κ := sq _
        _ ≤ tw κ * tw κ := mul_le_mul (lt_tw κ).le (lt_tw κ).le hκ0 (tw_pos κ).le
        _ = tw (κ + κ) := (tw_add κ κ).symm
        _ ≤ _ := tw_mono h₃
    have h₃ (y : V) : cav (row p.σ i) N (E y) * κ ≤ 1 := by
      have h₄ : 0 ≤ cav (row p.σ i) N (E y) := cav_nonneg hS (by show_over) fun f _ _ ↦ by
        simp only [E]; split_ifs; exacts [ind_nonneg _ _, le_rfl]
      have h₅ : cav (row p.σ i) N (E y) ^ 2 ≤ pot₁ N F.b F.D (row p.σ i) := by
        by_cases hy : znth B y < F.b
        · simp only [E, hy, ite_true]
          exact le_isum (F := fun y ↦ cav (row p.σ i) N (fun f ↦ ind F.D ⟪y, f⟫) ^ 2)
            (fun _ _ ↦ sq_nonneg _) hy
        · simp only [E, hy, ite_false]
          rw [cav_eq_zero fun _ _ ↦ rfl, zero_pow two_ne_zero]
          exact pot₁_nonneg _ _ _ hS
      refine (sq_le_one_iff₀ (mul_nonneg h₄ hκ0)).mp ?_
      calc _ = cav (row p.σ i) N (E y) ^ 2 * (κ : RatIn V) ^ 2 := by ring
        _ ≤ pot₁ N F.b F.D (row p.σ i) * tw (p.z φ) := by
            gcongr
            exact pot₁_nonneg _ _ _ hS
        _ ≤ 1 := hF.small i hi
    -- the sum over all entries
    have h₄ : isum (fun y ↦ cav (row p.σ i) N (E y)) F.d * ((2 * p.lam : V) : RatIn V) ≤ 1 := by
      have h₅ : isum (fun y ↦ cav (row p.σ i) N (E y)) F.d * κ ≤ F.d := by
        rw [← isum_mul_right _ (by show_over)]
        refine (isum_le_isum (fun y _ ↦ h₃ y) (by show_over) (.const _)).trans ?_
        rw [isum_const, _root_.mul_one]
      have h₆ := RatIn.of_nonneg F.d
      rw [hκ, RatIn.of_mul, RatIn.of_add, RatIn.of_one, ← mul_assoc] at h₅
      refine le_of_mul_le_mul_right (h₅.trans ?_) (by linarith : (0 : RatIn V) < F.d + 1)
      linarith
    have h₅ := RatIn.of_nonneg (2 * p.lam)
    calc _ ≤ (prob N X' (row p.σ i) + isum (fun y ↦ cav (row p.σ i) N (E y)) F.d) *
          ((2 * p.lam : V) : RatIn V) := by gcongr
      _ ≤ _ := by rw [add_mul]; gcongr
  have key := h.shrink hX' h.q_mem h2lam le_rfl h2lamb h.q_large hsub hmain
  exact ⟨_, key.1, key.2, fun f hf ↦ ((h₁ f).mp hf).2.2⟩

end P0027
