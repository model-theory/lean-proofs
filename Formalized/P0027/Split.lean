module

public import Formalized.P0027.Condition

/-!
# P0027: splitting one more row

This file contains Lemma 6.4 (a) of the paper: for every condition there is a stronger one in which
one more row has been split. This is an application of the statement `P0027.RowStatement`, which we
have proved for natural numbers. By overspill it is also true for numbers that are smaller than all
nonstandard elements of a submodel (`P0027.exists_rowBound`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {𝓗 : Set (Submodel V)}
  {c N : V} {r : Set ℕ} {p : Cond V}

/-- The bound for the splitting of a row, for numbers below `𝓗`. -/
theorem exists_rowBound (hne : 𝓗.Nonempty) {l m lam Φ : V} (hlK : l ∈ K) (hmK : m ∈ K)
    (hlamK : lam ∈ K) (hΦK : Φ ∈ K) (hl : IsBelowAll 𝓗 l) (hm : IsBelowAll 𝓗 m)
    (hlam : IsBelowAll 𝓗 lam) (hΦ : IsBelowAll 𝓗 Φ) :
    ∃ R ∈ K, IsBelowAll 𝓗 R ∧ RowStatement l m lam Φ R := by
  have hu (H : Submodel V) (hH : H ∈ 𝓗) : IsBelow H ⟪l, ⟪m, ⟪lam, Φ⟫⟫⟫ :=
    (hl H hH).pair ((hm H hH).pair ((hlam H hH).pair (hΦ H hH)))
  have key (H : Submodel V) (hH : H ∈ 𝓗) (Q : V → Prop)
      (hQ : PredOver H fun v : Fin 1 → V ↦ Q (v 0)) (h : ∀ n : ℕ, Q n) :
      ∃ R, Q R ∧ RowStatement l m lam Φ R := by
    have := (hu H hH).forall (P := fun u ↦ ∃ R, Q R ∧ RowStatement (π₁ u) (π₁ (π₂ u))
      (π₁ (π₂ (π₂ u))) (π₂ (π₂ (π₂ u))) R)
        (by show_over [RowStatement, IsInput, IsOutput]) fun n ↦ by
          obtain ⟨R, hR⟩ := exists_rowStatement V (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1
            (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1
              (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
          refine ⟨R, h R, ?_⟩
          simpa only [(natCast_unpair _).1, (natCast_unpair _).2] using hR
    simpa using this
  obtain ⟨H₀, hH₀⟩ := hne
  obtain ⟨R₀, -, hR₀⟩ := key H₀ hH₀ (fun _ ↦ True) (.const _) fun _ ↦ trivial
  obtain ⟨R₁, hR₁, hR₁'⟩ := PredOver.exists_min (P := fun R ↦ RowStatement l m lam Φ R)
    (by show_over [RowStatement, IsInput, IsOutput]) ⟨R₀, hR₀⟩
  obtain ⟨R, hRK, hR, hR'⟩ := PredOver.exists_mem (K := K) (P := fun R ↦
    RowStatement l m lam Φ R ∧ ∀ z < R, ¬RowStatement l m lam Φ z)
      (by show_over [RowStatement, IsInput, IsOutput]) ⟨R₁, hR₁, hR₁'⟩
  refine ⟨R, hRK, fun H hH t ht htn ↦ ?_, hR⟩
  obtain ⟨R', hR't, h⟩ := key H hH (fun R ↦ R < t) (by show_over) fun n ↦ htn n
  exact (not_lt.mp fun h' ↦ hR' R' h' h).trans_lt hR't

theorem cav_eq_zero {S : V → V} {F : V → RatIn V} {n : V} (h : ∀ u < pw 2 n, F u = 0) :
    cav S n F = 0 := by
  rw [cav, mass, isum_eq_zero fun u hu ↦ ?_, _root_.zero_div]
  split_ifs
  exacts [h u hu, rfl]

/-- One code for all families of small sets of a condition. -/
theorem IsCond.exists_merge (h : IsCond K 𝓗 c N r p) (hN : N ∈ K) (z' : ℕ → V)
    (hz' : ∀ φ < p.num, z' φ ∈ K) : ∃ D ∈ K, ∃ L ∈ K, ∃ Z ∈ K, ∃ b ∈ K, ∀ φ < p.num,
      znth L (φ : V) = (p.fam φ).ℓ ∧ znth Z (φ : V) = z' φ ∧
      (∀ S : V → V, (FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0)) →
        pot N b D φ S = pot₁ N (p.fam φ).b (p.fam φ).D S) ∧
      ∀ f < pw 2 N, isum (fun y ↦ ind D ⟪⟪(φ : V), y⟫, f⟫) b =
        isum (fun y ↦ ind (p.fam φ).D ⟪y, f⟫) (p.fam φ).b := by
  obtain ⟨L, hL, hL'⟩ := K.exists_code_nat p.num (fun φ ↦ (p.fam φ).ℓ) fun φ hφ ↦
    (h.isFam φ hφ).ℓ_mem
  obtain ⟨Z, hZ, hZ'⟩ := K.exists_code_nat p.num z' hz'
  obtain ⟨sD, hsD, hsD'⟩ := K.exists_code_nat p.num (fun φ ↦ (p.fam φ).D) fun φ hφ ↦
    (h.isFam φ hφ).D_mem
  obtain ⟨sb, hsb, hsb'⟩ := K.exists_code_nat p.num (fun φ ↦ (p.fam φ).b) fun φ hφ ↦
    (h.isFam φ hφ).b_mem
  obtain ⟨b, hb, hb'⟩ := K.exists_ge_nat p.num (fun φ ↦ (p.fam φ).b) fun φ hφ ↦
    (h.isFam φ hφ).b_mem
  have hnum := K.natCast_mem p.num
  obtain ⟨D, hD, hD'⟩ := PredOver.exists_code (K := K) (b := ⟪⟪(p.num : V), b⟫, pw 2 N⟫)
    (P := fun u ↦ π₂ (π₁ u) < znth sb (π₁ (π₁ u)) ∧ ⟪π₂ (π₁ u), π₂ u⟫ ∈ znth sD (π₁ (π₁ u)))
    (by show_over) (FunOver.mem (f := fun x ↦ ⟪⟪(p.num : V), b⟫, pw 2 x⟫) (by show_over) hN)
  refine ⟨D, hD, L, hL, Z, hZ, b, hb, fun φ hφ ↦ ⟨hL' φ hφ, hZ' φ hφ, ?_⟩⟩
  have h₁ (y f : V) (hf : f < pw 2 N) : ind D ⟪⟪(φ : V), y⟫, f⟫ =
      if y < (p.fam φ).b then ind (p.fam φ).D ⟪y, f⟫ else 0 := by
    have h₂ := hD' ⟪⟪(φ : V), y⟫, f⟫
    simp only [pi₁_pair, pi₂_pair, hsb' φ hφ, hsD' φ hφ] at h₂
    by_cases hy : y < (p.fam φ).b
    · rw [ite_eq_left hy]
      have h₃ : ⟪⟪(φ : V), y⟫, f⟫ < ⟪⟪(p.num : V), b⟫, pw 2 N⟫ :=
        pair_lt_pair (pair_lt_pair (by exact_mod_cast hφ) (hy.trans_le (hb' φ hφ))) hf
      simp only [h₃, hy, true_and] at h₂
      by_cases h₄ : ⟪y, f⟫ ∈ (p.fam φ).D
      · rw [ind_of_mem h₄, ind_of_mem (h₂.mpr h₄)]
      · rw [ind_of_notMem h₄, ind_of_notMem fun h ↦ h₄ (h₂.mp h)]
    · rw [ite_eq_right hy, ind_of_notMem fun h ↦ hy (h₂.mp h).2.1]
  refine ⟨fun S hS ↦ ?_, fun f hf ↦ ?_⟩
  · rw [pot, isum_eq_isum_of_le (hb' φ hφ) fun y hy ↦ ?_, pot₁]
    · exact isum_congr fun y hy ↦ by
        rw [cav_congr (fun _ _ ↦ rfl) fun f hf ↦ by rw [h₁ y f hf, ite_eq_left hy]]
    · rw [cav_eq_zero fun f hf ↦ by rw [h₁ y f hf, ite_eq_right (not_lt.mpr hy)]]
      norm_num
  · rw [isum_eq_isum_of_le (hb' φ hφ) fun y hy ↦ ?_]
    · exact isum_congr fun y hy ↦ by rw [h₁ y f hf, ite_eq_left hy]
    · rw [h₁ y f hf, ite_eq_right (not_lt.mpr hy)]

theorem RowStatement.pos {l m lam Φ R : V} (h : RowStatement l m lam Φ R) : 0 < R := by
  obtain ⟨m', C, -, -, -, -, -, h₁, h₂, -⟩ :=
    h 0 0 1 0 0 0 0 0 0 0 0 (by simp) (by simp) (.inl rfl) (by simp [IsInput])
  exact h₂.trans_le h₁

theorem pot₁_nonneg (N b D : V) {S : V → V} (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0)) :
    0 ≤ pot₁ N b D S := isum_nonneg fun _ _ ↦ sq_nonneg _

theorem target_eq (r : Set ℕ) (n : ℕ) :
    (target r n : V) = 1 ∨ (target r n : V) = 2 := by rw [target]; split_ifs <;> simp

/-- Lemma 6.4 (a): one more row can be split. -/
theorem IsCond.exists_split (h : IsCond K 𝓗 c N r p) (hne : 𝓗.Nonempty) (hN : N ∈ K) :
    ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧ p'.rows = p.rows + 1 := by
  classical
  have hm := h.m_mem
  have hq := h.q_mem
  have hlam := h.lam_mem
  have hσ := h.σ_mem
  have hX := h.X_mem
  have hG := h.G_mem
  have hn := K.natCast_mem p.rows
  have hnum := K.natCast_mem p.num
  set ε : V := target r p.rows with hεdef
  have hε : ε = 1 ∨ ε = 2 := target_eq r p.rows
  have hεK : ε ∈ K := by
    rcases hε with h | h <;> rw [h]
    exacts [K.one_mem, by simpa using K.natCast_mem 2]
  -- the positions in the new row
  obtain ⟨A, hA, hA'⟩ := PredOver.exists_code (K := K) (b := N) (P := fun x ↦ π₂ x = (p.rows : V))
    (by show_over) hN
  -- the bound
  have h2lam : 2 * p.lam ∈ K := FunOver.mem (f := fun x ↦ 2 * x) (by show_over) hlam
  obtain ⟨R, hR, hRb, hstat⟩ := exists_rowBound hne hq hm h2lam hnum h.q_below h.m_below
    (fun H hH ↦ .mul .two (h.lam_below H hH)) fun H _ ↦ .natCast p.num
  -- the exponents
  have hz' (φ : ℕ) (hφ : φ < p.num) : p.z φ / R - ((p.fam φ).ℓ + 1) ∈ K := by
    have h₁ := (h.isFam φ hφ).ℓ_mem
    exact FunOver.mem (f := fun x ↦ x / R - ((p.fam φ).ℓ + 1)) (by show_over) (h.isFam φ hφ).z_mem
  obtain ⟨D, hD, L, hL, Z, hZ, b, hb, hmerge⟩ := h.exists_merge hN _ hz'
  have hRpos : 0 < R := hstat.pos
  have hRz (φ : ℕ) (hφ : φ < p.num) (j : V) (hj : j ∈ K) (hjb : IsBelow (p.fam φ).H j) :
      j * ((p.fam φ).d + 1) + ((p.fam φ).ℓ + 1) ≤ p.z φ / R := by
    have hF := h.isFam φ hφ
    have hℓ := hF.ℓ_mem
    have h₁ := hF.large (R * (j + (p.fam φ).ℓ + 1))
      (FunOver.mem (f := fun j ↦ R * (j + (p.fam φ).ℓ + 1)) (by show_over) hj)
        ((hRb _ hF.H_mem).mul ((hjb.add hF.ℓ_below).add .one))
    calc j * ((p.fam φ).d + 1) + ((p.fam φ).ℓ + 1) ≤
          j * ((p.fam φ).d + 1) + ((p.fam φ).ℓ + 1) * ((p.fam φ).d + 1) := by
            gcongr; exact le_mul_of_one_le_right (by simp) (by simp)
      _ = R * ((j + (p.fam φ).ℓ + 1) * ((p.fam φ).d + 1)) / R := by
            rw [div_mul_right _ hRpos]; ring
      _ ≤ _ := div_monotone (by rwa [← mul_assoc]) _
  have hin : IsInput N p.σ p.m D L Z b p.num R := by
    refine ⟨h.state_le, fun φ hφ f hf ↦ ?_, fun φ hφ i hi ↦ ?_⟩
    all_goals
      obtain ⟨φ, rfl⟩ := eq_nat_of_lt_nat hφ
      have hφ' : φ < p.num := by exact_mod_cast hφ
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hmerge φ hφ'
      have hF := h.isFam φ hφ'
    · rw [e₄ f hf, e₁]
      exact hF.count f hf
    · rw [e₃ _ (by show_over), e₁, e₂]
      refine le_trans (mul_le_mul_of_nonneg_left (tw_mono ?_) (pot₁_nonneg _ _ _ (by show_over)))
        (hF.small i hi)
      have h₁ := hRz φ hφ' 0 K.zero_mem .zero
      rw [zero_mul, zero_add] at h₁
      rw [add_assoc, sub_add_self_of_le h₁]
      exact mul_div_le _ _
  -- the new states and the new colours
  obtain ⟨v, hvK, hv₁, hv₂, hv₃, hv₄, hv₅, hv₆⟩ : ∃ v : Fin 6 → V, (∀ i, v i ∈ K) ∧
      v 0 ≤ R ∧ v 1 ≤ R ∧ 0 < v 1 ∧
      IsOutput N A p.X D Z b p.num (2 * p.lam) p.σ p.m (v 2) (v 3) (v 0) ∧
      (∀ x < N, znth (v 4) x < v 1) ∧ ∀ i < p.m, ∀ Δ, ∃ k < v 0, znth (v 3) k = i ∧
        ∀ x < N, x ∈ A → (¬∃ t < R, znth (v 5) t = x) →
          (∃ t < p.q, znth Δ t = znth (v 4) x) → row p.σ i x ≠ 3 - ε → row (v 2) k x = ε := by
    obtain ⟨m', C, σ', β, g, η, ho⟩ :=
      hstat N A ε p.σ p.X D L Z b p.m p.num le_rfl le_rfl hε hin
    exact PredOver.exists_mem_tuple (by show_over [IsOutput]) ⟨![m', C, σ', β, g, η], ho⟩
  have hv0 := hvK 0
  have hv1 := hvK 1
  have hv4 := hvK 4
  have hv5 := hvK 5
  obtain ⟨G', hG'K, hG'⟩ := FunOver.exists_code (K := K) (f := fun x ↦ if x ∈ A then
    (if ∃ t < R, znth (v 5) t = x then 0 else ⟪ε, znth (v 4) x⟫ + 1) else znth p.G x)
      (by show_over) hN
  have hxA {x : V} {n : ℕ} (hx : π₂ x = n) (hn : n ≠ p.rows) : x ∉ A := fun h ↦ hn (by
    exact_mod_cast hx.symm.trans ((hA' x).mp h).2)
  refine ⟨{ p with
    rows := p.rows + 1
    m := v 0
    lam := 2 * p.lam
    σ := v 2
    G := G'
    z := fun φ ↦ p.z φ / R - ((p.fam φ).ℓ + 1) }, ?_, ?_, rfl⟩
  · refine
      { m_mem := hvK 0
        q_mem := hq
        lam_mem := h2lam
        σ_mem := hvK 2
        X_mem := hX
        G_mem := hG'K
        m_below := fun H hH ↦ (hRb H hH).of_le hv₁
        q_below := h.q_below
        lam_below := fun H hH ↦ .mul .two (h.lam_below H hH)
        q_large := h.q_large
        lt_of_mem := h.lt_of_mem
        state_le := fun k hk x hx ↦ ((hv₄.1 k hk).2 x hx).1
        state_zero := fun k hk x hx hxr ↦ ?_
        main := fun Δ ↦ ?_
        row_good := fun n hn ↦ ?_
        isFam := fun φ hφ ↦ ?_ }
    · -- the states prescribe nothing in the other rows
      have hx' : x ∉ A := fun h ↦ by
        rw [((hA' x).mp h).2] at hxr
        push_cast at hxr
        exact absurd hxr (by simp)
      rw [((hv₄.1 k hk).2 x hx).2.2 hx']
      exact h.state_zero _ (hv₄.1 k hk).1 x hx (le_trans (by push_cast; simp) hxr)
    · -- a state for the given colours
      obtain ⟨Δ', hΔ'⟩ := exists_code_top (f := fun t ↦ π₂ (znth Δ t)) (by show_over) p.q
      obtain ⟨i, hi, h₁, h₂⟩ := h.main Δ
      obtain ⟨k, hk, hki, h₃⟩ := hv₆ i hi Δ'
      refine ⟨k, hk, fun t ht x hx hxt ↦ ?_, ?_⟩
      · rw [hG' x hx] at hxt
        by_cases hx' : x ∈ A
        · rw [ite_eq_left hx'] at hxt
          split_ifs at hxt with he
          · simp at hxt
          · have h₄ : ⟪ε, znth (v 4) x⟫ = znth Δ t := add_right_cancel hxt
            rw [← h₄, pi₁_pair]
            refine h₃ x hx hx' he ⟨t, ht, by rw [hΔ' t ht, ← h₄, pi₂_pair]⟩ ?_
            rw [h.state_zero i hi x hx (le_of_eq ((hA' x).mp hx').2.symm)]
            rcases (three_sub hε).1 with h₅ | h₅ <;> rw [h₅] <;> simp
        · rw [ite_eq_right hx'] at hxt
          rw [((hv₄.1 k hk).2 x hx).2.2 hx', hki]
          exact h₁ t ht x hx hxt
      · have h₄ := hv₄.2.1 k hk
        rw [hki] at h₄
        push_cast at h₄ ⊢
        linarith
    · -- the colours of the rows
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · obtain ⟨C, hC, hCb, η, hη, hgood⟩ := h.row_good n hn
        refine ⟨C, hC, hCb, η, hη, fun x hx hxn ↦ ?_⟩
        rw [hG' x hx, ite_eq_right (hxA hxn hn.ne)]
        exact hgood x hx hxn
      · refine ⟨⟪2, v 1⟫ + 1 + R, FunOver.mem (f := fun x ↦ ⟪2, x⟫ + 1 + R) (by show_over) hv1,
          fun H hH ↦ ((IsBelow.two.pair ((hRb H hH).of_le hv₂)).add .one).add (hRb H hH),
            v 5, hv5, fun x hx hxn ↦ ?_⟩
        rw [hG' x hx, ite_eq_left ((hA' x).mpr ⟨hx, hxn⟩)]
        split_ifs with he
        · obtain ⟨t, ht, htx⟩ := he
          exact ⟨by simp, fun _ ↦ ⟨t, ht.trans_le (by simp), htx⟩, fun h ↦ absurd rfl h⟩
        · have hε2 : ε ≤ 2 := by rcases hε with h | h <;> rw [h]; simp
          refine ⟨le_trans ?_ (le_add_right le_rfl), fun h ↦ by simp at h,
            fun _ ↦ ⟨znth (v 4) x, rfl⟩⟩
          gcongr
          exact (hv₅ x hx).le
    · -- the families of small sets
      have hF := h.isFam φ hφ
      refine { hF with z_mem := hz' φ hφ, small := fun k hk ↦ ?_, large := fun j hj hjb ↦ ?_ }
      · have h₁ := hv₄.2.2 φ (by exact_mod_cast hφ) k hk
        have hv2 := hvK 2
        rwa [(hmerge φ hφ).2.2.1 _ (by show_over), (hmerge φ hφ).2.1] at h₁
      · obtain ⟨e, he⟩ := exists_add_of_le (hRz φ hφ j hj hjb)
        change _ ≤ p.z φ / R - ((p.fam φ).ℓ + 1)
        rw [he, add_right_comm, add_sub_self]
        simp
  · exact ⟨Nat.le_succ _, fun f hf ↦ hf, fun x hx hxr ↦ by
      rw [hG' x hx, ite_eq_right fun h ↦ hxr.ne ((hA' x).mp h).2], le_rfl, fun _ _ ↦ rfl⟩

end P0027
