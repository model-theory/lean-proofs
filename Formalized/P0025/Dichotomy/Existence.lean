module

public import Formalized.P0025.Dichotomy.Table
import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# P0025: tables of every length exist in `ℕ`

We define the truth of the relations with the numbers `e = 0, 1, …` (see
`Formalized.P0025.Dichotomy.Table`) in `ℕ`, by recursion on `e` (`P0025.F`), and choose levels that
grow so fast that the least witnesses for all arguments up to one level are below the next level.
Gödel's `β`-function gives numbers `a`, `b` that code the finite part of the array which is needed
(`P0025.exists_tab`).
-/

@[expose] public section

namespace P0025

/-! ### The truth in `ℕ` -/

/-- The first member of the pair with the number `p`. -/
def prL (p : ℕ) : ℕ := p - p.sqrt * p.sqrt

/-- The second member of the pair with the number `p`. -/
def prR (p : ℕ) : ℕ := p.sqrt - prL p

theorem sqrt_pr (x y : ℕ) : (pr x y).sqrt = x + y :=
  Nat.sqrt_add_eq (x + y) (by omega)

theorem prL_pr (x y : ℕ) : prL (pr x y) = x := by
  rw [prL, sqrt_pr, pr, Nat.add_sub_cancel_left]

theorem prR_pr (x y : ℕ) : prR (pr x y) = y := by
  rw [prR, prL_pr, sqrt_pr, Nat.add_sub_cancel_left]

theorem prL_le (p : ℕ) : prL p ≤ p := Nat.sub_le _ _

theorem prR_le (p : ℕ) : prR p ≤ p := (Nat.sub_le _ _).trans p.sqrt_le_self

/-- The condition on the witnesses for the operation with the number `k`. -/
def opR (k : ℕ) (P Q : ℕ → ℕ → Prop) (y c z₁ z₂ : ℕ) : Prop :=
  match k with
  | 0 => P z₁ c ∧ y = z₁ + 1
  | 1 => P z₁ c ∧ Q z₂ c ∧ y = z₁ + z₂
  | 2 => P z₁ c ∧ Q z₂ c ∧ y = z₁ * z₂
  | 3 => P z₁ c ∧ Q z₁ c
  | 4 => P z₁ c ∧ Q z₂ c ∧ z₁ < z₂
  | 5 => c = pr y z₁
  | 6 => c = pr z₁ z₂ ∧ P y z₂
  | 7 => P 0 (pr z₁ c) ∧ ¬ Q 0 (pr z₁ c)
  | _ => False

/-- The relation with the number `e`. -/
def F : ℕ → ℕ → ℕ → Prop
  | 0 => fun _ _ => False
  | e + 1 => fun y c => ∃ z₁ z₂, opR (e % 8) (F (prL (e / 8))) (F (prR (e / 8))) y c z₁ z₂
termination_by e => e
decreasing_by
  · have := prL_le (e / 8); omega
  · have := prR_le (e / 8); omega

theorem F_code (e₁ e₂ : ℕ) {k : ℕ} (hk : k < 8) (y c : ℕ) :
    F (8 * pr e₁ e₂ + (k + 1)) y c ↔ ∃ z₁ z₂, opR k (F e₁) (F e₂) y c z₁ z₂ := by
  rw [← add_assoc, F, show (8 * pr e₁ e₂ + k) / 8 = pr e₁ e₂ by omega,
    show (8 * pr e₁ e₂ + k) % 8 = k by omega, prL_pr, prR_pr]

open Classical in
/-- Witnesses for the relation with the number `e`; the first one is as small as possible. -/
theorem exists_wit : ∃ w₁ w₂ : ℕ → ℕ → ℕ → ℕ, ∀ e₁ e₂ k y c : ℕ, k < 8 →
    F (8 * pr e₁ e₂ + (k + 1)) y c →
      opR k (F e₁) (F e₂) y c (w₁ (8 * pr e₁ e₂ + (k + 1)) y c) (w₂ (8 * pr e₁ e₂ + (k + 1)) y c) ∧
        ∀ z < w₁ (8 * pr e₁ e₂ + (k + 1)) y c, ∀ z₂, ¬ opR k (F e₁) (F e₂) y c z z₂ := by
  have key : ∀ e y c : ℕ, ∃ z₁ z₂ : ℕ, ∀ e₁ e₂ k : ℕ, k < 8 → e = 8 * pr e₁ e₂ + (k + 1) →
      F e y c → opR k (F e₁) (F e₂) y c z₁ z₂ ∧
        ∀ z < z₁, ∀ z₂, ¬ opR k (F e₁) (F e₂) y c z z₂ := by
    intro e y c
    by_cases h : ∃ e₁ e₂ k : ℕ, k < 8 ∧ e = 8 * pr e₁ e₂ + (k + 1) ∧ F e y c
    · obtain ⟨e₁, e₂, k, hk, he, hF⟩ := h
      rw [he, F_code e₁ e₂ hk] at hF
      refine ⟨Nat.find hF, (Nat.find_spec hF).choose, fun e₁' e₂' k' hk' he' _ => ?_⟩
      have h₁ : pr e₁ e₂ = pr e₁' e₂' := by omega
      obtain rfl : k = k' := by omega
      obtain rfl : e₁ = e₁' := by rw [← prL_pr e₁ e₂, h₁, prL_pr]
      obtain rfl : e₂ = e₂' := by rw [← prR_pr e₁ e₂, h₁, prR_pr]
      exact ⟨(Nat.find_spec hF).choose_spec, fun z hz z₂ h => Nat.find_min hF hz ⟨z₂, h⟩⟩
    · exact ⟨0, 0, fun e₁ e₂ k hk he hF => (h ⟨e₁, e₂, k, hk, he, hF⟩).elim⟩
  choose w₁ w₂ hw using key
  exact ⟨w₁, w₂, fun e₁ e₂ k y c hk hF => hw _ y c e₁ e₂ k hk rfl hF⟩

/-! ### The array -/

theorem lk_iff {a b i r : ℕ} : Lk a b i r ↔ r = a % ((i + 1) * b + 1) := by
  constructor
  · rintro ⟨h, q, _, hq⟩
    rw [hq, mul_comm q, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)).symm
  · rintro rfl
    exact ⟨Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _)), a / ((i + 1) * b + 1),
      Nat.div_le_self _ _, (Nat.div_add_mod' _ _).symm⟩

theorem div_nat (l a b : ℕ) : Div l a b :=
  ⟨fun _ _ => ⟨_, Nat.mod_le _ _, lk_iff.2 rfl⟩, fun _ _ _ _ _ _ _ _ =>
    ⟨_, Nat.mod_le _ _, lk_iff.2 rfl⟩⟩

/-- Every finite sequence is coded by two numbers. -/
theorem exists_array (f : ℕ → ℕ) (n : ℕ) : ∃ a b : ℕ, ∀ i < n, ∀ r, Lk a b i r ↔ r = f i := by
  refine ⟨(Nat.unbeta ((List.range n).map f)).unpair.1,
    (Nat.unbeta ((List.range n).map f)).unpair.2, fun i hi r => ?_⟩
  have h : Nat.beta (Nat.unbeta ((List.range n).map f)) i = f i := by
    simpa using Nat.beta_unbeta_coe ((List.range n).map f) ⟨i, by simpa using hi⟩
  rw [lk_iff, ← h]
  rfl

/-! ### The table -/

/-- In `ℕ` there are tables of every length. -/
theorem exists_tab (l : ℕ) : ∃ a b : ℕ, Div l a b ∧ Tab l a b := by
  classical
  obtain ⟨w₁, w₂, hw⟩ := exists_wit
  -- a bound for the witnesses, and the levels
  let B : ℕ → ℕ := fun x => ∑ e ∈ Finset.range (8 * pr x x + 9), ∑ y ∈ Finset.range (x + 1),
    ∑ c ∈ Finset.range (x + 1), (w₁ e y c + w₂ e y c)
  have hB {x e y c : ℕ} (he : e ≤ 8 * pr x x + 8) (hy : y ≤ x) (hc : c ≤ x) :
      w₁ e y c + w₂ e y c ≤ B x :=
    calc w₁ e y c + w₂ e y c
        ≤ ∑ c ∈ Finset.range (x + 1), (w₁ e y c + w₂ e y c) :=
          Finset.single_le_sum (f := fun c => w₁ e y c + w₂ e y c) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ y ∈ Finset.range (x + 1), ∑ c ∈ Finset.range (x + 1), (w₁ e y c + w₂ e y c) :=
          Finset.single_le_sum (f := fun y => ∑ c ∈ Finset.range (x + 1), (w₁ e y c + w₂ e y c))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      _ ≤ B x := Finset.single_le_sum (f := fun e => ∑ y ∈ Finset.range (x + 1),
            ∑ c ∈ Finset.range (x + 1), (w₁ e y c + w₂ e y c))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  let u : ℕ → ℕ := fun i => i.rec l fun _ x => (x + 1) * (x + 1) + B x
  have hu (i : ℕ) : u (i + 1) = (u i + 1) * (u i + 1) + B (u i) := rfl
  have hmono : Monotone u := monotone_nat_of_le_succ fun i => by
    rw [hu]; nlinarith [Nat.zero_le (B (u i))]
  -- the array
  let f : ℕ → ℕ := fun n =>
    if n % 4 = 3 then u (n / 4)
    else if n % 4 = 2 then w₂ (prL (n / 4)) (prL (prR (n / 4))) (prR (prR (n / 4)))
    else if n % 4 = 1 then w₁ (prL (n / 4)) (prL (prR (n / 4))) (prR (prR (n / 4)))
    else if F (prL (n / 4)) (prL (prR (n / 4))) (prR (prR (n / 4))) then 1 else 0
  have hf3 (i : ℕ) : f (4 * i + 3) = u i := by
    simp [f, show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega]
  have hf2' (j : ℕ) : f (4 * j + 2) = w₂ (prL j) (prL (prR j)) (prR (prR j)) := by
    simp [f, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega]
  have hf1' (j : ℕ) : f (4 * j + 1) = w₁ (prL j) (prL (prR j)) (prR (prR j)) := by
    simp [f, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega]
  have hf0' (j : ℕ) : f (4 * j) = 1 ↔ F (prL j) (prL (prR j)) (prR (prR j)) := by simp [f]
  have hf2 (e y c : ℕ) : f (4 * cell e y c + 2) = w₂ e y c := by
    rw [hf2', cell, prL_pr, prR_pr, prL_pr, prR_pr]
  have hf1 (e y c : ℕ) : f (4 * cell e y c + 1) = w₁ e y c := by
    rw [hf1', cell, prL_pr, prR_pr, prL_pr, prR_pr]
  have hf0 (e y c : ℕ) : f (4 * cell e y c) = 1 ↔ F e y c := by
    rw [hf0', cell, prL_pr, prR_pr, prL_pr, prR_pr]
  let X := u l
  obtain ⟨a, b, hab⟩ := exists_array f (4 * cell (8 * pr X X + 8) X (pr X X) + 4 * l + 8)
  have hpr {x y x' y' : ℕ} (h : x ≤ x') (h' : y ≤ y') : pr x y ≤ pr x' y' := by
    unfold pr; gcongr
  have hcell {e y c : ℕ} (he : e ≤ 8 * pr X X + 8) (hy : y ≤ X) (hc : c ≤ pr X X) :
      cell e y c ≤ cell (8 * pr X X + 8) X (pr X X) := hpr he (hpr hy hc)
  have hT {e y c : ℕ} (he : e ≤ 8 * pr X X + 8) (hy : y ≤ X) (hc : c ≤ pr X X) :
      Tr a b e y c ↔ F e y c := by
    rw [Tr, hab _ (by have := hcell he hy hc; omega), ← hf0, eq_comm]
  have hU {e y c : ℕ} (he : e ≤ 8 * pr X X + 8) (hy : y ≤ X) (hc : c ≤ pr X X) :
      TrU a b e y c ↔ F e y c := by
    have hi : ∀ r, Lk a b (4 * cell e y c) r ↔ r = f (4 * cell e y c) :=
      hab _ (by have := hcell he hy hc; omega)
    rw [← hf0, TrU]
    refine ⟨fun h => ?_, fun h r _ hr => ((hi r).1 hr).trans h⟩
    have h' := (hi _).2 rfl
    exact h _ (h'.2.elim fun q hq => hq.2 ▸ Nat.le_add_left _ _) h'
  refine ⟨a, b, div_nat l a b, ?_, ?_⟩
  · intro r _ hr
    rw [show (3 : ℕ) = 4 * 0 + 3 from rfl, hab _ (by omega), hf3] at hr
    exact hr.ge
  · intro i _ hi x _ x' _ hx hx'
    rw [hab _ (by omega), hf3] at hx
    rw [hab _ (by omega), hf3] at hx'
    subst hx hx'
    refine ⟨(hu i).ge.trans' (Nat.le_add_right _ _), fun e₁ he₁ e₂ he₂ y hy c hc => ?_⟩
    have hiX : u i ≤ X := hmono hi.le
    have hiX' : u (i + 1) ≤ X := hmono hi
    have hXX : X ≤ pr X X := by unfold pr; omega
    have h1 : e₁ ≤ 8 * pr X X + 8 := by omega
    have h2 : e₂ ≤ 8 * pr X X + 8 := by omega
    have hcode {k : ℕ} (hk : k < 8) : 8 * pr e₁ e₂ + (k + 1) ≤ 8 * pr (u i) (u i) + 8 := by
      have := hpr he₁ he₂; omega
    have hcode' {k : ℕ} (hk : k < 8) : 8 * pr e₁ e₂ + (k + 1) ≤ 8 * pr X X + 8 :=
      (hcode hk).trans (by have := hpr hiX hiX; omega)
    have hcX : c ≤ X := hc.trans hiX
    -- the rule for one operation
    have rule {k : ℕ} (hk : k < 8) {HU HE : ℕ → ℕ → Prop}
        (h₁ : ∀ z₁ z₂, z₁ ≤ X → z₂ ≤ X → opR k (F e₁) (F e₂) y c z₁ z₂ →
          (∀ z < z₁, ∀ z₂, ¬ opR k (F e₁) (F e₂) y c z z₂) → HU z₁ z₂)
        (h₂ : ∀ z₁ z₂, z₁ ≤ X → z₂ ≤ X → HE z₁ z₂ → opR k (F e₁) (F e₂) y c z₁ z₂) :
        Rule a b (u (i + 1)) e₁ e₂ y c (k + 1) HU HE := by
      have hy' := hy.trans hiX
      constructor
      · intro hTr z₁ _ z₂ _ hz₁ hz₂
        have hc₁ := hcell (hcode' hk) hy' (hcX.trans hXX)
        rw [hab _ (by omega), hf1] at hz₁
        rw [hab _ (by omega), hf2] at hz₂
        subst hz₁ hz₂
        have hFc := (hT (hcode' hk) hy' (hcX.trans hXX)).1 hTr
        have hb := (hB (hcode hk) hy hc).trans ((Nat.le_add_left _ _).trans (hu i).ge)
        obtain ⟨h₃, h₄⟩ := hw e₁ e₂ k y c hk hFc
        have hw₁ := (Nat.le_add_right _ _).trans hb
        have hw₂ := (Nat.le_add_left _ _).trans hb
        exact ⟨hw₁, hw₂, h₁ _ _ (hw₁.trans hiX') (hw₂.trans hiX') h₃ h₄⟩
      · intro z₁ hz₁ z₂ hz₂ hH
        exact (hU (hcode' hk) hy' (hcX.trans hXX)).2 ((F_code e₁ e₂ hk y c).2
          ⟨z₁, z₂, h₂ z₁ z₂ (hz₁.trans hiX') (hz₂.trans hiX') hH⟩)
    have hc' := hcX.trans hXX
    refine ⟨rule (k := 0) (by norm_num) ?_ ?_, rule (k := 1) (by norm_num) ?_ ?_,
      rule (k := 2) (by norm_num) ?_ ?_, rule (k := 3) (by norm_num) ?_ ?_,
      rule (k := 4) (by norm_num) ?_ ?_, rule (k := 5) (by norm_num) ?_ ?_,
      rule (k := 6) (by norm_num) ?_ ?_, rule (k := 7) (by norm_num) ?_ ?_⟩
    · exact fun z₁ z₂ hz₁ hz₂ h _ => ⟨(hU h1 hz₁ hc').2 h.1, h.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h => ⟨(hT h1 hz₁ hc').1 h.1, h.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h _ => ⟨(hU h1 hz₁ hc').2 h.1, (hU h2 hz₂ hc').2 h.2.1, h.2.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h => ⟨(hT h1 hz₁ hc').1 h.1, (hT h2 hz₂ hc').1 h.2.1, h.2.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h _ => ⟨(hU h1 hz₁ hc').2 h.1, (hU h2 hz₂ hc').2 h.2.1, h.2.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h => ⟨(hT h1 hz₁ hc').1 h.1, (hT h2 hz₂ hc').1 h.2.1, h.2.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h _ => ⟨(hU h1 hz₁ hc').2 h.1, (hU h2 hz₁ hc').2 h.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h => ⟨(hT h1 hz₁ hc').1 h.1, (hT h2 hz₁ hc').1 h.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h _ => ⟨(hU h1 hz₁ hc').2 h.1, (hU h2 hz₂ hc').2 h.2.1, h.2.2⟩
    · exact fun z₁ z₂ hz₁ hz₂ h => ⟨(hT h1 hz₁ hc').1 h.1, (hT h2 hz₂ hc').1 h.2.1, h.2.2⟩
    · exact fun z₁ z₂ _ _ h _ => h
    · exact fun z₁ z₂ _ _ h => h
    · exact fun z₁ z₂ _ hz₂ h _ => ⟨h.1, (hU h1 (hy.trans hiX) (hz₂.trans hXX)).2 h.2⟩
    · exact fun z₁ z₂ _ hz₂ h => ⟨h.1, (hT h1 (hy.trans hiX) (hz₂.trans hXX)).1 h.2⟩
    · refine fun z₁ z₂ hz₁ _ h hmin => ⟨⟨(hU h1 (Nat.zero_le _) (hpr hz₁ hcX)).2 h.1,
        fun h' => h.2 ((hT h2 (Nat.zero_le _) (hpr hz₁ hcX)).1 h')⟩, fun z hz hz' hz'' => ?_⟩
      have hzX := hpr (hz.trans hz₁) hcX
      by_contra hn
      exact hmin z hz' 0 ⟨(hT h1 (Nat.zero_le _) hzX).1 hz'',
        fun h' => hn ((hU h2 (Nat.zero_le _) hzX).2 h')⟩
    · exact fun z₁ z₂ hz₁ _ h => ⟨(hT h1 (Nat.zero_le _) (hpr hz₁ hcX)).1 h.1,
        fun h' => h.2 ((hU h2 (Nat.zero_le _) (hpr hz₁ hcX)).2 h')⟩

end P0025
