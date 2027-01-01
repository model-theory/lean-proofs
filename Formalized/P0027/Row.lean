module

public import Formalized.P0027.Level

/-!
# P0027: splitting a row of a table

This file contains the statement that takes the place of Proposition 5.2 of the paper. We have a
list of states, given by the code `σ`, a set `A` of positions, an event `X`, and families of small
events. Then there are a colouring of the positions of `A`, with few colours and a few exceptional
positions without a colour, and a new list of states with the following property. For every old
state and for any `l` colours there is a new state that extends the old one and prescribes a given
value at all positions with these colours, if the old state does not prescribe the opposite value
there. The probability of `X` is hardly smaller, and the small events remain small.

The colouring has `l` levels, and each of them deals with one of the `l` colours
(`P0027.exists_level`). So the statement is proved by induction on `l`
(`P0027.exists_rowStatement`). It is essential that the bound `R` for the number of the new states
and of the colours does not depend on the number `N` of positions.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {k : ℕ}

/-! ### Lists of states, probabilities and families of small events -/

/-- The state with the number `i` in the list with the code `σ`, at the position `x`. -/
noncomputable def row (σ i x : V) : V := znth (znth σ i) x

@[definable_rule]
protected theorem FunOver.row {f g h : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g)
    (hh : FunOver K h) : FunOver K fun v ↦ row (f v) (g v) (h v) := by show_over [row]

open Classical in
/-- The characteristic function of the coded set `X`. -/
noncomputable def ind (X f : V) : RatIn V := if f ∈ X then 1 else 0

@[definable_rule]
protected theorem RatOver.ind {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
    RatOver K fun v ↦ ind (f v) (g v) := by show_over [ind]

theorem ind_nonneg (X f : V) : 0 ≤ ind X f := by rw [ind]; split_ifs <;> norm_num

theorem ind_le_one (X f : V) : ind X f ≤ 1 := by rw [ind]; split_ifs <;> norm_num

/-- The probability of the event `X`, if the values that are prescribed by the state `S` are given
and all other values are random. -/
noncomputable def prob (N X : V) (S : V → V) : RatIn V := cav S N (ind X)

/-- The set `D` codes families of events: the event with the number `y` in the family with the
number `φ` consists of all `f` with `⟪⟪φ, y⟫, f⟫ ∈ D`. This is the sum of the squares of the
probabilities of all events in one family. -/
noncomputable def pot (N b D φ : V) (S : V → V) : RatIn V :=
  isum (fun y ↦ cav S N (fun f ↦ ind D ⟪⟪φ, y⟫, f⟫) ^ 2) b

@[definable_rule]
protected theorem RatOver.prob {S : V → (Fin k → V) → V} {N X : (Fin k → V) → V}
    (hN : FunOver K N) (hX : FunOver K X)
    (hS : FunOver K fun w : Fin (k + 1) → V ↦ S (w 0) (w ∘ Fin.succ)) :
    RatOver K fun v ↦ prob (N v) (X v) (fun x ↦ S x v) := by
  have hX' : FunOver K fun w : Fin (k + 1) → V ↦ X (w ∘ Fin.succ) :=
    hX.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
  show_over [prob]

@[definable_rule]
protected theorem RatOver.pot {S : V → (Fin k → V) → V} {N b D φ : (Fin k → V) → V}
    (hN : FunOver K N) (hb : FunOver K b) (hD : FunOver K D) (hφ : FunOver K φ)
    (hS : FunOver K fun w : Fin (k + 1) → V ↦ S (w 0) (w ∘ Fin.succ)) :
    RatOver K fun v ↦ pot (N v) (b v) (D v) (φ v) (fun x ↦ S x v) := by
  have hN' : FunOver K fun w : Fin (k + 1) → V ↦ N (w ∘ Fin.succ) :=
    hN.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
  have hD' : FunOver K fun w : Fin (k + 2) → V ↦ D ((w ∘ Fin.succ) ∘ Fin.succ) :=
    hD.comp (F := fun w : Fin (k + 2) → V ↦ (w ∘ Fin.succ) ∘ Fin.succ) fun j ↦ .proj j.succ.succ
  have hφ' : FunOver K fun w : Fin (k + 2) → V ↦ φ ((w ∘ Fin.succ) ∘ Fin.succ) :=
    hφ.comp (F := fun w : Fin (k + 2) → V ↦ (w ∘ Fin.succ) ∘ Fin.succ) fun j ↦ .proj j.succ.succ
  show_over [pot, hS.curry]

theorem pot_nonneg (N b D φ : V) {S : V → V} (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0)) :
    0 ≤ pot N b D φ S := isum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every definable list of states has a code. -/
theorem exists_row {f : V → V → V} (hf : FunOver ⊤ fun v : Fin 2 → V ↦ f (v 0) (v 1)) (m n : V) :
    ∃ σ, ∀ i < m, ∀ x < n, row σ i x = f i x := by
  obtain ⟨σ, -, h⟩ := hf.exists_code₂ (m := m) (n := n) (by simp) (by simp)
  exact ⟨σ, h⟩

/-! ### The change of the states on one level -/

theorem three_sub {ε : V} (hε : ε = 1 ∨ ε = 2) : (3 - ε = 1 ∨ 3 - ε = 2) ∧ 3 - ε ≠ ε ∧
    zeta ε + zeta (3 - ε) = 0 ∧ zeta ε ^ 2 = 1 ∧ zeta (3 - ε) ^ 2 = 1 := by
  have h₁ : (3 : V) - 1 = 2 := by
    rw [← two_add_one_eq_three, add_sub_self]
  have h₂ : (3 : V) - 2 = 1 := by
    rw [← two_add_one_eq_three, add_sub_self']
  have h₃ : (2 : V) ≠ 1 := by simp
  rcases hε with rfl | rfl
  · rw [h₁]
    refine ⟨.inr rfl, h₃, ?_⟩
    simp [zeta]
  · rw [h₂]
    refine ⟨.inl rfl, h₃.symm, ?_⟩
    simp [zeta]

theorem state_cases {s : V} (h : s ≤ 2) : s = 0 ∨ s = 1 ∨ s = 2 := by
  rcases h.lt_or_eq with h | h
  · exact (le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp h)).imp_right .inl
  · exact .inr (.inr h)

theorem eq_zero_or_eq_of_ne {s ε : V} (hs : s ≤ 2) (hε : ε = 1 ∨ ε = 2) (h : s ≠ 3 - ε) :
    s = 0 ∨ s = ε := by
  obtain ⟨h₁, h₂, -⟩ := three_sub hε
  rcases state_cases hs with rfl | rfl | rfl <;> rcases hε with rfl | rfl <;> simp_all

theorem zeta_zero : zeta (0 : V) = 0 := by simp [zeta]

open Classical in
/-- The change of the state `S` if the state `ε` is prescribed at the positions of colour `p` and
the opposite state at the positions of colour `p'`. The change is made only at positions with the
property `act`. -/
noncomputable def twoMove (S : V → V) (act : V → Prop) (ε p p' x γ : V) : V :=
  if S x = 0 ∧ act x then if γ = p then ε else if γ = p' then 3 - ε else 0 else S x

theorem moves_twoMove {S : V → V} {act : V → Prop} {ε p p' C N : V}
    (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0)) (hact : PredOver ⊤ fun v : Fin 1 → V ↦ act (v 0))
    (hS2 : ∀ x < N, S x ≤ 2) (hC : 6 ≤ C) (hε : ε = 1 ∨ ε = 2)
    (hp : ∀ x, act x → p < C ∧ p' < C ∧ p ≠ p') :
    Moves S (twoMove S act ε p p') C N (2 / C) := by
  classical
  have hC0 : 0 < C := lt_of_lt_of_le (by simp) hC
  have hC' : (0 : RatIn V) < C := by exact_mod_cast hC0
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := three_sub hε
  -- the sum of a function of the new state over all colours
  have key {f : V → RatIn V} (hf : RatOver ⊤ fun v : Fin 1 → V ↦ f (v 0)) (hf0 : f 0 = 0) {x : V}
      (hx : S x = 0) : isum (fun γ ↦ f (twoMove S act ε p p' x γ)) C =
        if act x then f ε + f (3 - ε) else 0 := by
    split_ifs with ha
    · obtain ⟨hp₁, hp₂, hp₃⟩ := hp x ha
      rw [← isum_two_points hp₁ hp₂ hp₃]
      refine isum_congr fun γ _ ↦ ?_
      simp only [twoMove, hx, ha, and_true, ite_true]
      split_ifs <;> simp [hf0]
    · exact isum_eq_zero fun γ _ ↦ by simp [twoMove, hx, ha, hf0]
  refine
    { defS := hS
      defT := by show_over [twoMove]
      pos := hC0
      le_two := hS2
      le_two' := fun x hx γ _ ↦ ?_
      eq_of_ne := fun x _ hx γ _ ↦ by simp [twoMove, hx]
      sum_eq := fun x _ hx ↦ ?_
      sum_sq_le := fun x _ hx ↦ ?_
      nonneg := by positivity
      le_one := ?_ }
  · have h₆ : (1 : V) ≤ 2 := by simp
    have h₇ : ε ≤ 2 := by rcases hε with rfl | rfl <;> simp
    have h₈ : 3 - ε ≤ 2 := by rcases h₁ with h | h <;> simp [h]
    simp only [twoMove]
    split_ifs
    exacts [h₇, h₈, by simp, hS2 x hx]
  · rw [key (f := zeta) (by show_over) zeta_zero hx]
    split_ifs <;> simp [h₃]
  · rw [key (f := fun s ↦ zeta s ^ 2) (by show_over) (by simp [zeta_zero]) hx,
      div_mul_cancel₀ _ hC'.ne']
    split_ifs
    · rw [h₄, h₅]; norm_num
    · norm_num
  · rw [← mul_div_assoc, div_le_one₀ hC']
    have : ((6 : V) : RatIn V) ≤ C := RatIn.of_le.mpr hC
    rw [RatIn.of_ofNat] at this
    linarith

/-! ### Exceptional positions -/

open Classical in
/-- **Bessel's inequality**: the squares of the influences of all positions have a sum of at most
`1`. -/
theorem isum_influence_le {S : V → V} {N X : V} (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0))
    (hS2 : ∀ x < N, S x ≤ 2) :
    isum (fun x ↦ if S x = 0 then cav S N (fun u ↦ ind X u * sgn u x) ^ 2 else 0) N ≤ 1 := by
  have h := moves_twoMove (act := fun _ ↦ False) (ε := 1) (p := 0) (p' := 0) (C := 6) hS
    (.const _) hS2 le_rfl (.inl rfl) fun _ h ↦ h.elim
  obtain ⟨s, hs⟩ := exists_dec (F := ind X) (by show_over) (pw 2 N)
  have h₁ := (h.second_moment_dec N le_rfl s).2.2.2
  have h₂ : isum (fun x ↦ if S x = 0 then cav S N (fun u ↦ ind X u * sgn u x) ^ 2 else 0) N =
      isum (fun x ↦ if S x = 0 then cav S N (fun u ↦ dec s u * sgn u x) ^ 2 else 0) N :=
    isum_congr fun x _ ↦ by
      rw [cav_congr (fun _ _ ↦ rfl) fun u hu ↦ by rw [← hs u hu]]
  rw [h₂]
  refine h₁.trans ?_
  rw [← cav_const hS (n := N) hS2 1]
  refine cav_mono hS (by show_over) (.const 1) fun u hu _ ↦ ?_
  rw [hs u hu]
  exact pow_le_one₀ (ind_nonneg X u) (ind_le_one X u)

/-- The influence of the position `x` is large for one of the states in the list. -/
def Influential (N X σ m : V) (θ : RatIn V) (x : V) : Prop :=
  ∃ i < m, row σ i x = 0 ∧ θ < cav (row σ i) N (fun u ↦ ind X u * sgn u x) ^ 2

/-- There are only few influential positions. -/
theorem exists_influential {N X σ m C : V} (hσ : ∀ i < m, ∀ x < N, row σ i x ≤ 2) (hC : 0 < C) :
    ∃ η : V, ∀ x < N, Influential N X σ m (2 / C) x → ∃ t < m * C, znth η t = x := by
  classical
  have hC' : (0 : RatIn V) < C := by exact_mod_cast hC
  refine exists_listing (P := Influential N X σ m (2 / C)) (by show_over [Influential]) ?_
  let G (x i : V) : RatIn V :=
    if row σ i x = 0 then cav (row σ i) N (fun u ↦ ind X u * sgn u x) ^ 2 else 0
  have hG : RatOver ⊤ fun v : Fin 2 → V ↦ G (v 0) (v 1) := by show_over
  have hG0 (x i : V) : 0 ≤ G x i := by
    simp only [G]; split_ifs <;> positivity
  have h₁ (x : V) : (if Influential N X σ m (2 / C) x then 1 else 0 : RatIn V) ≤
      isum (fun i ↦ C * G x i) m := by
    have h₂ : 0 ≤ isum (fun i ↦ C * G x i) m :=
      isum_nonneg (fun i _ ↦ mul_nonneg hC'.le (hG0 x i)) (by show_over)
    split_ifs with h
    · obtain ⟨i, hi, h₃, h₄⟩ := h
      refine le_trans ?_ (le_isum (F := fun i ↦ C * G x i)
        (fun i _ ↦ mul_nonneg hC'.le (hG0 x i)) hi (by show_over))
      simp only [G, h₃, ite_true]
      rw [div_lt_iff₀ hC'] at h₄
      linarith
    · exact h₂
  calc _ ≤ isum (fun x ↦ isum (fun i ↦ C * G x i) m) N :=
        isum_le_isum (fun x _ ↦ h₁ x) (by show_over [Influential]) (by show_over)
    _ = isum (fun i ↦ C * isum (fun x ↦ G x i) N) m := by
        rw [isum_comm (by show_over)]
        exact isum_congr fun i _ ↦ isum_mul_left _ (by show_over)
    _ ≤ isum (fun _ ↦ (C : RatIn V) * 1) m := by
        refine isum_le_isum (fun i hi ↦ ?_) (by show_over) (.const _)
        exact mul_le_mul_of_nonneg_left (isum_influence_le (by show_over) (hσ i hi)) hC'.le
    _ = ((m * C : V) : RatIn V) := by rw [isum_const]; push_cast; ring

/-! ### The statement for one level -/

/-- The hypotheses on the list `σ` of `m` states and on the families of small events. The family
with the number `φ` has the events with the numbers `y < b`. No `f` belongs to more than `znth L φ`
of them, and their probabilities are extremely small. -/
def IsInput (N σ m D L Z b Φ R : V) : Prop :=
  (∀ i < m, ∀ x < N, row σ i x ≤ 2) ∧
  (∀ φ < Φ, ∀ f < pw 2 N, isum (fun y ↦ ind D ⟪⟪φ, y⟫, f⟫) b ≤ ((znth L φ : V) : RatIn V)) ∧
  ∀ φ < Φ, ∀ i < m, pot N b D φ (row σ i) * tw (R * (znth Z φ + znth L φ + 1)) ≤ 1

/-- The list `σ'` of `m'` states refines the list `σ` of `m` states: the state with the number `k`
in the new list extends the state with the number `znth β k` in the old list, and it differs from it
only at positions in `A`. The probability of `X` is hardly smaller, and the events in the families
are still small. -/
def IsOutput (N A X D Z b Φ lam σ m σ' β m' : V) : Prop :=
  (∀ k < m', znth β k < m ∧ ∀ x < N, row σ' k x ≤ 2 ∧
    (row σ (znth β k) x ≠ 0 → row σ' k x = row σ (znth β k) x) ∧
      (x ∉ A → row σ' k x = row σ (znth β k) x)) ∧
  (∀ k < m', prob N X (row σ (znth β k)) * lam ≤ prob N X (row σ' k) * lam + 1) ∧
  ∀ φ < Φ, ∀ k < m', pot N b D φ (row σ' k) * tw (znth Z φ) ≤ 1

theorem exists_code_top {f : V → V} (hf : FunOver ⊤ fun v : Fin 1 → V ↦ f (v 0)) (n : V) :
    ∃ s, ∀ x < n, znth s x = f x := by
  obtain ⟨s, -, h⟩ := hf.exists_code (n := n) (by simp)
  exact ⟨s, h⟩

/-- Among `q + 2` numbers there is one that is different from a given number and that does not lead
to one of `q` given values. -/
theorem exists_avoid (q : ℕ) (B β e Δ : V) (hB : 0 < B) :
    ∃ e' < ((q + 2 : ℕ) : V), e' ≠ e ∧ ∀ t < (q : V), znth Δ t ≠ β + B * e' := by
  by_contra! hcon
  -- every number `n < q + 2` is `e` or belongs to an entry of `Δ`
  have h₁ (n : Fin (q + 2)) : ∃ o : Option (Fin q),
      β + B * ((n : ℕ) : V) = o.elim (β + B * e) fun t ↦ znth Δ ((t : ℕ) : V) := by
    by_cases hn : ((n : ℕ) : V) = e
    · exact ⟨none, by rw [hn]; rfl⟩
    · obtain ⟨t, ht, h⟩ := hcon _ (by exact_mod_cast n.2) hn
      obtain ⟨t, rfl⟩ := eq_nat_of_lt_nat ht
      exact ⟨some ⟨t, by exact_mod_cast ht⟩, h.symm⟩
  choose f hf using h₁
  have hinj : Function.Injective f := fun n n' h ↦ by
    have h₂ : β + B * ((n : ℕ) : V) = β + B * ((n' : ℕ) : V) := by rw [hf, hf, h]
    have h₃ : ((n : ℕ) : V) = ((n' : ℕ) : V) := by
      have := add_left_cancel h₂
      exact mul_left_cancel₀ hB.ne' this
    exact Fin.ext (by exact_mod_cast h₃)
  have := Fintype.card_le_of_injective f hinj
  simp at this

theorem lt_add_mul {B β e b : V} (hβ : β < B) (he : e < b) : β + B * e < B * b := by
  calc β + B * e < B + B * e := by simpa using hβ
    _ = B * (e + 1) := by ring
    _ ≤ B * b := mul_le_mul_left (lt_iff_succ_le.mp he)

/-! The new states on one level have the numbers `κ < B * P`. The number `κ` stands for the
remainder `κ % B` and for the code `κ / B = ⟪i, ⟪e, e'⟫⟫`, where `i` is the number of the old state.
The colours are the numbers `κ % B + B * e` with `e < b₀`. -/

section

/-- The number of the old state. -/
noncomputable def lvBase (B m κ : V) : V := by classical exact
  if π₁ (κ / B) < m then π₁ (κ / B) else 0

/-- The positions at which the state is changed. -/
def LvAct (N A X σ B b₀ m κ x : V) : Prop :=
  x ∈ A ∧ ¬Influential N X σ m (2 / ((B * b₀ : V) : RatIn V)) x ∧ π₁ (κ / B) < m ∧
    π₁ (π₂ (κ / B)) < b₀ ∧ π₂ (π₂ (κ / B)) < b₀ ∧ π₁ (π₂ (κ / B)) ≠ π₂ (π₂ (κ / B))

/-- The new state at the position `x`, if the colour of this position is `γ`. -/
noncomputable def lvState (N A ε X σ B b₀ m κ x γ : V) : V :=
  twoMove (row σ (lvBase B m κ)) (LvAct N A X σ B b₀ m κ) ε (κ % B + B * π₁ (π₂ (κ / B)))
    (κ % B + B * π₂ (π₂ (κ / B))) x γ

variable {N A ε σ X D L Z b m Φ B P b₀ R R' : V} {lam : RatIn V}

theorem lvBase_lt (hm : 0 < m) (κ : V) : lvBase B m κ < m := by
  rw [lvBase]; split_ifs with h
  exacts [h, hm]

/-- One colouring for all new states on one level. -/
theorem exists_level_colouring (hm : 0 < m) (hε : ε = 1 ∨ ε = 2) (hB : 3 ≤ B) (hb₀ : 2 ≤ b₀)
    (hlam : 1 ≤ lam) (hBlam : (36 * lam ^ 2) ^ 2 * (P : RatIn V) ≤ B) (hR'1 : 1 ≤ R')
    (hR' : 4 * (B * P) * Φ ≤ R') (hR : 4 * R' ≤ R) (hin : IsInput N σ m D L Z b Φ R) :
    ∃ g < pw (B * b₀) N, ∀ κ < B * P,
      prob N X (row σ (lvBase B m κ)) * lam ≤
        prob N X (st (lvState N A ε X σ B b₀ m κ) (B * b₀) g) * lam + 1 ∧
      ∀ φ < Φ, pot N b D φ (st (lvState N A ε X σ B b₀ m κ) (B * b₀) g) * tw (znth Z φ) ≤ 1 := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := hin
  have hB0 : 0 < B := lt_of_lt_of_le (by simp) hB
  have hC6 : 6 ≤ B * b₀ := by
    calc (6 : V) = 3 * 2 := by norm_num
      _ ≤ B * b₀ := mul_le_mul' hB hb₀
  have hC0 : 0 < B * b₀ := lt_of_lt_of_le (by simp) hC6
  have hC' : (0 : RatIn V) < ((B * b₀ : V) : RatIn V) := by exact_mod_cast hC0
  let ε' (φ : V) : RatIn V := (tw (R' * (znth Z φ + znth L φ + 1)))⁻¹
  have hε' (φ : V) : 0 < ε' φ := inv_pos.mpr (tw_pos _)
  refine exists_colouring (S := fun κ ↦ row σ (lvBase B m κ)) (T := lvState N A ε X σ B b₀ m)
    (θ := 2 / ((B * b₀ : V) : RatIn V)) (M := B * P) (E := fun φ y f ↦ ind D ⟪⟪φ, y⟫, f⟫)
    (ℓ := fun φ ↦ znth L φ) (z := fun φ ↦ znth Z φ) (ε := ε') (by show_over [lvBase])
    (by show_over [lvState, twoMove, lvBase, LvAct, Influential]) (fun κ _ ↦ ?_) hC0
    (by show_over) (fun u _ ↦ pow_le_one₀ (ind_nonneg X u) (ind_le_one X u))
    (fun κ _ x _ hx ↦ ?_) hlam ?_ (by show_over) (fun _ _ _ _ ↦ ⟨ind_nonneg _ _, ind_le_one _ _⟩)
    (by show_over) h₂ (fun φ _ ↦ (hε' φ).le) (fun κ _ φ hφ ↦ ?_) fun φ hφ ↦ ?_
  · -- the changes satisfy the assumptions
    refine moves_twoMove (by show_over) (by show_over [LvAct, Influential])
      (h₁ _ (lvBase_lt hm κ)) hC6 hε fun x hx ↦ ?_
    obtain ⟨-, -, -, h₄, h₅, h₆⟩ := hx
    refine ⟨lt_add_mul (mod_lt _ hB0) h₄, lt_add_mul (mod_lt _ hB0) h₅, fun h ↦ h₆ ?_⟩
    exact mul_left_cancel₀ hB0.ne' (add_left_cancel h)
  · -- the state is only changed if the influence is small
    by_cases h₄ : Influential N X σ m (2 / ((B * b₀ : V) : RatIn V)) x
    · refine .inr fun γ _ ↦ ?_
      have : ¬LvAct N A X σ B b₀ m κ x := fun h ↦ h.2.1 h₄
      simp only [lvState, twoMove, this, and_false, ite_false, hx]
    · refine .inl (not_lt.mp fun h ↦ h₄ ⟨_, lvBase_lt hm κ, hx, h⟩)
  · -- the proportion of the changes is small
    have h₄ : (0 : RatIn V) ≤ P := RatIn.of_nonneg P
    have h₅ : (0 : RatIn V) < B := by exact_mod_cast hB0
    have h₆ : (1 : RatIn V) ≤ b₀ := by
      have : (1 : V) ≤ b₀ := le_trans (by simp) hb₀
      exact_mod_cast this
    rw [← mul_div_assoc, div_pow, div_mul_eq_mul_div, div_le_one₀ (by positivity)]
    push_cast
    calc (9 * lam ^ 2 * 2) ^ 2 * (4 * ((B : RatIn V) * P)) =
          (B : RatIn V) * ((36 * lam ^ 2) ^ 2 * P) := by ring
      _ ≤ (B : RatIn V) * B := by gcongr
      _ = (B : RatIn V) ^ 2 * 1 ^ 2 := by ring
      _ ≤ (B : RatIn V) ^ 2 * (b₀ : RatIn V) ^ 2 := by gcongr
      _ = _ := by ring
  · -- the small events
    have h₄ := h₃ φ hφ _ (lvBase_lt (B := B) hm κ)
    have h₅ : tw (R' * (znth Z φ + znth L φ + 1)) ^ 4 ≤ tw (R * (znth Z φ + znth L φ + 1)) := by
      have : tw (R' * (znth Z φ + znth L φ + 1)) ^ 4 = tw (4 * R' * (znth Z φ + znth L φ + 1)) := by
        rw [show 4 * R' * (znth Z φ + znth L φ + 1) = R' * (znth Z φ + znth L φ + 1) +
          R' * (znth Z φ + znth L φ + 1) + R' * (znth Z φ + znth L φ + 1) +
            R' * (znth Z φ + znth L φ + 1) by ring, tw_add, tw_add, tw_add]
        ring
      rw [this]
      exact tw_mono (mul_le_mul_of_nonneg_right hR (by simp))
    have h₆ := tw_pos (R' * (znth Z φ + znth L φ + 1))
    change pot N b D φ (row σ (lvBase B m κ)) ≤ ε' φ ^ 4
    have h₇ := pot_nonneg N b D φ (S := row σ (lvBase B m κ)) (by show_over)
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₅ h₇).trans h₄
  · have h₄ : tw (znth Z φ + znth L φ + R') ≤ tw (R' * (znth Z φ + znth L φ + 1)) := by
      refine tw_mono ?_
      calc znth Z φ + znth L φ + R' = 1 * (znth Z φ + znth L φ) + R' := by ring
        _ ≤ R' * (znth Z φ + znth L φ) + R' := by gcongr
        _ = _ := by ring
    have h₅ : ((4 : RatIn V) * ((B * P : V) : RatIn V) * Φ) ≤ tw R' := by
      have h₆ : ((4 * (B * P) * Φ : V) : RatIn V) ≤ R' := RatIn.of_le.mpr hR'
      push_cast at h₆ ⊢
      exact h₆.trans (lt_tw R').le
    have h₆ := tw_pos (R' * (znth Z φ + znth L φ + 1))
    change tw (znth Z φ) * (((znth L φ : V) : RatIn V) * (tw (R' * (znth Z φ + znth L φ + 1)))⁻¹) *
      (4 * ((B * P : V) : RatIn V) * Φ) ≤ 1
    rw [show tw (znth Z φ) * (((znth L φ : V) : RatIn V) *
      (tw (R' * (znth Z φ + znth L φ + 1)))⁻¹) * (4 * ((B * P : V) : RatIn V) * Φ) =
        (tw (znth Z φ) * ((znth L φ : V) : RatIn V) * (4 * ((B * P : V) : RatIn V) * Φ)) /
          tw (R' * (znth Z φ + znth L φ + 1)) by field_simp, div_le_one₀ h₆]
    refine le_trans ?_ h₄
    rw [tw_add, tw_add]
    have h₇ := (lt_tw (znth L φ)).le
    have h₈ := (tw_pos (znth Z φ)).le
    have h₉ := (tw_pos (znth L φ)).le
    have h₁₀ := RatIn.of_nonneg (B * P)
    have h₁₁ := RatIn.of_nonneg Φ
    gcongr

end

/-- **One level.** For all natural numbers `q`, `m`, `lam` and `Φ` there is a bound `R` with the
following property. Let `σ` be a list of at most `m` states. There are a colouring `g` of the
positions with at most `R` colours, at most `R` exceptional positions, and a list of at most `R` new
states that refines the list `σ`, such that the following is true for all positions in `A` that are
not exceptional and at which the old state prescribes nothing. For every old state, for every colour
`j` and for any `q` colours there is a new state that prescribes the value `ε` at the positions of
the colour `j` and does not prescribe the opposite value at the positions of the `q` colours. -/
theorem exists_level (q m lam Φ : ℕ) (hlam : 1 ≤ lam) : ∃ R : ℕ,
    ∀ N A ε σ X D L Z b m₀ Φ₀ : V, m₀ ≤ m → Φ₀ ≤ Φ → (ε = 1 ∨ ε = 2) →
      IsInput N σ m₀ D L Z b Φ₀ R → ∃ m' ≤ (R : V), ∃ C ≤ (R : V), ∃ σ' β g η : V, 0 < C ∧
        IsOutput N A X D Z b Φ₀ lam σ m₀ σ' β m' ∧
        (∀ x < N, znth g x < C) ∧
        ∀ i < m₀, ∀ j < C, ∀ Δ, ∃ k < m', znth β k = i ∧ ∀ x < N, x ∈ A →
          (¬∃ t < (R : V), znth η t = x) → row σ i x = 0 → (znth g x = j → row σ' k x = ε) ∧
            ∀ t < (q : V), znth Δ t = znth g x → row σ' k x ≠ 3 - ε := by
  classical
  -- the constants
  let P : ℕ := Nat.pair m (Nat.pair (q + 2) (q + 2))
  let B : ℕ := (36 * lam ^ 2) ^ 2 * P + 3
  let M : ℕ := B * P
  let C : ℕ := B * (q + 2)
  let R' : ℕ := 4 * M * Φ + 1
  refine ⟨4 * R' + M + (m + 1) * C + 1, fun N A ε σ X D L Z b m₀ Φ₀ hm₀ hΦ₀ hε hin ↦ ?_⟩
  rcases (zero_le (a := m₀)).eq_or_lt with rfl | hm0
  · -- there is no state
    obtain ⟨g, hg⟩ := exists_code_top (f := fun _ : V ↦ 0) (.const (by simp)) N
    exact ⟨0, by simp, 1, by simp, 0, 0, g, 0, by simp, by simp [IsOutput],
      fun x hx ↦ by rw [hg x hx]; simp, by simp⟩
  -- the constants as elements of the model
  have eP : (P : V) = ⟪(m : V), ⟪((q + 2 : ℕ) : V), ((q + 2 : ℕ) : V)⟫⟫ := by
    rw [coe_pair_eq_pair_coe, coe_pair_eq_pair_coe]
  have eM : (M : V) = B * P := by exact_mod_cast Nat.cast_mul (α := V) B P
  have eC : (C : V) = B * ((q + 2 : ℕ) : V) := Nat.cast_mul (α := V) B (q + 2)
  have hB0 : (0 : V) < B := by exact_mod_cast (by omega : 0 < B)
  have hlam' : (1 : RatIn V) ≤ (lam : RatIn V) := by exact_mod_cast hlam
  obtain ⟨g, -, hg⟩ := exists_level_colouring (N := N) (A := A) (ε := ε) (σ := σ) (X := X)
    (D := D) (L := L) (Z := Z) (b := b) (m := m₀) (Φ := Φ₀) (B := B) (P := P)
    (b₀ := ((q + 2 : ℕ) : V)) (R := ((4 * R' + M + (m + 1) * C + 1 : ℕ) : V)) (R' := R')
    (lam := (lam : RatIn V)) hm0 hε (by exact_mod_cast (by omega : 3 ≤ B))
    (by exact_mod_cast (by omega : 2 ≤ q + 2)) hlam'
    (by
      have : (36 * lam ^ 2) ^ 2 * P ≤ B := by omega
      have h : (((36 * lam ^ 2) ^ 2 * P : ℕ) : RatIn V) ≤ ((B : ℕ) : RatIn V) := by
        exact_mod_cast this
      push_cast at h ⊢
      simpa using h)
    (by exact_mod_cast (by omega : 1 ≤ R'))
    (by
      calc (4 : V) * (B * P) * Φ₀ ≤ 4 * (B * P) * Φ := by gcongr
        _ ≤ ((4 * M * Φ + 1 : ℕ) : V) := by push_cast; rw [eM]; simp)
    (by exact_mod_cast (by omega : 4 * R' ≤ 4 * R' + M + (m + 1) * C + 1)) hin
  -- the codes
  have hC0 : (0 : V) < B * ((q + 2 : ℕ) : V) := by
    rw [← eC]; exact_mod_cast Nat.mul_pos (by omega : 0 < B) (by omega : 0 < q + 2)
  obtain ⟨σ', hσ'⟩ := exists_row (f := fun κ x ↦
    st (lvState N A ε X σ B ((q + 2 : ℕ) : V) m₀ κ) (B * ((q + 2 : ℕ) : V)) g x)
      (by show_over [st, lvState, twoMove, lvBase, LvAct, Influential]) (B * P) N
  obtain ⟨β, hβ⟩ := exists_code_top (f := fun κ ↦ lvBase (B : V) m₀ κ) (by show_over [lvBase])
    (B * P)
  obtain ⟨g', hg'⟩ := exists_code_top (f := fun x ↦ dig (B * ((q + 2 : ℕ) : V)) g x)
    (by show_over) N
  obtain ⟨η, hη⟩ := exists_influential (X := X) hin.1 hC0
  have e₁ (κ : V) (hκ : κ < B * P) : cav (row σ' κ) N = cav (st (lvState N A ε X σ B
      ((q + 2 : ℕ) : V) m₀ κ) (B * ((q + 2 : ℕ) : V)) g) N :=
    funext fun F ↦ cav_congr (fun x hx ↦ hσ' κ hκ x hx) fun _ _ ↦ rfl
  refine ⟨B * P, ?_, B * ((q + 2 : ℕ) : V), ?_, σ', β, g', η, hC0, ⟨fun κ hκ ↦ ?_, fun κ hκ ↦ ?_,
    fun φ hφ κ hκ ↦ ?_⟩, fun x hx ↦ ?_, fun i hi j hj Δ ↦ ?_⟩
  · rw [← eM]; exact_mod_cast (by omega : M ≤ 4 * R' + M + (m + 1) * C + 1)
  · rw [← eC]
    have : C ≤ (m + 1) * C := Nat.le_mul_of_pos_left C (by omega)
    exact_mod_cast (by omega : C ≤ 4 * R' + M + (m + 1) * C + 1)
  · -- the new states refine the old ones
    rw [hβ κ hκ]
    refine ⟨lvBase_lt hm0 κ, fun x hx ↦ ?_⟩
    have h₁ := hin.1 _ (lvBase_lt (B := (B : V)) hm0 κ) x hx
    have h₂ := three_sub hε
    have h₃ (ε : V) (hε : ε = 1 ∨ ε = 2) : ε ≤ 2 := by rcases hε with rfl | rfl <;> simp
    rw [hσ' κ hκ x hx, st, lvState, twoMove]
    refine ⟨?_, fun h ↦ by simp [h], fun h ↦ ?_⟩
    · split_ifs
      exacts [h₃ _ hε, h₃ _ h₂.1, by simp, h₁]
    · exact ite_eq_right fun h' ↦ h h'.2.1
  · rw [hβ κ hκ, prob, prob, e₁ κ hκ]
    simpa [prob] using (hg κ hκ).1
  · rw [pot, e₁ κ hκ]
    exact (hg κ hκ).2 φ hφ
  · rw [hg' x hx]; exact dig_lt hC0 _ _
  · -- a new state for the colour `j`
    have hj' : j / B < ((q + 2 : ℕ) : V) := div_lt_of_lt_mul (by rwa [mul_comm] at hj)
    obtain ⟨e', he', hne, hΔ⟩ := exists_avoid q (B : V) (j % B) (j / B) Δ hB0
    set κ' : V := ⟪i, ⟪j / B, e'⟫⟫ with hκ'
    have h₁ : κ' < P := by
      rw [eP]; exact pair_lt_pair (hi.trans_le hm₀) (pair_lt_pair hj' he')
    have hκ : j % B + B * κ' < B * P := lt_add_mul (mod_lt _ hB0) h₁
    have h₂ : (j % B + B * κ') / B = κ' := by
      rw [div_add_mul_self' _ _ hB0, div_eq_zero_of_lt _ (mod_lt _ hB0), zero_add]
    have h₃ : (j % B + B * κ') % B = j % B := by
      rw [mod_add_mul' _ _ hB0, mod_eq_self_of_lt (mod_lt _ hB0)]
    have h₄ : lvBase (B : V) m₀ (j % B + B * κ') = i := by
      rw [lvBase, h₂, hκ', pi₁_pair, ite_eq_left hi]
    have h₅ : j % (B : V) + B * (j / B) = j := by rw [add_comm, div_add_mod]
    refine ⟨_, hκ, by rw [hβ _ hκ, h₄], fun x hx hxA hxη hx0 ↦ ?_⟩
    have hact : LvAct N A X σ B ((q + 2 : ℕ) : V) m₀ (j % B + B * κ') x := by
      refine ⟨hxA, fun h ↦ hxη ?_, ?_⟩
      · obtain ⟨t, ht, h⟩ := hη x hx (by simpa using h)
        refine ⟨t, ht.trans_le ?_, h⟩
        rw [← eC]
        calc m₀ * (C : V) ≤ m * C := by gcongr
          _ ≤ _ := by
            have : m * C ≤ (m + 1) * C := Nat.mul_le_mul_right C (by omega)
            exact_mod_cast (by omega : m * C ≤ 4 * R' + M + (m + 1) * C + 1)
      · rw [h₂, hκ']
        simp only [pi₁_pair, pi₂_pair]
        exact ⟨hi, hj', he', hne.symm⟩
    have h₆ : row σ' (j % B + B * κ') x = if znth g' x = j then ε else
        if znth g' x = j % B + B * e' then 3 - ε else 0 := by
      rw [hσ' _ hκ x hx, st, lvState, twoMove, h₄, ite_eq_left ⟨hx0, hact⟩, h₂, h₃, hg' x hx, hκ',
        pi₂_pair, pi₁_pair, pi₂_pair, h₅]
    obtain ⟨h₇, h₈, -⟩ := three_sub hε
    refine ⟨fun h ↦ by rw [h₆, ite_eq_left h], fun t ht h ↦ ?_⟩
    rw [h₆]
    split_ifs with h₉ h₁₀
    · exact h₈.symm
    · exact absurd (h.trans h₁₀) (hΔ t ht)
    · rcases h₇ with h₇ | h₇ <;> rw [h₇] <;> simp

/-! ### All levels -/

/-- The statement about the splitting of a row, for lists of at most `m` states and for at most `Φ`
families, with the bound `R`. For every old state and for any `l` colours there is a new state that
prescribes the value `ε` at all positions of `A` with these colours, with the exception of at most
`R` positions and of those at which the old state prescribes the opposite value. -/
def RowStatement (l m lam Φ R : V) : Prop :=
  ∀ N A ε σ X D L Z b m₀ Φ₀ : V, m₀ ≤ m → Φ₀ ≤ Φ → (ε = 1 ∨ ε = 2) →
    IsInput N σ m₀ D L Z b Φ₀ R → ∃ m' C σ' β g η : V, m' ≤ R ∧ C ≤ R ∧ 0 < C ∧
      IsOutput N A X D Z b Φ₀ lam σ m₀ σ' β m' ∧ (∀ x < N, znth g x < C) ∧
      ∀ i < m₀, ∀ Δ, ∃ k < m', znth β k = i ∧ ∀ x < N, x ∈ A → (¬∃ t < R, znth η t = x) →
        (∃ t < l, znth Δ t = znth g x) → row σ i x ≠ 3 - ε → row σ' k x = ε

theorem rowStatement_zero (m lam Φ : ℕ) :
    RowStatement (0 : V) m lam Φ ((m + 1 : ℕ) : V) := by
  intro N A ε σ X D L Z b m₀ Φ₀ hm₀ hΦ₀ hε hin
  obtain ⟨g, hg⟩ := exists_code_top (f := fun _ : V ↦ 0) (.const (by simp)) N
  obtain ⟨β, hβ⟩ := exists_code_top (f := fun k : V ↦ k) (.proj 0) m₀
  refine ⟨m₀, 1, σ, β, g, 0, hm₀.trans (by simp), by simp, by simp, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun φ hφ k hk ↦ ?_⟩, fun x hx ↦ by rw [hg x hx]; simp, fun i hi Δ ↦ ⟨i, hi, hβ i hi, ?_⟩⟩
  · rw [hβ k hk]
    exact ⟨hk, fun x hx ↦ ⟨hin.1 k hk x hx, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · rw [hβ k hk]
    simp
  · refine le_trans (mul_le_mul_of_nonneg_left (tw_mono ?_) (pot_nonneg N b D φ (by show_over)))
      (hin.2.2 φ hφ k hk)
    calc znth Z φ ≤ 1 * (znth Z φ + znth L φ + 1) := by
          rw [_root_.one_mul, add_assoc]; simp
      _ ≤ _ := by gcongr; simp
  · rintro x - - - ⟨t, ht, -⟩
    simp at ht

theorem rowStatement_succ {l m lam Φ R₁ R₂ : ℕ}
    (h₁ : ∀ N A ε σ X D L Z b m₀ Φ₀ : V, m₀ ≤ m → Φ₀ ≤ Φ → (ε = 1 ∨ ε = 2) →
      IsInput N σ m₀ D L Z b Φ₀ R₁ → ∃ m' ≤ (R₁ : V), ∃ C ≤ (R₁ : V), ∃ σ' β g η : V, 0 < C ∧
        IsOutput N A X D Z b Φ₀ ((2 * lam : ℕ) : V) σ m₀ σ' β m' ∧
        (∀ x < N, znth g x < C) ∧
        ∀ i < m₀, ∀ j < C, ∀ Δ, ∃ k < m', znth β k = i ∧ ∀ x < N, x ∈ A →
          (¬∃ t < (R₁ : V), znth η t = x) → row σ i x = 0 → (znth g x = j → row σ' k x = ε) ∧
            ∀ t < (l : V), znth Δ t = znth g x → row σ' k x ≠ 3 - ε)
    (h₂ : RowStatement (l : V) R₁ ((2 * lam : ℕ) : V) Φ R₂) :
    RowStatement ((l + 1 : ℕ) : V) m lam Φ ((R₁ * (R₂ + 1) + R₂ : ℕ) : V) := by
  classical
  intro N A ε σ X D L Z b m₀ Φ₀ hm₀ hΦ₀ hε hin
  have hR : ((R₁ * (R₂ + 1) + R₂ : ℕ) : V) = R₁ * (R₂ + 1) + R₂ := by push_cast; ring
  rw [hR] at hin ⊢
  set R : V := R₁ * (R₂ + 1) + R₂
  -- the exponents between the two parts
  obtain ⟨Z₁, hZ₁⟩ := exists_code_top (f := fun φ ↦ (R₂ : V) * (znth Z φ + znth L φ + 1))
    (by show_over) Φ₀
  have hin₁ : IsInput N σ m₀ D L Z₁ b Φ₀ R₁ := by
    refine ⟨hin.1, hin.2.1, fun φ hφ i hi ↦ ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (tw_mono ?_) (pot_nonneg N b D φ (by show_over)))
      (hin.2.2 φ hφ i hi)
    rw [hZ₁ φ hφ]
    calc (R₁ : V) * (R₂ * (znth Z φ + znth L φ + 1) + znth L φ + 1) ≤
          R₁ * (R₂ * (znth Z φ + znth L φ + 1) + (znth Z φ + znth L φ + 1)) := by
            rw [add_assoc]; gcongr; simp
      _ = R₁ * (R₂ + 1) * (znth Z φ + znth L φ + 1) := by ring
      _ ≤ R * (znth Z φ + znth L φ + 1) := by gcongr; simp [R]
  obtain ⟨m₁, hm₁, C₁, hC₁, σ₁, β₁, g₁, η₁, hC₁0, ⟨ha₁, ha₂, ha₃⟩, hb₁, hc₁⟩ :=
    h₁ N A ε σ X D L Z₁ b m₀ Φ₀ hm₀ hΦ₀ hε hin₁
  have hin₂ : IsInput N σ₁ m₁ D L Z b Φ₀ R₂ := by
    refine ⟨fun k hk x hx ↦ ((ha₁ k hk).2 x hx).1, hin.2.1, fun φ hφ k hk ↦ ?_⟩
    have := ha₃ φ hφ k hk
    rwa [hZ₁ φ hφ] at this
  obtain ⟨m₂, C₂, σ₂, β₂, g₂, η₂, hm₂, hC₂, hC₂0, ⟨hd₁, hd₂, hd₃⟩, he₁, hf₁⟩ :=
    h₂ N A ε σ₁ X D L Z b m₁ Φ₀ hm₁ hΦ₀ hε hin₂
  obtain ⟨β, hβ⟩ := exists_code_top (f := fun k ↦ znth β₁ (znth β₂ k)) (by show_over) m₂
  obtain ⟨g, hg⟩ := exists_code_top (f := fun x ↦ znth g₁ x + C₁ * znth g₂ x) (by show_over) N
  obtain ⟨η, hη⟩ := exists_code_top
    (f := fun t ↦ if t < (R₁ : V) then znth η₁ t else znth η₂ (t - R₁)) (by show_over) R
  refine ⟨m₂, C₁ * C₂, σ₂, β, g, η, ?_, ?_, ?_, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, hd₃⟩,
    fun x hx ↦ ?_, fun i hi Δ ↦ ?_⟩
  · exact hm₂.trans (by simp [R])
  · calc C₁ * C₂ ≤ R₁ * R₂ := by gcongr
      _ ≤ R := by simp only [R]; rw [mul_add, add_assoc]; simp
  · exact mul_pos hC₁0 hC₂0
  · rw [hβ k hk]
    obtain ⟨h₃, h₄⟩ := hd₁ k hk
    refine ⟨(ha₁ _ h₃).1, fun x hx ↦ ?_⟩
    obtain ⟨h₅, h₆, h₇⟩ := h₄ x hx
    obtain ⟨-, h₈, h₉⟩ := (ha₁ _ h₃).2 x hx
    refine ⟨h₅, fun h ↦ ?_, fun h ↦ (h₇ h).trans (h₉ h)⟩
    rw [h₆ (by rwa [h₈ h]), h₈ h]
  · rw [hβ k hk]
    have h₃ := ha₂ _ (hd₁ k hk).1
    have h₄ := hd₂ k hk
    push_cast at h₃ h₄ ⊢
    linarith
  · rw [hg x hx]
    exact lt_add_mul (hb₁ x hx) (he₁ x hx)
  · -- the colours for the two parts
    obtain ⟨Δ₁, hΔ₁⟩ := exists_code_top (f := fun t ↦ znth Δ t % C₁) (by show_over) l
    obtain ⟨Δ₂, hΔ₂⟩ := exists_code_top (f := fun t ↦ znth Δ t / C₁) (by show_over) l
    obtain ⟨k, hk, hki, h₃⟩ := hc₁ i hi (znth Δ l % C₁) (mod_lt _ hC₁0) Δ₁
    obtain ⟨k', hk', hki', h₄⟩ := hf₁ k hk Δ₂
    refine ⟨k', hk', by rw [hβ k' hk', hki', hki], fun x hx hxA hxη ⟨t, ht, htx⟩ hxi ↦ ?_⟩
    have hx₁ : ¬∃ t < (R₁ : V), znth η₁ t = x := fun ⟨t, ht, h⟩ ↦ hxη ⟨t, ht.trans_le (by
      simp only [R]; rw [mul_add, _root_.mul_one, add_right_comm]; simp), by
        rw [hη t (ht.trans_le (by
          simp only [R]; rw [mul_add, _root_.mul_one, add_right_comm]; simp)), ite_eq_left ht, h]⟩
    have hx₂ : ¬∃ t < (R₂ : V), znth η₂ t = x := fun ⟨t, ht, h⟩ ↦ by
      have h₅ : (R₁ : V) + t < R := by
        calc (R₁ : V) + t < R₁ + R₂ := by simpa using ht
          _ ≤ R := by simp only [R]; rw [mul_add, _root_.mul_one]; gcongr; simp
      exact hxη ⟨R₁ + t, h₅, by rw [hη _ h₅, ite_eq_right (by simp), add_sub_self', h]⟩
    -- the colour of `x`
    have hgx : znth g₁ x = znth Δ t % C₁ ∧ znth g₂ x = znth Δ t / C₁ := by
      rw [htx, hg x hx, mod_add_mul' _ _ hC₁0, mod_eq_self_of_lt (hb₁ x hx),
        div_add_mul_self' _ _ hC₁0, div_eq_zero_of_lt _ (hb₁ x hx), zero_add]
      exact ⟨rfl, rfl⟩
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
    have hk2 := (hd₁ k' hk').2 x hx
    rw [hki'] at hk2
    rcases eq_zero_or_eq_of_ne (hin.1 i hi x hx) hε hxi with hold | hold
    · have h₇ := h₃ x hx hxA hx₁ hold
      have ht : t ≤ l := by simpa using ht
      rcases ht.lt_or_eq with ht' | rfl
      · refine h₄ x hx hxA hx₂ ⟨t, ht', by rw [hΔ₂ t ht', hgx.2]⟩ (h₇.2 t ht' ?_)
        rw [hΔ₁ t ht', hgx.1]
      · have h₈ := h₇.1 hgx.1
        rw [hk2.2.1 (by rwa [h₈]), h₈]
    · have h₇ : row σ₁ k x = ε := by
        rw [← hold, ← hki]
        exact ((ha₁ k hk).2 x hx).2.1 (by rwa [hki, hold])
      rw [hk2.2.1 (by rwa [h₇]), h₇]

/-- **Splitting a row.** For all natural numbers `l`, `m`, `lam` and `Φ` there is a natural number
`R` with `P0027.RowStatement l m lam Φ R`. -/
theorem exists_rowStatement (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (l m lam Φ : ℕ) :
    ∃ R : ℕ, RowStatement (l : V) m lam Φ R := by
  -- it is enough to prove this for `lam ≥ 1`
  suffices H : ∀ l m lam : ℕ, 1 ≤ lam → ∃ R : ℕ, RowStatement (l : V) m lam Φ R by
    rcases Nat.eq_zero_or_pos lam with rfl | hlam
    · obtain ⟨R, hR⟩ := H l m 1 le_rfl
      refine ⟨R, fun N A ε σ X D L Z b m₀ Φ₀ hm₀ hΦ₀ hε hin ↦ ?_⟩
      obtain ⟨m', C, σ', β, g, η, h₁, h₂, h₃, h₄, h₅⟩ :=
        hR N A ε σ X D L Z b m₀ Φ₀ hm₀ hΦ₀ hε hin
      exact ⟨m', C, σ', β, g, η, h₁, h₂, h₃, ⟨h₄.1, fun k _ ↦ by simp, h₄.2.2⟩, h₅⟩
    · exact H l m lam hlam
  intro l
  induction l with
  | zero => exact fun m lam _ ↦ ⟨m + 1, by simpa using rowStatement_zero m lam Φ⟩
  | succ l ih =>
    intro m lam hlam
    obtain ⟨R₁, h₁⟩ := exists_level (V := V) l m (2 * lam) Φ (by omega)
    obtain ⟨R₂, h₂⟩ := ih R₁ (2 * lam) (by omega)
    exact ⟨_, rowStatement_succ h₁ h₂⟩

end P0027
