module

public import Formalized.P0027.Protected
public import Formalized.P0027.Row

/-!
# P0027: conditions

This file contains the finite approximations for the table of Proposition 6.1 of the paper. Let `K`
be a submodel of `V`, and let `𝓗` be a set of submodels `H ≤ K`. We say that a number is *below*
`𝓗` if it is smaller than all nonstandard elements of all `H ∈ 𝓗`.

A number `x < N` stands for the position `(π₁ x, π₂ x)` of a table. The row with the number `n`
consists of all positions `x` with `π₂ x = n`. A table is a number `f < 2 ^ N`, and its entry at the
position `x` is the digit `dig 2 f x`. A *condition* (Definition 6.2, `P0027.IsCond`) consists of

* a set `X` of tables, which contains the table that we look for;
* the number of the rows that already have been split, and a colouring `G` of the positions in these
  rows;
* a list `σ` of `m` states, such that for any `q` colours there is a state that prescribes the
  intended values at all positions with these colours, and for which the set `X` has at least the
  probability `1 / lam`;
* finitely many families of small sets (Definition 6.3).

The intended value is a part of the colour: the colour `⟪ε, j⟫ + 1` belongs to the state `ε`. The
positions of colour `0` do not have an intended value.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Tools -/

theorem isum_eq_isum_of_le {F : V → RatIn V} {b b' : V} (h : b ≤ b') (h0 : ∀ y, b ≤ y → F y = 0)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) : isum F b' = isum F b := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [isum_add_range, isum_eq_zero (F := fun i ↦ F (b + i)) fun i _ ↦ h0 _ (by simp), add_zero]

theorem isum_lt {F : V → RatIn V} {n : V} (hn : 0 < n) (h : ∀ i < n, F i < 1)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) : isum F n < n := by
  have h₁ : 1 - F 0 ≤ isum (fun i ↦ 1 - F i) n :=
    le_isum (F := fun i ↦ 1 - F i) (fun i hi ↦ by linarith [h i hi]) hn
  rw [isum_sub, isum_const] at h₁
  linarith [h 0 hn]

/-! ### Definition -/

/-- The potential of a family of events, which is given by its code `D`: the event with the number
`y < b` consists of all `f` with `⟪y, f⟫ ∈ D`. -/
noncomputable def pot₁ (N b D : V) (S : V → V) : RatIn V :=
  isum (fun y ↦ cav S N (fun f ↦ ind D ⟪y, f⟫) ^ 2) b

@[definable_rule]
protected theorem RatOver.pot₁ {K : Submodel V} {k : ℕ} {S : V → (Fin k → V) → V}
    {N b D : (Fin k → V) → V} (hN : FunOver K N) (hb : FunOver K b) (hD : FunOver K D)
    (hS : FunOver K fun w : Fin (k + 1) → V ↦ S (w 0) (w ∘ Fin.succ)) :
    RatOver K fun v ↦ pot₁ (N v) (b v) (D v) (fun x ↦ S x v) := by
  have hN' : FunOver K fun w : Fin (k + 1) → V ↦ N (w ∘ Fin.succ) :=
    hN.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
  have hD' : FunOver K fun w : Fin (k + 2) → V ↦ D ((w ∘ Fin.succ) ∘ Fin.succ) :=
    hD.comp (F := fun w : Fin (k + 2) → V ↦ (w ∘ Fin.succ) ∘ Fin.succ) fun j ↦ .proj j.succ.succ
  show_over [pot₁, hS.curry]

/-- A family of small sets. For every table `f` we have the set of the entries
`znth (znth t f) l` with `l < ℓ`, and `ℓ` is below the submodel `H`. All elements of this set that
belong to one of the sets `{znth B i | i < d}` with `B ∈ H` shall belong to the
set `{znth W j | j < w}`. For this, all elements outside of this set give an event of small
probability: the event with the number `y` consists of all `f` with `⟪y, f⟫ ∈ D`. -/
structure SmallFamily (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  H : Submodel V
  ℓ : V
  t : V
  W : V
  w : V
  d : V
  D : V
  b : V

/-- The data of a condition. -/
structure Cond (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  /-- The number of rows that have been split. -/
  rows : ℕ
  /-- The number of states. -/
  m : V
  /-- The number of colours for which the states prescribe the intended values. -/
  q : V
  /-- The set `X` has at least the probability `1 / lam`. -/
  lam : V
  /-- The list of the states. -/
  σ : V
  /-- The set of tables. -/
  X : V
  /-- The colouring of the positions. -/
  G : V
  /-- The number of families of small sets. -/
  num : ℕ
  /-- The families of small sets. -/
  fam : ℕ → SmallFamily V
  /-- The exponents that measure how small the events of these families are. -/
  z : ℕ → V

/-- The number `v` is smaller than all nonstandard elements of all submodels in `𝓗`. -/
def IsBelowAll (𝓗 : Set (Submodel V)) (v : V) : Prop := ∀ H ∈ 𝓗, IsBelow H v

open Classical in
/-- The state that prescribes the intended value in the row with the number `n`. -/
noncomputable def target (r : Set ℕ) (n : ℕ) : V := if n ∈ r then 2 else 1

/-- The colouring of the row with the number `n`. There are only few colours, and only few positions
have the colour `0`. -/
def RowGood (K : Submodel V) (𝓗 : Set (Submodel V)) (N : V) (r : Set ℕ) (G : V) (n : ℕ) : Prop :=
  ∃ C ∈ K, IsBelowAll 𝓗 C ∧ ∃ η ∈ K, ∀ x < N, π₂ x = n → znth G x ≤ C ∧
    (znth G x = 0 → ∃ t < C, znth η t = x) ∧ (znth G x ≠ 0 → ∃ j, znth G x = ⟪target r n, j⟫ + 1)

/-- The properties of the families of small sets in a condition. -/
structure IsFam (K : Submodel V) (𝓗 : Set (Submodel V)) (N m σ X : V) (F : SmallFamily V)
    (z : V) : Prop where
  H_mem : F.H ∈ 𝓗
  ℓ_mem : F.ℓ ∈ K
  t_mem : F.t ∈ K
  W_mem : F.W ∈ K
  w_mem : F.w ∈ K
  D_mem : F.D ∈ K
  b_mem : F.b ∈ K
  z_mem : z ∈ K
  d_mem : F.d ∈ F.H
  d_nonstandard : IsNonstandardElement F.d
  ℓ_below : IsBelow F.H F.ℓ
  w_below : IsBelow F.H F.w
  count : ∀ f < pw 2 N, isum (fun y ↦ ind F.D ⟪y, f⟫) F.b ≤ (F.ℓ : RatIn V)
  cover : ∀ f ∈ X, ∀ l < F.ℓ, (∃ j < F.w, znth F.W j = znth (znth F.t f) l) ∨
    (znth (znth F.t f) l < F.b ∧ ⟪znth (znth F.t f) l, f⟫ ∈ F.D)
  small : ∀ i < m, pot₁ N F.b F.D (row σ i) * tw z ≤ 1
  large : ∀ j ∈ K, IsBelow F.H j → j * (F.d + 1) ≤ z

/-- For any `q` colours there is a state that prescribes the intended values at all positions with
these colours, and for which `X` has at least the probability `1 / lam`. -/
def Main (N m q lam σ X G : V) : Prop :=
  ∀ Δ, ∃ i < m, (∀ t < q, ∀ x < N, znth G x = znth Δ t + 1 → row σ i x = π₁ (znth Δ t)) ∧
    1 ≤ prob N X (row σ i) * lam

/-- **Conditions** (Definition 6.2 of the paper). -/
structure IsCond (K : Submodel V) (𝓗 : Set (Submodel V)) (c N : V) (r : Set ℕ)
    (p : Cond V) : Prop where
  m_mem : p.m ∈ K
  q_mem : p.q ∈ K
  lam_mem : p.lam ∈ K
  σ_mem : p.σ ∈ K
  X_mem : p.X ∈ K
  G_mem : p.G ∈ K
  m_below : IsBelowAll 𝓗 p.m
  q_below : IsBelowAll 𝓗 p.q
  lam_below : IsBelowAll 𝓗 p.lam
  q_large : ∀ j : ℕ, (c + 1) ^ j ≤ p.q
  lt_of_mem : ∀ f ∈ p.X, f < pw 2 N
  state_le : ∀ i < p.m, ∀ x < N, row p.σ i x ≤ 2
  state_zero : ∀ i < p.m, ∀ x < N, (p.rows : V) ≤ π₂ x → row p.σ i x = 0
  main : Main N p.m p.q p.lam p.σ p.X p.G
  row_good : ∀ n < p.rows, RowGood K 𝓗 N r p.G n
  isFam : ∀ φ < p.num, IsFam K 𝓗 N p.m p.σ p.X (p.fam φ) (p.z φ)

/-- The condition `p'` is stronger than the condition `p`. -/
structure Ext (N : V) (p' p : Cond V) : Prop where
  rows_le : p.rows ≤ p'.rows
  subset : ∀ f ∈ p'.X, f ∈ p.X
  G_eq : ∀ x < N, π₂ x < (p.rows : V) → znth p'.G x = znth p.G x
  num_le : p.num ≤ p'.num
  fam_eq : ∀ φ < p.num, p'.fam φ = p.fam φ

theorem Ext.refl (N : V) (p : Cond V) : Ext N p p :=
  ⟨le_rfl, fun _ h ↦ h, fun _ _ _ ↦ rfl, le_rfl, fun _ _ ↦ rfl⟩

theorem Ext.trans {N : V} {p p' p'' : Cond V} (h : Ext N p'' p') (h' : Ext N p' p) :
    Ext N p'' p where
  rows_le := h'.rows_le.trans h.rows_le
  subset f hf := h'.subset f (h.subset f hf)
  G_eq x hx hxr := (h.G_eq x hx (hxr.trans_le (by exact_mod_cast h'.rows_le))).trans
    (h'.G_eq x hx hxr)
  num_le := h'.num_le.trans h.num_le
  fam_eq φ hφ := (h.fam_eq φ (hφ.trans_le h'.num_le)).trans (h'.fam_eq φ hφ)

variable {K : Submodel V} {𝓗 : Set (Submodel V)} {c N : V} {r : Set ℕ} {p : Cond V}

/-- A family of small sets remains good if the set `X` is replaced by a smaller one. -/
theorem IsFam.mono {m σ X X' : V} {F : SmallFamily V} {z : V} (h : IsFam K 𝓗 N m σ X F z)
    (hX : ∀ f ∈ X', f ∈ X) : IsFam K 𝓗 N m σ X' F z :=
  { h with cover := fun f hf ↦ h.cover f (hX f hf) }

/-- The set `X` may be replaced by a smaller one, if the main property remains true. -/
theorem IsCond.shrink (h : IsCond K 𝓗 c N r p) {X' q' lam' : V} (hX' : X' ∈ K) (hq' : q' ∈ K)
    (hlam' : lam' ∈ K) (hqle : q' ≤ p.q) (hlamb : IsBelowAll 𝓗 lam')
    (hql : ∀ j : ℕ, (c + 1) ^ j ≤ q') (hsub : ∀ f ∈ X', f ∈ p.X)
    (hmain : Main N p.m q' lam' p.σ X' p.G) :
    IsCond K 𝓗 c N r { p with X := X', q := q', lam := lam' } ∧
      Ext N { p with X := X', q := q', lam := lam' } p :=
  ⟨{ m_mem := h.m_mem
     q_mem := hq'
     lam_mem := hlam'
     σ_mem := h.σ_mem
     X_mem := hX'
     G_mem := h.G_mem
     m_below := h.m_below
     q_below := fun H hH ↦ (h.q_below H hH).of_le hqle
     lam_below := hlamb
     q_large := hql
     lt_of_mem := fun f hf ↦ h.lt_of_mem f (hsub f hf)
     state_le := h.state_le
     state_zero := h.state_zero
     main := hmain
     row_good := h.row_good
     isFam := fun φ hφ ↦ (h.isFam φ hφ).mono hsub },
   ⟨le_rfl, hsub, fun _ _ _ ↦ rfl, le_rfl, fun _ _ ↦ rfl⟩⟩

/-! ### A demand -/

theorem ind_of_mem {X f : V} (h : f ∈ X) : ind X f = 1 := by simp [ind, h]

theorem ind_of_notMem {X f : V} (h : f ∉ X) : ind X f = 0 := by simp [ind, h]

theorem prob_mono {S : V → V} {X Y : V} (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0))
    (h : ∀ f < pw 2 N, Agree S N f → f ∈ X → f ∈ Y) : prob N X S ≤ prob N Y S := by
  refine cav_mono hS (by show_over) (by show_over) fun f hf hS ↦ ?_
  by_cases hX : f ∈ X
  · rw [ind_of_mem hX, ind_of_mem (h f hf hS hX)]
  · rw [ind_of_notMem hX]
    exact ind_nonneg _ _

/-- Lemma 6.4 (b): the set `X` can be replaced by the set of all tables in `X` that have the
intended values at all positions of one colour. -/
theorem IsCond.exists_demand (h : IsCond K 𝓗 c N r p) (hN : N ∈ K) (hc : 1 ≤ c) {d : V}
    (hd : d ∈ K) (hd0 : π₁ d ≠ 0) : ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧ p'.G = p.G ∧
      p'.rows = p.rows ∧ ∀ f ∈ p'.X, ∀ x < N, znth p.G x = d + 1 → dig 2 f x + 1 = π₁ d := by
  classical
  have hX := h.X_mem
  have hG := h.G_mem
  obtain ⟨X', hX', h₁⟩ := PredOver.exists_code (K := K) (b := pw 2 N)
    (P := fun f ↦ f ∈ p.X ∧ ∀ x < N, znth p.G x = d + 1 → dig 2 f x + 1 = π₁ d) (by show_over)
    (FunOver.mem (f := fun x ↦ pw 2 x) (by show_over) hN)
  have hsub : ∀ f ∈ X', f ∈ p.X := fun f hf ↦ ((h₁ f).mp hf).2.1
  have hq0 : 1 ≤ p.q := by simpa using h.q_large 0
  obtain ⟨q', hq'⟩ : ∃ q', p.q = q' + 1 := ⟨p.q - 1, (sub_add_self_of_le hq0).symm⟩
  have hq'K : q' ∈ K := by
    have := FunOver.mem (K := K) (f := fun x ↦ x - 1) (by show_over) h.q_mem
    rwa [hq', add_sub_self] at this
  have key := h.shrink hX' hq'K h.lam_mem (by simp [hq']) h.lam_below (fun j ↦ ?_) hsub fun Δ ↦ ?_
  · exact ⟨_, key.1, key.2, rfl, rfl, fun f hf ↦ ((h₁ f).mp hf).2.2⟩
  · have h₂ := h.q_large (j + 1)
    have h₃ : 1 ≤ (c + 1) ^ j := one_le_pow₀ (by simp)
    rw [hq', pow_succ] at h₂
    refine le_of_add_le_add_right (a := 1) (le_trans ?_ h₂)
    calc (c + 1) ^ j + 1 ≤ (c + 1) ^ j * 1 + (c + 1) ^ j * 1 := by simpa using h₃
      _ ≤ (c + 1) ^ j * c + (c + 1) ^ j * 1 := by gcongr
      _ = _ := by ring
  · -- one more colour
    obtain ⟨Δ', hΔ'⟩ := exists_code_top (f := fun t ↦ if t < q' then znth Δ t else d)
      (by show_over) p.q
    obtain ⟨i, hi, h₂, h₃⟩ := h.main Δ'
    have hq'q : q' < p.q := by simp [hq']
    refine ⟨i, hi, fun t ht x hx hxt ↦ ?_, h₃.trans (mul_le_mul_of_nonneg_right
      (prob_mono (by show_over) fun f hf hS hfX ↦ (h₁ f).mpr ⟨hf, hfX, fun x hx hxd ↦ ?_⟩)
        (RatIn.of_nonneg _))⟩
    · have h₄ := h₂ t (ht.trans hq'q) x hx
      rw [hΔ' t (ht.trans hq'q), ite_eq_left ht] at h₄
      exact h₄ hxt
    · have h₄ := h₂ q' hq'q x hx
      rw [hΔ' q' hq'q, ite_eq_right (_root_.lt_irrefl _)] at h₄
      have h₅ := h₄ hxd
      rcases hS x hx with h₆ | h₆
      · exact absurd (h₅.symm.trans h₆) hd0
      · rw [← h₆, h₅]

/-! ### Decisions -/

/-- Lemma 6.4 (c): the set `X` can be replaced by the set of all tables in `X` for which a given
function, cut off at `c`, has one fixed value. -/
theorem IsCond.exists_decide (h : IsCond K 𝓗 c N r p) (hN : N ∈ K) (hcK : c ∈ K)
    (hcb : IsBelowAll 𝓗 c) {t : V} (ht : t ∈ K) : ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧
      ∃ v ∈ K, ∀ f ∈ p'.X, min (znth t f) c = v := by
  classical
  have hX := h.X_mem
  have hG := h.G_mem
  have hσ := h.σ_mem
  have hm := h.m_mem
  have hq := h.q_mem
  have hlam := h.lam_mem
  set q' := p.q / (c + 1) with hq'
  have hc0 : 0 < c + 1 := by simp
  have hqq : (c + 1) * q' ≤ p.q := mul_div_le _ _
  -- the set of the tables with the value `v`
  let E (v f : V) : RatIn V := if f ∈ p.X ∧ min (znth t f) c = v then 1 else 0
  have hE : RatOver K fun v : Fin 2 → V ↦ E (v 0) (v 1) := by show_over
  have hq'K : q' ∈ K := FunOver.mem (K := K) (f := fun x ↦ x / (c + 1)) (by show_over) h.q_mem
  obtain ⟨v, hvK, hvc, hv⟩ : ∃ v ∈ K, v ≤ c ∧ ∀ Δ, ∃ i < p.m, (∀ t < q', ∀ x < N,
      znth p.G x = znth Δ t + 1 → row p.σ i x = π₁ (znth Δ t)) ∧
        1 ≤ cav (row p.σ i) N (E v) * (p.lam * (c + 1) : V) := by
    refine PredOver.exists_mem (P := fun v ↦ v ≤ c ∧ ∀ Δ, ∃ i < p.m, (∀ t < q', ∀ x < N,
      znth p.G x = znth Δ t + 1 → row p.σ i x = π₁ (znth Δ t)) ∧
        1 ≤ cav (row p.σ i) N (E v) * (p.lam * (c + 1) : V)) (by show_over) ?_
    by_contra! hcon
    have hE' : RatOver ⊤ fun v : Fin 2 → V ↦ E (v 0) (v 1) := by show_over
    obtain ⟨Δ, hΔ, hΔ'⟩ := PredOver.exists_least (K := ⊤) (k := 1) (P := fun Δ w ↦ ∀ i < p.m,
      (∀ t < q', ∀ x < N, znth p.G x = znth Δ t + 1 → row p.σ i x = π₁ (znth Δ t)) →
        cav (row p.σ i) N (E (w 0)) * (p.lam * (c + 1) : V) < 1) (by show_over)
    -- one list of colours for all values
    obtain ⟨Δ', hΔ''⟩ := exists_code_top (f := fun s ↦ znth (Δ ![s / q']) (s % q'))
      (by show_over [hΔ.comp]) p.q
    obtain ⟨i, hi, h₂, h₃⟩ := h.main Δ'
    have h₄ (v : V) (hv : v < c + 1) :
        cav (row p.σ i) N (E v) * (p.lam * (c + 1) : V) < 1 := by
      refine (hΔ' ![v] (by simpa using hcon v (lt_succ_iff_le.mp hv))).1 i hi
        fun t ht x hx hxt ↦ ?_
      have hq0 : 0 < q' := (zero_le (a := t)).trans_lt ht
      have hs : t + q' * v < p.q := (lt_add_mul ht hv).trans_le (by rwa [mul_comm])
      have h₅ := h₂ (t + q' * v) hs x hx
      rw [hΔ'' _ hs, div_add_mul_self' _ _ hq0, div_eq_zero_of_lt _ ht, zero_add,
        mod_add_mul' _ _ hq0, mod_eq_self_of_lt ht] at h₅
      exact h₅ hxt
    have h₅ : isum (fun v ↦ cav (row p.σ i) N (E v)) (c + 1) = prob N p.X (row p.σ i) := by
      rw [← cav_isum (by show_over) hE']
      refine cav_congr (fun _ _ ↦ rfl) fun f hf ↦ ?_
      by_cases hfX : f ∈ p.X
      · rw [ind_of_mem hfX, ← isum_ite_eq (n := c + 1) (a := min (znth t f) c) 1
          (lt_succ_iff_le.mpr (min_le_right _ _))]
        exact isum_congr fun v _ ↦ by simp only [E, hfX, true_and, eq_comm]
      · rw [ind_of_notMem hfX]
        exact isum_eq_zero fun v _ ↦ by simp [E, hfX]
    have h₆ := isum_lt (n := c + 1) hc0 h₄ (by show_over)
    rw [isum_mul_right _ (by show_over), h₅] at h₆
    push_cast at h₆
    have h₇ : (0 : RatIn V) < c + 1 := by exact_mod_cast hc0
    nlinarith
  obtain ⟨X', hX', h₁⟩ := PredOver.exists_code (K := K) (b := pw 2 N)
    (P := fun f ↦ f ∈ p.X ∧ min (znth t f) c = v) (by show_over)
      (FunOver.mem (f := fun x ↦ pw 2 x) (by show_over) hN)
  have hsub : ∀ f ∈ X', f ∈ p.X := fun f hf ↦ ((h₁ f).mp hf).2.1
  have key := h.shrink (q' := q') (lam' := p.lam * (c + 1)) hX' hq'K
    (FunOver.mem (f := fun x ↦ x * (c + 1)) (by show_over) h.lam_mem) (div_le _ _)
      (fun H hH ↦ (h.lam_below H hH).mul ((hcb H hH).add .one)) (fun j ↦ ?_) hsub fun Δ ↦ ?_
  · exact ⟨_, key.1, key.2, v, hvK, fun f hf ↦ ((h₁ f).mp hf).2.2⟩
  · rw [← div_mul_left ((c + 1) ^ j) hc0, ← pow_succ]
    exact div_monotone (h.q_large (j + 1)) _
  · obtain ⟨i, hi, h₂, h₃⟩ := hv Δ
    refine ⟨i, hi, h₂, h₃.trans (le_of_eq (congrArg (· * _) ?_))⟩
    refine cav_congr (fun _ _ ↦ rfl) fun f hf ↦ ?_
    by_cases h₄ : f ∈ p.X ∧ min (znth t f) c = v
    · rw [ind_of_mem ((h₁ f).mpr ⟨hf, h₄⟩)]; exact ite_eq_left h₄
    · rw [ind_of_notMem fun h ↦ h₄ ((h₁ f).mp h).2]; exact ite_eq_right h₄

end P0027
