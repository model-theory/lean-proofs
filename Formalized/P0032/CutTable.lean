module

public import Formalized.P0032.GoodCut

/-!
# P0032: tables of truth values

Let `T` be a predicate on a model of Peano arithmetic. We think of `T ⟪k, z⟫` as "`z` belongs to the
truth set with the number `k`". The truth sets with standard numbers are the ones of
`Formalized.P0028.SimpleTruth`: the truth set `k` decides all formulas whose rank is at most `k`.
The table `cutTable T s u` codes the truth values at `u` of the formulas with the numbers `k < s`,
for all parameters `i < s`. The formula with the number `k` is read in the truth set `2 k + 1`,
whatever `s` is; this is enough, because its rank is at most `2 k + 1`.

If `T` is right for all standard numbers, and if the tables exist up to a nonstandard number `e`
(`P0032.IsTruth`), then the tables have the properties of a good cut that do not depend on the cut:
the tables with standard numbers are definable and decide all formulas, a table with a larger number
decides the ones with smaller numbers, and the tables with the number `s` are smaller than
`2 ^ ⟪s, s⟫`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

open P0028.Simple

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The place of the truth sets for the formula with the number `π₁ w` at `u` with the parameter
`π₂ w`. -/
noncomputable def place (u w : M) : M := ⟪π₁ w, u ∷ π₂ w ∷ 0⟫

@[definable_rule]
protected theorem DefFun.place {n : ℕ} {f g : (Fin n → M) → M} (hf : DefFun f) (hg : DefFun g) :
    DefFun fun v ↦ place (f v) (g v) := by
  unfold P0032.place
  exact (hg.pi₁).pair (hf.adjoin (hg.pi₂.adjoin .zero))

theorem aut_place {g : Equiv.Perm M} (hg : g ∈ aut M) (u w : M) :
    g (place u w) = place (g u) (g w) :=
  DefFun.aut₂ (f := fun u w ↦ place u w) (by show_definable) hg u w

/-- The truth sets decide the formulas of small rank. -/
theorem eval_place (φ : ArithmeticSemisentence 2) (u i : M) {n : ℕ} (h : rank φ ≤ n) :
    M ⊧/![place u ⟪(⌜φ⌝ : M), i⟫] (truthFormula n) ↔ M ⊧/![u, i] φ := by
  rw [← eval_truthFormula_iff n φ ![u, i] h]
  simp [place, Matrix.vecHead, Matrix.vecTail]

/-! ### The tables -/

/-- The element `D` codes the table with the number `s` at `u`. -/
def IsTable (T : M → Prop) (s u D : M) : Prop :=
  ∀ p, p ∈ D ↔ π₁ p < s ∧ π₂ p < s ∧ T ⟪2 * π₁ p + 1, place u p⟫

/-- The table with the number `s` at `u`. -/
noncomputable def cutTable (T : M → Prop) (s u : M) : M :=
  open Classical in if h : ∃ D, IsTable T s u D then h.choose else 0

theorem IsTable.unique {T : M → Prop} {s u D D' : M} (h : IsTable T s u D)
    (h' : IsTable T s u D') : D = D' :=
  mem_ext fun p ↦ (h p).trans (h' p).symm

theorem isTable_cutTable {T : M → Prop} {s u : M} (h : ∃ D, IsTable T s u D) :
    IsTable T s u (cutTable T s u) := by
  classical
  have h₁ : cutTable T s u = h.choose := dite_eq_left h
  rw [h₁]
  exact h.choose_spec

/-- The graph of the function `cutTable T`. -/
theorem eq_cutTable_iff {T : M → Prop} {s u D : M} :
    D = cutTable T s u ↔ IsTable T s u D ∨ (∀ D, ¬IsTable T s u D) ∧ D = 0 := by
  classical
  by_cases h : ∃ D, IsTable T s u D
  · refine ⟨fun h₁ ↦ .inl (h₁ ▸ isTable_cutTable h), ?_⟩
    rintro (h₁ | h₁)
    exacts [h₁.unique (isTable_cutTable h), absurd h (by simpa using h₁.1)]
  · rw [show cutTable T s u = 0 from dite_eq_right h]
    have h₁ : ∀ D, ¬IsTable T s u D := by simpa using h
    simp [h₁]

/-- A table with a larger number decides the ones with smaller numbers. -/
theorem cutTable_eq_of_le {T : M → Prop} {s s' : M} (hs : s ≤ s')
    (h : ∀ u, ∃ D, IsTable T s u D) (h' : ∀ u, ∃ D, IsTable T s' u D) {u u' : M}
    (hu : cutTable T s' u = cutTable T s' u') : cutTable T s u = cutTable T s u' := by
  refine mem_ext fun p ↦ ?_
  rw [isTable_cutTable (h u), isTable_cutTable (h u')]
  refine and_congr_right fun h₁ ↦ and_congr_right fun h₂ ↦ ?_
  have h₃ : p ∈ cutTable T s' u ↔ p ∈ cutTable T s' u' := by rw [hu]
  rw [isTable_cutTable (h' u), isTable_cutTable (h' u')] at h₃
  simpa [h₁.trans_le hs, h₂.trans_le hs] using h₃

/-- `T` is right for all standard numbers, and the tables exist up to the nonstandard number `e`. -/
structure IsTruth (T : M → Prop) (e : M) : Prop where
  nonstandard : IsNonstandardElement e
  eval (k : ℕ) (z : M) : T ⟪(k : M), z⟫ ↔ M ⊧/![z] (truthFormula k)
  exists_table {s : M} (hs : s ≤ e) (u : M) : ∃ D, IsTable T s u D

namespace IsTruth

variable {T : M → Prop} {e : M} (h : IsTruth T e)

include h

theorem mem_iff {s u p : M} (hs : s ≤ e) :
    p ∈ cutTable T s u ↔ π₁ p < s ∧ π₂ p < s ∧ T ⟪2 * π₁ p + 1, place u p⟫ :=
  isTable_cutTable (h.exists_table hs u) p

/-- The tables with the number `s` are elements below `2 ^ ⟪s, s⟫`. -/
theorem lt_exp {s : M} (hs : s ≤ e) (u : M) : cutTable T s u < Exp.exp ⟪s, s⟫ := by
  refine lt_exp_iff.mpr fun p hp ↦ ?_
  obtain ⟨h₁, h₂, -⟩ := (h.mem_iff hs).mp hp
  rw [← pair_unpair p]
  exact pair_lt_pair h₁ h₂

theorem mono {s s' : M} (hs : s ≤ s') (hs' : s' ≤ e) {u u' : M} :
    cutTable T s' u = cutTable T s' u' → cutTable T s u = cutTable T s u' :=
  cutTable_eq_of_le hs (h.exists_table (hs.trans hs')) (h.exists_table hs')

/-- The formula `φ` is decided by all tables with a number `s > ⌜φ⌝`, for the parameters `i < s`. -/
theorem eval_iff (φ : ArithmeticSemisentence 2) {i s : M} (hs : s ≤ e) (hφ : (⌜φ⌝ : M) < s)
    (hi : i < s) (u : M) : ⟪(⌜φ⌝ : M), i⟫ ∈ cutTable T s u ↔ M ⊧/![u, i] φ := by
  have h₁ : (2 * ⌜φ⌝ + 1 : M) = ((2 * (⌜φ⌝ : ℕ) + 1 : ℕ) : M) := by
    push_cast
    simp
  have h₂ : rank φ ≤ 2 * (⌜φ⌝ : ℕ) + 1 :=
    (rank_le φ).trans (by have := complexity_le_quote φ; omega)
  rw [h.mem_iff hs]
  simp only [pi₁_pair, pi₂_pair, hφ, hi, true_and]
  rw [h₁, h.eval, eval_place φ u i h₂]

/-- For standard `m` the table `cutTable T m` is definable without parameters. -/
theorem defFun (m : ℕ) : DefFun fun v : Fin 1 → M ↦ cutTable T m (v 0) := by
  have hm : (m : M) ≤ e := (h.nonstandard m).le
  refine .graph (.congr (P := fun w : Fin 2 → M ↦ ∀ p, p ∈ w 0 ↔ π₂ p < m ∧
    ∃ k : Fin m, π₁ p = ((k : ℕ) : M) ∧ M ⊧/![place (w 1) p] (truthFormula (2 * k + 1)))
      (by show_definable) fun w ↦ ?_)
  have h₁ (p u : M) : (π₂ p < m ∧ ∃ k : Fin m, π₁ p = ((k : ℕ) : M) ∧
      M ⊧/![place u p] (truthFormula (2 * k + 1))) ↔ p ∈ cutTable T m u := by
    rw [h.mem_iff hm]
    have h₂ (k : ℕ) (z : M) : M ⊧/![z] (truthFormula (2 * k + 1)) ↔ T ⟪2 * (k : M) + 1, z⟫ := by
      rw [← h.eval]
      push_cast
      rfl
    constructor
    · rintro ⟨hp, k, hk, hT⟩
      rw [hk]
      exact ⟨by exact_mod_cast k.2, hp, (h₂ k _).mp hT⟩
    · rintro ⟨hk, hp, hT⟩
      obtain ⟨k, hk'⟩ := eq_nat_of_lt_nat hk
      rw [hk'] at hk hT
      exact ⟨hp, ⟨k, by exact_mod_cast hk⟩, hk', (h₂ k _).mpr hT⟩
  constructor
  · intro hw
    exact mem_ext fun p ↦ (hw p).trans (h₁ p (w 1))
  · intro hw p
    rw [hw]
    exact (h₁ p (w 1)).symm

/-- Every formula in one variable is decided by the tables with some standard number. -/
theorem decides (φ : ArithmeticSemisentence 1) : ∃ m : ℕ, ∀ u u' : M,
    cutTable T m u = cutTable T m u' → (M ⊧/![u] φ ↔ M ⊧/![u'] φ) := by
  let φ' : ArithmeticSemisentence 2 := φ ⇜ ![#0]
  have hφ' (u : M) : M ⊧/![u, 0] φ' ↔ M ⊧/![u] φ := by
    simp only [φ', Semiformula.eval_substs]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e φ) (funext fun i ↦ ?_))
    rw [Subsingleton.elim i 0]
    simp
  refine ⟨(⌜φ'⌝ : ℕ) + 1, fun u u' hu ↦ ?_⟩
  have key (u : M) := h.eval_iff φ' (i := 0) (s := (((⌜φ'⌝ : ℕ) + 1 : ℕ) : M))
    (h.nonstandard _).le (by simp) (by simp) u
  rw [← hφ', ← hφ', ← key, ← key, hu]

end IsTruth

end P0032
