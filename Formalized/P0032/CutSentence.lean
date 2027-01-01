module

public import Formalized.P0032.CutTable
public import Formalized.Common.MarkedModels

/-!
# P0032: one sentence that describes a good cut

We want to transfer a good cut from a saturated elementary extension to a recursively saturated
model `M`. So we have to express "`I` is a good cut with the tables `cutTable T`" by a first-order
property of the predicates `I` and `T` and of the element `e`. In the definition of a good cut some
properties are stated for all lengths `n` of tuples, where `n` is a natural number. Here we replace
`n` by an element of `I`, and tuples by the elements that code them (`P0032.IsInternalGoodCut`). For
standard `n` the two versions are equivalent (`P0032.rankCoded_iff` and the lemmas after it).

* `P0032.expressible_isInternalGoodCut`: one formula expresses the property in all models of Peano
  arithmetic with three subsets. The first two subsets are `I` and `T`.
* `P0032.IsInternalGoodCut.isGoodCut`: it implies that `I` is a good cut. The properties of a good
  cut that are about formulas follow from the recursion for the truth sets.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

open P0028.Simple

section

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Tuples of standard length -/

theorem len_tup {n : ℕ} (x : M) (y : Fin n → M) : len (tup x y) = (n : M) + 1 := by
  rw [matrixToVec_len]
  push_cast
  rfl

theorem exists_eq_tup {n : ℕ} {X : M} (h : len X = (n : M) + 1) :
    ∃ (x : M) (y : Fin n → M), X = tup x y := by
  refine ⟨nth X 0, fun k ↦ nth X ((k : ℕ) + 1), nth_ext (h.trans (len_tup _ _).symm) ?_⟩
  intro i hi
  rw [h] at hi
  obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat (n := n + 1) (by push_cast; exact hi)
  have hi' : i < n + 1 := by exact_mod_cast hi
  rcases i with _ | i
  · simp
  · have := nth_tup_succ (nth X 0) (fun k : Fin n ↦ nth X ((k : ℕ) + 1)) ⟨i, by omega⟩
    push_cast
    exact this.symm

theorem forall_len_iff {n : ℕ} {P : M → Prop} :
    (∀ X, len X = (n : M) + 1 → P X) ↔ ∀ (x : M) (y : Fin n → M), P (tup x y) := by
  refine ⟨fun h x y ↦ h _ (len_tup x y), fun h X hX ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_eq_tup hX
  exact h x y

theorem exists_len_iff {n : ℕ} {P : M → Prop} :
    (∃ X, len X = (n : M) + 1 ∧ P X) ↔ ∃ (x : M) (y : Fin n → M), P (tup x y) := by
  constructor
  · rintro ⟨X, hX, h⟩
    obtain ⟨x, y, rfl⟩ := exists_eq_tup hX
    exact ⟨x, y, h⟩
  · rintro ⟨x, y, h⟩
    exact ⟨_, len_tup x y, h⟩

theorem forall_le_natCast_iff {n : ℕ} {P : M → Prop} :
    (∀ k ≤ (n : M), P k) ↔ P 0 ∧ ∀ k : Fin n, P ((k : ℕ) + 1) := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun k ↦ h _ (by exact_mod_cast k.2)⟩
  · rintro ⟨h₁, h₂⟩ k hk
    obtain ⟨k, rfl⟩ := eq_nat_of_le_nat hk
    rcases k with _ | k
    · simpa using h₁
    · have := h₂ ⟨k, by exact_mod_cast hk⟩
      simpa using this

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem exists_tup_eq_iff {n : ℕ} {x₀ : M} {y₀ : Fin n → M} {P : M → (Fin n → M) → Prop} :
    (∃ (x : M) (y : Fin n → M), (x = x₀ ∧ ∀ k, y k = y₀ k) ∧ P x y) ↔ P x₀ y₀ := by
  simp only [← funext_iff]
  exact ⟨by rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h, fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩

/-! ### The internal versions -/

/-- The property `HasSolution` for an element `n` of the model. -/
def InternalSolution (c : M → M → M) (n m i D s z : M) : Prop :=
  ∃ X, len X = n + 1 ∧ (∀ k ≤ n, c s ⟪nth z 0, nth X 0⟫ = c s ⟪nth z k, nth X k⟫) ∧
    ∃ w, len w = n + 1 ∧ (∀ k ≤ n, nth w k = znth (nth z k) 0) ∧ c m ⟪⟪X, w⟫, i⟫ ∈ D

/-- The property `RankCoded` for an element `n` of the model. -/
def InternalRank (e : M) (c : M → M → M) (n : M) : Prop :=
  ∀ p, len p = n + 1 → ∃ f, ∀ m ≤ e, znth f m ≤ e ∧ ∀ s ≤ e,
    (s ≤ znth f m ↔ ∃ X, len X = n + 1 ∧ (∀ k ≤ n, c s (nth X 0) = c s (nth X k)) ∧
      ∀ i < s, c m ⟪X, i⟫ = c m ⟪p, i⟫)

/-- The property `TablesDecide` for an element `n` of the model. -/
def InternalDecide (I : M → Prop) (c : M → M → M) (n : M) : Prop :=
  ∀ m, I m → ∀ i, I i → ∀ D, I D → ∀ s, I s → ∃ q, I q ∧ ∀ z z', c q z = c q z' →
    (InternalSolution c n m i D s z ↔ InternalSolution c n m i D s z')

/-- The element `z` codes the tuple of the first `j` entries of the components of `p`. -/
def IsInit (n p j z : M) : Prop :=
  len z = n + 1 ∧ ∀ k ≤ n, Seq (nth z k) ∧ lh (nth z k) = j ∧
    ∀ i < j, znth (nth z k) i = znth (nth p k) i

/-- The property `HasClosure` for an element `n` of the model. -/
def InternalClosure (I : M → Prop) (c : M → M → M) (n : M) : Prop :=
  ∀ p, len p = n + 1 → (∀ s, I s → ∀ k ≤ n, c s (nth p 0) = c s (nth p k)) →
    ∃ q, len q = n + 1 ∧ (∀ k ≤ n, znth (nth q k) 0 = nth p k) ∧
      (∀ s, I s → ∀ k ≤ n, c s (nth q 0) = c s (nth q k)) ∧
      (∀ m, I m → ∀ i, I i → ∀ D, I D →
        (∃ j, I j ∧ ∃ w, len w = n + 1 ∧ (∀ k ≤ n, nth w k = znth (nth q k) j) ∧
          c m ⟪⟪w, p⟫, i⟫ ∈ D) ∨
        ∃ j, I j ∧ 0 < j ∧ ∃ s, I s ∧ ∃ z, IsInit n q j z ∧ ¬InternalSolution c n m i D s z) ∧
      ∀ m, I m → ∀ j, I j → ∃ i, I i ∧ (∀ k ≤ n, znth (nth q k) i = znth (nth q 0) i) ∧
        (∃ z, IsInit n q j z ∧ z < lh (znth (nth q 0) i)) ∧
          ∀ u < lh (znth (nth q 0) i), znth (znth (nth q 0) i) u = c m u

variable {c : M → M → M} {e : M} (n : ℕ)

theorem hasSolution_iff {m i D s z : M} :
    InternalSolution c n m i D s z ↔ HasSolution n c m i D s z := by
  rw [InternalSolution, exists_len_iff]
  refine exists₂_congr fun x y ↦ and_congr ?_ ?_
  · rw [forall_le_natCast_iff]
    simp only [nth_tup_zero, nth_tup_succ, true_and]
  · simp only [exists_len_iff, forall_le_natCast_iff, nth_tup_zero, nth_tup_succ]
    exact exists_tup_eq_iff

theorem rankCoded_iff : InternalRank e c n ↔ RankCoded e c n := by
  simp only [InternalRank, RankCoded, forall_len_iff, exists_len_iff, forall_le_natCast_iff,
    nth_tup_zero, nth_tup_succ, true_and]

theorem tablesDecide_iff {I : Set M} :
    InternalDecide (· ∈ I) c n ↔ TablesDecide I c n := by
  simp only [InternalDecide, TablesDecide, hasSolution_iff]

theorem isInit_iff {a' j z : M} {b' : Fin n → M} :
    IsInit (n : M) (tup a' b') j z ↔ z = tup (init a' j) fun k ↦ init (b' k) j := by
  constructor
  · rintro ⟨hz, h⟩
    obtain ⟨x, y, rfl⟩ := exists_eq_tup hz
    rw [forall_le_natCast_iff] at h
    simp only [nth_tup_zero, nth_tup_succ, ← eq_init_iff] at h
    rw [h.1, funext h.2]
  · rintro rfl
    refine ⟨len_tup _ _, forall_le_natCast_iff.mpr ?_⟩
    simp only [nth_tup_zero, nth_tup_succ, ← eq_init_iff, implies_true, and_self]

theorem hasClosure_iff {I : Set M} : InternalClosure (· ∈ I) c n ↔ HasClosure I c n := by
  simp only [InternalClosure, HasClosure, forall_len_iff, exists_len_iff, forall_le_natCast_iff,
    nth_tup_zero, nth_tup_succ, true_and, isInit_iff, hasSolution_iff, exists_eq_left,
    exists_tup_eq_iff]
  simp only [and_assoc]

/-! ### Internal good cuts -/

/-- The first-order version of a good cut: the properties of the predicates `I` and `T` and of the
element `e` that we transfer. The predicate `T` contains the truth sets, and the tables are
`cutTable T`. -/
structure IsInternalGoodCut (I T : M → Prop) (e : M) : Prop where
  lt_mem : ∀ x y, I y → x < y → I x
  exp_mem : ∀ x, I x → I (Exp.exp x)
  pair_mem : ∀ x y, I x → I y → I ⟪x, y⟫
  zero_mem : I 0
  succ_mem : ∀ x, I x → I (x + 1)
  notMem : ¬I e
  exists_bound : ∀ f, ∃ b, ¬I b ∧ ∀ i, I i → I (znth f i) ∨ b < znth f i
  truth_zero : ∀ z, T ⟪0, z⟫ ↔ M ⊧/![z] (truthFormula 0)
  truth_succ : ∀ k, I k → ∀ z,
    (T ⟪k + 1, z⟫ ↔ ∃ w, M ⊧/![z, w] stepFormula ∧ ¬T ⟪k, w⟫)
  exists_table : ∀ s ≤ e, ∀ u, ∃ D, IsTable T s u D
  exists_code : ∀ s, I s → ∀ b, ∃ f, ∀ u < b, znth f u = cutTable T s u
  rank : ∀ n, I n → InternalRank e (cutTable T) n
  decide : ∀ n, I n → InternalDecide I (cutTable T) n
  closure : ∀ n, I n → InternalClosure I (cutTable T) n

/-- An internal good cut is a good cut. -/
theorem IsInternalGoodCut.isGoodCut {I : Set M} {T : M → Prop} {e : M}
    (h : IsInternalGoodCut (· ∈ I) T e) : IsGoodCut I e (cutTable T) := by
  have hnat (n : ℕ) : (n : M) ∈ I := by
    induction n with
    | zero => simpa using h.zero_mem
    | succ n ih => simpa using h.succ_mem _ ih
  have hlt {i : M} (hi : i ∈ I) : i < e := by
    refine lt_of_not_ge fun h' ↦ h.notMem ?_
    rcases h'.lt_or_eq with h' | rfl
    exacts [h.lt_mem _ _ hi h', hi]
  have hT : IsTruth T e := by
    refine ⟨fun n ↦ hlt (hnat n), fun k ↦ ?_, fun hs ↦ h.exists_table _ hs⟩
    induction k with
    | zero => simpa using h.truth_zero
    | succ k ih =>
      intro z
      push_cast
      rw [h.truth_succ k (hnat k), eval_truthFormula_succ]
      simp only [eval_stepFormula, ih]
  refine
    { lt_mem := h.lt_mem _ _
      exp_mem := h.exp_mem _
      pair_mem := h.pair_mem _ _
      natCast_mem := hnat
      notMem := h.notMem
      exists_bound := h.exists_bound
      eval_iff := fun φ i hi ↦ ?_
      eval_iff_nat := hT.decides
      invariant := hT.defFun
      exists_lt := fun {s} hs ↦ ⟨_, h.exp_mem _ (h.pair_mem _ _ hs hs), hT.lt_exp (hlt hs).le⟩
      mono := hT.mono
      exists_code := fun hs ↦ h.exists_code _ hs
      exists_rank := fun n ↦ (rankCoded_iff n).mp (h.rank n (hnat n))
      exists_decides := fun n ↦ (tablesDecide_iff n).mp (h.decide n (hnat n))
      exists_closed := fun n ↦ (hasClosure_iff n).mp (h.closure n (hnat n)) }
  have hs : Exp.exp ⟪(⌜φ⌝ : M), i⟫ ∈ I :=
    h.exp_mem _ (h.pair_mem _ _ (by simpa using hnat (⌜φ⌝ : ℕ)) hi)
  refine ⟨_, hs, fun u u' hu ↦ ?_⟩
  have key (u : M) := hT.eval_iff φ (hlt hs).le ((le_pair_left _ _).trans_lt (lt_exp _))
    ((le_pair_right _ _).trans_lt (lt_exp _)) u
  rw [← key, ← key, hu]

end

/-! ### The property is expressible -/

section

variable {n : ℕ}

@[definable_rule]
protected theorem ExpressibleFun.cutTable {f g : ∀ K : MarkedModel, (Fin n → K) → K}
    (hf : ExpressibleFun f) (hg : ExpressibleFun g) :
    ExpressibleFun fun K v ↦ cutTable (K.mark 1) (f K v) (g K v) := by
  refine .app₂ (s := fun K x y ↦ P0032.cutTable (K.mark 1) x y) hf hg (.congr (R := fun K w ↦
    IsTable (K.mark 1) (w 1) (w 2) (w 0) ∨ (∀ D, ¬IsTable (K.mark 1) (w 1) (w 2) D) ∧ w 0 = 0) ?_
      fun K w ↦ eq_cutTable_iff.symm)
  show_definable [IsTable, place]

/-- **The long formula.** One formula of the language with three more predicates says, in all models
of Peano arithmetic, that the first subset is a good cut whose tables are given by the second
subset. -/
theorem expressible_isInternalGoodCut : Expressible fun K (v : Fin 1 → K) ↦
    IsInternalGoodCut (K.mark 0) (K.mark 1) (v 0) := by
  refine .congr (R := fun K v ↦
    (∀ x y, K.mark 0 y → x < y → K.mark 0 x) ∧
    (∀ x, K.mark 0 x → K.mark 0 (Exp.exp x)) ∧
    (∀ x y, K.mark 0 x → K.mark 0 y → K.mark 0 ⟪x, y⟫) ∧
    K.mark 0 0 ∧
    (∀ x, K.mark 0 x → K.mark 0 (x + 1)) ∧
    ¬K.mark 0 (v 0) ∧
    (∀ f, ∃ b, ¬K.mark 0 b ∧ ∀ i, K.mark 0 i → K.mark 0 (znth f i) ∨ b < znth f i) ∧
    (∀ z, K.mark 1 ⟪0, z⟫ ↔ K ⊧/![z] (truthFormula 0)) ∧
    (∀ k, K.mark 0 k → ∀ z,
      (K.mark 1 ⟪k + 1, z⟫ ↔ ∃ w, K ⊧/![z, w] stepFormula ∧ ¬K.mark 1 ⟪k, w⟫)) ∧
    (∀ s ≤ v 0, ∀ u, ∃ D, IsTable (K.mark 1) s u D) ∧
    (∀ s, K.mark 0 s → ∀ b, ∃ f, ∀ u < b, znth f u = cutTable (K.mark 1) s u) ∧
    (∀ n, K.mark 0 n → InternalRank (v 0) (cutTable (K.mark 1)) n) ∧
    (∀ n, K.mark 0 n → InternalDecide (K.mark 0) (cutTable (K.mark 1)) n) ∧
    ∀ n, K.mark 0 n → InternalClosure (K.mark 0) (cutTable (K.mark 1)) n) ?_ fun K v ↦ ?_
  · show_definable [IsTable, place, InternalRank, InternalDecide, InternalClosure,
      InternalSolution, IsInit]
  · constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩

@[definable_rule]
protected theorem Expressible.isInternalGoodCut {f : ∀ K : MarkedModel, (Fin n → K) → K}
    (hf : ExpressibleFun f) :
    Expressible fun K v ↦ IsInternalGoodCut (K.mark 0) (K.mark 1) (f K v) :=
  .app₁ (R := fun K x ↦ IsInternalGoodCut (K.mark 0) (K.mark 1) x) hf
    expressible_isInternalGoodCut

end

end P0032
