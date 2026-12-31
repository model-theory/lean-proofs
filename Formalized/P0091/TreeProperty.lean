module

public import Formalized.P0091.StrictOrder
public import Formalized.P0091.Theory
public import Mathlib.ModelTheory.Graph
import Mathlib.Algebra.Order.Ring.Rat

/-!
# The tree property and the strong order properties

A linear order is a random order, and so it gives a structure of the class, without arrows. This
structure embeds into a model of the theory. In a model that contains the rational numbers with
their order we find the tree property and the strong order properties.
Only the relation symbols of arity two for the label `1` are used. They say that `x < y` is very
likely.

* `P0091.not_cycle`: a random order does not allow a short directed cycle of points `a₀, a₁, …`
  such that every inequality `aᵢ < aᵢ₊₁` is very likely.
* `P0091.hasStrongOrderProperty_theory`: the theory has the property SOPₙ for every `n ≥ 1`, in the
  sense of `FirstOrder.Language.Theory.HasStrongOrderProperty`.
* `P0091.graphHom`: a map from the language with a single binary relation symbol to the language of
  the construction.
* `P0091.treeFormula`, `P0091.exists_hasTreePropertyIn`: the formula `y₁ < x < y₂` has the tree
  property, already in the language with one binary relation symbol. The parameters are nested
  intervals of rational numbers.
-/

@[expose] public noncomputable section

namespace P0091

open FirstOrder Language Structure Function Rounded

/-! ### Linear orders in models of the theory -/

/-- The usual order of the rational numbers. -/
def ratLin : Lin ℚ := ⟨(· < ·), lt_irrefl, fun _ _ _ => lt_trans, fun _ _ => lt_or_gt_of_ne⟩

/-- There is a model of the theory that contains the rational numbers such that the label of a pair
`(x, y)` with `x < y` always stands for the probability `1`. -/
theorem exists_model_rat : ∃ (M : Type) (_ : lang.Structure M) (_ : Nonempty M) (_ : M ⊨ theory)
    (E : Frame M) (i : ℚ → M), E.toLabelling.Fits ∧
      ∀ (k : ℕ) {x y : ℚ}, x < y → E.lab k ![i x, i y] = Fin.last _ := by
  obtain ⟨F, -, hF⟩ := Frame.exists_ofLin ratLin
  obtain ⟨M, h₁, h₂, h₃, E, i, hE, hi⟩ := F.exists_model
  refine ⟨M, h₁, h₂, h₃, E, i, hE, fun k x y hxy => ?_⟩
  rw [← comp_pair, hi.lab]
  exact (hF k _).1 (Lin.chain_pair.2 hxy)

/-- **There are no short cycles.** Let `a₀, a₁, …, aₙ = a₀` be a cycle of points in a frame, and
suppose that the label of precision `k` of every pair `(aᵢ, aᵢ₊₁)` stands for the probability `1`.
Then `n` is not small, compared with `1 / rad k`. -/
theorem not_cycle {M : Type*} (E : Frame M) {n k : ℕ} (hn : 0 < n) (hk : n * (3 / 2 * rad k) < 1)
    {a : ℕ → M} (ha : a n = a 0) : ¬ ∀ i < n, E.lab k ![a i, a (i + 1)] = Fin.last _ := by
  intro h
  have h₁ := E.ord.one_le_sum_cycle hn ha
  have h₂ : ∑ i ∈ Finset.range n, (1 - E.ord.p ![a i, a (i + 1)]) ≤
      ∑ _i ∈ Finset.range n, 3 / 2 * rad k := Finset.sum_le_sum fun i hi => by
    have := E.abs_err_le k ![a i, a (i + 1)]
    rw [h i (Finset.mem_range.1 hi), val_last, abs_le] at this
    linarith [this.1]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₂
  linarith

/-! ### The strong order properties -/

/-- **The theory has the property SOPₙ for all `n ≥ 1`**, in the sense of
`Theory.HasStrongOrderProperty`. The formula says that the probability of `x < y` has a rounded
value of `1`, for a sufficiently high precision. -/
theorem hasStrongOrderProperty_theory {n : ℕ} (hn : 1 ≤ n) : theory.HasStrongOrderProperty n := by
  obtain ⟨M, _, _, _, E, i, hE, hi⟩ := exists_model_rat
  let φ : lang.Formula (Fin 1 ⊕ Fin 1) :=
    (labelSymb 0 (Fin.last _ : Label n)).formula ![Term.var (.inl 0), Term.var (.inr 0)]
  have hφ (x y : Fin 1 → M) : φ.Realize (Sum.elim x y) ↔ E.lab n ![x 0, y 0] = Fin.last _ := by
    rw [hE.realize_label]
    refine Eq.congr_left (congrArg _ (funext fun j => ?_))
    revert j
    simp [Fin.forall_fin_two]
  refine ⟨1, φ, M, inferInstance, inferInstance, inferInstance, ⟨fun j _ => i j, ?_⟩, ?_⟩
  · exact fun j j' h => (hφ _ _).2 (hi n (Nat.cast_lt.2 h))
  · rintro ⟨a, ha, h⟩
    refine not_cycle E (n := n) (k := n) hn ?_ (a := fun j => a j 0) (congrFun ha 0) fun j hj =>
      (hφ _ _).1 (h j hj)
    have h₁ : (n : ℝ) * (1 / 2) ^ n ≤ 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast n.lt_two_pow_self.le
    calc (n : ℝ) * (3 / 2 * rad n) = n * (1 / 2) ^ n * (3 / 64) := by
          rw [rad, pow_add]
          ring
      _ < 1 := by linarith

/-! ### The tree property -/

/-- The map to the language of the construction from the language with a single binary relation
symbol. The relation says that the probability of `x < y` has the rounded value `1`, for the
precision `0`. -/
def graphHom : Language.graph →ᴸ lang where
  onFunction := fun {_} (f : Empty) => f.elim
  onRelation := fun {n} (r : graphRel n) => match n, r with
    | _, .adj => labelSymb 0 (Fin.last _ : Label 0)

/-- The formula `y₁ < x ∧ x < y₂`, in the language with a single binary relation symbol. -/
def treeFormula : Language.graph.Formula (Fin 1 ⊕ Fin 2) :=
  adj.formula₂ (Term.var (.inr 0)) (Term.var (.inl 0)) ⊓
    adj.formula₂ (Term.var (.inl 0)) (Term.var (.inr 1))

/-- The child number `i` of an interval `(x, y)` of rational numbers. The children lie inside the
interval, and their closures are disjoint. -/
def child (I : ℚ × ℚ) (i : ℕ) : ℚ × ℚ :=
  (I.2 - (I.2 - I.1) / (2 * i + 2), I.2 - (I.2 - I.1) / (2 * i + 3))

/-- The interval that belongs to a finite sequence of natural numbers. -/
def interval (s : List ℕ) : ℚ × ℚ := s.foldl child (0, 1)

theorem interval_append (s : List ℕ) (i : ℕ) : interval (s ++ [i]) = child (interval s) i := by
  rw [interval, List.foldl_append]
  rfl

theorem child_fst_lt_snd {I : ℚ × ℚ} (h : I.1 < I.2) (i : ℕ) : (child I i).1 < (child I i).2 :=
  sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.2 h) (by positivity) (by linarith)) _

theorem child_snd_lt_fst {I : ℚ × ℚ} (h : I.1 < I.2) {i j : ℕ} (hij : i < j) :
    (child I i).2 < (child I j).1 := by
  have : (i : ℚ) + 1 ≤ j := by exact_mod_cast hij
  exact sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.2 h) (by positivity) (by linarith)) _

theorem interval_fst_lt_snd (s : List ℕ) : (interval s).1 < (interval s).2 := by
  induction s using List.reverseRecOn with
  | nil => exact zero_lt_one
  | append_singleton s i ih =>
    rw [interval_append]
    exact child_fst_lt_snd ih i

theorem interval_subset {s t : List ℕ} (h : t <+: s) :
    (interval t).1 ≤ (interval s).1 ∧ (interval s).2 ≤ (interval t).2 := by
  obtain ⟨u, rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    have h := interval_fst_lt_snd (t ++ u)
    rw [← List.append_assoc, interval_append, child]
    refine ⟨ih.1.trans ?_, (sub_le_self _ (by have := sub_pos.2 h; positivity)).trans ih.2⟩
    have := div_le_self (sub_pos.2 h).le
      (show (1 : ℚ) ≤ 2 * i + 2 by linarith [i.cast_nonneg (α := ℚ)])
    linarith

/-- **The tree property.** There is a model of the theory such that the formula `y₁ < x < y₂` has
the tree property in its reduct to the language with one binary relation symbol. -/
theorem exists_hasTreePropertyIn : ∃ (M : Type) (_ : lang.Structure M) (_ : Nonempty M),
    M ⊨ theory ∧ letI := graphHom.reduct M; treeFormula.HasTreePropertyIn M := by
  obtain ⟨M, _, _, hM, E, i, hE, hi⟩ := exists_model_rat
  refine ⟨M, inferInstance, inferInstance, hM, ?_⟩
  let := graphHom.reduct M
  have hrel (x y : M) : RelMap adj ![x, y] ↔ E.lab 0 ![x, y] = Fin.last _ :=
    hE.relMap_label 0 _ _
  have hφ (x : Fin 1 → M) (y : Fin 2 → M) : treeFormula.Realize (Sum.elim x y) ↔
      E.lab 0 ![y 0, x 0] = Fin.last _ ∧ E.lab 0 ![x 0, y 1] = Fin.last _ := by
    rw [← hrel, ← hrel, treeFormula, Formula.realize_inf, Formula.realize_rel₂,
      Formula.realize_rel₂]
    rfl
  refine ⟨2, fun s => ![i (interval s).1, i (interval s).2], fun s I hI => ?_, fun s => ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨m, n, hmn, rfl⟩ := Finset.card_eq_two.1 hI
    -- two children of the same node give a cycle of length three
    have key {m n : ℕ} (hmn : m < n)
        (hm : treeFormula.Realize
          (Sum.elim x ![i (interval (s ++ [m])).1, i (interval (s ++ [m])).2]))
        (hn : treeFormula.Realize
          (Sum.elim x ![i (interval (s ++ [n])).1, i (interval (s ++ [n])).2])) : False := by
      refine not_cycle E (n := 3) (k := 0) (by norm_num) (by rw [rad_zero]; norm_num)
        (a := fun j => match j with
          | 1 => i (interval (s ++ [m])).2
          | 2 => i (interval (s ++ [n])).1
          | _ => x 0) rfl fun j hj => ?_
      match j with
      | 0 => exact ((hφ _ _).1 hm).2
      | 1 =>
        refine hi 0 ?_
        rw [interval_append, interval_append]
        exact child_snd_lt_fst (interval_fst_lt_snd s) hmn
      | 2 => exact ((hφ _ _).1 hn).1
    rcases hmn.lt_or_gt with h | h
    exacts [key h (hx m (by simp)) (hx n (by simp)), key h (hx n (by simp)) (hx m (by simp))]
  · obtain ⟨z, hz₁, hz₂⟩ := exists_between (interval_fst_lt_snd s)
    refine ⟨fun _ => i z, fun t ht _ => (hφ _ _).2 ⟨hi 0 ?_, hi 0 ?_⟩⟩
    exacts [(interval_subset ht).1.trans_lt hz₁, hz₂.trans_le (interval_subset ht).2]

/-- **The theory is not simple.** -/
theorem not_isSimple_theory : ¬ theory.IsSimple := by
  obtain ⟨M, _, _, _, h⟩ := exists_hasTreePropertyIn
  let := graphHom.reduct M
  have : graphHom.IsExpansionOn M := LHom.isExpansionOn_reduct graphHom M
  refine fun hT => hT 1 2 (graphHom.onFormula treeFormula)
    ⟨M, inferInstance, inferInstance, inferInstance, ?_⟩
  simpa only [Formula.HasTreePropertyIn, LHom.realize_onFormula] using h

end P0091
