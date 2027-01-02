module

public import Formalized.P0026.Ren
public import Formalized.P0026.Kernel
public import Formalized.P0026.Marks

/-!
# P0026: the frame of the relational sentences with constants

The sentences of the relational language `Lr` with constants from a model `M` form a `Frame` in the
sense of `Kernel.lean`: the negation is `neg Lr`, the immediate subsentences are given by `Sub`, and
a sentence is positive (`Pos`) if it is a disjunction, an existential sentence, `⊥`, or a false
atomic or negated atomic sentence. The shape of a sentence is its translation into `ℒₒᵣ` in which
all constants are replaced by the same one; a sentence and its negation have the same shape.

* `good_frame`: the frame has the properties which the construction in `Kernel.lean` uses, for every
  partial truth class with the properties `MarkAxioms`.
* `frameSyntax_defines`: the frame is defined by the same formulas `frameSyntax` in all models.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ## Definitions -/

/-- `y` is an immediate subsentence of `x`. -/
def Sub (x y : M) : Prop :=
  (∃ q, x = y ^⋏ q ∨ x = q ^⋏ y ∨ x = y ^⋎ q ∨ x = q ^⋎ y) ∨
    ∃ q a, (x = ^∀ q ∨ x = ^∃ q) ∧ y = substs1 Lr (^&a) q

/-- `x` is a false atomic sentence or the negation of a true one. -/
def FalseAtom (x : M) : Prop :=
  (∃ a b, a ≠ b ∧ x = ^rel 2 ⌜Lr.eq⌝ ?[^&a, ^&b]) ∨
  (∃ a, x = ^nrel 2 ⌜Lr.eq⌝ ?[^&a, ^&a]) ∨
  (∃ a b c, a + b ≠ c ∧ x = ^rel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c]) ∨
  (∃ a b, x = ^nrel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&(a + b)]) ∨
  (∃ a b c, a * b ≠ c ∧ x = ^rel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c]) ∨
  (∃ a b, x = ^nrel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&(a * b)])

/-- The sentence `x` is true if and only if one of its immediate subsentences is. -/
def Pos (x : M) : Prop := (∃ p q, x = p ^⋎ q) ∨ (∃ q, x = ^∃ q) ∨ x = ^⊥ ∨ FalseAtom x

/-- A formula and its negation have the same norm. -/
noncomputable def norm (v : M) : M := min v (neg ℒₒᵣ v)

/-- The shape of a sentence: all constants are replaced by the same one, up to negation. -/
noncomputable def shape (x : M) : M := norm (ren 0 x)

/-- The shapes of the immediate subsentences, computed from the shape `u` of a sentence: for a
conjunction or a disjunction the norm of the first and of the second part, for a quantified sentence
the norm of the instance for the constant `^&0`. -/
noncomputable def kid : Fin 3 → M → M :=
  ![fun u ↦ norm (π₁ (π₂ (u - 1))), fun u ↦ norm (π₂ (π₂ (u - 1))),
    fun u ↦ norm (substs1 ℒₒᵣ (^&0) (π₂ (u - 1)))]

/-- The frame of the sentences of `Lr` with constants from `M`, with the partial truth class `P 1`
and its domain `P 0`. -/
noncomputable def frame (P : Fin 3 → M → Prop) : Frame M where
  sent := IsFormula Lr
  pos := Pos
  sub := Sub
  neg := neg Lr
  shape := shape
  kid := kid
  lt u v := formulaComplexity ℒₒᵣ u < formulaComplexity ℒₒᵣ v
  dom := P 0
  tr := P 1

/-- The properties of the partial truth class `P 1` with domain `P 0` and of the cut `P 2` that are
transferred to elementarily equivalent structures. Here a cut is a set of numbers that contains `0`
and is closed under successor. A sentence belongs to the domain if its constants can be listed by a
vector with a length in the cut. -/
structure MarkAxioms (P : Fin 3 → M → Prop) : Prop where
  sent {x : M} : P 0 x → IsFormula Lr x
  dom_neg {x : M} : P 0 x → P 0 (neg Lr x)
  dom_sub {x y : M} : P 0 x → Sub x y → P 0 y
  tr_neg {x : M} : P 0 x → (P 1 (neg Lr x) ↔ ¬P 1 x)
  tr_pos {x : M} : P 0 x → Pos x → (P 1 x ↔ ∃ y, Sub x y ∧ P 1 y)
  cut_zero : P 2 0
  cut_succ {n : M} : P 2 n → P 2 (n + 1)
  few {n v x : M} : P 2 n → len v ≤ n → IsFormula Lr x →
    (∀ a, a ∈ freeVariables Lr x → ∃ i < len v, v.[i] = a) → P 0 x
  disj {S δ : M} : P 0 δ → IsDisjunctionOf S δ → (P 1 δ ↔ ∃ σ, σ ∈ S ∧ P 1 σ)
  dom_disj {S δ σ : M} : P 0 δ → IsDisjunctionOf S δ → σ ∈ S → P 0 σ

variable {a b c p q x y v : M}

/-! ## The sentences of `Lr` with constants -/

/-- The terms of `Lr` without bound variables are the constants. -/
lemma isTerm_Lr_iff {t : M} : IsSemiterm Lr 0 t ↔ ∃ a, t = ^&a := by
  constructor
  · intro h
    rcases h.case with ⟨z, hz, rfl⟩ | ⟨a, rfl⟩ | ⟨k, f, v, hf, -, -⟩
    · simp at hz
    · exact ⟨a, rfl⟩
    · exact absurd hf not_isFunc_Lr
  · rintro ⟨a, rfl⟩
    simp

/-- The pairs of terms of `Lr` without bound variables are the pairs of constants. -/
lemma isTermVec_Lr_two_iff : IsSemitermVec Lr 2 0 v ↔ ∃ a b, v = ?[^&a, ^&b] := by
  constructor
  · intro h
    obtain ⟨s, t, rfl⟩ := eq_doubleton_of_len_eq_two.mp h.lh
    rw [IsSemitermVec.doubleton, isTerm_Lr_iff, isTerm_Lr_iff] at h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    simp

/-- The triples of terms of `Lr` without bound variables are the triples of constants. -/
lemma isTermVec_Lr_three_iff : IsSemitermVec Lr 3 0 v ↔ ∃ a b c, v = ?[^&a, ^&b, ^&c] := by
  have h₃ : (3 : M) = 2 + 1 := two_add_one_eq_three.symm
  constructor
  · intro h
    rcases nil_or_adjoin v with rfl | ⟨s, w, rfl⟩
    · have := h.lh
      simp at this
    · rw [h₃, IsSemitermVec.cons_iff, isTermVec_Lr_two_iff, isTerm_Lr_iff] at h
      obtain ⟨⟨a, rfl⟩, ⟨b, c, rfl⟩⟩ := h
      exact ⟨a, b, c, rfl⟩
  · rintro ⟨a, b, c, rfl⟩
    rw [h₃, IsSemitermVec.cons_iff]
    simp

lemma isFormula_Lr_eq : IsFormula Lr (^rel 2 ⌜Lr.eq⌝ ?[^&a, ^&b] : M) :=
  IsSemiformula.rel.mpr ⟨isRel_Lr_eq, isTermVec_Lr_two_iff.mpr ⟨a, b, rfl⟩⟩

lemma isFormula_Lr_add : IsFormula Lr (^rel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c] : M) :=
  IsSemiformula.rel.mpr ⟨isRel_Lr_add, isTermVec_Lr_three_iff.mpr ⟨a, b, c, rfl⟩⟩

lemma isFormula_Lr_mul : IsFormula Lr (^rel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c] : M) :=
  IsSemiformula.rel.mpr ⟨isRel_Lr_mul, isTermVec_Lr_three_iff.mpr ⟨a, b, c, rfl⟩⟩

/-! ## Positive sentences -/

private lemma quote_add_eq_quote_mul : (⌜Lr.add⌝ : M) = ⌜Lr.mul⌝ ↔ False := by
  rw [quote_Lr_add, quote_Lr_mul]
  exact iff_false_intro zero_ne_one

lemma pos_or : Pos (p ^⋎ q) := Or.inl ⟨p, q, rfl⟩

lemma pos_exs : Pos (^∃ p) := Or.inr (Or.inl ⟨p, rfl⟩)

lemma pos_falsum : Pos (^⊥ : M) := Or.inr (Or.inr (Or.inl rfl))

lemma not_pos_and : ¬Pos (p ^⋏ q) := by
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqAnd, qqOr, qqExs]

lemma not_pos_all : ¬Pos (^∀ p) := by
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqOr, qqAll, qqExs]

lemma not_pos_verum : ¬Pos (^⊤ : M) := by
  simp [Pos, FalseAtom, qqRel, qqNRel, qqVerum, qqFalsum, qqOr, qqExs]

lemma pos_eq_iff : Pos (^rel 2 ⌜Lr.eq⌝ ?[^&a, ^&b] : M) ↔ a ≠ b := by
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqOr, qqExs]

lemma pos_neq_iff : Pos (^nrel 2 ⌜Lr.eq⌝ ?[^&a, ^&b] : M) ↔ a = b := by
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqOr, qqExs, eq_comm]

lemma pos_add_iff : Pos (^rel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c] : M) ↔ a + b ≠ c := by
  have h := quote_add_eq_quote_mul (M := M)
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqOr, qqExs, h]

lemma pos_nadd_iff : Pos (^nrel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c] : M) ↔ a + b = c := by
  have h := quote_add_eq_quote_mul (M := M)
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqOr, qqExs, h, eq_comm]

lemma pos_mul_iff : Pos (^rel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c] : M) ↔ a * b ≠ c := by
  have h := eq_comm.trans (quote_add_eq_quote_mul (M := M))
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqOr, qqExs, h]

lemma pos_nmul_iff : Pos (^nrel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c] : M) ↔ a * b = c := by
  have h := eq_comm.trans (quote_add_eq_quote_mul (M := M))
  simp [Pos, FalseAtom, qqRel, qqNRel, qqFalsum, qqOr, qqExs, h, eq_comm]

/-- Exactly one of a sentence and its negation is positive. -/
lemma pos_neg_iff (hx : IsFormula Lr x) : Pos (neg Lr x) ↔ ¬Pos x := by
  rcases IsSemiformula.case_iff.mp hx with ⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ |
    rfl | rfl | ⟨p, q, hp, hq, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [neg_rel hR hv.isUTerm]
    rcases isRel_Lr_iff.mp hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a, b, rfl⟩ := isTermVec_Lr_two_iff.mp hv
      rw [pos_neq_iff, pos_eq_iff, not_not]
    · obtain ⟨a, b, c, rfl⟩ := isTermVec_Lr_three_iff.mp hv
      rw [pos_nadd_iff, pos_add_iff, not_not]
    · obtain ⟨a, b, c, rfl⟩ := isTermVec_Lr_three_iff.mp hv
      rw [pos_nmul_iff, pos_mul_iff, not_not]
  · rw [neg_nrel hR hv.isUTerm]
    rcases isRel_Lr_iff.mp hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a, b, rfl⟩ := isTermVec_Lr_two_iff.mp hv
      rw [pos_neq_iff, pos_eq_iff]
    · obtain ⟨a, b, c, rfl⟩ := isTermVec_Lr_three_iff.mp hv
      rw [pos_nadd_iff, pos_add_iff]
    · obtain ⟨a, b, c, rfl⟩ := isTermVec_Lr_three_iff.mp hv
      rw [pos_nmul_iff, pos_mul_iff]
  · rw [neg_verum]
    exact iff_of_true pos_falsum not_pos_verum
  · rw [neg_falsum]
    exact iff_of_false not_pos_verum (not_not_intro pos_falsum)
  · rw [neg_and hp.isUFormula hq.isUFormula]
    exact iff_of_true pos_or not_pos_and
  · rw [neg_or hp.isUFormula hq.isUFormula]
    exact iff_of_false not_pos_and (not_not_intro pos_or)
  · rw [neg_all hp.isUFormula]
    exact iff_of_true pos_exs not_pos_all
  · rw [neg_ex hp.isUFormula]
    exact iff_of_false not_pos_all (not_not_intro pos_exs)

/-! ## Immediate subsentences -/

lemma not_sub_rel {k R v : M} : ¬Sub (^rel k R v) y := by
  simp [Sub, qqRel, qqAnd, qqOr, qqAll, qqExs]

lemma not_sub_nrel {k R v : M} : ¬Sub (^nrel k R v) y := by
  simp [Sub, qqNRel, qqAnd, qqOr, qqAll, qqExs]

lemma not_sub_verum : ¬Sub ^⊤ y := by
  simp [Sub, qqVerum, qqAnd, qqOr, qqAll, qqExs]

lemma not_sub_falsum : ¬Sub ^⊥ y := by
  simp [Sub, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

lemma sub_and_iff : Sub (p ^⋏ q) y ↔ y = p ∨ y = q := by
  simp [Sub, qqAnd, qqOr, qqAll, qqExs, exists_or, eq_comm (a := y)]

lemma sub_or_iff : Sub (p ^⋎ q) y ↔ y = p ∨ y = q := by
  simp [Sub, qqAnd, qqOr, qqAll, qqExs, exists_or, eq_comm (a := y)]

lemma sub_all_iff : Sub (^∀ p) y ↔ ∃ a, y = substs1 Lr (^&a) p := by
  simp [Sub, qqAnd, qqOr, qqAll, qqExs]

lemma sub_exs_iff : Sub (^∃ p) y ↔ ∃ a, y = substs1 Lr (^&a) p := by
  simp [Sub, qqAnd, qqOr, qqAll, qqExs]

/-- The immediate subsentences of a sentence are sentences. -/
lemma isFormula_of_sub (hx : IsFormula Lr x) (h : Sub x y) : IsFormula Lr y := by
  rcases h with ⟨q, rfl | rfl | rfl | rfl⟩ | ⟨q, a, rfl | rfl, rfl⟩
  · exact (IsSemiformula.and.mp hx).1
  · exact (IsSemiformula.and.mp hx).2
  · exact (IsSemiformula.or.mp hx).1
  · exact (IsSemiformula.or.mp hx).2
  · exact IsSemiformula.substs1 (by simp) (by simpa using IsSemiformula.all.mp hx)
  · exact IsSemiformula.substs1 (by simp) (by simpa using IsSemiformula.exs.mp hx)

private lemma neg_substs1 {L : Language} [L.Encodable] [L.LORDefinable] {t : M}
    (hp : IsSemiformula L 1 p) (ht : IsSemiterm L 0 t) :
    neg L (substs1 L t p) = substs1 L t (neg L p) :=
  (substs_neg hp (IsSemitermVec.singleton.mpr ht)).symm

/-- The negation of an immediate subsentence is an immediate subsentence of the negation. -/
lemma sub_neg_neg (hx : IsFormula Lr x) (h : Sub x y) : Sub (neg Lr x) (neg Lr y) := by
  rcases h with ⟨q, rfl | rfl | rfl | rfl⟩ | ⟨q, a, rfl | rfl, rfl⟩
  · obtain ⟨hy, hq⟩ := IsSemiformula.and.mp hx
    rw [neg_and hy.isUFormula hq.isUFormula]
    exact sub_or_iff.mpr (Or.inl rfl)
  · obtain ⟨hq, hy⟩ := IsSemiformula.and.mp hx
    rw [neg_and hq.isUFormula hy.isUFormula]
    exact sub_or_iff.mpr (Or.inr rfl)
  · obtain ⟨hy, hq⟩ := IsSemiformula.or.mp hx
    rw [neg_or hy.isUFormula hq.isUFormula]
    exact sub_and_iff.mpr (Or.inl rfl)
  · obtain ⟨hq, hy⟩ := IsSemiformula.or.mp hx
    rw [neg_or hq.isUFormula hy.isUFormula]
    exact sub_and_iff.mpr (Or.inr rfl)
  · have hq : IsSemiformula Lr 1 q := by simpa using IsSemiformula.all.mp hx
    rw [neg_all hq.isUFormula, neg_substs1 hq (by simp)]
    exact sub_exs_iff.mpr ⟨a, rfl⟩
  · have hq : IsSemiformula Lr 1 q := by simpa using IsSemiformula.exs.mp hx
    rw [neg_ex hq.isUFormula, neg_substs1 hq (by simp)]
    exact sub_all_iff.mpr ⟨a, rfl⟩

/-! ## Shapes -/

lemma norm_neg (hv : IsUFormula ℒₒᵣ v) : norm (neg ℒₒᵣ v) = norm v := by
  rw [norm, norm, hv.neg_neg, min_comm]

private lemma formulaComplexity_norm (hv : IsUFormula ℒₒᵣ v) :
    formulaComplexity ℒₒᵣ (norm v) = formulaComplexity ℒₒᵣ v := by
  rcases min_choice v (neg ℒₒᵣ v) with h | h
  · rw [norm, h]
  · rw [norm, h, formulaComplexity_neg hv]

private lemma kid_norm {i : Fin 3} (h : kid i (neg ℒₒᵣ v) = kid i v) :
    kid i (norm v) = kid i v := by
  rcases min_choice v (neg ℒₒᵣ v) with h' | h'
  · rw [norm, h']
  · rw [norm, h', h]

private lemma kid_zero_and : kid 0 (p ^⋏ q) = norm p := by simp [kid, qqAnd]

private lemma kid_zero_or : kid 0 (p ^⋎ q) = norm p := by simp [kid, qqOr]

private lemma kid_one_and : kid 1 (p ^⋏ q) = norm q := by simp [kid, qqAnd]

private lemma kid_one_or : kid 1 (p ^⋎ q) = norm q := by simp [kid, qqOr]

private lemma kid_two_all : kid 2 (^∀ p) = norm (substs1 ℒₒᵣ (^&0) p) := by simp [kid, qqAll]

private lemma kid_two_exs : kid 2 (^∃ p) = norm (substs1 ℒₒᵣ (^&0) p) := by simp [kid, qqExs]

/-- A sentence and its negation have the same shape. -/
lemma shape_neg (hx : IsFormula Lr x) : shape (neg Lr x) = shape x := by
  rw [shape, shape, ren_neg hx.isUFormula, norm_neg (isSemiformula_ren hx).isUFormula]

/-- The shapes of the immediate subsentences are determined by the shape of the sentence. Since a
sentence and its negation have the same shape, only conjunctions and universal sentences have to be
considered. -/
lemma exists_shape_eq_kid (hx : IsFormula Lr x) (h : Sub x y) : ∃ i, shape y = kid i (shape x) := by
  wlog hp : ¬Pos x generalizing x y
  · rw [← shape_neg hx, ← shape_neg (isFormula_of_sub hx h)]
    exact this hx.neg (sub_neg_neg hx h) (by rwa [pos_neg_iff hx])
  rcases h with ⟨q, rfl | rfl | rfl | rfl⟩ | ⟨q, a, rfl | rfl, rfl⟩
  · obtain ⟨hy, hq⟩ := IsSemiformula.and.mp hx
    have hy' := (isSemiformula_ren (g := 0) hy).isUFormula
    have hq' := (isSemiformula_ren (g := 0) hq).isUFormula
    refine ⟨0, ?_⟩
    rw [shape, shape, ren_and hy.isUFormula hq.isUFormula, kid_norm, kid_zero_and]
    rw [neg_and hy' hq', kid_zero_or, kid_zero_and, norm_neg hy']
  · obtain ⟨hq, hy⟩ := IsSemiformula.and.mp hx
    have hy' := (isSemiformula_ren (g := 0) hy).isUFormula
    have hq' := (isSemiformula_ren (g := 0) hq).isUFormula
    refine ⟨1, ?_⟩
    rw [shape, shape, ren_and hq.isUFormula hy.isUFormula, kid_norm, kid_one_and]
    rw [neg_and hq' hy', kid_one_or, kid_one_and, norm_neg hy']
  · exact absurd pos_or hp
  · exact absurd pos_or hp
  · have hq : IsSemiformula Lr 1 q := by simpa using IsSemiformula.all.mp hx
    have hq' : IsSemiformula ℒₒᵣ 1 (ren 0 q) := isSemiformula_ren hq
    refine ⟨2, ?_⟩
    rw [shape, shape, ren_all hq.isUFormula, ren_substs1 hq, nth_zero_idx, kid_norm, kid_two_all]
    rw [neg_all hq'.isUFormula, kid_two_exs, kid_two_all, ← neg_substs1 hq' (by simp),
      norm_neg (IsSemiformula.substs1 (n := 0) (by simp) hq').isUFormula]
  · exact absurd pos_exs hp

/-- The shapes of the immediate subsentences have smaller complexity. -/
lemma formulaComplexity_shape_lt (hx : IsFormula Lr x) (h : Sub x y) :
    formulaComplexity ℒₒᵣ (shape y) < formulaComplexity ℒₒᵣ (shape x) := by
  wlog hp : ¬Pos x generalizing x y
  · rw [← shape_neg hx, ← shape_neg (isFormula_of_sub hx h)]
    exact this hx.neg (sub_neg_neg hx h) (by rwa [pos_neg_iff hx])
  have hy := isFormula_of_sub hx h
  rw [shape, shape, formulaComplexity_norm (isSemiformula_ren hx).isUFormula,
    formulaComplexity_norm (isSemiformula_ren hy).isUFormula]
  rcases h with ⟨q, rfl | rfl | rfl | rfl⟩ | ⟨q, a, rfl | rfl, rfl⟩
  · have hq := (IsSemiformula.and.mp hx).2
    rw [ren_and hy.isUFormula hq.isUFormula, formulaComplexity_and
      (isSemiformula_ren hy).isUFormula (isSemiformula_ren hq).isUFormula]
    exact lt_max_succ_left _ _
  · have hq := (IsSemiformula.and.mp hx).1
    rw [ren_and hq.isUFormula hy.isUFormula, formulaComplexity_and
      (isSemiformula_ren hq).isUFormula (isSemiformula_ren hy).isUFormula]
    exact lt_max_succ_right _ _
  · exact absurd pos_or hp
  · exact absurd pos_or hp
  · have hq : IsSemiformula Lr 1 q := by simpa using IsSemiformula.all.mp hx
    rw [ren_all hq.isUFormula, ren_substs1 hq,
      formulaComplexity_all (isSemiformula_ren hq).isUFormula,
      fomulaComplexity_substs1 (isSemiformula_ren hq) (m := 0) (by simp)]
    exact lt_add_one _
  · exact absurd pos_exs hp

/-- The sentences with constants, together with a partial truth class that satisfies `MarkAxioms`,
are a good frame. -/
theorem good_frame {P : Fin 3 → M → Prop} (h : MarkAxioms P) : (frame P).Good where
  sent_neg hx := hx.neg
  neg_neg hx := hx.isUFormula.neg_neg
  pos_neg hx := pos_neg_iff hx
  sent_sub hx hy := isFormula_of_sub hx hy
  sub_neg hx hy := sub_neg_neg hx hy
  shape_neg hx := shape_neg hx
  shape_sub hx hy := exists_shape_eq_kid hx hy
  lt_irrefl := _root_.lt_irrefl _
  lt_trans := _root_.lt_trans
  lt_sub hx hy := formulaComplexity_shape_lt hx hy
  sent_of_dom := h.sent
  dom_neg := h.dom_neg
  dom_sub := h.dom_sub
  tr_neg := h.tr_neg
  tr_pos := h.tr_pos

end

/-! ## Formulas that define the frame

The formulas are formulas of `ℒₒᵣ` without parameters. They do not depend on the model.
-/

/-- The formula for "`x` is a sentence". -/
noncomputable def sentFormula : Semisentence ℒₒᵣ 1 := “x. !(isSemiformula Lr) 0 x”

/-- The formula for "`y` is an immediate subsentence of `x`". -/
noncomputable def subFormula : Semisentence ℒₒᵣ 2 := “x y.
  (∃ q, !qqAndDef x y q ∨ !qqAndDef x q y ∨ !qqOrDef x y q ∨ !qqOrDef x q y) ∨
    ∃ q a, (!qqAllDef x q ∨ !qqExsDef x q) ∧ ∃ c, !qqFvarDef c a ∧ !(substs1Graph Lr) y c q”

/-- The formula for `v = ?[^&a, ^&b]`. -/
noncomputable def pairFormula : Semisentence ℒₒᵣ 3 :=
  “v a b. ∃ s t, !qqFvarDef s a ∧ !qqFvarDef t b ∧ !mkVec₂Def v s t”

/-- The formula for `v = ?[^&a, ^&b, ^&c]`. -/
noncomputable def tripleFormula : Semisentence ℒₒᵣ 4 :=
  “v a b c. ∃ s w, !qqFvarDef s a ∧ !pairFormula w b c ∧ !adjoinDef v s w”

/-- The formula for "`x` is a false atomic sentence or the negation of a true one". The codes of the
relation symbols `eq`, `add` and `mul` are `0`, `0` and `1`. -/
noncomputable def falseAtomFormula : Semisentence ℒₒᵣ 1 := “x.
  (∃ a b, a ≠ b ∧ ∃ v, !pairFormula v a b ∧ !qqRelDef x 2 0 v) ∨
  (∃ a v, !pairFormula v a a ∧ !qqNRelDef x 2 0 v) ∨
  (∃ a b c, a + b ≠ c ∧ ∃ v, !tripleFormula v a b c ∧ !qqRelDef x 3 0 v) ∨
  (∃ a b v, !tripleFormula v a b (a + b) ∧ !qqNRelDef x 3 0 v) ∨
  (∃ a b c, a * b ≠ c ∧ ∃ v, !tripleFormula v a b c ∧ !qqRelDef x 3 1 v) ∨
  (∃ a b v, !tripleFormula v a b (a * b) ∧ !qqNRelDef x 3 1 v)”

/-- The formula for "`x` is positive". -/
noncomputable def posFormula : Semisentence ℒₒᵣ 1 := “x.
  (∃ p q, !qqOrDef x p q) ∨ (∃ q, !qqExsDef x q) ∨ !qqFalsumDef x ∨ !falseAtomFormula x”

/-- The formula for `y = norm v`. -/
noncomputable def normFormula : Semisentence ℒₒᵣ 2 :=
  “y v. ∃ w, !(negGraph ℒₒᵣ) w v ∧ !min.dfn y v w”

/-- The formula for `y = shape x`. -/
noncomputable def shapeFormula : Semisentence ℒₒᵣ 2 :=
  “y x. ∃ v, !renGraph v 0 x ∧ !normFormula y v”

/-- The formulas for `y = kid i u`. -/
noncomputable def kidFormula : Fin 3 → Semisentence ℒₒᵣ 2 :=
  ![“y u. ∃ r, !subDef r u 1 ∧ ∃ s, !pi₂Def s r ∧ ∃ t, !pi₁Def t s ∧ !normFormula y t”,
    “y u. ∃ r, !subDef r u 1 ∧ ∃ s, !pi₂Def s r ∧ ∃ t, !pi₂Def t s ∧ !normFormula y t”,
    “y u. ∃ r, !subDef r u 1 ∧ ∃ s, !pi₂Def s r ∧ ∃ c, !qqFvarDef c 0 ∧
      ∃ t, !(substs1Graph ℒₒᵣ) t c s ∧ !normFormula y t”]

/-- The formula for "`u` has smaller complexity than `v`". -/
noncomputable def ltFormula : Semisentence ℒₒᵣ 2 := “u v.
  ∃ c d, !(formulaComplexityGraph ℒₒᵣ) c u ∧ !(formulaComplexityGraph ℒₒᵣ) d v ∧ c < d”

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

instance sentFormula_defined : DefinedPred (IsFormula Lr : M → Prop) sentFormula :=
  ⟨fun v ↦ by simp [sentFormula]⟩

instance subFormula_defined : DefinedRel (Sub : M → M → Prop) subFormula :=
  ⟨fun v ↦ by simp [subFormula, Sub]⟩

instance pairFormula_defined : DefinedFunction₂ (fun a b : M ↦ ?[^&a, ^&b]) pairFormula :=
  ⟨fun v ↦ by simp [pairFormula]⟩

instance tripleFormula_defined :
    DefinedFunction₃ (fun a b c : M ↦ ?[^&a, ^&b, ^&c]) tripleFormula :=
  ⟨fun v ↦ by simp [tripleFormula]⟩

instance falseAtomFormula_defined : DefinedPred (FalseAtom : M → Prop) falseAtomFormula :=
  ⟨fun v ↦ by
    unfold FalseAtom
    rw [quote_Lr_eq, quote_Lr_add, quote_Lr_mul]
    simp [falseAtomFormula]⟩

instance posFormula_defined : DefinedPred (Pos : M → Prop) posFormula :=
  ⟨fun v ↦ by simp [posFormula, Pos]⟩

instance normFormula_defined : DefinedFunction₁ (norm : M → M) normFormula :=
  ⟨fun v ↦ by simp [normFormula, norm]⟩

instance shapeFormula_defined : DefinedFunction₁ (shape : M → M) shapeFormula :=
  ⟨fun v ↦ by simp [shapeFormula, shape]⟩

instance kidFormula_defined (i : Fin 3) : DefinedFunction₁ (kid i : M → M) (kidFormula i) :=
  match i with
  | 0 => ⟨fun v ↦ by simp [kidFormula, kid]⟩
  | 1 => ⟨fun v ↦ by simp [kidFormula, kid]⟩
  | 2 => ⟨fun v ↦ by simp [kidFormula, kid]⟩

instance ltFormula_defined :
    DefinedRel (fun u v : M ↦ formulaComplexity ℒₒᵣ u < formulaComplexity ℒₒᵣ v) ltFormula :=
  ⟨fun v ↦ by simp [ltFormula]⟩

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- What a formula of arithmetic defines in `M` it also defines in `M` with three subsets. -/
lemma defined_lMap_toLm {k : ℕ} {R : (Fin k → M) → Prop} {φ : Semisentence ℒₒᵣ k}
    (h : Defined R φ) (P : Fin 3 → M → Prop) :
    Defined (L := Lm) (M := Marked M P) R (φ.lMap toLm) :=
  ⟨fun v ↦ (eval_lMap_toLm P φ v _).trans (h.iff v)⟩

end

/-- Formulas that define the frame in all models. -/
noncomputable def frameSyntax : FrameSyntax Lm where
  sent := sentFormula.lMap toLm
  pos := posFormula.lMap toLm
  sub := subFormula.lMap toLm
  neg := (negGraph Lr).val.lMap toLm
  shape := shapeFormula.lMap toLm
  kid i := (kidFormula i).lMap toLm
  lt := ltFormula.lMap toLm
  dom := markAt 0 #0
  tr := markAt 1 #0

/-- The formulas `frameSyntax` define the frame of the sentences of `Lr` with constants, in every
model `M` with three subsets. -/
theorem frameSyntax_defines (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (P : Fin 3 → M → Prop) : frameSyntax.Defines (A := Marked M P) (@frame M _ _ P) where
  sent := defined_lMap_toLm sentFormula_defined P
  pos := defined_lMap_toLm posFormula_defined P
  sub := defined_lMap_toLm subFormula_defined P
  neg := defined_lMap_toLm ⟨(neg.defined (V := M) (L := Lr)).df⟩ P
  shape := defined_lMap_toLm shapeFormula_defined P
  kid i := defined_lMap_toLm (kidFormula_defined i) P
  lt := defined_lMap_toLm ltFormula_defined P
  dom := ⟨fun v ↦ by simp [frameSyntax, frame]⟩
  tr := ⟨fun v ↦ by simp [frameSyntax, frame]⟩

end P0026
