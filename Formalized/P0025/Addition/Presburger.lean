module

public import Formalized.P0025.Dichotomy.Models
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import PaperLib.ModelTheory.Arithmetic.PresburgerQE
import Mathlib.Data.ZMod.Basic
import PaperLib.ModelTheory.Arithmetic.PresburgerDecidability

/-!
# P0025: the addition of a model of `PA⁻` and Presburger arithmetic

Let `M` be a model of `PA⁻` that has division with remainder by the standard numbers `1, 2, 3, …`.
Then `M` with `0`, `1` and the addition is a model of Presburger arithmetic. We use quantifier
elimination in the following form (`P0025.realize_iff_clauses`). For every formula `φ` in the
language `{0, 1, +}` there is a finite list of clauses such that `φ` is true for a tuple `z` if and
only if every clause has a member that is false for `z`. The members are linear inequalities and
congruences with standard coefficients (`P0025.Lit`). The list depends only on the formula, and not
on the model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.OrderedPresburger

universe u

namespace P0025

/-! ### Models of Presburger arithmetic -/

section Models

variable (M : Type u) [PAMinus M]

/-- Division with remainder by the numbers `1, 2, 3, …` is possible in `M`. -/
def DivStd : Prop := ∀ (x : M) (d : ℕ), 1 ≤ d → ∃ (q : M) (r : ℕ), r < d ∧ x = d * q + r

theorem divStd_nat : DivStd ℕ := fun x d hd =>
  ⟨x / d, x % d, Nat.mod_lt _ hd, (Nat.div_add_mod x d).symm⟩

variable {M}

theorem divStd_of_div (h : ∀ y z : M, 0 < z → ∃ q j, y = z * q + j ∧ j < z) : DivStd M := by
  intro x d hd
  obtain ⟨q, j, h₁, h₂⟩ := h x d (Nat.cast_pos.2 hd)
  obtain ⟨r, _, rfl⟩ := exists_natCast_of_le h₂.le
  exact ⟨q, r, Nat.cast_lt.1 h₂, h₁⟩

variable (M) in
/-- The model `M` as a structure for the language `{0, 1, +, ≤}`. -/
@[instance_reducible]
def orderedStr : CompatibleOrderedPresburger M := compatibleOrderedPresburgerOf M

attribute [local instance] orderedStr

theorem models_orderedPresburgerTheory (h : DivStd M) : M ⊨ orderedPresburgerTheory := by
  rw [orderedPresburgerTheory_def, Theory.model_union_iff, Theory.model_union_iff]
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · simp only [Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    refine ⟨realize_addAssocSentence.2 add_assoc, realize_addCommSentence.2 add_comm,
      realize_addZeroSentence.2 add_zero, realize_zeroNeOneSentence.2 zero_ne_one,
      realize_addLtAddRightSentence.2 fun x y z hxy => by gcongr,
      realize_leIffExistsAddSentence.2 fun x y => ?_, realize_discreteSentence.2 fun x y =>
        add_one_le_iff.symm⟩
    exact ⟨fun hxy => (exists_add_of_le hxy).imp fun _ h => h.symm, fun ⟨z, hz⟩ =>
      hz ▸ le_self_add⟩
  · refine (Theory.model_iff _).2 ?_
    rintro _ ⟨d, hd, rfl⟩
    refine (realize_euclideanDivSentence d).2 fun x => ?_
    obtain ⟨q, r, hr, hx⟩ := h x d hd
    exact ⟨⟨r, hr⟩, q, by rw [nsmul_eq_mul]; exact hx⟩

theorem modAddMonoidHom_eq_iff [M ⊨ orderedPresburgerTheory] (d : ℕ) [NeZero d] {x y : M} :
    modAddMonoidHom d x = modAddMonoidHom d y ↔ ∃ w, x + d * w = y ∨ y + d * w = x := by
  constructor
  · intro h
    rw [modAddMonoidHom_apply, modAddMonoidHom_apply, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (remainder d x).2, Nat.mod_eq_of_lt (remainder d y).2] at h
    have hx := divMod_spec d x
    have hy := divMod_spec d y
    rw [nsmul_eq_mul] at hx hy
    rw [h] at hx
    generalize quotient d x = a at hx
    generalize quotient d y = b at hy
    generalize ((remainder d y).val : M) = r at hx hy
    rcases le_total a b with hab | hab
    · obtain ⟨w, rfl⟩ := exists_add_of_le hab
      exact ⟨w, .inl (by rw [hx, hy]; ring)⟩
    · obtain ⟨w, rfl⟩ := exists_add_of_le hab
      exact ⟨w, .inr (by rw [hx, hy]; ring)⟩
  · have key (z w : M) : modAddMonoidHom d (z + d * w) = modAddMonoidHom d z := by
      rw [modAddMonoidHom_add, ← nsmul_eq_mul, modAddMonoidHom_dvd_nsmul_eq_zero dvd_rfl, add_zero]
    rintro ⟨w, rfl | rfl⟩
    · exact (key x w).symm
    · exact key y w

end Models

/-! ### Linear inequalities and congruences -/

/-- A linear expression `c₀ + c₁ z₁ + ⋯ + cₖ zₖ` with natural numbers as coefficients. -/
abbrev Lin (k : ℕ) : Type := ℕ × (Fin k → ℕ)

/-- An inequality or a congruence. The triple `(q, L, L')` stands for `L ≤ L'` if `q = 0`, and for
`L ≡ L'` modulo `q` if `q > 0`. -/
abbrev Lit (k : ℕ) : Type := ℕ × Lin k × Lin k

section

variable {M : Type u} [PAMinus M] {k : ℕ}

/-- The value of a linear expression. -/
def Lin.val (l : Lin k) (z : Fin k → M) : M := l.1 + ∑ i, (l.2 i : M) * z i

/-- The truth of an inequality or of a congruence. -/
def Lit.Holds (a : Lit k) (z : Fin k → M) : Prop :=
  (a.1 = 0 ∧ a.2.1.val z ≤ a.2.2.val z) ∨
    (a.1 ≠ 0 ∧ ∃ w, a.2.1.val z + a.1 * w = a.2.2.val z ∨ a.2.2.val z + a.1 * w = a.2.1.val z)

/-- The inequalities and congruences in the notation of the library. -/
def toLit : PresAtom k → Lit k
  | .le l r => (0, (l.const, l.coeff), (r.const, r.coeff))
  | .congr p l r => (p + 1, (l.const, l.coeff), (r.const, r.coeff))

theorem val_eq_eval (l : LinExpr k) (z : Fin k → M) :
    Lin.val (l.const, l.coeff) z = l.eval z := by
  simp only [Lin.val, LinExpr.eval_def, nsmul_eq_mul]

attribute [local instance] orderedStr

theorem holds_toLit [M ⊨ orderedPresburgerTheory] (a : PresAtom k) (z : Fin k → M) :
    (toLit a).Holds z ↔ a.Realize z := by
  cases a with
  | le l r => simp [toLit, Lit.Holds, val_eq_eval]
  | congr p l r =>
    rw [PresAtom.realize_congr, modAddMonoidHom_eq_iff]
    simp [toLit, Lit.Holds, val_eq_eval]

/-! ### Quantifier elimination -/

/-- The clauses that belong to a formula. -/
def clauses (φ : Language.presburger.BoundedFormula Empty k) : List (List (Lit k)) :=
  (PresQF.toDNF (qeBoundedFormula
    (Language.presburgerToOrderedPresburgerLHom.onBoundedFormula φ)).not).map (·.map toLit)

/-- **Quantifier elimination.** A formula is true for a tuple if and only if every one of its
clauses has a member that is false for this tuple. -/
theorem realize_iff_clauses (h : DivStd M) (φ : Language.presburger.BoundedFormula Empty k)
    (z : Fin k → M) :
    φ.Realize default z ↔ ∀ c ∈ clauses φ, ∃ a ∈ c, ¬ a.Holds z := by
  have := models_orderedPresburgerTheory h
  let ψ := Language.presburgerToOrderedPresburgerLHom.onBoundedFormula φ
  have h₁ : φ.Realize default z ↔ (qeBoundedFormula ψ).Realize z :=
    (LHom.realize_onBoundedFormula _ φ).symm.trans (realize_qeBoundedFormula ψ _ z).symm
  have h₂ := PresQF.realize_toDNF (qeBoundedFormula ψ).not z
  rw [PresQF.realize_not, ← h₁] at h₂
  rw [← not_iff_not, ← h₂]
  simp only [clauses, List.mem_map, PresQF.dnfRealize]
  push Not
  constructor
  · rintro ⟨c, hc, h₃⟩
    refine ⟨_, ⟨c, hc, rfl⟩, fun a ha => ?_⟩
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact (holds_toLit a' z).2 (h₃ a' ha')
  · rintro ⟨_, ⟨c, hc, rfl⟩, h₃⟩
    exact ⟨c, hc, fun a ha => (holds_toLit a z).1 (h₃ _ (List.mem_map_of_mem ha))⟩

/-- If two tuples in two models satisfy the same linear inequalities and congruences, then they
satisfy the same formulas. -/
theorem realize_iff_of_lits {N : Type*} [PAMinus N] (h : DivStd M) (h' : DivStd N)
    {z : Fin k → M} {z' : Fin k → N} (hz : ∀ a : Lit k, a.Holds z ↔ a.Holds z')
    (φ : Language.presburger.BoundedFormula Empty k) :
    φ.Realize default z ↔ φ.Realize default z' := by
  rw [realize_iff_clauses h, realize_iff_clauses h']
  simp only [hz]

/-- Every sentence that is true in `ℕ` is true in `M`. -/
theorem models_of_nat (h : DivStd M) {σ : Language.presburger.Sentence} (hσ : ℕ ⊨ σ) : M ⊨ σ := by
  have := models_orderedPresburgerTheory h
  have h₁ := (models_orderedPresburgerTheory_iff_mem_completeTheory_nat _).2
    (mem_completeTheory.2 ((LHom.realize_onSentence ℕ
      Language.presburgerToOrderedPresburgerLHom σ).2 hσ))
  exact (LHom.realize_onSentence M _ σ).1 (h₁.realize_sentence M)

end

end P0025
