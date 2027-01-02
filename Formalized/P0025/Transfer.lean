module

public import Formalized.P0025.BDioph
public import Formalized.P0025.Defs
public import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring

/-!
# P0025: transfer from `ℕ` to the models of `∀E₁(ℕ)`

* `P0025.models_paMinusTheory`: every model of the theory `∀E₁(ℕ)` is a model of the theory `PA⁻`
  of the discretely ordered semirings. (All axioms except `x ≤ y ↔ ∃ z, x + z = y` are universal.
  This one follows from two `∀E₁` sentences, since the number `z` is at most `y`.)
* `P0025.transfer`: if for every tuple `v` of natural numbers there is a tuple `w` with entries
  `≤ t(v)` that satisfies `θ(v, w)`, where `t` is a term and `θ` is quantifier-free, then the same
  holds in every model of `∀E₁(ℕ)`.
* `P0025.exists_terms`: every polynomial with integer coefficients is the difference of two terms
  of the language.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

variable {M : Type*}

/-! ### Universal sentences -/

/-- A sentence that begins with universal quantifiers, followed by a quantifier-free formula, is the
universal closure of a quantifier-free formula. -/
theorem exists_alls_of_isUniversal {n : ℕ} {ψ : Language.arithmetic.BoundedFormula Empty n}
    (hψ : ψ.IsUniversal) : ∃ (m : ℕ) (φ : Language.arithmetic.BoundedFormula Empty m),
      φ.IsQF ∧ ψ.alls = φ.alls := by
  induction hψ with
  | of_isQF h => exact ⟨_, _, h, rfl⟩
  | all _ ih => exact ih

/-- Universal sentences that are true in `ℕ` belong to `∀E₁(ℕ)`. -/
theorem mem_trueForallE₁_of_isUniversal {σ : Language.arithmetic.Sentence}
    (hσ : BoundedFormula.IsUniversal σ) (h : ℕ ⊨ σ) : σ ∈ trueForallE₁ := by
  obtain ⟨m, φ, hφ, hσφ⟩ := exists_alls_of_isUniversal hσ
  exact ⟨h, m, φ, .of_isQF hφ, hσφ⟩

/-! ### Blocks of bounded existential quantifiers -/

/-- The formula `∃ y₁ ≤ t, …, ∃ yₘ ≤ t, φ`; the term `t` contains none of the variables `yᵢ`. -/
def exBlock {n : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin n)) :
    ∀ m : ℕ, Language.arithmetic.BoundedFormula Empty (n + m) →
      Language.arithmetic.BoundedFormula Empty n
  | 0, φ => φ
  | m + 1, φ => exBlock t m (.bdExLe (t.relabel (Sum.map id (Fin.castAdd m))) φ)

/-- A block of bounded existential quantifiers in front of an `E₁` formula is an `E₁` formula. -/
theorem isE₁_exBlock {n : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin n)) (m : ℕ)
    {φ : Language.arithmetic.BoundedFormula Empty (n + m)} (hφ : IsE₁ φ) :
    IsE₁ (exBlock t m φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih => exact ih (.bdExLe _ hφ)

/-- The meaning of a block of bounded existential quantifiers. -/
theorem realize_exBlock [LE M] [Language.arithmetic.Structure M]
    [Language.arithmetic.OrderedStructure M] {n : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin n)) (m : ℕ)
    (φ : Language.arithmetic.BoundedFormula Empty (n + m)) (v : Empty → M) (xs : Fin n → M) :
    (exBlock t m φ).Realize v xs ↔ ∃ ys : Fin m → M,
      (∀ i, ys i ≤ t.realize (Sum.elim v xs)) ∧ φ.Realize v (Fin.append xs ys) := by
  induction m with
  | zero =>
    have h : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys =>
      funext fun i => Fin.append_left xs ys i
    simp only [h, exBlock]
    exact ⟨fun h => ⟨nofun, nofun, h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ m ih =>
    have h : ∀ ys : Fin m → M, Sum.elim v (Fin.append xs ys) ∘ Sum.map id (Fin.castAdd m) =
        Sum.elim v xs := fun ys => funext fun
      | .inl _ => rfl
      | .inr i => Fin.append_left xs ys i
    rw [exBlock, ih]
    simp only [BoundedFormula.realize_bdExLe, Term.realize_relabel, h]
    constructor
    · rintro ⟨ys, hys, y, hy, hφ⟩
      refine ⟨Fin.snoc ys y, Fin.lastCases (by simpa using hy) (by simpa using hys), ?_⟩
      rwa [Fin.append_snoc]
    · rintro ⟨ys, hys, hφ⟩
      refine ⟨Fin.init ys, fun i => hys i.castSucc, ys (Fin.last m), hys _, ?_⟩
      rwa [← Fin.append_snoc, Fin.snoc_init_self]

/-! ### The transfer theorem -/

section Transfer

variable {ι κ : Type} {n m : ℕ}

/-- The formula `∃ w ≤ t(v), θ(v, w)`, in which `v` and `w` are tuples that are enumerated by
`e` and `e'`. -/
def exFormula (e : ι ≃ Fin n) (e' : κ ≃ Fin m) (θ : Language.arithmetic.Formula (ι ⊕ κ))
    (t : Language.arithmetic.Term ι) : Language.arithmetic.BoundedFormula Empty n :=
  exBlock (t.relabel fun i => .inr (e i)) m
    (BoundedFormula.relabel (n := n + m) (k := 0)
      (Sum.elim (fun i => .inr (Fin.castAdd m (e i))) fun k => .inr (Fin.natAdd n (e' k))) θ)

/-- The formula `∃ w ≤ t(v), θ(v, w)` is an `E₁` formula if `θ` is quantifier-free. -/
theorem isE₁_exFormula (e : ι ≃ Fin n) (e' : κ ≃ Fin m)
    {θ : Language.arithmetic.Formula (ι ⊕ κ)} (hθ : BoundedFormula.IsQF θ)
    (t : Language.arithmetic.Term ι) : IsE₁ (exFormula e e' θ t) :=
  isE₁_exBlock _ m (.of_isQF (hθ.relabel _))

/-- The universal closure of `∃ w ≤ t(v), θ(v, w)` holds if and only if every `v` has
such a `w`. -/
theorem realize_alls_exFormula [LE M] [Language.arithmetic.Structure M]
    [Language.arithmetic.OrderedStructure M] (e : ι ≃ Fin n) (e' : κ ≃ Fin m)
    (θ : Language.arithmetic.Formula (ι ⊕ κ)) (t : Language.arithmetic.Term ι) :
    M ⊨ (exFormula e e' θ t).alls ↔
      ∀ v : ι → M, ∃ w : κ → M, (∀ k, w k ≤ t.realize v) ∧ θ.Realize (Sum.elim v w) := by
  have h : ∀ v : ι → M, (exFormula e e' θ t).Realize default (v ∘ e.symm) ↔
      ∃ ys : Fin m → M, (∀ i, ys i ≤ t.realize v) ∧ θ.Realize (Sum.elim v (ys ∘ e')) := by
    intro v
    have h₁ : (Sum.elim (default : Empty → M) (v ∘ e.symm)) ∘ (fun i => .inr (e i)) = v :=
      funext fun i => congrArg v (e.symm_apply_apply i)
    rw [exFormula, realize_exBlock, Term.realize_relabel, h₁]
    refine exists_congr fun ys => and_congr_right fun _ => ?_
    have h₂ : Sum.elim (default : Empty → M) (Fin.append (v ∘ e.symm) ys ∘ Fin.castAdd 0) ∘
        Sum.elim (fun i => .inr (Fin.castAdd m (e i))) (fun k => .inr (Fin.natAdd n (e' k))) =
        Sum.elim v (ys ∘ e') := funext fun
      | .inl i => (Fin.append_left (v ∘ e.symm) ys (e i)).trans
          (congrArg v (e.symm_apply_apply i))
      | .inr k => Fin.append_right (v ∘ e.symm) ys (e' k)
    exact BoundedFormula.realize_relabel.trans
      (by rw [h₂]; exact iff_of_eq (congrArg _ (Subsingleton.elim _ _)))
  refine BoundedFormula.realize_alls.trans ⟨fun H v => ?_, fun H xs => ?_⟩
  · obtain ⟨ys, hys, hθ⟩ := (h v).1 (H _)
    exact ⟨ys ∘ e', fun k => hys _, hθ⟩
  · obtain ⟨w, hw, hθ⟩ := H (xs ∘ e)
    have h₁ : (xs ∘ e) ∘ e.symm = xs := funext fun i => congrArg xs (e.apply_symm_apply i)
    have h₂ : (w ∘ e'.symm) ∘ e' = w := funext fun k => congrArg w (e'.symm_apply_apply k)
    rw [← h₁]
    exact (h _).2 ⟨w ∘ e'.symm, fun i => hw _, by rwa [h₂]⟩

/-- The transfer theorem for structures in which only the order relation has a name. -/
theorem transfer_of_orderedStructure [LE M] [Language.arithmetic.Structure M]
    [Language.arithmetic.OrderedStructure M] (hM : M ⊨ trueForallE₁) [Finite ι] [Finite κ]
    {θ : Language.arithmetic.Formula (ι ⊕ κ)} (hθ : BoundedFormula.IsQF θ)
    (t : Language.arithmetic.Term ι)
    (h : ∀ v : ι → ℕ, ∃ w : κ → ℕ, (∀ k, w k ≤ t.realize v) ∧ θ.Realize (Sum.elim v w))
    (v : ι → M) : ∃ w : κ → M, (∀ k, w k ≤ t.realize v) ∧ θ.Realize (Sum.elim v w) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, ⟨e'⟩⟩ := Finite.exists_equiv_fin κ
  exact (realize_alls_exFormula e e' θ t).1 (hM.realize_of_mem _
    ⟨(realize_alls_exFormula e e' θ t).2 h, n, _, isE₁_exFormula e e' hθ t, rfl⟩) v

end Transfer

/-! ### The models of `∀E₁(ℕ)` are discretely ordered semirings -/

/-- The formula `x ≤ y → x + z = y`. -/
def subFormula : Language.arithmetic.Formula (Fin 2 ⊕ Unit) :=
  Term.le (.var (.inl (.inl 0))) (.var (.inl (.inl 1))) ⟹
    ((.var (.inl (.inl 0)) + .var (.inl (.inr ())) : Language.arithmetic.Term _) ='
      .var (.inl (.inl 1)))

/-- The formula `x ≤ y → x + z = y` is quantifier-free. -/
theorem isQF_subFormula : BoundedFormula.IsQF subFormula :=
  .imp (.of_isAtomic (.rel _ _)) (.of_isAtomic (.equal _ _))

/-- The formula `x ≤ x + y`. -/
def leAddFormula : Language.arithmetic.Formula (Fin 2 ⊕ Empty) :=
  Term.le (.var (.inl (.inl 0)))
    (.var (.inl (.inl 0)) + .var (.inl (.inl 1)) : Language.arithmetic.Term _)

/-- The formula `x ≤ x + y` is quantifier-free. -/
theorem isQF_leAddFormula : BoundedFormula.IsQF leAddFormula := .of_isAtomic (.rel _ _)

section

variable [Zero M] [One M] [Add M] [Mul M] [LE M] [Arithmetic.CompatibleArithmetic M]

/-- The meaning of the formula `x ≤ y → x + z = y`. -/
theorem realize_subFormula (v : Fin 2 → M) (w : Unit → M) :
    subFormula.Realize (Sum.elim v w) ↔ (v 0 ≤ v 1 → v 0 + w () = v 1) := by
  simp [subFormula, Formula.Realize]

/-- The meaning of the formula `x ≤ x + y`. -/
theorem realize_leAddFormula (v : Fin 2 → M) (w : Empty → M) :
    leAddFormula.Realize (Sum.elim v w) ↔ v 0 ≤ v 0 + v 1 := by
  simp [leAddFormula, Formula.Realize]

end

/-- In every model of `∀E₁(ℕ)`, `x ≤ y` holds if and only if `x + z = y` for some `z`. -/
theorem realize_leIffExistsAddSentence_of_models [Language.arithmetic.Structure M]
    (hM : M ⊨ trueForallE₁) : M ⊨ Arithmetic.leIffExistsAddSentence := by
  let _ := Arithmetic.zeroOfStructure M
  let _ := Arithmetic.oneOfStructure M
  let _ := Arithmetic.addOfStructure M
  let _ := Arithmetic.mulOfStructure M
  let _ := Arithmetic.leOfStructure M
  let _ := Arithmetic.compatibleArithmeticOfStructure M
  refine Arithmetic.realize_leIffExistsAddSentence.2 fun x y => ⟨fun hxy => ?_, ?_⟩
  · obtain ⟨w, -, hw⟩ := transfer_of_orderedStructure hM isQF_subFormula (.var 1)
      (fun v => ⟨fun _ => v 1 - v 0, fun _ => Nat.sub_le _ _,
        (realize_subFormula v _).2 Nat.add_sub_cancel'⟩) ![x, y]
    exact ⟨w (), (realize_subFormula ![x, y] w).1 hw hxy⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, -, hw⟩ := transfer_of_orderedStructure hM isQF_leAddFormula (.var 0)
      (fun v => ⟨nofun, nofun, (realize_leAddFormula v _).2 (Nat.le_add_right _ _)⟩) ![x, z]
    exact (realize_leAddFormula ![x, z] w).1 hw

/-- Every model of the theory `∀E₁(ℕ)` is a model of the theory `PA⁻`, that is, it is a discretely
ordered semiring in which `x ≤ y` implies that `y = x + z` for some `z`. -/
theorem models_paMinusTheory [Language.arithmetic.Structure M] (hM : M ⊨ trueForallE₁) :
    M ⊨ Arithmetic.paMinusTheory := by
  have hℕ : ℕ ⊨ Arithmetic.paMinusTheory := inferInstance
  have hU : ∀ σ ∈ Arithmetic.paMinusTheory, BoundedFormula.IsUniversal σ → M ⊨ σ := fun σ hσ h =>
    hM.realize_of_mem σ (mem_trueForallE₁_of_isUniversal h (hℕ.realize_of_mem σ hσ))
  refine (Theory.model_iff _).2 fun σ hσ => ?_
  by_cases hσ' : σ = Arithmetic.leIffExistsAddSentence
  · exact hσ' ▸ realize_leIffExistsAddSentence_of_models hM
  · refine hU σ hσ ?_
    rcases hσ with hσ | hσ
    · exact Theory.IsUniversal.isUniversal_of_mem hσ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hσ', false_or] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · repeat apply BoundedFormula.IsUniversal.all
        apply BoundedFormula.IsUniversal.of_isQF
        repeat first
          | exact .falsum
          | exact .of_isAtomic (.equal _ _)
          | exact .of_isAtomic (.rel _ _)
          | apply BoundedFormula.IsQF.imp

/-- **Transfer.** Let `t` be a term and `θ` a quantifier-free formula. If for all natural numbers
`v` there are natural numbers `w ≤ t(v)` such that `θ(v, w)` holds, then the same is true in every
model of the theory `∀E₁(ℕ)`. -/
theorem transfer [CommSemiring M] [LinearOrder M] [Arithmetic.CompatibleArithmetic M]
    (hM : M ⊨ trueForallE₁) {ι κ : Type} [Finite ι] [Finite κ]
    {θ : Language.arithmetic.Formula (ι ⊕ κ)} (hθ : BoundedFormula.IsQF θ)
    (t : Language.arithmetic.Term ι)
    (h : ∀ v : ι → ℕ, ∃ w : κ → ℕ, (∀ k, w k ≤ t.realize v) ∧ θ.Realize (Sum.elim v w))
    (v : ι → M) : ∃ w : κ → M, (∀ k, w k ≤ t.realize v) ∧ θ.Realize (Sum.elim v w) :=
  transfer_of_orderedStructure hM hθ t h v

/-! ### Polynomials and terms -/

/-- Every polynomial with integer coefficients is the difference of two terms of the language of
arithmetic. -/
theorem exists_terms {α : Type} (p : Poly α) : ∃ s t : Language.arithmetic.Term α,
    ∀ v : α → ℕ, p v = ((s.realize v : ℕ) : ℤ) - ((t.realize v : ℕ) : ℤ) := by
  induction p using Poly.induction with
  | H1 i => exact ⟨.var i, 0, fun v => by simp⟩
  | H2 n =>
    refine ⟨((n.toNat : ℕ) : Language.arithmetic.Term α),
      (((-n).toNat : ℕ) : Language.arithmetic.Term α), fun v => ?_⟩
    rw [Arithmetic.realize_natCast, Arithmetic.realize_natCast, Poly.const_apply]
    simp only [Nat.cast_id]
    omega
  | H3 f g hf hg =>
    obtain ⟨s, t, h⟩ := hf
    obtain ⟨s', t', h'⟩ := hg
    refine ⟨s + t', t + s', fun v => ?_⟩
    change f v - g v = _
    rw [Arithmetic.realize_add, Arithmetic.realize_add, h, h']
    push_cast
    ring
  | H4 f g hf hg =>
    obtain ⟨s, t, h⟩ := hf
    obtain ⟨s', t', h'⟩ := hg
    refine ⟨s * s' + t * t', s * t' + t * s', fun v => ?_⟩
    change f v * g v = _
    simp only [Arithmetic.realize_add, Arithmetic.realize_mul, h, h']
    push_cast
    ring

end P0025
