module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.ModelTheory.Semantics
public import Formalized.P0128.Forms
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# P0128: the language and the axioms

Let `p` be a prime. The models of the theory `T = P0128.theory p n` are the vector spaces `V ≠ 0`
over the field with `p` elements that carry `n` alternating bilinear forms `B₁, …, Bₙ` with the
property (S): for all vectors `a₁, …, aₙ`, not all zero, there is a vector `x` with
`B₁(x, a₁) + ⋯ + Bₙ(x, aₙ) ≠ 0`.

The language `Lₙ = P0128.lang n` has a constant `0`, a binary function symbol `+` and binary
relation symbols `R₁, …, Rₙ`. A space with `n` forms is an `Lₙ`-structure in which `Rᵢ(x, y)` means
that `Bᵢ(x, y) = 1`. For `c ≠ 0` the condition `Bᵢ(x, y) = c` is then expressed by
`Rᵢ(c⁻¹ x, y)`, and `Bᵢ(x, y) = 0` means that `Rᵢ(k x, y)` is false for all `k ≠ 0`
(`P0128.value`). The multiple `k x` is the term `0 + x + ⋯ + x`. The language of the paper (Section
2.1) also has function symbols for the multiplication by the elements of the field and a relation
symbol for every condition `Bᵢ(x, y) = c`. As we have just seen, they can be expressed in `Lₙ`
without quantifiers.

* `P0128.axiomSentence p n`: the single axiom of the theory. It is a finite conjunction, which is
  written down explicitly.
* `P0128.realize_axiomSentence_iff`: its models are the spaces described above.
-/

@[expose] public noncomputable section

namespace P0128

open FirstOrder Language Structure

/-! ### The language -/

/-- The function symbols `0` and `+`. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | add : Func 2

/-- The relation symbols `R₁, …, Rₙ`. All of them are binary. -/
inductive Rel (n : ℕ) : ℕ → Type
  | form (i : Fin n) : Rel n 2

/-- The language `Lₙ` with the symbols `0`, `+` and `R₁, …, Rₙ`. The relation symbol `Rᵢ` stands for
the set of all pairs `(x, y)` with `Bᵢ(x, y) = 1`. -/
def lang (n : ℕ) : Language.{0, 0} := ⟨Func, Rel n⟩

variable {p n : ℕ}

/-- The constant symbol `0`. -/
abbrev zeroSymb : (lang n).Functions 0 := Func.zero

/-- The function symbol `+`. -/
abbrev addSymb : (lang n).Functions 2 := Func.add

/-- The relation symbol `Rᵢ`. -/
abbrev formSymb (i : Fin n) : (lang n).Relations 2 := Rel.form i

/-- The language has only finitely many symbols. -/
instance : Finite (lang n).Symbols := by
  have h₁ : Finite (Σ k, (lang n).Functions k) :=
    Finite.of_surjective (fun b : Bool => if b then ⟨0, .zero⟩ else ⟨2, .add⟩) (by
      rintro ⟨_, _ | _⟩
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩])
  have h₂ : Finite (Σ k, (lang n).Relations k) :=
    Finite.of_surjective (fun i : Fin n => ⟨2, .form i⟩) (by
      rintro ⟨_, ⟨i⟩⟩
      exact ⟨i, rfl⟩)
  exact inferInstanceAs (Finite ((Σ k, (lang n).Functions k) ⊕ Σ k, (lang n).Relations k))

/-! ### The axioms -/

section Axioms

variable {α : Type*} {m : ℕ}

instance : Zero ((lang n).Term α) := ⟨Constants.term zeroSymb⟩

instance : Add ((lang n).Term α) := ⟨addSymb.apply₂⟩

/-- The term `k t`, that is, `0 + t + ⋯ + t` with `k` summands `t`. -/
def mult (t : (lang n).Term α) : ℕ → (lang n).Term α
  | 0 => 0
  | k + 1 => mult t k + t

/-- The formula `Rᵢ(s, t)`, which says that `Bᵢ(s, t) = 1`. -/
def rel (i : Fin n) (s t : (lang n).Term (α ⊕ Fin m)) : (lang n).BoundedFormula α m :=
  (formSymb i).boundedFormula₂ s t

variable [Fact p.Prime]

/-- The formula that says that `Bᵢ(s, t) = c`. For `c ≠ 0` this is the formula `Rᵢ(c⁻¹ s, t)`, and
for `c = 0` it is the conjunction of the formulas `¬ Rᵢ(k s, t)` for all `k ≠ 0`. -/
def value (i : Fin n) (c : ZMod p) (s t : (lang n).Term (α ⊕ Fin m)) :
    (lang n).BoundedFormula α m :=
  if c = 0 then BoundedFormula.iInf fun k : {k : ZMod p // k ≠ 0} => ∼(rel i (mult s k.1.val) t)
  else rel i (mult s (c⁻¹).val) t

variable (p n)

/-- The axioms for a vector space `V ≠ 0` over the field with `p` elements. -/
def spaceAxioms : (lang n).Sentence :=
  (∀' ∀' ∀' (((&0 + &1) + &2) =' (&0 + (&1 + &2)))) ⊓
  (∀' ∀' ((&0 + &1) =' (&1 + &0))) ⊓
  (∀' ((&0 + 0) =' &0)) ⊓
  (∀' (mult &0 p =' 0)) ⊓
  (∃' ∼(&0 =' 0))

variable {n}

/-- The axioms that say that `Rᵢ` belongs to an alternating bilinear form `Bᵢ`: for all `x` and `y`
there is at most one `k ≠ 0` with `Rᵢ(k x, y)`; the function `Bᵢ` is additive in both arguments; and
`Bᵢ(x, x) = 0`. -/
def formAxioms (i : Fin n) : (lang n).Sentence :=
  (BoundedFormula.iInf fun k : {k : ZMod p × ZMod p // k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ k.1 ≠ k.2} =>
    ∀' ∀' ∼(rel i (mult &0 k.1.1.val) &1 ⊓ rel i (mult &0 k.1.2.val) &1)) ⊓
  (BoundedFormula.iInf fun c : ZMod p × ZMod p => ∀' ∀' ∀'
    (value i c.1 &0 &2 ⟹ value i c.2 &1 &2 ⟹ value i (c.1 + c.2) (&0 + &1) &2)) ⊓
  (BoundedFormula.iInf fun c : ZMod p × ZMod p => ∀' ∀' ∀'
    (value i c.1 &0 &1 ⟹ value i c.2 &0 &2 ⟹ value i (c.1 + c.2) &0 (&1 + &2))) ⊓
  (∀' value i (0 : ZMod p) &0 &0)

variable (n)

/-- The axiom (S). In the formula the variables `a₁, …, aₙ` are the first `n` variables, and `x` is
the last one. That `∑ᵢ Bᵢ(x, aᵢ) ≠ 0` is expressed by a finite disjunction over all possible
values `c₁, …, cₙ` with `c₁ + ⋯ + cₙ ≠ 0`. -/
def separationAxiom : (lang n).Sentence :=
  ((BoundedFormula.iSup fun i : Fin n => ∼(&i =' 0)) ⟹
    ∃' (BoundedFormula.iSup fun c : {c : Fin n → ZMod p // ∑ i, c i ≠ 0} =>
      BoundedFormula.iInf fun i => value i (c.1 i) &(Fin.last n) &(i.castSucc))).alls

/-- The conjunction of all axioms. Its models are the vector spaces `V ≠ 0` over the field with `p`
elements with `n` alternating forms that satisfy (S), see `P0128.realize_axiomSentence_iff`. -/
def axiomSentence : (lang n).Sentence :=
  spaceAxioms p n ⊓ BoundedFormula.iInf (formAxioms p) ⊓ separationAxiom p n

/-- The theory with this one axiom. For `n ≥ 2` all its models are infinite, and so they are the
models of the theory `T_{n,0}` of the paper for the field with `p` elements, up to the choice of the
symbols. -/
def theory : (lang n).Theory := {axiomSentence p n}

end Axioms

/-! ### Structures and spaces -/

/-- The symbols `0` and `+` have their usual meaning in `M`, and `Rᵢ` stands for the relation
`R i`. -/
structure Interprets (M : Type*) [Zero M] [Add M] [(lang n).Structure M]
    (R : Fin n → M → M → Prop) : Prop where
  funMap_zero : ∀ x : Fin 0 → M, funMap (zeroSymb (n := n)) x = 0
  funMap_add : ∀ x : Fin 2 → M, funMap (addSymb (n := n)) x = x 0 + x 1
  relMap_form : ∀ i (x : Fin 2 → M), RelMap (formSymb i) x ↔ R i (x 0) (x 1)

variable [Fact p.Prime]

/-- The structure on the vector space `V` is the one that belongs to the forms `F`: the symbols `0`
and `+` have their usual meaning, and `Rᵢ(x, y)` holds if and only if `Bᵢ(x, y) = 1`. -/
abbrev Represents {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [(lang n).Structure V]
    (F : Forms (ZMod p) (Fin n) V) : Prop :=
  Interprets V fun i x y => F.B i x y = 1

/-- The structure that belongs to a space with `n` forms. -/
@[instance_reducible]
def formStructure {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (F : Forms (ZMod p) (Fin n) V) : (lang n).Structure V where
  funMap := fun f => match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
  RelMap := fun r => match r with
    | .form i => fun x => F.B i (x 0) (x 1) = 1

theorem represents_formStructure {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (F : Forms (ZMod p) (Fin n) V) :
    letI := formStructure F
    Represents F :=
  letI := formStructure F
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

/-! ### The meaning of the axioms -/

section Meaning

variable {M : Type*} [Zero M] [Add M]

/-- The multiple `k x = 0 + x + ⋯ + x`. -/
private def multM (x : M) : ℕ → M
  | 0 => 0
  | k + 1 => multM x k + x

/-- The relation `Bᵢ(x, y) = c`, expressed by the relations `R i`. -/
private def ValueM (R : Fin n → M → M → Prop) (i : Fin n) (c : ZMod p) (x y : M) : Prop :=
  if c = 0 then ∀ k : ZMod p, k ≠ 0 → ¬ R i (multM x k.val) y else R i (multM x (c⁻¹).val) y

variable [(lang n).Structure M] {R : Fin n → M → M → Prop} {α : Type*} {m : ℕ}

theorem Interprets.realize_zero (h : Interprets M R) (v : α → M) :
    (0 : (lang n).Term α).realize v = 0 :=
  h.funMap_zero _

theorem Interprets.realize_add (h : Interprets M R) (s t : (lang n).Term α) (v : α → M) :
    (s + t).realize v = s.realize v + t.realize v :=
  h.funMap_add _

private theorem Interprets.realize_mult (h : Interprets M R) (t : (lang n).Term α) (k : ℕ)
    (v : α → M) : (mult t k).realize v = multM (t.realize v) k := by
  induction k with
  | zero => exact h.realize_zero v
  | succ k ih => rw [mult, h.realize_add, ih, multM]

theorem Interprets.realize_rel (h : Interprets M R) (i : Fin n)
    (s t : (lang n).Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    (rel i s t).Realize v xs ↔ R i (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) :=
  (BoundedFormula.realize_rel₂).trans (h.relMap_form _ _)

private theorem Interprets.realize_value (h : Interprets M R) (i : Fin n) (c : ZMod p)
    (s t : (lang n).Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    (value i c s t).Realize v xs ↔
      ValueM R i c (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
  unfold value ValueM
  split_ifs with hc
  · simp [h.realize_rel, h.realize_mult]
  · rw [h.realize_rel, h.realize_mult]

/-- What the axioms say. -/
private theorem Interprets.realize_iff (h : Interprets M R) : M ⊨ axiomSentence p n ↔
    ((∀ x y z : M, x + y + z = x + (y + z)) ∧
      (∀ x y : M, x + y = y + x) ∧
      (∀ x : M, x + 0 = x) ∧
      (∀ x : M, multM x p = 0) ∧
      ∃ x : M, x ≠ 0) ∧
    (∀ i, (∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → k ≠ l → ∀ x y : M,
          ¬ (R i (multM x k.val) y ∧ R i (multM x l.val) y)) ∧
      (∀ (c d : ZMod p) (x y z : M), ValueM R i c x z → ValueM R i d y z →
        ValueM R i (c + d) (x + y) z) ∧
      (∀ (c d : ZMod p) (x y z : M), ValueM R i c x y → ValueM R i d x z →
        ValueM R i (c + d) x (y + z)) ∧
      ∀ x : M, ValueM R i (0 : ZMod p) x x) ∧
    ∀ a : Fin n → M, (∃ i, a i ≠ 0) →
      ∃ (x : M) (c : Fin n → ZMod p), ∑ i, c i ≠ 0 ∧ ∀ i, ValueM R i (c i) x (a i) := by
  rw [axiomSentence, Sentence.realize_inf, Sentence.realize_inf, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp [spaceAxioms, Sentence.Realize, Formula.Realize, Fin.snoc, h.realize_zero, h.realize_add,
      h.realize_mult, and_assoc]
  · simp [formAxioms, Sentence.Realize, Formula.Realize, Fin.snoc, h.realize_add, h.realize_mult,
      h.realize_rel, h.realize_value, and_assoc]
  · simp [separationAxiom, Sentence.Realize, h.realize_zero, h.realize_value,
      BoundedFormula.realize_alls]

/-! ### From structures to spaces -/

/-- A map with values in the field with `p` elements that is additive in both arguments is
bilinear. -/
def bilin {M : Type*} [AddCommGroup M] [Module (ZMod p) M] (f : M → M → ZMod p)
    (h₁ : ∀ x y z, f (x + y) z = f x z + f y z) (h₂ : ∀ x y z, f x (y + z) = f x y + f x z) :
    M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) f h₁
    (fun c x y => ZMod.map_smul (AddMonoidHom.mk' (fun x => f x y) fun x x' => h₁ x x' y) c x) h₂
    (fun c x y => ZMod.map_smul (AddMonoidHom.mk' (f x) (h₂ x)) c y)

private theorem multM_eq_nsmul {M : Type*} [AddCommGroup M] (x : M) (k : ℕ) :
    multM x k = k • x := by
  induction k with
  | zero => exact (zero_nsmul x).symm
  | succ k ih => rw [multM, ih, succ_nsmul]

private theorem multM_val {M : Type*} [AddCommGroup M] [Module (ZMod p) M] (x : M) (k : ZMod p) :
    multM x k.val = k • x := by
  rw [multM_eq_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private theorem valueM_iff {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {R : Fin n → M → M → Prop} {i : Fin n} {c : ZMod p} {x y : M} : ValueM R i c x y ↔
      if c = 0 then ∀ k : ZMod p, k ≠ 0 → ¬ R i (k • x) y else R i (c⁻¹ • x) y := by
  simp only [ValueM, multM_val]

/-- For the relations that belong to the forms, `ValueM` has the intended meaning. -/
private theorem valueM_forms_iff {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (F : Forms (ZMod p) (Fin n) V) (i : Fin n) (c : ZMod p) (x y : V) :
    ValueM (fun i x y => F.B i x y = 1) i c x y ↔ F.B i x y = c := by
  rw [valueM_iff]
  split_ifs with hc
  · subst hc
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun h => ?_, fun h k _ => by simp [h]⟩
    by_contra hne
    exact h _ (inv_ne_zero hne) (inv_mul_cancel₀ hne)
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_one₀ hc, eq_comm]

/-- If a relation has the properties that the axioms demand, then it belongs to an alternating
bilinear form. -/
private theorem exists_form {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {R : Fin n → M → M → Prop} {i : Fin n}
    (h₁ : ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → k ≠ l → ∀ x y : M, ¬ (R i (k • x) y ∧ R i (l • x) y))
    (h₂ : ∀ (c d : ZMod p) (x y z : M), ValueM R i c x z → ValueM R i d y z →
      ValueM R i (c + d) (x + y) z)
    (h₃ : ∀ (c d : ZMod p) (x y z : M), ValueM R i c x y → ValueM R i d x z →
      ValueM R i (c + d) x (y + z))
    (h₄ : ∀ x : M, ValueM R i (0 : ZMod p) x x) :
    ∃ B : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p, (∀ x, B x x = 0) ∧
      ∀ c x y, ValueM R i c x y ↔ B x y = c := by
  -- every pair of vectors has exactly one value
  have huniq : ∀ (x y : M) (c d : ZMod p), ValueM R i c x y → ValueM R i d x y → c = d := by
    intro x y c d hc hd
    rw [valueM_iff] at hc hd
    by_contra hcd
    split_ifs at hc hd with hc0 hd0 hd0
    · exact hcd (hc0.trans hd0.symm)
    · exact hc _ (inv_ne_zero hd0) hd
    · exact hd _ (inv_ne_zero hc0) hc
    · exact h₁ _ _ (inv_ne_zero hc0) (inv_ne_zero hd0) (fun h => hcd (inv_injective h)) x y
        ⟨hc, hd⟩
  have hex : ∀ x y : M, ∃ c : ZMod p, ValueM R i c x y := by
    intro x y
    by_cases h : ∃ k : ZMod p, k ≠ 0 ∧ R i (k • x) y
    · obtain ⟨k, hk, hR⟩ := h
      exact ⟨k⁻¹, valueM_iff.2 (by rwa [ite_eq_right (inv_ne_zero hk), inv_inv])⟩
    · push Not at h
      exact ⟨0, valueM_iff.2 (by rwa [ite_eq_left rfl])⟩
  choose f hf using hex
  have hf' : ∀ c x y, ValueM R i c x y ↔ f x y = c := fun c x y =>
    ⟨fun h => huniq x y _ _ (hf x y) h, fun h => h ▸ hf x y⟩
  have hf₁ : ∀ x y z, f (x + y) z = f x z + f y z := fun x y z =>
    (hf' _ _ _).1 (h₂ _ _ _ _ _ (hf x z) (hf y z))
  have hf₂ : ∀ x y z, f x (y + z) = f x y + f x z := fun x y z =>
    (hf' _ _ _).1 (h₃ _ _ _ _ _ (hf x y) (hf x z))
  exact ⟨bilin f hf₁ hf₂, fun x => (hf' _ _ _).1 (h₄ x), hf'⟩

end Meaning

/-- In every structure the symbols can be read as operations and relations. -/
theorem exists_interprets (M : Type*) [(lang n).Structure M] :
    ∃ (_ : Zero M) (_ : Add M) (R : Fin n → M → M → Prop), Interprets M R := by
  let _ : Zero M := ⟨funMap (zeroSymb (n := n)) ![]⟩
  let _ : Add M := ⟨fun x y => funMap (addSymb (n := n)) ![x, y]⟩
  have eta : ∀ x : Fin 2 → M, x = ![x 0, x 1] := fun x =>
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact ⟨_, _, fun i x y => RelMap (formSymb i) ![x, y],
    fun x => by rw [Subsingleton.elim x ![] ]; rfl, fun x => congrArg _ (eta x),
    fun i x => by rw [← eta x]⟩

/-- **The models of the axiom** are the vector spaces `V ≠ 0` over the field with `p` elements with
`n` alternating bilinear forms that satisfy (S). -/
theorem realize_axiomSentence_iff {M : Type*} [(lang n).Structure M] :
    M ⊨ axiomSentence p n ↔ ∃ (_ : AddCommGroup M) (_ : Module (ZMod p) M)
      (F : Forms (ZMod p) (Fin n) M), Represents F ∧ Nontrivial M ∧ F.Separates := by
  constructor
  · intro hM
    obtain ⟨_, _, R, hI⟩ := exists_interprets (n := n) M
    obtain ⟨⟨h1, h2, h3, h4, z, hz⟩, h5, h6⟩ := hI.realize_iff.1 hM
    let _ : Neg M := ⟨fun x => multM x (p - 1)⟩
    let _ : AddCommGroup M :=
      { AddGroup.ofLeftAxioms (G := M) h1 (fun x => (h2 _ _).trans (h3 x)) (fun x => by
          have : multM x (p - 1 + 1) = 0 := by
            rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
            exact h4 x
          exact this) with
        add_comm := h2 }
    let _ : Module (ZMod p) M :=
      AddCommGroup.zmodModule fun x => (multM_eq_nsmul x p).symm.trans (h4 x)
    choose B hB hB' using fun i => exists_form (i := i)
      (fun k l hk hl hkl x y => by simpa only [multM_val] using (h5 i).1 k l hk hl hkl x y)
      (h5 i).2.1 (h5 i).2.2.1 (h5 i).2.2.2
    refine ⟨inferInstance, inferInstance, ⟨B, hB⟩, ⟨hI.funMap_zero, hI.funMap_add, fun i x => ?_⟩,
      ⟨z, 0, hz⟩, fun a ha => ?_⟩
    · refine (hI.relMap_form i x).trans (Iff.trans ?_ (hB' i 1 _ _))
      rw [valueM_iff, ite_eq_right one_ne_zero, inv_one, one_smul]
    · obtain ⟨x, c, hc, hx⟩ := h6 a (Function.ne_iff.1 ha)
      exact ⟨x, by simpa only [fun i => (hB' i (c i) x (a i)).1 (hx i)] using hc⟩
  · rintro ⟨_, _, F, hF, _, hS⟩
    refine hF.realize_iff.2 ⟨⟨add_assoc, add_comm, add_zero, fun x => ?_, exists_ne 0⟩,
      fun i => ⟨fun k l hk hl hkl x y => ?_, ?_, ?_, ?_⟩, fun a ha => ?_⟩
    · rw [multM_eq_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
    · simp only [multM_val, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rintro ⟨h, h'⟩
      exact hkl (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h) (h.trans h'.symm))
    · intro c d x y z
      simp only [valueM_forms_iff]
      rintro rfl rfl
      simp
    · intro c d x y z
      simp only [valueM_forms_iff]
      rintro rfl rfl
      simp
    · intro x
      rw [valueM_forms_iff, F.alt]
    · obtain ⟨x, hx⟩ := hS a (Function.ne_iff.2 ha)
      exact ⟨x, fun i => F.B i x (a i), hx, fun i => (valueM_forms_iff F i _ _ _).2 rfl⟩

/-- The models of the theory are those of its axiom. -/
theorem model_theory_iff {M : Type*} [(lang n).Structure M] :
    M ⊨ theory p n ↔ ∃ (_ : AddCommGroup M) (_ : Module (ZMod p) M)
      (F : Forms (ZMod p) (Fin n) M), Represents F ∧ Nontrivial M ∧ F.Separates := by
  rw [theory, Theory.model_singleton_iff, realize_axiomSentence_iff]

/-- Every space `V ≠ 0` with `n` forms that satisfies (S) is a model of the theory. -/
theorem model_formStructure {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Nontrivial V]
    {F : Forms (ZMod p) (Fin n) V} (hF : F.Separates) :
    letI := formStructure F
    V ⊨ theory p n :=
  letI := formStructure F
  model_theory_iff.2 ⟨inferInstance, inferInstance, F, represents_formStructure F, inferInstance,
    hF⟩

end P0128
