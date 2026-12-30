module

public import Formalized.P0128.Functionals
public import Mathlib.ModelTheory.Semantics
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# P0128: the language and the axioms for spaces with forms and functionals

Let `K` be a finite field. The models of the theory `P0128.mixedTheory K n m` are the vector spaces
`V ≠ 0` over `K` with `n` alternating bilinear forms `B₁, …, Bₙ` and `m` linear functionals
`f₁, …, fₘ` that satisfy (S): for all vectors `a₁, …, aₙ` and all scalars `l₁, …, lₘ`, not all zero,
there is a vector `x` with `∑ᵢ Bᵢ(x, aᵢ) + ∑ⱼ lⱼ fⱼ(x) ≠ 0`.

The language `P0128.mixedLang K n m` has a constant `0`, a binary function symbol `+`, a function
symbol for the multiplication by `c`, for every `c` in `K`, and a relation symbol for each of the
conditions `Bᵢ(x, y) = c` and `fⱼ(x) = c`. So it is finite.

* `P0128.mixedAxiom K n m`: the single axiom of the theory. It is a finite conjunction, which is
  written down explicitly.
* `P0128.model_mixedTheory_iff`: its models are the spaces described above.
-/

@[expose] public noncomputable section

namespace P0128

open FirstOrder Language Structure

/-! ### The language -/

/-- The function symbols: the constant `0`, the sum, and the multiplication by `c`, for every scalar
`c`. -/
inductive MixedFunc (K : Type) : ℕ → Type
  | zero : MixedFunc K 0
  | add : MixedFunc K 2
  | smul (c : K) : MixedFunc K 1

/-- The relation symbols: `form i c` stands for the condition `Bᵢ(x, y) = c`, and `func j c` stands
for the condition `fⱼ(x) = c`. -/
inductive MixedRel (K : Type) (n m : ℕ) : ℕ → Type
  | form (i : Fin n) (c : K) : MixedRel K n m 2
  | func (j : Fin m) (c : K) : MixedRel K n m 1

/-- The language of the spaces over `K` with `n` alternating forms and `m` functionals: the symbols
`0` and `+`, a function symbol for the multiplication by each `c` in `K`, and a relation symbol for
each of the conditions `Bᵢ(x, y) = c` and `fⱼ(x) = c`. -/
def mixedLang (K : Type) (n m : ℕ) : Language.{0, 0} := ⟨MixedFunc K, MixedRel K n m⟩

variable {K : Type} {n m : ℕ}

/-- If `K` is finite, then the language has only finitely many symbols. -/
instance [Finite K] : Finite (mixedLang K n m).Symbols :=
  Finite.of_surjective (fun s : Bool ⊕ K ⊕ (Fin n × K) ⊕ (Fin m × K) => (match s with
    | .inl true => .inl ⟨0, .zero⟩
    | .inl false => .inl ⟨2, .add⟩
    | .inr (.inl c) => .inl ⟨1, .smul c⟩
    | .inr (.inr (.inl q)) => .inr ⟨2, .form q.1 q.2⟩
    | .inr (.inr (.inr q)) => .inr ⟨1, .func q.1 q.2⟩ : (mixedLang K n m).Symbols)) (by
      rintro (⟨_, _ | _ | c⟩ | ⟨_, ⟨i, c⟩ | ⟨j, c⟩⟩)
      exacts [⟨.inl true, rfl⟩, ⟨.inl false, rfl⟩, ⟨.inr (.inl c), rfl⟩,
        ⟨.inr (.inr (.inl (i, c))), rfl⟩, ⟨.inr (.inr (.inr (j, c))), rfl⟩])

/-! ### The axioms -/

section Axioms

variable {α : Type*} {k : ℕ}

instance : Zero ((mixedLang K n m).Term α) := ⟨.func MixedFunc.zero ![]⟩

instance : Add ((mixedLang K n m).Term α) := ⟨fun s t => .func MixedFunc.add ![s, t]⟩

instance : SMul K ((mixedLang K n m).Term α) := ⟨fun c t => .func (MixedFunc.smul c) ![t]⟩

/-- The formula `Bᵢ(s, t) = c`. -/
def formEq (i : Fin n) (c : K) (s t : (mixedLang K n m).Term (α ⊕ Fin k)) :
    (mixedLang K n m).BoundedFormula α k :=
  Relations.boundedFormula₂ (L := mixedLang K n m) (MixedRel.form i c) s t

/-- The formula `fⱼ(t) = c`. -/
def funcEq (j : Fin m) (c : K) (t : (mixedLang K n m).Term (α ⊕ Fin k)) :
    (mixedLang K n m).BoundedFormula α k :=
  Relations.boundedFormula₁ (L := mixedLang K n m) (MixedRel.func j c) t

variable (K n m) [Field K] [Finite K]

/-- The axioms for a vector space `V ≠ 0` over `K`. The rules for scalars are conjunctions over all
scalars. (The other rules, for example that every `x` has the inverse `(-1) x`, follow.) -/
def mixedSpaceAxiom : (mixedLang K n m).Sentence :=
  (∀' ∀' ∀' (((&0 + &1) + &2) =' (&0 + (&1 + &2)))) ⊓
  (∀' ∀' ((&0 + &1) =' (&1 + &0))) ⊓
  (∀' ((&0 + 0) =' &0)) ⊓
  (∀' (((0 : K) • &0) =' 0)) ⊓
  (∀' (((1 : K) • &0) =' &0)) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀' (((c.1 + c.2) • &0) =' (c.1 • &0 + c.2 • &0))) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀' (((c.1 * c.2) • &0) =' (c.1 • c.2 • &0))) ⊓
  (BoundedFormula.iInf fun c : K => ∀' ∀' ((c • (&0 + &1)) =' (c • &0 + c • &1))) ⊓
  (∃' ∼(&0 =' 0))

variable {n} in
/-- The axioms for an alternating bilinear form `Bᵢ`: for all `x` and `y` there is exactly one `c`
with `Bᵢ(x, y) = c`; the function `Bᵢ` is linear in both arguments; and `Bᵢ(x, x) = 0`. -/
def mixedFormAxiom (i : Fin n) : (mixedLang K n m).Sentence :=
  (∀' ∀' BoundedFormula.iSup fun c : K => formEq i c &0 &1) ⊓
  (BoundedFormula.iInf fun c : {c : K × K // c.1 ≠ c.2} =>
    ∀' ∀' ∼(formEq i c.1.1 &0 &1 ⊓ formEq i c.1.2 &0 &1)) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀' ∀' ∀'
    (formEq i c.1 &0 &2 ⟹ formEq i c.2 &1 &2 ⟹ formEq i (c.1 + c.2) (&0 + &1) &2)) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀' ∀'
    (formEq i c.2 &0 &1 ⟹ formEq i (c.1 * c.2) (c.1 • &0) &1)) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀' ∀' ∀'
    (formEq i c.1 &0 &1 ⟹ formEq i c.2 &0 &2 ⟹ formEq i (c.1 + c.2) &0 (&1 + &2))) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀' ∀'
    (formEq i c.2 &0 &1 ⟹ formEq i (c.1 * c.2) &0 (c.1 • &1))) ⊓
  (∀' formEq i 0 &0 &0)

variable {m} in
/-- The axioms for a linear functional `fⱼ`: for every `x` there is exactly one `c` with
`fⱼ(x) = c`, and the function `fⱼ` is linear. -/
def mixedFuncAxiom (j : Fin m) : (mixedLang K n m).Sentence :=
  (∀' BoundedFormula.iSup fun c : K => funcEq j c &0) ⊓
  (BoundedFormula.iInf fun c : {c : K × K // c.1 ≠ c.2} =>
    ∀' ∼(funcEq j c.1.1 &0 ⊓ funcEq j c.1.2 &0)) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀' ∀'
    (funcEq j c.1 &0 ⟹ funcEq j c.2 &1 ⟹ funcEq j (c.1 + c.2) (&0 + &1))) ⊓
  (BoundedFormula.iInf fun c : K × K => ∀'
    (funcEq j c.2 &0 ⟹ funcEq j (c.1 * c.2) (c.1 • &0)))

/-- The axiom (S). It is a conjunction over all tuples `l₁, …, lₘ` of scalars. In the formulas the
variables `a₁, …, aₙ` are the first `n` variables, and `x` is the last one. The premise says that
some `aᵢ` or some `lⱼ` is not zero. The conclusion `∑ᵢ Bᵢ(x, aᵢ) + ∑ⱼ lⱼ fⱼ(x) ≠ 0` is a disjunction
over all values `c₁, …, cₙ` of the forms and `d₁, …, dₘ` of the functionals with
`∑ᵢ cᵢ + ∑ⱼ lⱼ dⱼ ≠ 0`. -/
def mixedSeparationAxiom : (mixedLang K n m).Sentence :=
  BoundedFormula.iInf fun l : Fin m → K =>
    ((BoundedFormula.iSup fun s : Fin n ⊕ {j : Fin m // l j ≠ 0} =>
        Sum.elim (fun i => ∼(&i =' 0)) (fun _ => ⊤) s) ⟹
      ∃' BoundedFormula.iSup fun c : {c : (Fin n → K) × (Fin m → K) //
          ∑ i, c.1 i + ∑ j, l j * c.2 j ≠ 0} =>
        (BoundedFormula.iInf fun i => formEq i (c.1.1 i) &(Fin.last n) &(i.castSucc)) ⊓
          BoundedFormula.iInf fun j => funcEq j (c.1.2 j) &(Fin.last n)).alls

/-- The conjunction of all axioms. Its models are the vector spaces `V ≠ 0` over `K` with `n`
alternating forms and `m` functionals that satisfy (S), see `P0128.model_mixedTheory_iff`. -/
def mixedAxiom : (mixedLang K n m).Sentence :=
  mixedSpaceAxiom K n m ⊓ BoundedFormula.iInf (mixedFormAxiom K m) ⊓
    BoundedFormula.iInf (mixedFuncAxiom K n) ⊓ mixedSeparationAxiom K n m

/-- The theory of spaces with `n` alternating forms and `m` functionals that satisfy (S). It has one
axiom. -/
def mixedTheory : (mixedLang K n m).Theory := {mixedAxiom K n m}

end Axioms

/-! ### The meaning of the axioms -/

/-- The symbols `0` and `+` and the symbols for the scalars have their usual meaning in `M`, and the
relation symbols stand for the relations `R i c` and `P j c`. -/
structure InterpretsMixed (M : Type*) [Zero M] [Add M] [SMul K M] [(mixedLang K n m).Structure M]
    (R : Fin n → K → M → M → Prop) (P : Fin m → K → M → Prop) : Prop where
  funMap_zero : ∀ x : Fin 0 → M, funMap (L := mixedLang K n m) MixedFunc.zero x = 0
  funMap_add : ∀ x : Fin 2 → M, funMap (L := mixedLang K n m) MixedFunc.add x = x 0 + x 1
  funMap_smul : ∀ c (x : Fin 1 → M), funMap (L := mixedLang K n m) (MixedFunc.smul c) x = c • x 0
  relMap_form : ∀ i c (x : Fin 2 → M),
    RelMap (L := mixedLang K n m) (MixedRel.form i c) x ↔ R i c (x 0) (x 1)
  relMap_func : ∀ j c (x : Fin 1 → M),
    RelMap (L := mixedLang K n m) (MixedRel.func j c) x ↔ P j c (x 0)

/-- The structure on the vector space `V` is the one that belongs to the forms and functionals `F`:
the function symbols have their usual meaning, and the relation symbols stand for the conditions
`Bᵢ(x, y) = c` and `fⱼ(x) = c`. -/
abbrev RepresentsMixed [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [(mixedLang K n m).Structure V] (F : MixedForms K (Fin n) (Fin m) V) : Prop :=
  InterpretsMixed V (fun i c x y => F.B i x y = c) fun j c x => F.f j x = c

/-- The structure that belongs to a space with forms and functionals. -/
@[instance_reducible]
def mixedStructure [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (F : MixedForms K (Fin n) (Fin m) V) : (mixedLang K n m).Structure V where
  funMap := fun f => match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
    | .smul c => fun x => c • x 0
  RelMap := fun r => match r with
    | .form i c => fun x => F.B i (x 0) (x 1) = c
    | .func j c => fun x => F.f j (x 0) = c

theorem representsMixed_mixedStructure [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (F : MixedForms K (Fin n) (Fin m) V) :
    letI := mixedStructure F
    RepresentsMixed F :=
  letI := mixedStructure F
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

section Meaning

variable {M : Type*} [Zero M] [Add M] [SMul K M] [(mixedLang K n m).Structure M]
  {R : Fin n → K → M → M → Prop} {P : Fin m → K → M → Prop} {α : Type*} {k : ℕ}

theorem InterpretsMixed.realize_zero (h : InterpretsMixed M R P) (v : α → M) :
    (0 : (mixedLang K n m).Term α).realize v = 0 :=
  h.funMap_zero _

theorem InterpretsMixed.realize_add (h : InterpretsMixed M R P) (s t : (mixedLang K n m).Term α)
    (v : α → M) : (s + t).realize v = s.realize v + t.realize v :=
  h.funMap_add _

theorem InterpretsMixed.realize_smul (h : InterpretsMixed M R P) (c : K)
    (t : (mixedLang K n m).Term α) (v : α → M) : (c • t).realize v = c • t.realize v :=
  h.funMap_smul _ _

private theorem InterpretsMixed.realize_formEq (h : InterpretsMixed M R P) (i : Fin n) (c : K)
    (s t : (mixedLang K n m).Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (formEq i c s t).Realize v xs ↔
      R i c (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂.trans (h.relMap_form _ _ _)

private theorem InterpretsMixed.realize_funcEq (h : InterpretsMixed M R P) (j : Fin m) (c : K)
    (t : (mixedLang K n m).Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (funcEq j c t).Realize v xs ↔ P j c (t.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₁.trans (h.relMap_func _ _ _)

/-- What the axioms say. -/
private theorem InterpretsMixed.realize_iff [Field K] [Finite K] (h : InterpretsMixed M R P) :
    M ⊨ mixedAxiom K n m ↔
    ((∀ x y z : M, x + y + z = x + (y + z)) ∧ (∀ x y : M, x + y = y + x) ∧ (∀ x : M, x + 0 = x) ∧
      (∀ x : M, (0 : K) • x = 0) ∧ (∀ x : M, (1 : K) • x = x) ∧
      (∀ (c d : K) (x : M), (c + d) • x = c • x + d • x) ∧
      (∀ (c d : K) (x : M), (c * d) • x = c • d • x) ∧
      (∀ (c : K) (x y : M), c • (x + y) = c • x + c • y) ∧ ∃ x : M, x ≠ 0) ∧
    (∀ i, (∀ x y, ∃ c, R i c x y) ∧ (∀ c d, c ≠ d → ∀ x y, ¬ (R i c x y ∧ R i d x y)) ∧
      (∀ c d x y z, R i c x z → R i d y z → R i (c + d) (x + y) z) ∧
      (∀ c d x y, R i d x y → R i (c * d) (c • x) y) ∧
      (∀ c d x y z, R i c x y → R i d x z → R i (c + d) x (y + z)) ∧
      (∀ c d x y, R i d x y → R i (c * d) x (c • y)) ∧ ∀ x, R i 0 x x) ∧
    (∀ j, (∀ x, ∃ c, P j c x) ∧ (∀ c d, c ≠ d → ∀ x, ¬ (P j c x ∧ P j d x)) ∧
      (∀ c d x y, P j c x → P j d y → P j (c + d) (x + y)) ∧
      ∀ c d x, P j d x → P j (c * d) (c • x)) ∧
    ∀ (l : Fin m → K) (a : Fin n → M), ((∃ i, a i ≠ 0) ∨ ∃ j, l j ≠ 0) →
      ∃ (x : M) (c : Fin n → K), (∀ i, R i (c i) x (a i)) ∧ ∃ d : Fin m → K,
        ∑ i, c i + ∑ j, l j * d j ≠ 0 ∧ ∀ j, P j (d j) x := by
  rw [mixedAxiom, Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf, and_assoc,
    and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp [mixedSpaceAxiom, Sentence.Realize, Formula.Realize, Fin.snoc, h.realize_zero,
      h.realize_add, h.realize_smul, and_assoc]
  · simp [mixedFormAxiom, Sentence.Realize, Formula.Realize, Fin.snoc, h.realize_add,
      h.realize_smul, h.realize_formEq, and_assoc]
  · simp [mixedFuncAxiom, Sentence.Realize, Formula.Realize, Fin.snoc, h.realize_add,
      h.realize_smul, h.realize_funcEq, and_assoc]
  · refine BoundedFormula.realize_iInf.trans (forall_congr' fun l =>
      (BoundedFormula.realize_alls (v := default)).trans ?_)
    simp [h.realize_zero, h.realize_formEq, h.realize_funcEq]

end Meaning

/-- If the relations `Q c` hold for exactly one `c` at every `x`, then they belong to a function. -/
private theorem exists_function {X : Type*} {Q : K → X → Prop} (h₁ : ∀ x, ∃ c, Q c x)
    (h₂ : ∀ c d, c ≠ d → ∀ x, ¬ (Q c x ∧ Q d x)) : ∃ g : X → K, ∀ c x, Q c x ↔ g x = c := by
  choose g hg using h₁
  exact ⟨g, fun c x => ⟨fun h => by_contra fun hne => h₂ _ _ hne x ⟨hg x, h⟩, fun h => h ▸ hg x⟩⟩

variable [Field K] [Finite K]

/-- **The models of the theory** are the vector spaces `V ≠ 0` over `K` with `n` alternating
bilinear forms and `m` linear functionals that satisfy (S). -/
theorem model_mixedTheory_iff {M : Type*} [(mixedLang K n m).Structure M] :
    M ⊨ mixedTheory K n m ↔ ∃ (_ : AddCommGroup M) (_ : Module K M)
      (F : MixedForms K (Fin n) (Fin m) M), RepresentsMixed F ∧ Nontrivial M ∧ F.Separates := by
  rw [mixedTheory, Theory.model_singleton_iff]
  constructor
  · intro hM
    -- read the symbols as operations and relations
    let _ : Zero M := ⟨funMap (L := mixedLang K n m) MixedFunc.zero ![]⟩
    let _ : Add M := ⟨fun x y => funMap (L := mixedLang K n m) MixedFunc.add ![x, y]⟩
    let _ : SMul K M := ⟨fun c x => funMap (L := mixedLang K n m) (MixedFunc.smul c) ![x]⟩
    have eta (x : Fin 2 → M) : x = ![x 0, x 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have eta' (x : Fin 1 → M) : x = ![x 0] := funext (Fin.forall_fin_one.2 rfl)
    have hI : InterpretsMixed M
        (fun i c x y => RelMap (L := mixedLang K n m) (MixedRel.form i c) ![x, y])
        fun j c x => RelMap (L := mixedLang K n m) (MixedRel.func j c) ![x] :=
      ⟨fun x => by rw [Subsingleton.elim x ![] ]; rfl, fun x => congrArg _ (eta x),
        fun c x => congrArg _ (eta' x), fun i c x => by rw [← eta x], fun j c x => by rw [← eta' x]⟩
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, z, hz⟩, hR, hP, hS⟩ := hI.realize_iff.1 hM
    let _ : Neg M := ⟨fun x => (-1 : K) • x⟩
    let _ : AddCommGroup M :=
      { AddGroup.ofLeftAxioms (G := M) h1 (fun x => (h2 _ _).trans (h3 x)) (fun x => by
          have := h6 (-1) 1 x
          rw [neg_add_cancel, h4, h5] at this
          exact this.symm) with
        add_comm := h2 }
    let _ : Module K M :=
      { one_smul := h5
        mul_smul := h7
        smul_add := h8
        smul_zero := fun c => by
          have := h7 c 0 0
          rwa [mul_zero, h4, eq_comm] at this
        add_smul := h6
        zero_smul := h4 }
    choose B hB using fun i => exists_function (X := M × M) (fun q => (hR i).1 q.1 q.2)
      fun c d hcd q => (hR i).2.1 c d hcd q.1 q.2
    choose f hf using fun j => exists_function (hP j).1 (hP j).2.1
    have hB₀ (i x y) := (hB i _ (x, y)).2 rfl
    have hf₀ (j x) := (hf j _ x).2 rfl
    refine ⟨inferInstance, inferInstance,
      ⟨⟨fun i => LinearMap.mk₂ K (fun x y => B i (x, y))
          (fun x y z => (hB i _ (x + y, z)).1 ((hR i).2.2.1 _ _ _ _ _ (hB₀ i x z) (hB₀ i y z)))
          (fun c x y => (hB i _ (c • x, y)).1 ((hR i).2.2.2.1 c _ _ _ (hB₀ i x y)))
          (fun x y z => (hB i _ (x, y + z)).1
            ((hR i).2.2.2.2.1 _ _ _ _ _ (hB₀ i x y) (hB₀ i x z)))
          fun c x y => (hB i _ (x, c • y)).1 ((hR i).2.2.2.2.2.1 c _ _ _ (hB₀ i x y)),
          fun i x => (hB i _ (x, x)).1 ((hR i).2.2.2.2.2.2 x)⟩,
        fun j =>
          { toFun := f j
            map_add' := fun x y => (hf j _ _).1 ((hP j).2.2.1 _ _ _ _ (hf₀ j x) (hf₀ j y))
            map_smul' := fun c x => (hf j _ _).1 ((hP j).2.2.2 c _ _ (hf₀ j x)) }⟩,
      ⟨hI.funMap_zero, hI.funMap_add, hI.funMap_smul,
        fun i c x => (hI.relMap_form i c x).trans (hB i c (_, _)),
        fun j c x => (hI.relMap_func j c x).trans (hf j c _)⟩, ⟨z, 0, hz⟩, fun a l hal => ?_⟩
    obtain ⟨x, c, hx, d, hcd, hx'⟩ := hS l a (hal.imp Function.ne_iff.1 Function.ne_iff.1)
    obtain rfl : (fun i => B i (x, a i)) = c := funext fun i => (hB i _ (x, a i)).1 (hx i)
    obtain rfl : (fun j => f j x) = d := funext fun j => (hf j _ x).1 (hx' j)
    exact ⟨x, hcd⟩
  · rintro ⟨_, _, F, hF, _, hS⟩
    refine hF.realize_iff.2 ⟨⟨add_assoc, add_comm, add_zero, zero_smul K, one_smul K, add_smul,
      mul_smul, smul_add, exists_ne 0⟩,
      fun i => ⟨fun x y => ⟨_, rfl⟩, fun c d hcd x y h => hcd (h.1.symm.trans h.2), ?_, ?_, ?_, ?_,
        F.alt i⟩, fun j => ⟨fun x => ⟨_, rfl⟩, fun c d hcd x h => hcd (h.1.symm.trans h.2), ?_, ?_⟩,
      fun l a hal => ?_⟩
    · rintro c d x y z rfl rfl
      simp
    · rintro c d x y rfl
      simp
    · rintro c d x y z rfl rfl
      simp
    · rintro c d x y rfl
      simp
    · rintro c d x y rfl rfl
      simp
    · rintro c d x rfl
      simp
    · obtain ⟨x, hx⟩ := hS a l (hal.imp Function.ne_iff.2 Function.ne_iff.2)
      exact ⟨x, fun i => F.B i x (a i), fun _ => rfl, fun j => F.f j x, hx, fun _ => rfl⟩

/-- Every space `V ≠ 0` with forms and functionals that satisfies (S) is a model of the theory. -/
theorem model_mixedStructure {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    {F : MixedForms K (Fin n) (Fin m) V} (hF : F.Separates) :
    letI := mixedStructure F
    V ⊨ mixedTheory K n m :=
  letI := mixedStructure F
  model_mixedTheory_iff.2 ⟨inferInstance, inferInstance, F, representsMixed_mixedStructure F,
    inferInstance, hF⟩

end P0128
