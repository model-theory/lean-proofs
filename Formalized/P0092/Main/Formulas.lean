module

public import Formalized.P0092.Main.Internal
public import Mathlib.ModelTheory.Definability

/-!
# P0092: formulas with named variables

Internal relations are given by formulas in two variables, the parameter `n` and the code of the
argument. In the construction of the model we need formulas whose variables belong to the
generators. In this file we collect the tools to pass from one form to the other.

* `P0092.Main.varB`, `P0092.Main.boundB`: the variables of a formula are renamed.
* `P0092.Main.subst'`: definable values are inserted into a formula.
* `P0092.Main.least`: the formula which says that an element is the least one with a given property.
* `P0092.Main.Internal.of_formula`: a formula at internal arguments, which are natural numbers, is
  an internal relation.
* `P0092.Main.exists_codeFormula`: a formula that defines the code of a list from its entries.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open FirstOrder.Arithmetic FirstOrder.Arithmetic.ArithTheoryPresentation Encodable

namespace P0092.Main

set_option linter.concreteInstances false

section Formulas

variable {α β : Type*} {M : Type*} [Lₐ.Structure M]

/-- The formula `γ(v 0, …, v (k - 1))` with named variables. -/
def varB {k : ℕ} (γ : Lₐ.BoundedFormula Empty k) (v : Fin k → α) : Lₐ.Formula α :=
  γ.toFormula.relabel (Sum.elim Empty.elim v)

@[simp] theorem realize_varB {k : ℕ} {γ : Lₐ.BoundedFormula Empty k} {v : Fin k → α} {w : α → M} :
    (varB γ v).Realize w ↔ γ.Realize Empty.elim fun i => w (v i) := by
  rw [varB, Formula.realize_relabel, realize_toFormula]
  refine iff_of_eq (congr_arg₂ γ.Realize (Subsingleton.elim _ _) (funext fun i => ?_))
  rfl

/-- A formula whose variables are numbered, as a formula with bound variables. -/
def boundB {k : ℕ} (φ : Lₐ.Formula (Fin k)) : Lₐ.BoundedFormula Empty k :=
  BoundedFormula.relabel (n := k) (fun i : Fin k => .inr i) φ

@[simp] theorem realize_boundB {k : ℕ} {φ : Lₐ.Formula (Fin k)} {w : Fin k → M} :
    (boundB φ).Realize Empty.elim w ↔ φ.Realize w := by
  rw [boundB, realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) (funext fun i => ?_)
    (Subsingleton.elim _ _))
  simp

/-- The formula `ψ` in which the values that are defined by the formulas `φ b` are inserted for the
variables in `β`. -/
noncomputable def subst' [Finite β] (φ : β → Lₐ.Formula (α ⊕ Unit)) (ψ : Lₐ.Formula (α ⊕ β)) :
    Lₐ.Formula α :=
  Formula.iExs β ((Formula.iInf fun b => (φ b).relabel (Sum.elim .inl fun _ => .inr b)) ⊓ ψ)

@[simp] theorem realize_subst' [Finite β] {φ : β → Lₐ.Formula (α ⊕ Unit)} {ψ : Lₐ.Formula (α ⊕ β)}
    {v : α → M} : (subst' φ ψ).Realize v ↔
      ∃ z : β → M, (∀ b, (φ b).Realize (Sum.elim v fun _ => z b)) ∧ ψ.Realize (Sum.elim v z) := by
  rw [subst', Formula.realize_iExs]
  refine exists_congr fun z => ?_
  rw [Formula.realize_inf, Formula.realize_iInf]
  refine and_congr_left fun _ => forall_congr' fun b => ?_
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg (φ b).Realize (funext fun i => ?_))
  rcases i with i | i <;> rfl

/-- The formula which says that the variable `inr ()` is the least element that satisfies `θ`. -/
noncomputable def least (θ : Lₐ.Formula (α ⊕ Unit)) : Lₐ.Formula (α ⊕ Unit) :=
  θ ⊓ Formula.iAlls Unit ((θ.relabel (Sum.elim (.inl ∘ .inl) .inr)).imp
    (Term.le (.var (.inl (.inl (.inr ())))) (.var (.inl (.inr ())))))

variable [M ⊨ peanoTheory]

@[simp] theorem realize_least {θ : Lₐ.Formula (α ⊕ Unit)} {v : α → M} {y : M} :
    (least θ).Realize (Sum.elim v fun _ => y) ↔ θ.Realize (Sum.elim v fun _ => y) ∧
      ∀ y', θ.Realize (Sum.elim v fun _ => y') → y ≤ y' := by
  have key : ∀ i : Unit → M, ((θ.relabel (Sum.elim (.inl ∘ .inl) .inr)).imp
      (Term.le (.var (.inl (.inl (.inr ())))) (.var (.inl (.inr ()))))).Realize
        (fun a => Sum.elim (Sum.elim v fun _ => y) i a) ↔
      (θ.Realize (Sum.elim v fun _ => i ()) → y ≤ i ()) := by
    intro i
    rw [Formula.realize_imp, Formula.realize_relabel]
    refine imp_congr (iff_of_eq (congrArg θ.Realize (funext fun a => ?_))) ?_
    · rcases a with a | a <;> rfl
    · simp only [Formula.Realize, Term.realize_le]
      rfl
  rw [least, Formula.realize_inf, Formula.realize_iAlls]
  simp only [key]
  exact and_congr_right fun _ => ⟨fun h y' => h fun _ => y', fun h i => h (i ())⟩

/-- **The least number principle.** -/
theorem exists_least (θ : Lₐ.Formula (α ⊕ Unit)) (v : α → M)
    (h : ∃ y, θ.Realize (Sum.elim v fun _ => y)) :
    ∃ y, (least θ).Realize (Sum.elim v fun _ => y) := by
  have hdef : (Set.univ : Set M).Definable₁ Lₐ {y | θ.Realize (Sum.elim v fun _ => y)} := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    refine ⟨θ.relabel (Sum.map (fun i => ⟨v i, trivial⟩) fun _ => 0), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg θ.Realize (funext fun i => ?_))
    rcases i with i | i <;> rfl
  obtain ⟨y, hy, hmin⟩ := definable₁_exists_least hdef h
  exact ⟨y, realize_least.2 ⟨hy, hmin⟩⟩

end Formulas

/-! ### Internal relations and formulas -/

section Internal

variable [Models] {X : Type*} [Primcodable X]

/-- A formula at internal arguments, which are natural numbers, is an internal relation. -/
theorem Internal.of_formula {α : Type*} [Finite α] (φ : Lₐ.Formula α) {g : α → ℕ → X → ℕ}
    (hg : ∀ i, IntFun (g i)) :
    Internal fun n x => φ.Realize fun i => ((g i n x : ℕ) : K n) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  -- it is enough to consider the list of all arguments
  have h : Internal fun n (l : List ℕ) => φ.Realize fun i => ((l.getD (e i) 0 : ℕ) : K n) := by
    have hγ : ∀ i : ℕ, ∃ γ : Lₐ.BoundedFormula Empty 2, ∀ (M : Type) [Lₐ.Structure M]
        [M ⊨ peanoTheory] (a : ℕ) (y : M), γ.Realize Empty.elim ![(a : M), y] ↔
          y = ((Denumerable.ofNat (List ℕ) a).getD i 0 : ℕ) := fun i =>
      exists_rep₁ (((Primrec.list_getD 0).comp (Primrec.ofNat (List ℕ))
        (Primrec.const i)).to_comp)
    choose γ hγ using hγ
    refine ⟨boundB (subst' (fun i : α => varB (γ (e i)) ![.inl 1, .inr ()]) (φ.relabel .inr)),
      Eventually.of_forall fun n l => ?_⟩
    simp only [realize_boundB, realize_subst', realize_varB, Formula.realize_relabel]
    have hiff : ∀ (i : α) (y : K n), (γ (e i)).Realize Empty.elim (fun j =>
        (Sum.elim ![((n : ℕ) : K n), ((encode l : ℕ) : K n)] fun _ => y : Fin 2 ⊕ Unit → K n)
          ((![.inl 1, .inr ()] : Fin 2 → Fin 2 ⊕ Unit) j)) ↔
        y = ((l.getD (e i) 0 : ℕ) : K n) := by
      intro i y
      have h := hγ (e i) (K n) (encode l) y
      rw [Denumerable.ofNat_encode] at h
      rw [← h]
      refine iff_of_eq (congrArg _ (funext fun j => ?_))
      fin_cases j <;> rfl
    simp only [hiff]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain rfl : z = fun i => ((l.getD (e i) 0 : ℕ) : K n) := funext hz
      exact h
    · exact fun h => ⟨_, fun _ => rfl, h⟩
  refine (h.comp_intFun (IntFun.ofFn fun i : Fin k => hg (e.symm i))).congr' fun n x => ?_
  simp [List.getD]

omit [Models] in
/-- There is a formula that defines, in all models of Peano arithmetic, the code of a list of `m`
natural numbers from its entries. -/
theorem exists_codeFormula (m : ℕ) : ∃ κ : Lₐ.Formula (Fin m ⊕ Unit),
    ∀ (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory] (l : Fin m → ℕ) (c : M),
      κ.Realize (Sum.elim (fun i => (l i : M)) fun _ => c) ↔
        c = ((encode (List.ofFn l) : ℕ) : M) := by
  induction m with
  | zero =>
    refine ⟨varB (&0 =' 0) ![.inr ()], fun M _ _ l c => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨κ, hκ⟩ := ih
    obtain ⟨γ, hγ⟩ := exists_rep₂ (f := fun a b => (Nat.pair a b).succ)
      (Primrec.succ.comp Primrec₂.natPair).to_comp
    refine ⟨subst' (β := Unit) (fun _ => κ.relabel (Sum.elim (fun i => .inl (.inl i.succ)) .inr))
      (varB γ ![.inl (.inl 0), .inr (), .inl (.inr ())]), fun M _ _ l c => ?_⟩
    simp only [realize_subst', Formula.realize_relabel, realize_varB]
    have h₁ : ∀ y : M, κ.Realize ((Sum.elim (Sum.elim (fun i => ((l i : ℕ) : M)) fun _ : Unit => c)
        fun _ : Unit => y) ∘ (Sum.elim (fun i : Fin m => .inl (.inl i.succ)) .inr)) ↔
          y = ((encode (List.ofFn fun i : Fin m => l i.succ) : ℕ) : M) := by
      intro y
      rw [← hκ M (fun i => l i.succ) y]
      refine iff_of_eq (congrArg κ.Realize (funext fun i => ?_))
      rcases i with i | i <;> rfl
    have h₂ : ∀ y : Unit → M, γ.Realize Empty.elim (fun j => (Sum.elim (Sum.elim
        (fun i => ((l i : ℕ) : M)) fun _ => c) y : (Fin (m + 1) ⊕ Unit) ⊕ Unit → M)
          ((![.inl (.inl 0), .inr (), .inl (.inr ())] :
            Fin 3 → (Fin (m + 1) ⊕ Unit) ⊕ Unit) j)) ↔
          γ.Realize Empty.elim ![((l 0 : ℕ) : M), y (), c] := by
      intro y
      refine iff_of_eq (congrArg _ (funext fun j => ?_))
      fin_cases j <;> rfl
    simp only [h₁, h₂]
    rw [List.ofFn_succ, encode_list_cons, encode_nat]
    constructor
    · rintro ⟨z, hz, h⟩
      rw [hz ()] at h
      exact (hγ M _ _ c).1 h
    · exact fun h => ⟨fun _ => _, fun _ => rfl, (hγ M _ _ c).2 h⟩

/-- An internal function of lists is given by a formula in the parameter `n` and in the entries of
the list. The formula defines the value also among the nonstandard elements. -/
theorem IntFun.exists_formula {t : ℕ → List ℕ → ℕ} (ht : IntFun t) (m : ℕ) :
    ∃ θ : Lₐ.Formula (Option (Fin m) ⊕ Unit), ∀ᶠ n in 𝒰, ∀ (l : Fin m → ℕ) (y : K n),
      θ.Realize (Sum.elim (fun o => o.elim ((n : ℕ) : K n) fun i => ((l i : ℕ) : K n)) fun _ => y) ↔
        y = ((t n (List.ofFn l) : ℕ) : K n) := by
  obtain ⟨φ, hφ⟩ := ht
  obtain ⟨κ, hκ⟩ := exists_codeFormula m
  obtain ⟨π, hπ⟩ := exists_rep₂ Primrec₂.natPair.to_comp
  let θ₁ : Lₐ.BoundedFormula Empty 3 :=
    ∃' (π.substBound ![&1, &2, &3] ⊓ φ.substBound ![&0, &3])
  let θ₀ : Lₐ.Formula (Option (Fin m) ⊕ Unit) := subst' (β := Unit)
    (fun _ => κ.relabel (Sum.elim (fun i => .inl (.inl (some i))) .inr))
    (varB θ₁ ![.inl (.inl none), .inr (), .inl (.inr ())])
  refine ⟨least θ₀, ?_⟩
  filter_upwards [hφ] with n hn l y
  -- the formula `θ₀` for natural numbers
  have key : ∀ b : ℕ, θ₀.Realize (Sum.elim (fun o => o.elim ((n : ℕ) : K n)
      fun i => ((l i : ℕ) : K n)) fun _ => (b : K n)) ↔ b = t n (List.ofFn l) := by
    intro b
    simp only [θ₀, realize_subst', Formula.realize_relabel, realize_varB]
    have h₁ : ∀ z : K n, κ.Realize ((Sum.elim (Sum.elim (fun o => o.elim ((n : ℕ) : K n)
        fun i => ((l i : ℕ) : K n)) fun _ : Unit => (b : K n)) fun _ : Unit => z) ∘
          (Sum.elim (fun i : Fin m => .inl (.inl (some i))) .inr)) ↔
            z = ((encode (List.ofFn l) : ℕ) : K n) := by
      intro z
      rw [← hκ (K n) l z]
      refine iff_of_eq (congrArg κ.Realize (funext fun i => ?_))
      rcases i with i | i <;> rfl
    have h₂ : ∀ z : Unit → K n, θ₁.Realize Empty.elim (fun j => (Sum.elim (Sum.elim
        (fun o => o.elim ((n : ℕ) : K n) fun i => ((l i : ℕ) : K n)) fun _ => (b : K n))
          z : (Option (Fin m) ⊕ Unit) ⊕ Unit → K n)
          ((![.inl (.inl none), .inr (), .inl (.inr ())] :
            Fin 3 → (Option (Fin m) ⊕ Unit) ⊕ Unit) j)) ↔
          θ₁.Realize Empty.elim ![((n : ℕ) : K n), z (), (b : K n)] := by
      intro z
      refine iff_of_eq (congrArg _ (funext fun j => ?_))
      fin_cases j <;> rfl
    simp only [h₁, h₂]
    have h₃ : θ₁.Realize Empty.elim ![((n : ℕ) : K n), ((encode (List.ofFn l) : ℕ) : K n),
        (b : K n)] ↔ b = t n (List.ofFn l) := by
      simp only [θ₁, realize_ex, realize_inf, fin_snoc_3, realize_subst2_M, realize_subst3_M,
        realize_bvar_M]
      rw [← hn (List.ofFn l, b)]
      constructor
      · rintro ⟨c, hc, h⟩
        obtain rfl := (hπ (K n) (encode (List.ofFn l)) b c).1 hc
        exact h
      · exact fun h => ⟨_, (hπ (K n) (encode (List.ofFn l)) b _).2 rfl, h⟩
    rw [← h₃]
    exact ⟨fun ⟨z, hz, h⟩ => hz () ▸ h, fun h => ⟨fun _ => _, fun _ => rfl, h⟩⟩
  rw [realize_least]
  constructor
  · rintro ⟨h, hmin⟩
    obtain ⟨b, rfl⟩ := mem_range_natCast_of_le_natCast (hmin _ ((key _).2 rfl))
    rw [(key b).1 h]
  · rintro rfl
    refine ⟨(key _).2 rfl, fun y' hy' => ?_⟩
    by_contra hlt
    obtain ⟨b, rfl⟩ := mem_range_natCast_of_le_natCast (le_of_lt (not_le.1 hlt))
    rw [(key b).1 hy'] at hlt
    exact hlt le_rfl

end Internal

end P0092.Main
