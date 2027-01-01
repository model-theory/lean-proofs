module

public import Formalized.Common.DefinableOver
public import Formalized.P0087.Elimination.Defs
public import Formalized.P0087.Elimination.Transfer
public import TauCeti.ModelTheory.QuantifierElimination
import Formalized.Common.HahnField.ModelComplete
import Formalized.P0087.Elimination.Formulas
import Formalized.P0087.Roots

/-!
# P0087: quantifier elimination with predicates for additive equations

Let `F` be a finite field with `q` elements and characteristic `p`, and let `K = F((t^ℚ))`. For
`n ≥ 1` let `S_n(x₀, …, x_{n-1}, y)` be the relation

`∃ w, w ^ (p ^ n) + x_{n-1} w ^ (p ^ (n - 1)) + … + x₀ w = y`.

These relations come from Boissonneau's thesis (Münster 2022, Section 2.5.8). We derive the
following results from the elimination down to additive conditions.

* `P0087.hasQuantifierElimination_rootLang`: the field `K` has quantifier elimination in the
  language of rings with constants for the elements of `F`, a symbol for the function `r` and the
  relation symbols `S_n`.
* `P0087.hasQuantifierElimination_solvLang_of_natCard_eq_two`: if `q = 2`, then `K` has quantifier
  elimination in the language of rings with the relation symbols `S_n`.

Both are cases of one theorem on languages that consist of the language of rings, the relation
symbols `S_n` and further function symbols (`P0087.exists_isQF_solvLang`). We assume that the
further functions are definable in the valued field `K` with parameters from `F`, that there are
terms for the elements of `F`, and that for every term `t` there is a term `s` such that `t(x)` is
the product of `s(x) ^ (q - 1)` and a `(q - 1)`-th root of unity. Then every formula of the language
is equivalent to a finite disjunction of finite conjunctions of conditions
`∃ w, c₀(x) w + … + c_m(x) w ^ (p ^ m) = g(x)`, where the `c_i` and `g` are terms. Let `j` be the
largest number with `c_j(x) ≠ 0`. We write `w / c_j(x)` for `w` and multiply the equation by
`c_j(x) ^ (p ^ j - 1)`. This gives an instance of `S_j`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti HahnField
open scoped HahnSeries

universe u v w

namespace P0087

/-! ### The languages -/

/-- The relation symbols `S_n` for `n ≥ 1`. The symbol `S_n` has `n + 1` places, and it is
`SolvRel.solvable m` with `n = m + 1`. -/
inductive SolvRel : ℕ → Type
  | solvable (m : ℕ) : SolvRel (m + 2)

/-- The language of rings with the relation symbols `S_n` for `n ≥ 1` and further function symbols
from `G`, where `G k` is the set of the symbols with `k` places. -/
abbrev solvLang (G : ℕ → Type u) : Language := Language.ring.sum ⟨G, SolvRel⟩

/-- A field `K` as a structure for the language `solvLang G`. The symbols of the language of rings
have their usual meaning, `S_n(x₀, …, x_{n-1}, y)` is the relation
`∃ w, w ^ (p ^ n) + ∑ i < n, x_i w ^ (p ^ i) = y`, and the symbols in `G` are interpreted by the
functions `I`. -/
@[instance_reducible]
def solvStructure (p : ℕ) (K : Type*) [Field K] {G : ℕ → Type u}
    (I : ∀ k, G k → (Fin k → K) → K) : (solvLang G).Structure K :=
  letI := compatibleRingOfRing K
  letI : Language.Structure ⟨G, SolvRel⟩ K :=
    { funMap := fun {k} => I k
      RelMap := fun
        | .solvable m, x => ∃ w : K, w ^ p ^ (m + 1) +
            ∑ i : Fin (m + 1), x i.castSucc * w ^ p ^ (i : ℕ) = x (Fin.last (m + 1)) }
  Language.sumStructure _ _ K

/-- The further function symbols for `𝔽_q((t^ℚ))`: constants for the elements of `F`, and a symbol
for the function `r`. -/
inductive RootFunc (F : Type u) : ℕ → Type u
  | const (c : F) : RootFunc F 0
  | root : RootFunc F 1

/-- The meaning of these symbols in `F((t^ℚ))`. -/
noncomputable def rootFuncMap (F : Type u) [Field F] :
    ∀ k, RootFunc F k → (Fin k → F⟦ℚ⟧) → F⟦ℚ⟧
  | _, .const c, _ => HahnSeries.C c
  | _, .root, x => root (x 0)

/-- No further function symbols. -/
def noFuncMap (K : Type*) : ∀ k, (fun _ : ℕ => Empty) k → (Fin k → K) → K := fun _ e => e.elim

/-! ### Terms and quantifier-free formulas -/

section Terms

variable {p : ℕ} {K : Type*} [Field K] {G : ℕ → Type u} {I : ∀ k, G k → (Fin k → K) → K}
  {α : Type*}

/-- The ring of all functions that are given by terms of the language `solvLang G`. -/
def termFunctions (p : ℕ) (I : ∀ k, G k → (Fin k → K) → K) (α : Type*) :
    Subring ((α → K) → K) where
  carrier := {h | ∃ t : (solvLang G).Term α,
    (letI := solvStructure p K I; fun x => t.realize x) = h}
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨Term.func (.inl ringFunc.mul) ![s, t], rfl⟩
  one_mem' := ⟨Term.func (.inl ringFunc.one) ![], rfl⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨Term.func (.inl ringFunc.add) ![s, t], rfl⟩
  zero_mem' := ⟨Term.func (.inl ringFunc.zero) ![], rfl⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨Term.func (.inl ringFunc.neg) ![s], rfl⟩

/-- The equation `∑ i < n, a_i w ^ (p ^ i) + d w ^ (p ^ n) = g` with `d ≠ 0` has a solution if and
only if the equation `w ^ (p ^ n) + ∑ i < n, a_i d ^ (p ^ n - 1 - p ^ i) w ^ (p ^ i) =
g d ^ (p ^ n - 1)` has one. -/
theorem exists_normalized_iff (hp : 1 < p) {n : ℕ} (a : Fin n → K) {d : K} (hd : d ≠ 0) (g : K) :
    (∃ w : K, w ^ p ^ n + ∑ i, a i * d ^ (p ^ n - 1 - p ^ (i : ℕ)) * w ^ p ^ (i : ℕ) =
        g * d ^ (p ^ n - 1)) ↔
      ∃ w : K, ∑ i, a i * w ^ p ^ (i : ℕ) + d * w ^ p ^ n = g := by
  have hpos : 0 < p ^ n := pow_pos (zero_lt_one.trans hp) n
  have key (w : K) : (d * w) ^ p ^ n +
      ∑ i, a i * d ^ (p ^ n - 1 - p ^ (i : ℕ)) * (d * w) ^ p ^ (i : ℕ) =
        (∑ i, a i * w ^ p ^ (i : ℕ) + d * w ^ p ^ n) * d ^ (p ^ n - 1) := by
    have h1 (i : Fin n) : a i * d ^ (p ^ n - 1 - p ^ (i : ℕ)) * (d * w) ^ p ^ (i : ℕ) =
        a i * w ^ p ^ (i : ℕ) * d ^ (p ^ n - 1) := by
      have h2 : p ^ (i : ℕ) ≤ p ^ n - 1 := Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right hp i.2)
      have h3 : d ^ (p ^ n - 1) = d ^ (p ^ n - 1 - p ^ (i : ℕ)) * d ^ p ^ (i : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel h2]
      rw [h3, mul_pow]
      ring
    have h4 : d ^ p ^ n = d * d ^ (p ^ n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, mul_pow, h4]
    ring
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w / d, mul_right_cancel₀ (pow_ne_zero (p ^ n - 1) hd) ?_⟩
    rw [← key, mul_div_cancel₀ _ hd, hw]
  · rintro ⟨w, hw⟩
    exact ⟨d * w, by rw [key, hw]⟩

/-- **Additive conditions without quantifiers.** Let `c_i` and `g` be given by terms of the language
`solvLang G`. Then the condition `∃ w, ∑ i, c_i(x) w ^ (p ^ i) = g(x)` is expressed by a
quantifier-free formula of this language. -/
theorem exists_isQF_condSet (hp : 1 < p) {n : ℕ} (c : Fin n → termFunctions p I α)
    (g : termFunctions p I α) : ∃ ψ : (solvLang G).Formula α, ψ.IsQF ∧ ∀ x : α → K,
      (letI := solvStructure p K I; ψ.Realize x) ↔
        x ∈ condSet p (fun i => (c i : (α → K) → K)) g := by
  let := solvStructure p K I
  have hzero (x : α → K) :
      (Term.func (.inl ringFunc.zero) ![] : (solvLang G).Term α).realize x = (0 : K) := rfl
  -- equations
  have heq (h : termFunctions p I α) : ∃ ψ : (solvLang G).Formula α, ψ.IsQF ∧
      ∀ x : α → K, ψ.Realize x ↔ (h : (α → K) → K) x = 0 := by
    obtain ⟨t, ht⟩ := h.2
    refine ⟨t.equal (Term.func (.inl ringFunc.zero) ![]),
      (BoundedFormula.IsAtomic.equal _ _).isQF, fun x => ?_⟩
    rw [Formula.realize_equal, hzero, ← ht]
  induction n with
  | zero =>
    obtain ⟨ψ, hψ, h⟩ := heq g
    refine ⟨ψ, hψ, fun x => (h x).trans ⟨fun hx => ⟨0, by simp [hx]⟩, ?_⟩⟩
    rintro ⟨w, hw⟩
    simpa using hw.symm
  | succ n ih =>
    obtain ⟨ψ₀, hψ₀, h₀⟩ := ih fun i => c i.castSucc
    obtain ⟨E, hE, hE'⟩ := heq (c (Fin.last n))
    -- the formula for the tuples with `c_n(x) ≠ 0`
    obtain ⟨θ, hθ, h₁⟩ : ∃ θ : (solvLang G).Formula α, θ.IsQF ∧
        ∀ x : α → K, (c (Fin.last n) : (α → K) → K) x ≠ 0 →
          (θ.Realize x ↔ x ∈ condSet p (fun i => (c i : (α → K) → K)) g) := by
      rcases n with _ | m
      · refine ⟨⊤, .top, fun x hx => iff_of_true (by simp)
          ⟨(g : (α → K) → K) x / (c (Fin.last 0) : (α → K) → K) x, ?_⟩⟩
        rw [Fin.sum_univ_one]
        simpa using mul_div_cancel₀ _ hx
      · let d := c (Fin.last (m + 1))
        let e : Fin (m + 2) → termFunctions p I α :=
          Fin.snoc (fun i : Fin (m + 1) => c i.castSucc * d ^ (p ^ (m + 1) - 1 - p ^ (i : ℕ)))
            (g * d ^ (p ^ (m + 1) - 1))
        choose s hs using fun i => (e i).2
        refine ⟨Relations.formula (.inr (.solvable m) : (solvLang G).Relations (m + 2)) s,
          (BoundedFormula.IsAtomic.rel _ _).isQF, fun x hx => ?_⟩
        have hs' (i : Fin (m + 2)) : (s i).realize x = (e i : (α → K) → K) x := congrFun (hs i) x
        refine Formula.realize_rel.trans ?_
        change (∃ w : K, w ^ p ^ (m + 1) + ∑ i : Fin (m + 1),
          (s i.castSucc).realize x * w ^ p ^ (i : ℕ) = (s (Fin.last _)).realize x) ↔
            ∃ w : K, ∑ i : Fin (m + 2), (c i : (α → K) → K) x * w ^ p ^ (i : ℕ) =
              (g : (α → K) → K) x
        simp only [hs', e, Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_castSucc (n := m + 1),
          Fin.val_castSucc, Fin.val_last]
        exact exists_normalized_iff hp (fun i => (c i.castSucc : (α → K) → K) x) hx _
    refine ⟨(E ⊓ ψ₀) ⊔ (E.not ⊓ θ), (hE.inf hψ₀).sup (hE.not.inf hθ), fun x => ?_⟩
    rw [Formula.realize_sup, Formula.realize_inf, Formula.realize_inf, Formula.realize_not, hE']
    by_cases hx : (c (Fin.last n) : (α → K) → K) x = 0
    · rw [and_iff_right hx, or_iff_left (fun h => h.1 hx), h₀]
      refine exists_congr fun w => ?_
      simp only [Fin.sum_univ_castSucc, hx, zero_mul, add_zero, Fin.val_castSucc]
    · rw [or_iff_right (fun h => hx h.1), and_iff_right hx, h₁ x hx]

end Terms

/-! ### Definability in the valued field -/

section Definable

variable {K : Type v} [Field K]

/-- The field operations are definable in the language of valued fields. -/
theorem definableField_valLang (V : ValuationSubring K) :
    letI := V.valStructure
    DefinableField valLang K := by
  let := V.valStructure
  constructor
  · have h : (fun v : Fin 2 → K => v 0 + v 1) =
        Structure.funMap (L := valLang) (.inl addFunc) :=
      (V.valStructure_funMap addFunc).symm
    rw [h]
    exact Set.DefinableFun.fun_symbol (L := valLang) _
  · have h : (fun v : Fin 2 → K => v 0 * v 1) =
        Structure.funMap (L := valLang) (.inl mulFunc) :=
      (V.valStructure_funMap mulFunc).symm
    rw [h]
    exact Set.DefinableFun.fun_symbol (L := valLang) _

/-- Powers of definable functions are definable. -/
theorem definableOver_pow {L : Language} [L.Structure K] [DefinableField L K] {A : Set K}
    {X : Type*} [PlotSpace L K X] {h : X → K} (hh : L.DefinableOver A h) (k : ℕ) :
    L.DefinableOver A fun x => h x ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using DefinableOver.one
  | succ k ih => simpa only [pow_succ] using ih.mul hh

/-- Let the further functions of the language `solvLang G` be definable over `A` in the valued field
`K`. Then every formula of this language defines a set that is definable over `A` in the valued
field `K`. -/
theorem definableOver_realize {p : ℕ} {G : ℕ → Type w} {I : ∀ k, G k → (Fin k → K) → K}
    (V : ValuationSubring K) {A : Set K}
    (hI : ∀ k (g : G k), letI := V.valStructure; valLang.DefinableOver A (I k g)) {α : Type}
    {n : ℕ} (φ : (solvLang G).BoundedFormula α n) :
    letI := V.valStructure
    valLang.DefinableOver A fun q : (α → K) × (Fin n → K) =>
      (letI := solvStructure p K I; φ.Realize q.1 q.2) := by
  let := V.valStructure
  have := definableField_valLang V
  -- terms
  have hterm {β : Type} (t : (solvLang G).Term β) : valLang.DefinableOver A fun v : β → K =>
      (letI := solvStructure p K I; t.realize v) := by
    induction t with
    | var i => exact .apply i
    | @func k f ts ih =>
      rcases f with f | g
      · cases f with
        | add => exact (ih 0).add (ih 1)
        | mul => exact (ih 0).mul (ih 1)
        | neg => exact (ih 0).neg
        | zero => exact .zero
        | one => exact .one
      · exact (hI k g).comp (.pi fun i => ih i)
  have hterm' {n : ℕ} (t : (solvLang G).Term (α ⊕ Fin n)) :
      valLang.DefinableOver A fun q : (α → K) × (Fin n → K) =>
        (letI := solvStructure p K I; t.realize (Sum.elim q.1 q.2)) :=
    (hterm t).comp (.sumElim .fst .snd)
  induction φ with
  | falsum => exact .const_prop False
  | equal t₁ t₂ => exact (hterm' t₁).eq (hterm' t₂)
  | @rel n k R ts =>
    rcases R with R | R
    · exact R.elim
    · cases R with
      | solvable m =>
        refine DefinableOver.exists_elem (P := fun (q : (α → K) × (Fin n → K)) (w : K) =>
          w ^ p ^ (m + 1) + ∑ i : Fin (m + 1), (letI := solvStructure p K I;
            (ts i.castSucc).realize (Sum.elim q.1 q.2)) * w ^ p ^ (i : ℕ) =
              (letI := solvStructure p K I; (ts (Fin.last _)).realize (Sum.elim q.1 q.2))) ?_
        exact ((definableOver_pow .snd _).add (.sum fun i =>
          ((hterm' _).comp .fst).mul (definableOver_pow .snd _))).eq ((hterm' _).comp .fst)
  | imp _ _ h₁ h₂ => exact h₁.imp h₂
  | @all n φ ih =>
    refine DefinableOver.forall_elem (P := fun (q : (α → K) × (Fin n → K)) (a : K) =>
      (letI := solvStructure p K I; φ.Realize q.1 (Fin.snoc q.2 a))) ?_
    have hsnoc (i : Fin (n + 1)) :
        valLang.DefinableOver A fun x : ((α → K) × (Fin n → K)) × K =>
          (Fin.snoc x.1.2 x.2 : Fin (n + 1) → K) i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have h : (fun x : ((α → K) × (Fin n → K)) × K =>
            (Fin.snoc x.1.2 x.2 : Fin (n + 1) → K) (Fin.last n)) = fun x => x.2 :=
          funext fun x => Fin.snoc_last _ _
        rw [h]
        exact .snd
      · have h : (fun x : ((α → K) × (Fin n → K)) × K =>
            (Fin.snoc x.1.2 x.2 : Fin (n + 1) → K) j.castSucc) = fun x => x.1.2 j :=
          funext fun x => Fin.snoc_castSucc _ _ _
        rw [h]
        exact (DefinableOver.apply j).comp (DefinableOver.snd.comp .fst)
    exact ih.comp (.prodMk (DefinableOver.fst.comp .fst) (.pi hsnoc))

end Definable

/-! ### The general theorem -/

/-- **Quantifier elimination, general form.** Let `F` be a finite field with `q` elements and
characteristic `p`, and let `K = F((t^ℚ))`. We consider the language that consists of the language
of rings, the relation symbols `S_n` and further function symbols. Suppose that the further
functions are definable in the valued field `K` with parameters from `F`, that the elements of `F`
are given by terms, and that for every term `t` there is a term `s` such that `t(x)` is the product
of `s(x) ^ (q - 1)` and a `(q - 1)`-th root of unity, for all `x`. Then every formula of this
language is equivalent in `K` to a quantifier-free formula. -/
theorem exists_isQF_solvLang (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p]
    {G : ℕ → Type w} {I : ∀ k, G k → (Fin k → F⟦ℚ⟧) → F⟦ℚ⟧}
    (hI : ∀ k (g : G k), letI := (hahnRing F).valStructure
      valLang.DefinableOver (Set.range (HahnSeries.C : F →+* F⟦ℚ⟧)) (I k g))
    {α : Type} [Finite α] (hconst : ∀ c : F, (fun _ => HahnSeries.C c) ∈ termFunctions p I α)
    (hroot : ∀ h ∈ termFunctions p I α, ∃ r ∈ termFunctions p I α, ∀ x, ∃ c : F⟦ℚ⟧,
      c ^ (Nat.card F - 1) = 1 ∧ h x = c * r x ^ (Nat.card F - 1))
    (φ : (solvLang G).Formula α) :
    ∃ ψ : (solvLang G).Formula α, ψ.IsQF ∧ ∀ x : α → F⟦ℚ⟧,
      (letI := solvStructure p F⟦ℚ⟧ I; φ.Realize x) ↔
        (letI := solvStructure p F⟦ℚ⟧ I; ψ.Realize x) := by
  classical
  have hp : 1 < p := by
    obtain ⟨p', f, hp', hFp', -, -⟩ := exists_charP_natCard_eq_pow F
    obtain rfl := CharP.eq F hFp' ‹CharP F p›
    exact hp'.out.one_lt
  let A : Set F⟦ℚ⟧ := Set.range (HahnSeries.C : F →+* F⟦ℚ⟧)
  -- the formula `φ` is equivalent to a formula of the language of valued fields with constants
  obtain ⟨φ', hφ'⟩ : ∃ φ' : valLang.Formula (A ⊕ α), ∀ x : α → F⟦ℚ⟧,
      (letI := solvStructure p F⟦ℚ⟧ I; φ.Realize x) ↔
        (hahnRing F).Realize φ' (Sum.elim (↑) x) := by
    let := (hahnRing F).valStructure
    have h1 : valLang.DefinableOver A fun x : α → F⟦ℚ⟧ =>
        (letI := solvStructure p F⟦ℚ⟧ I; φ.Realize x) := by
      have h2 := (definableOver_realize (p := p) (hahnRing F) hI φ).comp
        (.prodMk .id (.pi fun i => i.elim0) :
          valLang.DefinableOver A fun x : α → F⟦ℚ⟧ => (x, (default : Fin 0 → F⟦ℚ⟧)))
      refine (congrArg (valLang.DefinableOver A) (funext fun x => ?_)).mp h2
      let := solvStructure p F⟦ℚ⟧ I
      exact congrArg (fun v => BoundedFormula.Realize φ x v) (Subsingleton.elim _ _)
    obtain ⟨φ', hφ'⟩ :=
      Set.definable_iff_exists_formula_sum.1 (definableOver_iff_definable.1 h1)
    exact ⟨φ', fun x => Set.ext_iff.1 hφ' x⟩
  have : Finite A := (Set.finite_range _).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨T, hT⟩ := exists_finset_condSet F p (termFunctions p I α) hconst hroot
    (φ'.relabel (Sum.map e id)) (Sum.elim
      (fun i => ⟨fun _ => (e.symm i : F⟦ℚ⟧), by
        obtain ⟨c, hc⟩ := (e.symm i).2
        rw [← hc]
        exact hconst c⟩)
      fun j => ⟨fun x => x j, Term.var j, rfl⟩)
  -- the additive conditions are expressed by quantifier-free formulas
  let := solvStructure p F⟦ℚ⟧ I
  obtain ⟨ψ, hψ, h⟩ := exists_formula_realize_iff (L := solvLang G) (M := F⟦ℚ⟧)
    (P := fun ψ : (solvLang G).Formula α => ψ.IsQF) .top BoundedFormula.isQF_bot
    (fun _ _ => .inf) (fun _ _ => .sup) (D := Set.univ)
    (H := fun (i : Σ n, (Fin n → termFunctions p I α) × termFunctions p I α) x =>
      x ∈ condSet p (fun j => (i.2.1 j : (α → F⟦ℚ⟧) → F⟦ℚ⟧)) i.2.2) (fun i => by
        obtain ⟨ψ, hψ, h⟩ := exists_isQF_condSet hp i.2.1 i.2.2
        exact ⟨ψ, hψ, fun x _ => h x⟩) T
  refine ⟨ψ, hψ, fun x => ?_⟩
  rw [h x trivial, ← hT x, hφ']
  let := (hahnRing F).valStructure
  refine Iff.trans ?_ (Formula.realize_relabel (L := valLang)).symm
  refine iff_of_eq (congrArg (fun v => φ'.Realize v) (funext fun i => ?_))
  rcases i with i | i
  · simp
  · rfl

/-- Quantifier elimination for the complete theory of a structure can be tested in the structure,
for formulas in the variables `x₁, …, xₙ`. -/
theorem hasQuantifierElimination_completeTheory {L : Language.{v, w}} {K : Type u} [L.Structure K]
    [Nonempty K] (h : ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧
      ∀ x : Fin n → K, φ.Realize x ↔ ψ.Realize x) :
    (L.completeTheory K).HasQuantifierElimination := by
  refine (Theory.hasQuantifierElimination_iff_finite_isQFEquivalent _).2 fun {α} _ φ => ?_
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨ψ, hψ, h⟩ := h n (φ.relabel e)
  refine .of_isQF (ψ := ψ.relabel e.symm) (hψ.relabel _)
    (iff_completeTheory_of_forall_realize_iff fun x => ?_)
  rw [Formula.realize_relabel, ← h, Formula.realize_relabel, Function.comp_assoc,
    e.symm_comp_self, Function.comp_id]

/-! ### The field with the function `r` -/

/-- The graph of the function `r`. -/
theorem root_eq_iff {F : Type u} [Field F] [Finite F] (a b : F⟦ℚ⟧) :
    root a = b ↔ (a = 0 ∧ b = 0) ∨ ((∃ d : F⟦ℚ⟧, d ≠ 0 ∧ b = d ^ (Nat.card F - 1)) ∧
      ∃ c : F, c ≠ 0 ∧ a = HahnSeries.C c * b ^ (Nat.card F - 1)) := by
  have hlc {d : F⟦ℚ⟧} (hd : d ≠ 0) : (d ^ (Nat.card F - 1)).leadingCoeff = 1 := by
    have : Fintype F := Fintype.ofFinite F
    rw [HahnSeries.leadingCoeff_pow, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (HahnSeries.leadingCoeff_ne_zero.2 hd)
  constructor
  · rintro rfl
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl ⟨rfl, root_zero⟩
    · obtain ⟨h1, h2⟩ := root_spec ha
      have h3 : root a ≠ 0 := HahnSeries.leadingCoeff_ne_zero.1 (by rw [h1]; exact one_ne_zero)
      obtain ⟨h4, h5⟩ := root_spec h3
      refine Or.inr ⟨⟨root (root a), ?_, ?_⟩, a.leadingCoeff,
        HahnSeries.leadingCoeff_ne_zero.2 ha, h2⟩
      · exact HahnSeries.leadingCoeff_ne_zero.1 (by rw [h4]; exact one_ne_zero)
      · rwa [h1, map_one, one_mul] at h5
  · rintro (⟨rfl, rfl⟩ | ⟨⟨d, hd, rfl⟩, c, hc, ha⟩)
    · exact root_zero
    · have h1 := hlc hd
      have h2 : a.leadingCoeff = c := by
        rw [ha, leadingCoeff_C_mul, HahnSeries.leadingCoeff_pow, h1, one_pow, mul_one]
      refine root_unique ?_ h1 (by rw [h2]; exact ha)
      rw [← HahnSeries.leadingCoeff_ne_zero, h2]
      exact hc

/-- The function `r` is definable in the valued field `F((t^ℚ))` with parameters from `F`. -/
theorem definableOver_root (F : Type u) [Field F] [Finite F] :
    letI := (hahnRing F).valStructure
    valLang.DefinableOver (Set.range (HahnSeries.C : F →+* F⟦ℚ⟧)) (root (F := F)) := by
  let := (hahnRing F).valStructure
  have := definableField_valLang (hahnRing F)
  refine .of_graph ?_
  simp only [root_eq_iff]
  refine .or (.and (DefinableOver.fst.eq .zero) (DefinableOver.snd.eq .zero)) (.and ?_ ?_)
  · refine DefinableOver.exists_elem (P := fun (q : F⟦ℚ⟧ × F⟦ℚ⟧) (d : F⟦ℚ⟧) =>
      d ≠ 0 ∧ q.2 = d ^ (Nat.card F - 1)) ?_
    exact .and (.not (DefinableOver.snd.eq .zero))
      ((DefinableOver.snd.comp .fst).eq (definableOver_pow .snd _))
  · refine .exists_finite fun c => .and (.const_prop _) (DefinableOver.fst.eq
      (.mul (.const ?_) (definableOver_pow .snd _)))
    exact (valLang.dcl F⟦ℚ⟧).le_closure _ ⟨c, rfl⟩

/-- **Theorem.** Let `F` be a finite field of characteristic `p`. The field `F((t^ℚ))` has
quantifier elimination in the language of rings with constants for the elements of `F`, a symbol for
the function `r` and the relation symbols `S_n` for `n ≥ 1`. -/
theorem hasQuantifierElimination_rootLang (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    letI := solvStructure p F⟦ℚ⟧ (rootFuncMap F)
    ((solvLang (RootFunc F)).completeTheory F⟦ℚ⟧).HasQuantifierElimination := by
  let := solvStructure p F⟦ℚ⟧ (rootFuncMap F)
  have hF : 1 < Nat.card F := Finite.one_lt_card
  refine hasQuantifierElimination_completeTheory fun n φ => ?_
  refine exists_isQF_solvLang F p (fun k g => ?_) (fun c => ?_) ?_ φ
  · let := (hahnRing F).valStructure
    cases g with
    | const c => exact .const ((valLang.dcl F⟦ℚ⟧).le_closure _ ⟨c, rfl⟩)
    | root => exact (definableOver_root F).comp (.apply 0)
  · exact ⟨Term.func (.inr (.const c)) ![], rfl⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨_, ⟨Term.func (.inr .root) ![t], rfl⟩, fun x => ?_⟩
    change ∃ c : F⟦ℚ⟧, c ^ (Nat.card F - 1) = 1 ∧
      t.realize x = c * root (t.realize x) ^ (Nat.card F - 1)
    rcases eq_or_ne (t.realize x) 0 with h0 | h0
    · refine ⟨1, one_pow _, ?_⟩
      rw [h0, root_zero, zero_pow (by omega), mul_zero]
    · have : Fintype F := Fintype.ofFinite F
      refine ⟨HahnSeries.C (t.realize x).leadingCoeff, ?_, (root_spec h0).2⟩
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one _
        (HahnSeries.leadingCoeff_ne_zero.2 h0), map_one]

/-! ### The field with two elements -/

/-- **Theorem.** Let `F` be the field with two elements. The field `F((t^ℚ))` has quantifier
elimination in the language of rings with the relation symbols `S_n` for `n ≥ 1`. -/
theorem hasQuantifierElimination_solvLang_of_natCard_eq_two (F : Type u) [Field F]
    (hF : Nat.card F = 2) :
    letI := solvStructure 2 F⟦ℚ⟧ (noFuncMap F⟦ℚ⟧)
    ((solvLang fun _ => Empty).completeTheory F⟦ℚ⟧).HasQuantifierElimination := by
  let := solvStructure 2 F⟦ℚ⟧ (noFuncMap F⟦ℚ⟧)
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  have := charP_two_of_natCard_eq_two hF
  refine hasQuantifierElimination_completeTheory fun n φ => ?_
  refine exists_isQF_solvLang F 2 (fun k g => g.elim) (fun c => ?_) (fun h hh => ?_) φ
  · rcases eq_or_ne c 0 with rfl | hc
    · rw [map_zero]
      exact zero_mem _
    · have h1 : c = 1 := by
        have h2 := FiniteField.pow_card_sub_one_eq_one c hc
        rwa [← Nat.card_eq_fintype_card, hF, pow_one] at h2
      rw [h1, map_one]
      exact one_mem _
  · exact ⟨h, hh, fun x => ⟨1, one_pow _, by rw [hF, one_mul, pow_one]⟩⟩

end P0087
