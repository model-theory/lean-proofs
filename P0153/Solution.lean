module

public import Formalized.P0153
public import Formalized.P0153.Sharp
public import Formalized.P0153.Theories
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import TauCeti.ModelTheory.Sublanguage

/-!
# Monadically dependent classes have few types over finite sets: the proofs

The definitions are those of `Challenge.lean`, word for word. Then follow the proofs that they mean
the same as those of the library, which are in `Formalized/P0153/Defs.lean`,
`Formalized/P0153/Theories.lean` and `Formalized/Common/VCDensity.lean`. The first theorem follows
from `P0153.answer`. The second one is derived from it: only finitely many symbols occur in a
formula `φ`, and the type of a tuple in the language with these symbols determines its `φ`-type. The
third theorem is `P0153.exists_class_without_bound`, and the last one is `P0153.vc_eq`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped NNReal ENNReal

universe u v w u₁

namespace P0153

variable {L : Language.{u, v}}

/-! ### Monadically dependent classes -/

/-- The symbols `U₀, …, Uₙ₋₁` for the additional predicates. Each of them has one argument. -/
inductive UnarySymbol (n : ℕ) : ℕ → Type
  | U (i : Fin n) : UnarySymbol n 1

/-- The language with the unary predicates `U₀, …, Uₙ₋₁` and nothing else. (In Lean a language
consists of the sets of its function symbols and of its relation symbols with a given number of
arguments. `Empty` is the empty set.) So a structure for this language is a set with `n` subsets,
which may be chosen freely. -/
def unaryPredicates (n : ℕ) : Language.{0, 0} := ⟨fun _ => Empty, UnarySymbol n⟩

/-- The class `C` is **monadically independent**: there are a number `n` and a formula `θ(x, y)` in
the language `L` with `n` additional unary predicates such that every finite graph `H` is isomorphic
to an induced subgraph of the following graph, for some structure `M` in `C` and some interpretation
of the predicates by subsets of `M`. Its vertices are the elements of `M`, and two different
elements `a` and `b` are adjacent if `θ(a, b)` or `θ(b, a)` is true. (Dreier, Mählmann and
Toruńczyk, Section 4, for graphs; J. Duron, N. Mählmann and S. Toruńczyk, *Almost linear
neighborhood complexity in monadically dependent classes, via UDTFS*, arXiv:2612.26832v1,
Definition 2.2, for structures.) -/
def IsMonadicallyIndependent (C : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ∃ (n : ℕ) (θ : (L.sum (unaryPredicates n)).Formula (Fin 2)),
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      ∃ (M : Type w) (_ : L.Structure M) (_ : (unaryPredicates n).Structure M),
        C M ∧ H.IsIndContained (SimpleGraph.fromRel fun a b : M => θ.Realize ![a, b])

/-- The class `C` is **monadically dependent** if it is not monadically independent. -/
def IsMonadicallyDependent (C : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ¬ IsMonadicallyIndependent C

/-! ### Types over finite sets -/

/-- The **quantifier rank** of a formula: the depth of nesting of its quantifiers. In Lean formulas
are built from the false formula, equations and atomic formulas with a relation symbol by means of
implications and universal quantifiers. The other connectives and the existential quantifier are
abbreviations: `¬ φ` is `φ → ⊥`, and `∃ x, φ` is `¬ ∀ x, ¬ φ`. (L. Libkin, *Elements of finite model
theory*, Definition 3.8.) `L.BoundedFormula α n` consists of the formulas that may have `n` further
free variables; quantifiers bind them one after the other. -/
def quantifierRank {α : Type u₁} : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | _, .all φ => quantifierRank φ + 1

/-- `tp_q(b/A)`, the **type of quantifier rank `q`** of the tuple `b` over the finite set `A`. It
consists of all formulas with parameters from `A` and of quantifier rank at most `q` that are true
for `b`. In Lean, such a formula has the variables `x₁, …, x_k` for the tuple and one more variable
for each element `a` of `A`, and the value of this variable is `a`. (Dreier, Mählmann and Toruńczyk,
Section 4.) -/
def tp {M : Type w} [L.Structure M] {k : ℕ} (q : ℕ) (A : Finset M) (b : Fin k → M) :
    Set (L.Formula (A ⊕ Fin k)) :=
  {φ | quantifierRank φ ≤ q ∧ φ.Realize (Sum.elim (fun a : A => (a : M)) b)}

variable (L) in
/-- `Types_{k,q}(M/A)`, the set of the types of quantifier rank `q` over `A` that are realized by
`k`-tuples in `M`. (Dreier, Mählmann and Toruńczyk, Section 4.) In Lean `Set.range f` is the set of
all values of the function `f`. -/
def Types {M : Type w} [L.Structure M] (k q : ℕ) (A : Finset M) :
    Set (Set (L.Formula (A ⊕ Fin k))) :=
  Set.range fun b : Fin k → M => tp q A b

/-- The set of the **`φ`-types** over `A` that are realized in `M`. The `φ`-type of a tuple `b` is
the set of all tuples `a` of elements of `A` such that `φ(b; a)` is true. (Dreier, Eleftheriadis,
Mählmann, McCarty, Pilipczuk and Toruńczyk, Conjecture 3, where the two tuples of variables are
exchanged.) -/
def FormulaTypes {M : Type w} [L.Structure M] {k m : ℕ} (φ : L.Formula (Fin k ⊕ Fin m))
    (A : Finset M) : Set (Set (Fin m → A)) :=
  Set.range fun b : Fin k → M => {a | φ.Realize (Sum.elim b fun i => (a i : M))}

/-! ### Monadically NIP theories and the VC-density -/

variable (L) in
/-- The structure `M` has the **independence property**: there is a formula `φ(x; y)` such that for
every `n` there are tuples `b₀, …, bₙ₋₁` with the following property. For every set `I` of numbers
less than `n` there is a tuple `a` such that `φ(a; bᵢ)` is true if and only if `i ∈ I`. -/
def HasIndependenceProperty (M : Type w) [L.Structure M] : Prop :=
  ∃ (k m : ℕ) (φ : L.Formula (Fin k ⊕ Fin m)), ∀ n : ℕ, ∃ b : Fin n → Fin m → M,
    ∀ I : Set (Fin n), ∃ a : Fin k → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- The theory `T` is **monadically NIP**: no expansion of a model of `T` by finitely many unary
predicates has the independence property. (A formula contains only finitely many of the predicates.
So it does not matter whether one allows infinitely many. For the origin of the notion see
J. T. Baldwin and S. Shelah, *Second-order quantifiers and the complexity of theories*, 1985.) -/
def IsMonadicallyNIP (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (n : ℕ)
    [(unaryPredicates n).Structure M], ¬ HasIndependenceProperty (L.sum (unaryPredicates n)) M

/-- The real number `r` is a possible exponent for the formula `φ(x; y)` in the theory `T`: there is
a constant `c` such that every finite nonempty set `Y` of tuples in a model `M` of `T` has at most
`c |Y| ^ r` subsets of the form `{a ∈ Y | φ(a; b)}`, where `b` is a tuple of elements of `M`. -/
def IsVCExponent (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (Y : Finset (Fin m → M)),
    Y.Nonempty → ((Set.range fun b : Fin n → M =>
      {a : Fin m → M | a ∈ Y ∧ φ.Realize (Sum.elim a b)}).ncard : ℝ) ≤ c * (Y.card : ℝ) ^ r

/-- The **VC-density** of the formula `φ(x; y)` in the theory `T`: the infimum of all real numbers
`r ≥ 0` that are possible exponents. It is `∞` if there are none. (M. Aschenbrenner, A. Dolich,
D. Haskell, D. Macpherson and S. Starchenko, *Vapnik–Chervonenkis density in some theories without
the independence property, I*, arXiv:1109.5438v1, Section 3.) -/
noncomputable def vcDensity (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : IsVCExponent T φ r), (r : ℝ≥0∞)

/-- `vc^T(n)`, the supremum of the VC-densities of all formulas `φ(x; y)` in which the tuple `y` of
parameters has length `n`. (Aschenbrenner, Dolich, Haskell, Macpherson and Starchenko,
Section 3.2.) -/
noncomputable def vc (T : L.Theory) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), vcDensity T φ

/-! ### The definitions above mean the same as those of the library -/

/-- The two definitions of the quantifier rank agree. -/
theorem quantifierRank_eq_foRank {α : Type u₁} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), quantifierRank φ = φ.foRank
  | _, .falsum => by rw [quantifierRank, BoundedFormula.foRank_falsum]
  | _, .equal _ _ => by rw [quantifierRank, BoundedFormula.foRank_equal]
  | _, .rel _ _ => by rw [quantifierRank, BoundedFormula.foRank_rel]
  | _, .imp φ ψ => by
    rw [quantifierRank, quantifierRank_eq_foRank φ, quantifierRank_eq_foRank ψ,
      BoundedFormula.foRank_imp]
  | _, .all φ => by rw [quantifierRank, quantifierRank_eq_foRank φ, BoundedFormula.foRank_all]

/-- The two definitions of the type of a tuple agree. -/
theorem tp_eq_typeOver {M : Type w} [L.Structure M] {k : ℕ} (q : ℕ) (A : Finset M)
    (b : Fin k → M) : tp (L := L) q A b = typeOver q A b := by
  ext φ
  simp only [tp, typeOver, Set.mem_ofPred_eq, quantifierRank_eq_foRank]

/-- The names of the predicates in the library and here. -/
def symbolMap (n : ℕ) : colours (Fin n) →ᴸ unaryPredicates n where
  onFunction _ f := Empty.elim f
  onRelation _ := fun | .colour i => .U i

/-- Subsets of `M` as an interpretation of the predicates. -/
@[reducible] def interpretation {n : ℕ} {M : Type w} (σ : Fin n → Set M) :
    (unaryPredicates n).Structure M where
  funMap f := Empty.elim f
  RelMap := fun | .U i => fun x => x 0 ∈ σ i

/-- A class that is monadically dependent as defined above is so in the library. -/
theorem IsMonadicallyDependent.monadicallyDependent {C : ∀ (M : Type w) [L.Structure M], Prop}
    (hC : IsMonadicallyDependent C) :
    MonadicallyDependent {M : CategoryTheory.Bundled.{w} L.Structure | C M} := by
  rintro ⟨n, θ, h⟩
  refine hC ⟨n, ((LHom.id L).sumMap (symbolMap n)).onFormula θ, fun m H => ?_⟩
  obtain ⟨M, hM, σ, f, hf⟩ := h m H
  let := interpretation σ
  let := coloursStructure σ
  have : (symbolMap n).IsExpansionOn M :=
    ⟨fun g => Empty.elim g, fun R x => by cases R; rfl⟩
  refine ⟨M, inferInstance, inferInstance, hM, ⟨f, fun {i j} => ?_⟩⟩
  rw [SimpleGraph.fromRel_adj, LHom.realize_onFormula, LHom.realize_onFormula]
  by_cases hij : i = j
  · simp [hij]
  · rw [hf i j hij]
    exact and_iff_right (f.injective.ne hij)

/-- The names of the predicates here and in the library. -/
def symbolMap' (n : ℕ) : unaryPredicates n →ᴸ colours (Fin n) where
  onFunction _ f := Empty.elim f
  onRelation _ := fun | .U i => .colour i

/-- A class that is monadically dependent in the library is so as defined above. -/
theorem MonadicallyDependent.isMonadicallyDependent {C : ∀ (M : Type w) [L.Structure M], Prop}
    (hC : MonadicallyDependent {M : CategoryTheory.Bundled.{w} L.Structure | C M}) :
    IsMonadicallyDependent C := by
  rintro ⟨n, θ, h⟩
  refine hC ⟨n, ((LHom.id L).sumMap (symbolMap' n)).onFormula θ, fun m H => ?_⟩
  obtain ⟨M, _, S, hM, ⟨f⟩⟩ := h m H
  let σ : Fin n → Set M := fun i => {a | S.RelMap (UnarySymbol.U i) ![a]}
  let := coloursStructure σ
  have : (symbolMap' n).IsExpansionOn M := by
    refine ⟨fun g => Empty.elim g, fun R x => ?_⟩
    cases R with
    | U i =>
      have hx : x = ![x 0] := funext fun j => by rw [Subsingleton.elim j 0]; rfl
      rw [hx]
      rfl
  refine ⟨⟨M, inferInstance⟩, hM, σ, f.toEmbedding, fun i j hij => ?_⟩
  have h1 := (f.map_adj_iff (v := i) (w := j)).symm
  rw [SimpleGraph.fromRel_adj] at h1
  refine (h1.trans (and_iff_right (f.injective.ne hij))).trans (or_congr ?_ ?_)
  · exact (LHom.realize_onFormula ((LHom.id L).sumMap (symbolMap' n)) θ).symm
  · exact (LHom.realize_onFormula ((LHom.id L).sumMap (symbolMap' n)) θ).symm

/-- A theory that is monadically NIP as defined above is so in the library. -/
theorem IsMonadicallyNIP.monadicallyNIP {T : L.Theory} (hT : IsMonadicallyNIP T) :
    MonadicallyNIP T := by
  intro M _ _ _ n σ
  let := interpretation σ
  let := coloursStructure σ
  refine Theory.isNIP_completeTheory fun k m φ => ?_
  by_contra! h
  have : (symbolMap n).IsExpansionOn M :=
    ⟨fun g => Empty.elim g, fun R x => by cases R; rfl⟩
  refine hT M n ⟨k, m, ((LHom.id L).sumMap (symbolMap n)).onFormula φ, fun r => ?_⟩
  obtain ⟨b, hb⟩ := h r
  refine ⟨b, fun I => (hb I).imp fun a ha i => ?_⟩
  rw [LHom.realize_onFormula]
  exact ha i

/-- If the tuples `x` and `y` are exchanged, then the possible exponents are those of the library.
There the types of the first tuple are counted. -/
theorem isVCExponent_iff {T : L.Theory} {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)}
    {ψ : L.Formula (Fin n ⊕ Fin m)} (h : ∀ (M : Type (max u v)) [L.Structure M] (a : Fin m → M)
      (b : Fin n → M), ψ.Realize (Sum.elim b a) ↔ φ.Realize (Sum.elim a b)) {r : ℝ} :
    IsVCExponent T φ r ↔ T.HasVCExponent ψ r := by
  have key (M : Type (max u v)) [L.Structure M] (Y : Finset (Fin m → M)) :
      (fun b : Fin n → M => {a : Fin m → M | a ∈ Y ∧ φ.Realize (Sum.elim a b)}) =
        ψ.typeOver (Y : Set (Fin m → M)) :=
    funext fun b => Set.ext fun a => and_congr_right fun _ => (h M a b).symm
  simp only [IsVCExponent, Theory.HasVCExponent, key]

/-- The function `vc^T` agrees with that of the library. -/
theorem vc_eq_vc (T : L.Theory) (n : ℕ) : vc T n = T.vc n := by
  have hswap {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type (max u v)) [L.Structure M]
      (a : Fin m → M) (b : Fin n → M) :
      (φ.relabel Sum.swap).Realize (Sum.elim b a) ↔ φ.Realize (Sum.elim a b) := by
    rw [Formula.realize_relabel, Sum.elim_swap]
  refine le_antisymm (iSup₂_le fun m φ => ?_) (iSup₂_le fun m ψ => ?_)
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (m : ℕ) (ψ : L.Formula (Fin n ⊕ Fin m)) =>
      T.vcDensity ψ) m (φ.relabel Sum.swap))
    simp only [vcDensity, Theory.vcDensity, isVCExponent_iff (hswap φ)]
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (m : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) =>
      vcDensity T φ) m (ψ.relabel Sum.swap))
    simp only [vcDensity, Theory.vcDensity, isVCExponent_iff (φ := ψ.relabel Sum.swap) (ψ := ψ)
      fun M _ a b => (hswap ψ M b a).symm]

/-! ### The theorems -/

theorem ncard_types_le [L.IsRelational] [Finite L.Symbols]
    (C : ∀ (M : Type w) [L.Structure M], Prop) (hC : IsMonadicallyDependent C) (k q : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (M : Type w) [L.Structure M], C M → ∀ A : Finset M, A.Nonempty →
      (Types L k q A).Finite ∧ ((Types L k q A).ncard : ℝ) ≤ c * (A.card : ℝ) ^ (k + ε) := by
  have : Finite (Σ n, L.Relations n) :=
    .of_injective (Sum.inr : _ → L.Symbols) Sum.inr_injective
  obtain ⟨c, hc⟩ := answer hC.monadicallyDependent k q ε hε
  refine ⟨c, fun M _ hM A hA => ?_⟩
  have := hc ⟨M, inferInstance⟩ hM A hA
  simpa only [Types, tp_eq_typeOver] using this

theorem ncard_formulaTypes_le [L.IsRelational]
    (C : ∀ (M : Type w) [L.Structure M], Prop) (hC : IsMonadicallyDependent C) {k m : ℕ}
    (φ : L.Formula (Fin k ⊕ Fin m)) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (M : Type w) [L.Structure M], C M → ∀ A : Finset M, A.Nonempty →
      ((FormulaTypes φ A).ncard : ℝ) ≤ c * (A.card : ℝ) ^ (k + ε) := by
  -- The formula `φ` comes from a formula `φ₀` in a language `L₀` with finitely many symbols of `L`.
  obtain ⟨F, hF, R, hR, h⟩ := φ.exists_finite_forall_mem_range_onBoundedFormula
  obtain ⟨φ₀, rfl⟩ := h F R subset_rfl subset_rfl
  have : Finite (symbSublang F R).Symbols := by
    have := hF.to_subtype
    have := hR.to_subtype
    refine .of_injective (Sum.map (fun s => (⟨⟨s.1, s.2.1⟩, s.2.2⟩ : F))
      fun s => (⟨⟨s.1, s.2.1⟩, s.2.2⟩ : R)) (Function.Injective.sumMap ?_ ?_) <;>
    · rintro ⟨n, s, hs⟩ ⟨n', s', hs'⟩ h
      cases congrArg Subtype.val h
      rfl
  -- The reducts of the structures in `C` to `L₀` form a monadically dependent class.
  have hC₀ : IsMonadicallyDependent (L := symbSublang F R) (fun (M : Type w) _ =>
      ∃ _ : L.Structure M, C M ∧ (symbSublangIncl F R).IsExpansionOn M) := by
    rintro ⟨n, θ, hθ⟩
    refine hC ⟨n, ((symbSublangIncl F R).sumMap (LHom.id _)).onFormula θ, fun m H => ?_⟩
    obtain ⟨M, _, _, ⟨_, hM, _⟩, hH⟩ := hθ m H
    refine ⟨M, inferInstance, inferInstance, hM, ?_⟩
    simpa only [LHom.realize_onFormula] using hH
  -- The type of a tuple in the language `L₀` determines its `φ`-type.
  obtain ⟨c, hc⟩ := ncard_types_le _ hC₀ k (quantifierRank φ₀) ε hε
  refine ⟨c, fun M _ hM A hA => ?_⟩
  let := (symbSublangIncl F R).reduct M
  obtain ⟨hfin, hle⟩ := hc M ⟨inferInstance, hM, inferInstance⟩ A hA
  refine le_trans ?_ hle
  have key : FormulaTypes ((symbSublangIncl F R).onFormula φ₀) A =
      (fun T => {a : Fin m → A | Formula.relabel (Sum.elim .inr (.inl ∘ a)) φ₀ ∈ T}) ''
        Types (symbSublang F R) k (quantifierRank φ₀) A := by
    rw [Types, ← Set.range_comp, FormulaTypes]
    refine congrArg _ (funext fun b => Set.ext fun a => ?_)
    have h₁ : quantifierRank (Formula.relabel (Sum.elim .inr (.inl ∘ a) :
        Fin k ⊕ Fin m → A ⊕ Fin k) φ₀) ≤ quantifierRank φ₀ := by
      rw [quantifierRank_eq_foRank, quantifierRank_eq_foRank]
      exact (BoundedFormula.foRank_relabel _ _).le
    have h₂ : Sum.elim (fun a : A => (a : M)) b ∘ Sum.elim .inr (.inl ∘ a) =
        Sum.elim b fun i => (a i : M) := by
      funext i
      cases i <;> rfl
    simp only [Set.mem_ofPred_eq, Function.comp_apply, tp, h₁, true_and, Formula.realize_relabel,
      h₂, LHom.realize_onFormula]
  exact_mod_cast key ▸ Set.ncard_image_le hfin

theorem exists_class_not_ncard_types_le :
    ∃ C : ∀ (M : Type) [Language.graph.Structure M], Prop,
      (∀ (M : Type) [Language.graph.Structure M], C M → Finite M ∧ M ⊨ Theory.simpleGraph) ∧
      IsMonadicallyDependent C ∧
      ∀ k q : ℕ, 1 ≤ k → ¬ ∃ c : ℝ, ∀ (M : Type) [Language.graph.Structure M], C M →
        ∀ A : Finset M, A.Nonempty →
          ((Types Language.graph k q A).ncard : ℝ) ≤ c * (A.card : ℝ) ^ k := by
  obtain ⟨C, hfin, hdep, h⟩ := exists_class_without_bound
  refine ⟨fun M _ => (⟨M, inferInstance⟩ : CategoryTheory.Bundled Language.graph.Structure) ∈ C,
    fun M _ hM => hfin _ hM, MonadicallyDependent.isMonadicallyDependent hdep,
    fun k q hk ⟨c, hc⟩ => h k q hk ⟨c, ?_⟩⟩
  intro M hM A hA
  have := hc M hM A hA
  simpa only [Types, tp_eq_typeOver] using this

theorem vc_eq_of_isMonadicallyNIP {T : L.Theory} (hT : T.IsComplete)
    (hinf : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M)
    (hN : IsMonadicallyNIP T) (n : ℕ) : vc T n = n := by
  rw [vc_eq_vc]
  exact vc_eq hT hN.monadicallyNIP hinf n

end P0153
