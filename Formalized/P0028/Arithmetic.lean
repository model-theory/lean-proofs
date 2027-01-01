module

public import Formalized.Common.PeanoInduction
public import Formalized.P0028.SkolemLanguage

/-!
# P0028: completions of Peano arithmetic are arithmetic theories

Let `M₀` be a model of Peano arithmetic. This file shows that the complete theory of `M₀` in the
language with Skolem functions is arithmetic in the sense of `P0028.IsArithmetic`
(`P0028.isArithmetic`). An element `s` codes a finite set by its binary expansion. The entry of `s`
at the place `i` is the least `y` such that the pair `⟪i, y⟫` belongs to this set, and `0` if there
is no such `y`.

The set of the Gödel numbers of the true sentences is not definable without parameters in any model
of this theory (`P0028.not_definesTrace_trueCodes`). This is Tarski's theorem. A model that codes
its theory codes this set (`P0028.CodesTheory.codes`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0028

/-- The language with Skolem functions has countably many function symbols. -/
instance countable_skolemLang_functions : Countable (Σ l, skolemLang.Functions l) :=
  inferInstanceAs (Countable (Σ l, ArithmeticSemisentence (l + 1)))

/-- The language with Skolem functions has countably many relation symbols. -/
instance countable_skolemLang_relations : Countable (Σ l, skolemLang.Relations l) :=
  inferInstanceAs (Countable (Σ l, ArithmeticSemisentence l))

/-- The formula `⟪i, y⟫ ∈ s` with the variables `y`, `s`, `i`, in this order. -/
def entryFormula : ArithmeticSemisentence 3 := “y s i. !memRel s i y”

/-- The symbol for the **entry** of `s` at the place `i`: the least `y` such that the pair `⟪i, y⟫`
belongs to the finite set with the code `s`, and `0` if there is no such `y`. The arguments are `s`
and `i`, in this order. -/
def appSymb : skolemLang.Functions 2 := entryFormula

/-- The formula `y = exp ⟪e, b⟫` with the variables `y`, `b`, `e`, in this order. -/
def boundFormula : ArithmeticSemisentence 3 := “y b e. ∃ p, !pairDef p e b ∧ !expDef y p”

/-- The symbol for the number `exp ⟪e, b⟫`, a bound for the codes of the functions from `[0,e)` to
`[0,b)`. The arguments are `b` and `e`, in this order. -/
def boundSymb : skolemLang.Functions 2 := boundFormula

/-! ### Models of the theory -/

/-- A linear order that fits the structure of a model of Peano arithmetic is the order of this
model. -/
theorem linearOrder_eq {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {o : LinearOrder M}
    (h : @_root_.FirstOrder.Language.OrderedStructure skolemLang M _ o.toLE (skolemStructure M)) :
    instLinearOrder_foundation = o :=
  LinearOrder.ext fun x y => ((orderedStructure_skolemStructure (M := M)).relMap_leSymb
    ![x, y]).symm.trans (h.relMap_leSymb ![x, y])

/-- Every model of `skolemTheory M₀` with an order that fits the structure comes from a model of
Peano arithmetic that satisfies the same sentences as `M₀`, and the order is the order of this
model. -/
theorem exists_oRingStructure_linearOrder {M₀ : Type} [ORingStructure M₀] [M₀↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {M : Type} [s : skolemLang.Structure M] [h : _root_.FirstOrder.Language.Theory.Model M
      (skolemTheory M₀)] [o : LinearOrder M] [ho : skolemLang.OrderedStructure M] :
    ∃ (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔), skolemStructure M = s ∧
      (instLinearOrder_foundation : LinearOrder M) = o ∧
        ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ M₀↓[ℒₒᵣ] ⊧ σ := by
  have : Nonempty M := ⟨s.funMap (⊤ : ArithmeticSemisentence 1) ![]⟩
  obtain ⟨r, hPA, rfl, hσ⟩ := exists_oRingStructure h
  exact ⟨r, hPA, rfl, linearOrder_eq ho, hσ⟩

/-! ### Formulas of the language with Skolem functions -/

/-- Every formula of the language with Skolem functions, with variables from an arbitrary type, is
equivalent to a formula of the language of arithmetic in finitely many of these variables, in all
models of Peano arithmetic. -/
theorem exists_semisentence_of_formula {γ : Type} (φ : skolemLang.Formula γ) :
    ∃ (n : ℕ) (e : Fin n → γ) (ψ : ArithmeticSemisentence n), ∀ (M : Type) [ORingStructure M]
      [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (v : γ → M), @_root_.FirstOrder.Language.Formula.Realize skolemLang M
        (skolemStructure M) _ φ v ↔ M ⊧/(v ∘ e) ψ := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_semisentence (φ.restrictFreeVar φ.freeVarFinset.equivFin)
  refine ⟨_, fun i => φ.freeVarFinset.equivFin.symm i, ψ, fun M _ _ v => ?_⟩
  let _ := skolemStructure M
  rw [← hψ]
  exact (_root_.FirstOrder.Language.BoundedFormula.realize_restrictFreeVar v (by simp)).symm

/-- The least element that satisfies a formula is the value of a term. -/
theorem exists_term_least {α : Type} (φ : skolemLang.Formula (α ⊕ Unit)) :
    ∃ f : skolemLang.Term α, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      let _ := skolemStructure M
      ∀ (v : α → M) (y : M), φ.Realize (Sum.elim v fun _ => y) →
        φ.Realize (Sum.elim v fun _ => f.realize v) ∧ f.realize v ≤ y := by
  obtain ⟨n, e, ψ, hψ⟩ := exists_semisentence_of_formula φ
  -- In `θ`, the variable `y` is the first one. The variables of `ψ` that stood for `y` do not occur
  -- in `θ` any more, and a constant takes their places in the term.
  let θ : ArithmeticSemisentence (n + 1) :=
    Rew.subst (fun i => Sum.elim (fun _ => #i.succ) (fun _ => #0) (e i)) ▹ ψ
  let c : skolemLang.Term α := .func (⊤ : ArithmeticSemisentence 1) ![]
  let g : Fin n → skolemLang.Term α := fun i => Sum.elim .var (fun _ => c) (e i)
  refine ⟨.func θ g, fun M _ _ => ?_⟩
  intro _ v y hy
  have hθ (z : M) : M ⊧/(z :> fun i => (g i).realize v) θ ↔
      φ.Realize (Sum.elim v fun _ => z) := by
    rw [hψ]
    refine (FirstOrder.Semiformula.eval_substs _ ψ).trans
      (iff_of_eq (congrArg (fun w => M ⊧/w ψ) (funext fun i => ?_)))
    rcases h : e i with a | a <;> simp [g, h]
  obtain ⟨h₁, h₂⟩ := isLeastWitness_skolem θ (fun i => (g i).realize v) ⟨y, (hθ y).2 hy⟩
  exact ⟨(hθ _).1 h₁, not_lt.1 fun h => h₂ y h ((hθ y).2 hy)⟩

section

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

attribute [local instance] skolemStructure

/-- A relation that is defined by a formula of the language with Skolem functions, with parameters,
is definable in the language of arithmetic, with parameters. -/
theorem definable_realize {α : Type} {k : ℕ} (φ : skolemLang.Formula (α ⊕ Fin k)) (v : α → M) :
    (ℒₒᵣ).Definable fun w : Fin k → M => φ.Realize (Sum.elim v w) := by
  obtain ⟨n, e, ψ, hψ⟩ := exists_semisentence_of_formula φ
  refine ⟨Rew.embSubsts (fun i => Sum.elim (fun a => &(v a)) (fun j => #j) (e i)) ▹ ψ,
    fun w => (FirstOrder.Semiformula.eval_embSubsts _ ψ).trans ((iff_of_eq
      (congrArg (fun w => M ⊧/w ψ) (funext fun i => ?_))).trans (hψ M _).symm)⟩
  rcases h : e i with a | a <;> simp [h]

/-! ### Codes of finite functions -/

/-- If `y` is the only element with `⟪i, y⟫ ∈ s`, then `y` is the entry of `s` at the place `i`. -/
theorem ap_appSymb_eq {s i y : M} (h : ⟪i, y⟫ ∈ s) (h' : ∀ z, ⟪i, z⟫ ∈ s → z = y) :
    ap appSymb s i = y := by
  have h₁ (z : M) : M ⊧/(z :> ![s, i]) entryFormula ↔ ⟪i, z⟫ ∈ s := by simp [entryFormula]
  exact h' _ ((h₁ _).1 (isLeastWitness_skolem entryFormula ![s, i] ⟨y, (h₁ y).2 h⟩).1)

/-- The pair of a place of a sequence and of the entry at this place belongs to the sequence. -/
theorem mk_ap_appSymb_mem {s i : M} (hs : Seq s) (hi : i < lh s) : ⟪i, ap appSymb s i⟫ ∈ s := by
  obtain ⟨y, hy⟩ := hs.exists hi
  rwa [ap_appSymb_eq hy fun z hz => hs.isMapping.uniq hz hy]

/-- Every definable function on a bounded interval is coded by a sequence. -/
theorem exists_seq_of_definable {R : M → M → Prop} (hR : ℒₒᵣ-relation R) {b : M}
    (h : ∀ i < b, ∃ y, R i y) : ∃ s, Seq s ∧ lh s = b ∧ ∀ i y, ⟪i, y⟫ ∈ s → R i y := by
  suffices ∀ c, c ≤ b → ∃ s, Seq s ∧ lh s = c ∧ ∀ i y, ⟪i, y⟫ ∈ s → R i y from this b le_rfl
  apply definable_induction
  · have h₁ : (ℒₒᵣ).Definable fun w : Fin 4 → M => ⟪w 1, w 0⟫ ∈ w 2 :=
      definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
    have h₂ : (ℒₒᵣ).Definable fun w : Fin 2 → M => ∀ i y, ⟪i, y⟫ ∈ w 0 → R i y :=
      .all (R := fun w i => ∀ y, ⟪i, y⟫ ∈ w 0 → R i y) <|
        .all (R := fun w y => ⟪w 0, y⟫ ∈ w 1 → R (w 0) y) <|
          h₁.imp (hR.retraction ![1, 0])
    exact .imp (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)) <|
      .exs (R := fun w s => Seq s ∧ lh s = w 0 ∧ ∀ i y, ⟪i, y⟫ ∈ s → R i y) <|
        .and (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)) <|
          .and (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)) h₂
  · exact fun _ => ⟨∅, by simp, by simp, by simp⟩
  · intro c ih hc
    obtain ⟨s, hs, rfl, hsR⟩ := ih (le_trans (by simp) hc)
    obtain ⟨y, hy⟩ := h (lh s) (lt_of_lt_of_le (by simp) hc)
    refine ⟨s ⁀' y, hs.seqCons y, by simp [hs], fun i z hz => ?_⟩
    rcases mem_seqCons_iff.1 hz with ⟨rfl, rfl⟩ | hz
    · exact hy
    · exact hsR i z hz

/-- Every definable function on a bounded interval has a code. -/
theorem exists_forall_ap_appSymb {R : M → M → Prop} (hR : ℒₒᵣ-relation R) {b : M}
    (h : ∀ i < b, ∃ y, R i y) : ∃ s : M, ∀ i < b, R i (ap appSymb s i) := by
  obtain ⟨s, hs, rfl, hsR⟩ := exists_seq_of_definable hR h
  exact ⟨s, fun i hi => hsR i _ (mk_ap_appSymb_mem hs hi)⟩

/-- The functions from `[0,e)` to `[0,b)` have codes below `exp ⟪e, b⟫`. -/
theorem exists_lt_exp_pair {b e u : M} (h : ∀ i < e, ap appSymb u i < b) :
    ∃ s < Exp.exp ⟪e, b⟫, ∀ i < e, ap appSymb s i = ap appSymb u i := by
  have hR : ℒₒᵣ-relation fun i y : M => y = ap appSymb u i := by
    let φ : skolemLang.Formula (Unit ⊕ Fin 2) := (_root_.FirstOrder.Language.Term.var
      (.inr 1)).equal (.func appSymb ![.var (.inl ()), .var (.inr 0)])
    refine (definable_realize φ fun _ => u).of_iff fun w => ?_
    refine (_root_.FirstOrder.Language.Formula.realize_equal.trans ?_).symm
    refine iff_of_eq (congrArg (fun v => w 1 = skolem entryFormula v) (funext fun i => ?_))
    cases i using Fin.cases <;> simp
  obtain ⟨s, hs, rfl, hsR⟩ := exists_seq_of_definable hR (b := e) fun i _ => ⟨_, rfl⟩
  refine ⟨s, lt_exp_iff.2 fun p hp => ?_, fun i hi => hsR i _ (mk_ap_appSymb_mem hs hi)⟩
  rw [← pair_unpair p] at hp ⊢
  have hi := hs.lt_lh_of_mem hp
  exact pair_lt_pair hi (hsR _ _ hp ▸ h _ hi)

/-- The value of the symbol `boundSymb`. -/
theorem ap_boundSymb (b e : M) : ap boundSymb b e = Exp.exp ⟪e, b⟫ := by
  have h (y : M) : M ⊧/(y :> ![b, e]) boundFormula ↔ y = Exp.exp ⟪e, b⟫ := by simp [boundFormula]
  exact (h _).1 (isLeastWitness_skolem boundFormula ![b, e] ⟨_, (h _).2 rfl⟩).1

end

/-! ### The main theorem -/

/-- **Completions of Peano arithmetic are arithmetic theories**: the complete theory of a model `M₀`
of Peano arithmetic in the language with Skolem functions is arithmetic. -/
theorem isArithmetic (M₀ : Type) [ORingStructure M₀] [M₀↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    IsArithmetic (skolemTheory M₀) appSymb where
  isComplete := by
    let _ := skolemStructure M₀
    exact _root_.FirstOrder.Language.completeTheory.isComplete skolemLang M₀
  linearOrder φ hφ := by
    let _ := skolemStructure M₀
    have := orderedStructure_skolemStructure (M := M₀)
    exact _root_.FirstOrder.Language.Theory.models_sentence_of_mem
      (skolemLang.mem_completeTheory.2
        (_root_.FirstOrder.Language.Theory.realize_sentence_of_mem skolemLang.linearOrderTheory hφ))
  exists_gt M _ _ _ _ x := by
    obtain ⟨_, _, rfl, rfl, -⟩ := exists_oRingStructure_linearOrder (M₀ := M₀) (M := M)
    exact ⟨x + 1, by simp⟩
  exists_pred M _ _ _ _ x y h := by
    obtain ⟨_, _, rfl, rfl, -⟩ := exists_oRingStructure_linearOrder (M₀ := M₀) (M := M)
    obtain rfl | ⟨z, rfl⟩ := zero_or_succ x
    · simp at h
    · exact ⟨z, by simp, fun w hw => lt_succ_iff_le.1 hw⟩
  exists_least φ := by
    obtain ⟨f, hf⟩ := exists_term_least φ
    refine ⟨f, fun M _ _ _ _ v y => ?_⟩
    obtain ⟨_, _, rfl, rfl, -⟩ := exists_oRingStructure_linearOrder (M₀ := M₀) (M := M)
    exact hf M v y
  exists_code M _ _ _ _ α φ v b h := by
    obtain ⟨_, _, rfl, rfl, -⟩ := exists_oRingStructure_linearOrder (M₀ := M₀) (M := M)
    let _ := skolemStructure M
    refine exists_forall_ap_appSymb (R := fun i y => φ.Realize (Sum.elim v ![i, y])) ?_ h
    exact (definable_realize φ v).of_iff fun w =>
      iff_of_eq (congrArg (fun w => φ.Realize (Sum.elim v w)) (Matrix.fun_eq_vec_two w).symm)
  exists_bound := by
    refine ⟨.func boundSymb ![.var 0, .var 1], fun M _ _ _ _ b e => ?_⟩
    obtain ⟨_, _, rfl, rfl, -⟩ := exists_oRingStructure_linearOrder (M₀ := M₀) (M := M)
    let _ := skolemStructure M
    have hβ : (_root_.FirstOrder.Language.Term.func boundSymb ![.var 0, .var 1]).realize ![b, e] =
        Exp.exp ⟪e, b⟫ := by
      rw [← ap_boundSymb]
      refine congrArg (skolem boundFormula) (funext fun i => ?_)
      cases i using Fin.cases <;> simp
    rw [hβ]
    exact ⟨⟨0, exp_pos _⟩, fun u hu => exists_lt_exp_pair hu⟩

/-! ### The Gödel numbers of the true sentences -/

/-- The set of the Gödel numbers of the sentences that are true in `M`. -/
def trueCodes (M : Type) [ORingStructure M] : Set ℕ :=
  {n | ∃ σ : ArithmeticSentence, (⌜σ⌝ : ℕ) = n ∧ M↓[ℒₒᵣ] ⊧ σ}

/-- The Gödel number of a sentence belongs to `trueCodes M` if and only if the sentence is true in
`M`. -/
@[simp]
theorem quote_mem_trueCodes {M : Type} [ORingStructure M] {σ : ArithmeticSentence} :
    (⌜σ⌝ : ℕ) ∈ trueCodes M ↔ M↓[ℒₒᵣ] ⊧ σ := by
  simp [trueCodes]

/-- Models with the same true sentences have the same set of Gödel numbers of true sentences. -/
theorem trueCodes_congr {M₀ M : Type} [ORingStructure M₀] [ORingStructure M]
    (h : ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ M₀↓[ℒₒᵣ] ⊧ σ) : trueCodes M = trueCodes M₀ := by
  simp only [trueCodes, h]

/-- **Tarski's theorem**: the set of the Gödel numbers of the sentences that are true in `M₀` is not
definable without parameters in any model of the theory of `M₀`. -/
theorem not_definesTrace_trueCodes (M₀ : Type) [ORingStructure M₀] [M₀↓[ℒₒᵣ] ⊧* 𝗣𝗔] (M : Type)
    [skolemLang.Structure M] [_root_.FirstOrder.Language.Theory.Model M (skolemTheory M₀)]
    [LinearOrder M] [skolemLang.OrderedStructure M] :
    ¬ DefinesTrace skolemLang M (trueCodes M₀) := by
  obtain ⟨_, _, rfl, rfl, hσ⟩ := exists_oRingStructure_linearOrder (M₀ := M₀) (M := M)
  let _ := skolemStructure M
  rintro ⟨D, hD, h⟩
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 hD
  obtain ⟨τ, hτ⟩ := exists_semisentence φ
  have h₁ (σ : ArithmeticSentence) : M ⊧/![⌜σ⌝] τ ↔ M↓[ℒₒᵣ] ⊧ σ := by
    rw [← hτ, hσ, ← quote_mem_trueCodes, ← ncard_Iio_natCast (M := M) ⌜σ⌝,
      ← h _ (isStandard_iff.2 ⟨_, rfl⟩), Sentence.coe_quote_eq_quote]
    exact (Set.ext_iff.1 hφ ![⌜σ⌝]).symm
  -- The sentence that says of itself that it does not satisfy `τ` gives a contradiction.
  have h₂ := models_of_provable (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (diagonal (T := 𝗣𝗔) (∼τ))
  simp [h₁, models_iff] at h₂

/-- A model that codes its theory codes the set of the Gödel numbers of its true sentences. -/
theorem CodesTheory.codes {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (h : CodesTheory M) :
    let _ := skolemStructure M
    Codes skolemLang M (trueCodes M) := by
  intro _
  obtain ⟨u, hu⟩ := h
  -- The set contains all elements of `u` that are Gödel numbers of sentences.
  let R : ArithmeticSemisentence 2 := “x u. x ∈ u ∧ !(isSentence ℒₒᵣ).sigma x”
  have hR (x : M) : M ⊧/![x, u] R ↔ x ∈ u ∧ (ℒₒᵣ).IsSentence x := by simp [R]
  refine ⟨{x | x ∈ u ∧ (ℒₒᵣ).IsSentence x}, Set.definable_iff_exists_formula_sum.2
    ⟨_root_.FirstOrder.Language.Relations.formula (L := skolemLang) (n := 2) R
      ![.var (.inr 0), .var (.inl ⟨u, trivial⟩)], ?_⟩, fun x hx => ?_⟩
  · ext x
    refine (hR _).symm.trans (iff_of_eq (congrArg (fun w => M ⊧/w R) (funext fun i => ?_)))
    cases i using Fin.cases <;> simp
  · obtain ⟨n, rfl⟩ := isStandard_iff.1 hx
    rw [ncard_Iio_natCast]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using h₂)
      exact quote_mem_trueCodes.2 ((hu σ).1 (by simpa using h₁))
    · rintro ⟨σ, rfl, h₁⟩
      simpa using (hu σ).2 h₁

/-- Let `M` be a model with the same true sentences as `M₀`. If `M` codes its theory, then `M` codes
the set of the Gödel numbers of the sentences that are true in `M₀`. -/
theorem CodesTheory.codes_of_iff {M₀ M : Type} [ORingStructure M₀] [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (h : CodesTheory M)
    (hσ : ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ M₀↓[ℒₒᵣ] ⊧ σ) :
    let _ := skolemStructure M
    Codes skolemLang M (trueCodes M₀) :=
  trueCodes_congr hσ ▸ h.codes

end P0028
