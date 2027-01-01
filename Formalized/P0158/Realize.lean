module

public import Formalized.P0158.Frame
public import Formalized.P0158.Limit

/-!
# Random elements as terms, and their realizations in the limit

Let `fr : P0158.Frame st` be a frame. A term of the language `P0158.opLang L l` has a value at
every stage, for given values of its variables (`P0158.Frame.val`).

A *scenario* (`P0158.Scenario`) consists of a finite probability space for every stage, with
random points `pt i` for `i : I` (tuples of length `m`) and random tuples `w k` for `k : K`
(of length `l`). The variables of a scenario (`P0158.Var`) are the terms in the coordinates of the
points, and the coordinates of the tuples `w k`. So a scenario gives a sequence of probability
spaces with a family of elements of `𝕄` (`P0158.Frame.sys`), to which
`P0158.RandSys.exists_realize_likely` can be applied.

* `P0158.fixedVar t`: the variable of a closed term `t`, a *fixed element*.
* `P0158.ptVar i t`: the variable of a term `t` in the coordinates of the point `i`.
* `P0158.wVar k c`: the coordinate `c` of the tuple `w k`.
* `P0158.Frame.isModelSet_fixed`, `P0158.Frame.isModelSet_pt`: if `σ` realizes all likely
  formulas, then the values of the fixed elements form an elementary substructure, and so do the
  values of the terms in the coordinates of one point.
* `P0158.Frame.realize_fixed_iff`: a formula about fixed elements is true for `σ` if and only if
  it is true at almost all stages.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal

namespace P0158

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}

/-- The variables of a scenario with the points `I` and the tuples `K`. -/
abbrev Var (L : Language.{u, v}) (l m : ℕ) (I K : Type) : Type (max u v) :=
  (opLang L l).Term (I × Fin m) ⊕ K × Fin l

/-- The variable of a closed term. -/
def fixedVar {I K : Type} (t : (opLang L l).Term Empty) : Var L l m I K :=
  .inl (t.relabel Empty.elim)

/-- The variable of a term in the coordinates of the point `i`. -/
def ptVar {I K : Type} (i : I) (t : (opLang L l).Term (Fin m)) : Var L l m I K :=
  .inl (t.relabel fun c => (i, c))

/-- The coordinate `c` of the tuple `w k`. -/
def wVar {I K : Type} (k : K) (c : Fin l) : Var L l m I K := .inr (k, c)

theorem fixedVar_eq_ptVar {I K : Type} (i : I) (t : (opLang L l).Term Empty) :
    (fixedVar t : Var L l m I K) = ptVar i (t.relabel Empty.elim) := by
  unfold fixedVar ptVar
  rw [Term.relabel_relabel]
  congr 2
  funext x
  exact x.elim

/-- A scenario: finite probability spaces with random points and random tuples. -/
structure Scenario (𝕄 : Type w) (l m : ℕ) (I K : Type) where
  /-- The sample space with number `j`. -/
  Ω : ℕ → Type w
  /-- The sample spaces are finite. -/
  fin : ∀ j, Fintype (Ω j)
  /-- The probability of a point. -/
  P : ∀ j, Ω j → ℝ
  nonneg : ∀ j ω, 0 ≤ P j ω
  sum_one : ∀ j, ∑ ω, P j ω = 1
  /-- The random points. -/
  pt : ∀ j, Ω j → I → Fin m → 𝕄
  /-- The random tuples. -/
  w : ∀ j, Ω j → K → Fin l → 𝕄

attribute [instance] Scenario.fin

variable [Nonempty 𝕄] {p : Set (L.Formula (Fin l))} {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ}
  {st : Stages (𝕄 := 𝕄) p φ lam C}

namespace Frame

variable (fr : Frame st)

/-- The value of a term at the stage `j`. -/
noncomputable def val (j : ℕ) {α : Type*} (a : α → 𝕄) (t : (opLang L l).Term α) : 𝕄 :=
  @Term.realize (opLang L l) 𝕄 (fr.str j) α a t

theorem val_func (j : ℕ) {α : Type*} (a : α → 𝕄) {n : ℕ} (f : (opLang L l).Functions n)
    (ts : Fin n → (opLang L l).Term α) :
    fr.val j a (Term.func f ts) = (fr.str j).funMap f fun i => fr.val j a (ts i) := rfl

theorem val_sk (j : ℕ) {α : Type*} (a : α → 𝕄) {n : ℕ} (ψ : L.Formula (Unit ⊕ Fin n))
    (ts : Fin n → (opLang L l).Term α) :
    fr.val j a (Term.func (Op.sk ψ : (opLang L l).Functions n) ts) =
      skolem ψ fun i => fr.val j a (ts i) :=
  fr.sk_eq j n ψ fun i => fr.val j a (ts i)

theorem val_relabel (j : ℕ) {α β : Type*} (g : α → β) (a : β → 𝕄) (t : (opLang L l).Term α) :
    fr.val j a (t.relabel g) = fr.val j (a ∘ g) t :=
  @Term.realize_relabel (opLang L l) 𝕄 (fr.str j) α β t g a

/-- The value of a fixed element at the stage `j`. -/
noncomputable def fix (j : ℕ) (t : (opLang L l).Term Empty) : 𝕄 := fr.val j Empty.elim t

variable {I K : Type}

/-- The sequence of probability spaces with elements of `𝕄` that belongs to a scenario. -/
noncomputable def sys (sc : Scenario 𝕄 l m I K) : RandSys 𝕄 (Var L l m I K) where
  Ω := sc.Ω
  fin := sc.fin
  P := sc.P
  nonneg := sc.nonneg
  sum_one := sc.sum_one
  ev j ω := Sum.elim (fun t => fr.val j (fun ic => sc.pt j ω ic.1 ic.2) t)
    fun kc => sc.w j ω kc.1 kc.2

variable (sc : Scenario 𝕄 l m I K)

theorem ev_fixedVar (j : ℕ) (ω : sc.Ω j) (t : (opLang L l).Term Empty) :
    (fr.sys sc).ev j ω (fixedVar t) = fr.fix j t := by
  change fr.val j _ (t.relabel Empty.elim) = _
  rw [val_relabel, fix]
  congr 1
  funext x
  exact x.elim

theorem ev_ptVar (j : ℕ) (ω : sc.Ω j) (i : I) (t : (opLang L l).Term (Fin m)) :
    (fr.sys sc).ev j ω (ptVar i t) = fr.val j (sc.pt j ω i) t := by
  change fr.val j _ (t.relabel _) = _
  rw [val_relabel]
  rfl

theorem ev_wVar (j : ℕ) (ω : sc.Ω j) (k : K) (c : Fin l) :
    (fr.sys sc).ev j ω (wVar k c) = sc.w j ω k c := rfl

theorem prob_sys (j : ℕ) (E : sc.Ω j → Prop) : (fr.sys sc).prob j E = cprob (sc.P j) E := rfl

end Frame

/-- The values of the fixed elements for a realization `σ`. -/
def fixedSet {I K : Type} (σ : Var L l m I K → 𝕄) : Set 𝕄 :=
  Set.range fun t : (opLang L l).Term Empty => σ (fixedVar t)

/-- The values of the terms in the coordinates of the point `i` for a realization `σ`. -/
def ptSet {I K : Type} (σ : Var L l m I K → 𝕄) (i : I) : Set 𝕄 :=
  Set.range fun t : (opLang L l).Term (Fin m) => σ (ptVar i t)

omit [L.Structure 𝕄] [Nonempty 𝕄] in
theorem fixedSet_subset_ptSet {I K : Type} (σ : Var L l m I K → 𝕄) (i : I) :
    fixedSet σ ⊆ ptSet σ i := by
  rintro _ ⟨t, rfl⟩
  exact ⟨t.relabel Empty.elim, by
    change σ (ptVar i _) = σ (fixedVar t)
    rw [fixedVar_eq_ptVar i]⟩

omit [L.Structure 𝕄] [Nonempty 𝕄] in
theorem mk_fixedSet_lt {I K : Type} [Countable L.Symbols] (σ : Var L l m I K → 𝕄)
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ < κ) : #(fixedSet σ) < κ :=
  (Set.countable_range _).le_aleph0.trans_lt hκ

omit [L.Structure 𝕄] [Nonempty 𝕄] in
theorem mk_ptSet_lt {I K : Type} [Countable L.Symbols] (σ : Var L l m I K → 𝕄) (i : I)
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ < κ) : #(ptSet σ i) < κ :=
  (Set.countable_range _).le_aleph0.trans_lt hκ

namespace Frame

variable (fr : Frame st) {I K : Type} (sc : Scenario 𝕄 l m I K) {𝒰 : Ultrafilter ℕ}
  {σ : Var L l m I K → 𝕄}
  (hσ : ∀ ψ : L.Formula (Var L l m I K), (fr.sys sc).Likely 𝒰 ψ → ψ.Realize σ)

include hσ

/-- A formula that is true at all points of almost all stages is true for the realization. -/
theorem realize_of_eventually {ψ : L.Formula (Var L l m I K)}
    (h : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ ω, ψ.Realize ((fr.sys sc).ev j ω)) : ψ.Realize σ :=
  hσ ψ (RandSys.likely_of_eventually h)

theorem realize_of_forall {ψ : L.Formula (Var L l m I K)}
    (h : ∀ j ω, ψ.Realize ((fr.sys sc).ev j ω)) : ψ.Realize σ :=
  fr.realize_of_eventually sc hσ (Filter.Eventually.of_forall h)

/-- **Models from terms.** The values of a set of terms that is closed under the Skolem functions
form an elementary substructure. -/
theorem isModelSet_image (𝒯 : Set ((opLang L l).Term (I × Fin m)))
    (h𝒯 : ∀ (n : ℕ) (ψ : L.Formula (Unit ⊕ Fin n)) (ts : Fin n → (opLang L l).Term (I × Fin m)),
      (∀ i, ts i ∈ 𝒯) → Term.func (Op.sk ψ : (opLang L l).Functions n) ts ∈ 𝒯) :
    IsModelSet L (σ '' (Sum.inl '' 𝒯)) :=
  isModelSet_image_of_skolemFormula fun n ψ c hc => by
    choose ts hts hc' using hc
    refine ⟨.inl (Term.func (Op.sk ψ : (opLang L l).Functions n) ts),
      ⟨_, h𝒯 n ψ ts hts, rfl⟩, ?_⟩
    refine fr.realize_of_forall sc hσ fun j ω => realize_skolemFormula_of_eq ?_
    change fr.val j _ (Term.func (Op.sk ψ : (opLang L l).Functions n) ts) = _
    rw [val_sk]
    congr 1
    funext i
    rw [Function.comp, ← hc' i]
    rfl

/-- The values of the fixed elements form an elementary substructure. -/
theorem isModelSet_fixed : IsModelSet L (fixedSet σ) := by
  have h := fr.isModelSet_image sc hσ (Set.range (Term.relabel (Empty.elim : Empty → I × Fin m)))
    (fun n ψ ts hts => by
      choose t ht using hts
      exact ⟨Term.func (Op.sk ψ : (opLang L l).Functions n) t, by
        rw [← funext ht]
        rfl⟩)
  have e : σ '' (Sum.inl '' Set.range (Term.relabel (Empty.elim : Empty → I × Fin m))) =
      fixedSet σ := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
  rwa [e] at h

/-- The values of the terms in the coordinates of one point form an elementary substructure. -/
theorem isModelSet_pt (i : I) : IsModelSet L (ptSet σ i) := by
  have h := fr.isModelSet_image sc hσ
    (Set.range (Term.relabel (fun c : Fin m => ((i, c) : I × Fin m))))
    (fun n ψ ts hts => by
      choose t ht using hts
      exact ⟨Term.func (Op.sk ψ : (opLang L l).Functions n) t, by
        rw [← funext ht]
        rfl⟩)
  have e : σ '' (Sum.inl '' Set.range (Term.relabel (fun c : Fin m => ((i, c) : I × Fin m)))) =
      ptSet σ i := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
  rwa [e] at h

/-- **Formulas about fixed elements.** A formula whose variables are fixed elements is true for
the realization if and only if it is true at almost all stages. -/
theorem realize_fixed_iff {α : Type*} (θ : L.Formula α) (ts : α → (opLang L l).Term Empty) :
    θ.Realize (fun a => σ (fixedVar (ts a))) ↔
      ∀ᶠ j in (𝒰 : Filter ℕ), θ.Realize fun a => fr.fix j (ts a) := by
  have := RandSys.realize_iff_eventually hσ (ψ := θ.relabel fun a => fixedVar (ts a))
    (E := fun j => θ.Realize fun a => fr.fix j (ts a)) (fun j ω => by
      rw [Formula.realize_relabel]
      have : (fr.sys sc).ev j ω ∘ (fun a => fixedVar (ts a)) = fun a => fr.fix j (ts a) :=
        funext fun a => fr.ev_fixedVar sc j ω (ts a)
      rw [this])
  rwa [Formula.realize_relabel] at this

end Frame

end P0158
