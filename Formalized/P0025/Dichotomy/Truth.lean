module

public import Formalized.P0025.Dichotomy.Segment

/-!
# P0025: the segment that is given by a table satisfies induction

We continue `Formalized.P0025.Dichotomy.Segment`. The initial segment `J` of the levels with
standard indices is the image of a model `N` of `PA⁻` under an embedding `f`.

* `P0025.Good.exists_row_term` and `P0025.Good.exists_row_formula`: every term and every formula has
  a standard number, such that the table describes its value and its truth in `N`. The variables of
  the formula are found at given places of the sequence `c`, and one more place contains the
  number `0`.
* `P0025.Good.induction`: the model `N` satisfies induction for all formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v

namespace P0025

open Question

variable {M : Type u} [PAMinus M] {N : Type v} [PAMinus N]

/-- The sequence `c` has the member `0` at the place `σ none`, and the values of the variables `xs`
at the places `σ (some k)`. -/
def Env (f : N →+* M) {n : ℕ} (σ : Option (Fin n) → ℕ) (c : M) (xs : Fin n → N) : Prop :=
  Comp (σ none) c 0 ∧ ∀ k, Comp (σ (some k)) c (f (xs k))

/-- The places of the variables after a new member is added at the beginning of the sequence; the
new member is the value of a new variable. -/
def placeSnoc {n : ℕ} (σ : Option (Fin n) → ℕ) : Option (Fin (n + 1)) → ℕ :=
  fun o => o.elim (σ none + 1) (Fin.snoc (fun k => σ (some k) + 1) 0)

theorem Env.up {f : N →+* M} {n : ℕ} {σ : Option (Fin n) → ℕ} {c : M} {xs : Fin n → N}
    (h : Env f σ c xs) (z : M) : Env f (fun o => σ o + 1) (pr z c) xs :=
  ⟨comp_succ.2 h.1, fun k => comp_succ.2 (h.2 k)⟩

theorem Env.snoc {f : N →+* M} {n : ℕ} {σ : Option (Fin n) → ℕ} {c : M} {xs : Fin n → N}
    (h : Env f σ c xs) (x : N) : Env f (placeSnoc σ) (pr (f x) c) (Fin.snoc xs x) := by
  refine ⟨comp_succ.2 h.1, fun k => ?_⟩
  induction k using Fin.lastCases with
  | last => simpa [placeSnoc] using comp_zero.2 rfl
  | cast k => simpa [placeSnoc] using comp_succ.2 (h.2 k)

namespace Good

theorem map_mem {a b : M} {U : ℕ → M} (_ : Good a b U) {f : N →+* M}
    (hJ : ∀ x, x ∈ segment U ↔ ∃ n, f n = x) (x : N) : f x ∈ segment U := (hJ _).2 ⟨x, rfl⟩

variable {a b : M} {U : ℕ → M} (h : Good a b U) {f : N →+* M}
  (hJ : ∀ x, x ∈ segment U ↔ ∃ n, f n = x)

include h hJ

theorem exists_env (n : ℕ) : ∃ σ : Option (Fin n) → ℕ, ∀ xs : Fin n → N,
    ∃ c ∈ segment U, Env f σ c xs := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun xs => ⟨0, h.zero_mem, comp_zero_zero, fun k => k.elim0⟩⟩
  | succ n ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨placeSnoc σ, fun xs => ?_⟩
    obtain ⟨c, hc, hc'⟩ := hσ (Fin.init xs)
    exact ⟨pr (f (xs (Fin.last n))) c, h.pr_mem (h.map_mem hJ _) hc, by
      simpa using hc'.snoc (xs (Fin.last n))⟩

attribute [local instance] lstr

/-- Every term has a number. -/
theorem exists_row_term {n : ℕ} (σ : Option (Fin n) → ℕ) (t : lang.Term (Empty ⊕ Fin n)) :
    ∃ R, Row a b U R ∧ ∀ c ∈ segment U, ∀ xs : Fin n → N, Env f σ c xs → ∀ y ∈ segment U,
      (R y c ↔ y = f (t.realize (Sum.elim default xs))) := by
  induction t with
  | var k =>
    obtain e | k := k
    · exact e.elim
    · exact ⟨_, h.row_comp (σ (some k)), fun c _ xs hc y _ =>
        ⟨fun hy => hy.unique (hc.2 k), fun hy => hy ▸ hc.2 k⟩⟩
  | func g ts ih =>
    cases g with
    | zero =>
      refine ⟨_, h.row_comp (σ none), fun c _ xs hc y _ => ?_⟩
      have h0 : f ((Term.func zeroSymb ts).realize (Sum.elim default xs)) = 0 := map_zero f
      refine ⟨fun hy => (hy.unique hc.1).trans h0.symm, fun hy => (hy.trans h0) ▸ hc.1⟩
    | succ =>
      obtain ⟨R, hR, hR'⟩ := ih 0
      refine ⟨_, h.row_succ hR, fun c hc xs he y _ => ?_⟩
      have h1 : f ((Term.func succSymb ts).realize (Sum.elim default xs)) =
          f ((ts 0).realize (Sum.elim default xs)) + 1 :=
        (map_add f _ _).trans (congrArg _ (map_one f))
      rw [h1]
      exact ⟨fun ⟨z, hz, hz', hy⟩ => hy.trans (congrArg (· + 1) ((hR' c hc xs he z hz).1 hz')),
        fun hy => ⟨_, h.map_mem hJ _, (hR' c hc xs he _ (h.map_mem hJ _)).2 rfl, hy⟩⟩
    | add =>
      obtain ⟨R, hR, hR'⟩ := ih 0
      obtain ⟨S, hS, hS'⟩ := ih 1
      refine ⟨_, h.row_add hR hS, fun c hc xs he y _ => ?_⟩
      have h1 : f ((Term.func addSymb ts).realize (Sum.elim default xs)) =
          f ((ts 0).realize (Sum.elim default xs)) + f ((ts 1).realize (Sum.elim default xs)) :=
        map_add f _ _
      rw [h1]
      refine ⟨fun ⟨z₁, hz₁, z₂, hz₂, h₁, h₂, hy⟩ => ?_, fun hy => ⟨_, h.map_mem hJ _, _,
        h.map_mem hJ _, (hR' c hc xs he _ (h.map_mem hJ _)).2 rfl,
        (hS' c hc xs he _ (h.map_mem hJ _)).2 rfl, hy⟩⟩
      rw [hy, (hR' c hc xs he z₁ hz₁).1 h₁, (hS' c hc xs he z₂ hz₂).1 h₂]
    | mul =>
      obtain ⟨R, hR, hR'⟩ := ih 0
      obtain ⟨S, hS, hS'⟩ := ih 1
      refine ⟨_, h.row_mul hR hS, fun c hc xs he y _ => ?_⟩
      have h1 : f ((Term.func mulSymb ts).realize (Sum.elim default xs)) =
          f ((ts 0).realize (Sum.elim default xs)) * f ((ts 1).realize (Sum.elim default xs)) :=
        map_mul f _ _
      rw [h1]
      refine ⟨fun ⟨z₁, hz₁, z₂, hz₂, h₁, h₂, hy⟩ => ?_, fun hy => ⟨_, h.map_mem hJ _, _,
        h.map_mem hJ _, (hR' c hc xs he _ (h.map_mem hJ _)).2 rfl,
        (hS' c hc xs he _ (h.map_mem hJ _)).2 rfl, hy⟩⟩
      rw [hy, (hR' c hc xs he z₁ hz₁).1 h₁, (hS' c hc xs he z₂ hz₂).1 h₂]

omit hJ in
/-- A relation with a number that is true for all sequences with the member `0` at the place
`j`. -/
theorem exists_row_true (j : ℕ) : ∃ R, Row a b U R ∧ ∀ c, Comp j c 0 → R 0 c :=
  ⟨_, h.row_eq (h.row_comp j) (h.row_comp j), fun _ hc => ⟨0, h.zero_mem, hc, hc⟩⟩

/-- Every formula has a number. -/
theorem exists_row_formula (hf : StrictMono f) {n : ℕ} (φ : lang.BoundedFormula Empty n) :
    ∀ σ : Option (Fin n) → ℕ, ∃ R, Row a b U R ∧ ∀ c ∈ segment U, ∀ xs : Fin n → N,
      Env f σ c xs → (R 0 c ↔ φ.Realize default xs) := by
  induction φ with
  | falsum =>
    refine fun σ => ⟨_, h.row_lt (h.row_comp (σ none)) (h.row_comp (σ none)), fun c _ xs _ => ?_⟩
    refine iff_of_false ?_ id
    rintro ⟨z₁, _, z₂, _, h₁, h₂, h₃⟩
    exact h₃.ne (h₁.unique h₂)
  | equal t₁ t₂ =>
    intro σ
    obtain ⟨R, hR, hR'⟩ := h.exists_row_term hJ σ t₁
    obtain ⟨S, hS, hS'⟩ := h.exists_row_term hJ σ t₂
    refine ⟨_, h.row_eq hR hS, fun c hc xs he => ?_⟩
    refine ⟨fun ⟨z, hz, h₁, h₂⟩ => hf.injective (((hR' c hc xs he z hz).1 h₁).symm.trans
      ((hS' c hc xs he z hz).1 h₂)), fun heq => ⟨_, h.map_mem hJ _,
        (hR' c hc xs he _ (h.map_mem hJ _)).2 rfl, (hS' c hc xs he _ (h.map_mem hJ _)).2
          (congrArg f heq)⟩⟩
  | rel r ts =>
    intro σ
    cases r with
    | lt =>
      obtain ⟨R, hR, hR'⟩ := h.exists_row_term hJ σ (ts 0)
      obtain ⟨S, hS, hS'⟩ := h.exists_row_term hJ σ (ts 1)
      refine ⟨_, h.row_lt hR hS, fun c hc xs he => ?_⟩
      refine ⟨fun ⟨z₁, hz₁, z₂, hz₂, h₁, h₂, h₃⟩ => ?_, fun hlt => ⟨_, h.map_mem hJ _, _,
        h.map_mem hJ _, (hR' c hc xs he _ (h.map_mem hJ _)).2 rfl,
        (hS' c hc xs he _ (h.map_mem hJ _)).2 rfl, hf hlt⟩⟩
      rw [(hR' c hc xs he z₁ hz₁).1 h₁, (hS' c hc xs he z₂ hz₂).1 h₂] at h₃
      exact hf.lt_iff_lt.1 h₃
  | imp φ ψ ih ih' =>
    intro σ
    obtain ⟨R, hR, hR'⟩ := ih fun o => σ o + 1 + 1
    obtain ⟨S, hS, hS'⟩ := ih' fun o => σ o + 1 + 1
    obtain ⟨T, hT, hT'⟩ := h.exists_row_true (σ none + 1)
    refine ⟨_, (h.row_diff hT (h.row_diff hR hS).1).1, fun c hc xs he => ?_⟩
    constructor
    · rintro ⟨z₀, hz₀, _, hn⟩ hφ
      have hm := h.pr_mem h.zero_mem (h.pr_mem hz₀ hc)
      have he' := (he.up z₀).up 0
      by_contra hψ
      exact hn ⟨0, h.zero_mem, (hR' _ hm xs he').2 hφ, fun hs => hψ ((hS' _ hm xs he').1 hs)⟩
    · refine fun hi => ⟨0, h.zero_mem, hT' _ (comp_succ.2 he.1), ?_⟩
      rintro ⟨z, hz, h₁, h₂⟩
      have hm := h.pr_mem hz (h.pr_mem h.zero_mem hc)
      have he' := (he.up 0).up z
      exact h₂ ((hS' _ hm xs he').2 (hi ((hR' _ hm xs he').1 h₁)))
  | all φ ih =>
    intro σ
    obtain ⟨S, hS, hS'⟩ := ih (placeSnoc fun o => σ o + 1)
    obtain ⟨T, hT, hT'⟩ := h.exists_row_true (σ none + 1)
    obtain ⟨T₂, hT₂, hT₂'⟩ := h.exists_row_true (σ none + 1 + 1)
    refine ⟨_, (h.row_diff hT (h.row_diff hT₂ hS).1).1, fun c hc xs he => ?_⟩
    constructor
    · rintro ⟨z₀, hz₀, _, hn⟩ x
      have hx := h.map_mem hJ x
      by_contra hφ
      exact hn ⟨f x, hx, hT₂' _ (comp_succ.2 (comp_succ.2 he.1)), fun hs =>
        hφ ((hS' _ (h.pr_mem hx (h.pr_mem hz₀ hc)) _ ((he.up z₀).snoc x)).1 hs)⟩
    · refine fun ha => ⟨0, h.zero_mem, hT' _ (comp_succ.2 he.1), ?_⟩
      rintro ⟨z, hz, _, h₂⟩
      obtain ⟨x, rfl⟩ := (hJ z).1 hz
      exact h₂ ((hS' _ (h.pr_mem hz (h.pr_mem h.zero_mem hc)) _ ((he.up 0).snoc x)).2 (ha x))

/-- The model that is given by the levels satisfies induction for all formulas. -/
theorem induction (hf : IsInitial f) {n : ℕ} (φ : lang.BoundedFormula Empty (n + 1)) :
    SatisfiesInduction N φ := by
  intro xs h0 hs
  by_contra! hy
  obtain ⟨y, hy⟩ := hy
  obtain ⟨σ, hσ⟩ := h.exists_env hJ n
  obtain ⟨c, hc, he⟩ := hσ xs
  obtain ⟨S, hS, hS'⟩ := h.exists_row_formula hJ hf.strictMono φ (placeSnoc σ)
  obtain ⟨T, hT, hT'⟩ := h.exists_row_true (σ none + 1)
  have key (x : N) : S 0 (pr (f x) c) ↔ φ.Realize default (Fin.snoc xs x : Fin (n + 1) → N) :=
    hS' _ (h.pr_mem (h.map_mem hJ x) hc) _ (he.snoc x)
  -- the least counterexample
  obtain ⟨z, hz, ⟨_, hz'⟩, hmin⟩ := (h.row_diff hT hS).2 c hc
    ⟨f y, h.map_mem hJ y, hT' _ (comp_succ.2 he.1), fun hs' => hy ((key y).1 hs')⟩
  obtain ⟨x, rfl⟩ := (hJ z).1 hz
  rw [key] at hz'
  rcases eq_zero_or_eq_add_one x with rfl | ⟨x, rfl⟩
  · exact hz' h0
  · exact hz' (hs x ((key x).1 (hmin (f x) (hf.strictMono (lt_add_one x))
      (hT' _ (comp_succ.2 he.1)))))

end Good

/-! ### Initial segments that satisfy Peano arithmetic -/

section HasPASegment

variable {M : Type u} [PAMinus M]

/-- A substructure of a model of `PA⁻` as a semiring. -/
def subsemiringOf (S : @Substructure lang M (lstr M)) : Subsemiring M :=
  let _ := lstr M
  { carrier := S
    zero_mem' := S.fun_mem zeroSymb ![] fun i => i.elim0
    one_mem' := by
      have h := S.fun_mem succSymb ![0] fun i => by
        fin_cases i; exact S.fun_mem zeroSymb ![] fun i => i.elim0
      exact (zero_add (1 : M)) ▸ h
    add_mem' := fun {x y} hx hy => S.fun_mem addSymb ![x, y] fun i => by
      fin_cases i <;> [exact hx; exact hy]
    mul_mem' := fun {x y} hx hy => S.fun_mem mulSymb ![x, y] fun i => by
      fin_cases i <;> [exact hx; exact hy] }

/-- A semiring in a model of `PA⁻` as a substructure. -/
def substructureOf (J : Subsemiring M) : @Substructure lang M (lstr M) :=
  let _ := lstr M
  { carrier := J
    fun_mem := by
      rintro n (_ | _ | _ | _) v hv
      exacts [J.zero_mem, J.add_mem (hv 0) J.one_mem, J.add_mem (hv 0) (hv 1),
        J.mul_mem (hv 0) (hv 1)] }

theorem inducedStructure_eq (S : @Substructure lang M (lstr M))
    (hS : IsLowerSet (subsemiringOf S : Set M)) :
    @Substructure.inducedStructure lang M (lstr M) S =
      @lstr S (paMinusSubsemiring (subsemiringOf S) hS) := by
  refine Language.Structure.ext ?_ ?_ <;> funext n g v <;> cases g <;> rfl

/-- The notion of a nonstandard initial segment that satisfies Peano arithmetic, in terms of ordered
semirings. -/
theorem hasPASegment_iff : @HasPASegment M (lstr M) ↔
    ∃ (J : Subsemiring M) (hJ : IsLowerSet (J : Set M)), (∃ x ∈ J, ∀ n : ℕ, (n : M) < x) ∧
      ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
        @SatisfiesInduction J (@lstr J (paMinusSubsemiring J hJ)) n φ := by
  let _ := lstr M
  constructor
  · rintro ⟨S, hS, ⟨x, hx, hx'⟩, hS'⟩
    have hJ : IsLowerSet (subsemiringOf S : Set M) := fun x y hyx hx =>
      hyx.lt_or_eq.elim (fun h => hS x hx y h) fun h => h ▸ hx
    refine ⟨subsemiringOf S, hJ, ⟨x, hx, not_isStandard_iff.1 hx'⟩, fun n φ => ?_⟩
    have := hS'.induction φ
    rwa [inducedStructure_eq S hJ] at this
  · rintro ⟨J, hJ, ⟨x, hx, hx'⟩, hind⟩
    refine ⟨substructureOf J, fun x hx y hy => hJ (le_of_lt hy) hx,
      ⟨x, hx, not_isStandard_iff.2 hx'⟩, ?_⟩
    have hJ' : IsLowerSet (subsemiringOf (substructureOf J) : Set M) := hJ
    rw [show (substructureOf J).inducedStructure = _ from inducedStructure_eq _ hJ']
    exact @IsModelPA.mk _ (@lstr _ (paMinusSubsemiring _ hJ'))
      (@isModelPAMinus_lstr _ (paMinusSubsemiring _ hJ')) fun {n} φ => hind n φ

/-- A model of `PA⁻` that contains a table of nonstandard length has a nonstandard initial segment
that satisfies Peano arithmetic. -/
theorem hasPASegment_of_tab {l a b : M} (hl : ∀ n : ℕ, (n : M) < l) (hD : Div l a b)
    (hT : Tab l a b) : @HasPASegment M (lstr M) := by
  obtain ⟨U, h, h0⟩ := exists_good hl hD hT
  let J : Subsemiring M :=
    { carrier := segment U
      zero_mem' := h.zero_mem
      one_mem' := by simpa using h.natCast_mem 1
      add_mem' := h.add_mem
      mul_mem' := h.mul_mem }
  have hJ : IsLowerSet (J : Set M) := fun x y hyx hx => Good.mem_of_le hx hyx
  refine hasPASegment_iff.2 ⟨J, hJ, ⟨l, ⟨0, h0⟩, hl⟩, fun n φ => ?_⟩
  let _ := paMinusSubsemiring J hJ
  exact h.induction (f := J.subtype) (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩)
    (isInitial_subtype J hJ) φ

end HasPASegment

end P0025
