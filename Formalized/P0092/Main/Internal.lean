module

public import Formalized.P0092.Thick
public import Formalized.P0092.Main.Sequence
public import Formalized.P0092.Main.Tuples
public import Mathlib.Tactic.FunProp

/-!
# P0092: internal relations

Let `K 0, K 1, K 2, …` be models of Peano arithmetic, and let `𝒰` be a nonprincipal ultrafilter on
`ℕ` (`P0092.Main.Models`). A relation `R n x` between natural numbers `n` and elements `x` of a
countable set, for example natural numbers or lists of numbers, is *internal* if there is one
formula `φ` with the following property: for almost all `n` and for all `x`, the formula `φ(n, x)`
holds in `K n` if and only if `R n x` is true (`P0092.Main.Internal`). Here `x` is replaced by its
code, which is a natural number, and natural numbers are elements of `K n`.

Internal relations are closed under Boolean operations, under computable functions
(`P0092.Main.Internal.comp`), and under quantifiers over finite lists (`Internal.exists_mem`). A
function `f n x` is internal if the relation `y = f n x` is internal (`P0092.Main.IntFun`). An
internal function can be inserted into an internal relation (`Internal.comp_fun`), the number of the
elements of a list with an internal property is an internal function (`IntFun.count`), and if for
every `x` there is some `y` with `R n x y`, then there is an internal choice function
(`Internal.exists_intFun`).

A formula that describes an internal relation says nothing about the nonstandard elements of `K n`.
Therefore a value that is given by such a formula has to be described as the least element with this
property.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open FirstOrder.Arithmetic FirstOrder.Arithmetic.ArithTheoryPresentation Encodable

namespace P0092.Main

/-! ### Computable functions

The tactic `fun_prop` proves that functions that are composed of pairs, projections and entries of
lists are computable. -/

section Computable

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem computable_id' : Computable fun a : α => a := Computable.id

theorem _root_.Computable.fst' {f : α → β × γ} (h : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp h

theorem _root_.Computable.snd' {f : α → β × γ} (h : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp h

theorem _root_.Computable.getD' {f : α → List β} {g : α → ℕ} {d : β} (h : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) d :=
  (Primrec.list_getD d).to_comp.comp h hg

theorem _root_.Computable.length' {f : α → List β} (h : Computable f) :
    Computable fun a => (f a).length :=
  Primrec.list_length.to_comp.comp h

attribute [fun_prop] Computable computable_id' Computable.const Computable.comp Computable.pair
  Computable.fst Computable.snd Computable.fst' Computable.snd' Computable.encode Computable.getD'
  Computable.length'

end Computable

/-- Proves that a function of two variables that is composed of pairs, projections, codes and
entries of lists is computable. -/
macro "comput" : tactic => `(tactic| (unfold Computable₂; fun_prop))

set_option linter.concreteInstances false

/-- The data for the construction of the model: a nonprincipal ultrafilter on `ℕ`, and a sequence of
models `K n` of Peano arithmetic. -/
class Models extends Index where
  /-- The models. -/
  K : ℕ → Type
  /-- The structure of the models. -/
  str : ∀ n, Lₐ.Structure (K n)
  peano : ∀ n, K n ⊨ peanoTheory

export Models (K)

attribute [reducible, instance] Models.str
attribute [instance] Models.peano

variable [Models] {X Y Z : Type*} [Primcodable X] [Primcodable Y] [Primcodable Z]

/-- The relation `R n x` is *internal*: for almost all `n` and all `x` it is equivalent to the
statement `φ(n, x)` in the model `K n`, for one formula `φ`. The second argument of `φ` is the code
of `x`. -/
def Internal (R : ℕ → X → Prop) : Prop :=
  ∃ φ : Lₐ.BoundedFormula Empty 2, ∀ᶠ n in 𝒰, ∀ x : X,
    φ.Realize Empty.elim ![((n : ℕ) : K n), ((encode x : ℕ) : K n)] ↔ R n x

/-- The function `f n x` is *internal*: the relation `y = f n x` is internal. -/
def IntFun (f : ℕ → X → Y) : Prop := Internal fun n (p : X × Y) => p.2 = f n p.1

/-! ### Boolean operations and computable functions -/

section Internal

variable {R R' : ℕ → X → Prop}

theorem Internal.congr (h : Internal R) (hR : ∀ᶠ n in 𝒰, ∀ x, R n x ↔ R' n x) : Internal R' := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, ?_⟩
  filter_upwards [hφ, hR] with n h₁ h₂ x using (h₁ x).trans (h₂ x)

theorem Internal.congr' (h : Internal R) (hR : ∀ n x, R n x ↔ R' n x) : Internal R' :=
  h.congr (Eventually.of_forall hR)

theorem Internal.not (h : Internal R) : Internal fun n x => ¬ R n x := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.not, ?_⟩
  filter_upwards [hφ] with n h₁ x
  rw [realize_not, h₁]

theorem Internal.and (h : Internal R) (h' : Internal R') : Internal fun n x => R n x ∧ R' n x := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  refine ⟨φ ⊓ φ', ?_⟩
  filter_upwards [hφ, hφ'] with n h₁ h₂ x
  rw [realize_inf, h₁, h₂]

theorem Internal.or (h : Internal R) (h' : Internal R') : Internal fun n x => R n x ∨ R' n x :=
  (h.not.and h'.not).not.congr' fun n x => by tauto

theorem Internal.imp (h : Internal R) (h' : Internal R') : Internal fun n x => R n x → R' n x :=
  (h.not.or h').congr' fun _ _ => imp_iff_not_or.symm

theorem Internal.iff (h : Internal R) (h' : Internal R') : Internal fun n x => R n x ↔ R' n x :=
  ((h.imp h').and (h'.imp h)).congr' fun _ _ => iff_iff_implies_and_implies.symm

/-- **Substitution of a computable function.** -/
theorem Internal.comp {R : ℕ → Y → Prop} (h : Internal R) {f : ℕ → X → Y} (hf : Computable₂ f) :
    Internal fun n x => R n (f n x) := by
  obtain ⟨φ, hφ⟩ := h
  let g : ℕ → ℕ → ℕ := fun n c => (encode ((decode (α := X) c).map (f n))).pred
  have hg : Computable₂ g := by
    refine Computable.pred.comp (Computable.encode.comp (Computable.option_map
      (Computable.decode.comp Computable.snd) ?_))
    exact hf.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hgx : ∀ n x, g n (encode x) = encode (f n x) := fun n x => by simp [g]
  obtain ⟨γ, hγ⟩ := exists_rep₂ hg
  refine ⟨∃' (γ ⊓ φ.substBound ![&0, &2]), ?_⟩
  filter_upwards [hφ] with n h₁ x
  simp only [realize_ex, realize_inf, fin_snoc_2, hγ, hgx, realize_subst2_M, realize_bvar_M]
  simp [h₁]

/-- A computable relation is internal. -/
theorem internal_of_computablePred (h : ComputablePred fun p : ℕ × X => R p.1 p.2) :
    Internal R := by
  classical
  have h₁ : Internal fun _ (b : Bool) => b = true := by
    refine ⟨&1 =' 1, Eventually.of_forall fun n b => ?_⟩
    cases b <;> simp
  obtain ⟨_, h⟩ := h
  exact (h₁.comp (f := fun n x => decide (R n x)) (h.of_eq fun p => by simp)).congr'
    fun n x => by simp

/-- A property that depends neither on `n` nor on `x`. -/
theorem internal_const (p : Prop) : Internal fun _ (_ : X) => p := by
  by_cases h : p
  · exact ⟨⊤, Eventually.of_forall fun n x => by simp [h]⟩
  · exact ⟨⊥, Eventually.of_forall fun n x => by simp [h]⟩

theorem Internal.forall_finset {ι : Type*} (s : Finset ι) {R : ι → ℕ → X → Prop}
    (h : ∀ i ∈ s, Internal (R i)) : Internal fun n x => ∀ i ∈ s, R i n x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (internal_const True).congr' fun n x => by simp
  | insert i s _ ih =>
    exact ((h i (Finset.mem_insert_self i s)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr' fun n x => by simp

theorem Internal.exists_finset {ι : Type*} (s : Finset ι) {R : ι → ℕ → X → Prop}
    (h : ∀ i ∈ s, Internal (R i)) : Internal fun n x => ∃ i ∈ s, R i n x :=
  (Internal.forall_finset s fun i hi => (h i hi).not).not.congr' fun n x => by simp

/-- The set of the codes of all `x` with an internal property is internal. So we may assume that the
formula `φ(n, c)` does not hold for numbers `c` that are not codes. -/
theorem Internal.code (h : Internal R) : Internal fun n (c : ℕ) => ∃ x, encode x = c ∧ R n x := by
  obtain ⟨φ, hφ⟩ := h
  have hv : PrimrecPred fun p : ℕ × ℕ => decode₂ X p.2 ≠ none :=
    (Primrec.eq.comp (Primrec.decode₂.comp Primrec.snd) (Primrec.const none)).not
  obtain ⟨ψ, hψ⟩ := internal_of_computablePred (R := fun _ (c : ℕ) => decode₂ X c ≠ none)
    hv.computablePred
  refine ⟨φ ⊓ ψ, ?_⟩
  filter_upwards [hφ, hψ] with n h₁ h₂ c
  rw [realize_inf, h₂, decode₂_ne_none_iff]
  constructor
  · rintro ⟨h, x, rfl⟩
    exact ⟨x, rfl, (h₁ x).1 h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨(h₁ x).2 h, x, rfl⟩

/-- **Quantifiers with a bound.** -/
theorem Internal.exists_lt {R : ℕ → X → ℕ → Prop}
    (h : Internal fun n (p : X × ℕ) => R n p.1 p.2) :
    Internal fun n (p : X × ℕ) => ∃ i < p.2, R n p.1 i := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨γ₁, h₁⟩ := exists_rep₁ (f := fun z => z.unpair.1)
    (Primrec.fst.comp Primrec.unpair).to_comp
  obtain ⟨γ₂, h₂⟩ := exists_rep₁ (f := fun z => z.unpair.2)
    (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨π, hπ⟩ := exists_rep₂ Primrec₂.natPair.to_comp
  refine ⟨∃' ∃' ∃' ∃' (γ₁.substBound ![&1, &2] ⊓ (γ₂.substBound ![&1, &3] ⊓ (Term.lt &4 &3 ⊓
    (π.substBound ![&2, &4, &5] ⊓ φ.substBound ![&0, &5])))), ?_⟩
  filter_upwards [hφ] with n hn ⟨x₀, b₀⟩
  simp only [realize_ex, realize_inf, fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5,
    realize_subst2_M, realize_subst3_M, realize_bvar_M, Term.realize_lt]
  constructor
  · rintro ⟨x, b, i, z, hx, hb, hi, hz, h⟩
    replace hx := (h₁ (K n) (encode (x₀, b₀)) x).1 hx
    replace hb := (h₂ (K n) (encode (x₀, b₀)) b).1 hb
    simp only [encode_prod_val, Nat.unpair_pair, encode_nat] at hx hb
    subst hx hb
    replace hi : i < (b₀ : K n) := hi
    obtain ⟨i, rfl⟩ := mem_range_natCast_of_le_natCast hi.le
    replace hz := (hπ (K n) _ i z).1 hz
    subst hz
    exact ⟨i, by exact_mod_cast hi, (hn (x₀, i)).1 h⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨(encode x₀ : ℕ), (b₀ : ℕ), i, (Nat.pair (encode x₀) i : ℕ),
      (h₁ (K n) (encode (x₀, b₀)) _).2 ?_, (h₂ (K n) (encode (x₀, b₀)) _).2 ?_, ?_,
      (hπ (K n) _ i _).2 rfl, (hn (x₀, i)).2 h⟩
    · simp [encode_prod_val]
    · simp [encode_prod_val]
    · exact (Nat.cast_lt (α := K n)).2 hi

/-- **Substitution of an internal function.** -/
theorem Internal.comp_fun {R : ℕ → X → Y → Prop} (h : Internal fun n (p : X × Y) => R n p.1 p.2)
    {f : ℕ → X → Y} (hf : IntFun f) : Internal fun n x => R n x (f n x) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := Internal.code hf
  obtain ⟨π, hπ⟩ := exists_rep₂ Primrec₂.natPair.to_comp
  -- the value is the least element `y` such that the pair `(x, y)` has the property `ψ`
  refine ⟨∃' ((∃' (π.substBound ![&1, &2, &3] ⊓ ψ.substBound ![&0, &3])) ⊓
    ((∀' (Term.lt &3 &2 ⟹ ∼(∃' (π.substBound ![&1, &3, &4] ⊓ ψ.substBound ![&0, &4])))) ⊓
      ∃' (π.substBound ![&1, &2, &3] ⊓ φ.substBound ![&0, &3]))), ?_⟩
  filter_upwards [hφ, hψ] with n h₁ h₂ x
  simp only [realize_ex, realize_inf, realize_all, realize_imp, realize_not, fin_snoc_2,
    fin_snoc_3, fin_snoc_4, realize_subst2_M, realize_subst3_M, realize_bvar_M, Term.realize_lt]
  have hπ' : ∀ (b : ℕ) (z : K n), π.Realize Empty.elim ![((encode x : ℕ) : K n), (b : K n), z] ↔
      z = (Nat.pair (encode x) b : ℕ) := fun b z => hπ (K n) _ b z
  have key : ∀ b : ℕ, (∃ z : K n, π.Realize Empty.elim ![((encode x : ℕ) : K n), (b : K n), z] ∧
      ψ.Realize Empty.elim ![(n : K n), z]) ↔ b = encode (f n x) := by
    intro b
    simp only [hπ', exists_eq_left]
    refine (h₂ (Nat.pair (encode x) b)).trans ⟨?_, ?_⟩
    · rintro ⟨⟨x', y⟩, hp, hy⟩
      simp only [encode_prod_val, Nat.pair_eq_pair, encode_inj] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [← hy]
    · rintro rfl
      exact ⟨(x, f n x), rfl, rfl⟩
  have hval : (∃ z : K n, π.Realize Empty.elim ![((encode x : ℕ) : K n),
      ((encode (f n x) : ℕ) : K n), z] ∧ φ.Realize Empty.elim ![(n : K n), z]) ↔ R n x (f n x) := by
    simp only [hπ', exists_eq_left]
    exact h₁ (x, f n x)
  constructor
  · rintro ⟨y, hy, hmin, h⟩
    have hle : y ≤ ((encode (f n x) : ℕ) : K n) := by
      by_contra hlt
      exact hmin _ (not_le.1 hlt) ((key _).2 rfl)
    obtain ⟨b, rfl⟩ := mem_range_natCast_of_le_natCast hle
    obtain rfl := (key b).1 hy
    exact hval.1 h
  · intro h
    refine ⟨_, (key _).2 rfl, fun y hy hy' => ?_, hval.2 h⟩
    obtain ⟨b, rfl⟩ := mem_range_natCast_of_le_natCast (le_of_lt hy)
    obtain rfl := (key b).1 hy'
    exact lt_irrefl _ hy

end Internal

/-! ### Internal functions -/

section IntFun

variable {W : Type*} [Primcodable W] {f f' : ℕ → X → Y} {g : ℕ → X → Z}

/-- An internal function may be inserted into an internal relation. -/
theorem Internal.comp_intFun {R : ℕ → Y → Prop} (h : Internal R) (hf : IntFun f) :
    Internal fun n x => R n (f n x) :=
  Internal.comp_fun (R := fun n _ y => R n y)
    (h.comp (f := fun _ (p : X × Y) => p.2) (by comput)) hf

theorem IntFun.congr (h : IntFun f) (hf : ∀ᶠ n in 𝒰, ∀ x, f n x = f' n x) : IntFun f' :=
  Internal.congr h (hf.mono fun n h p => by rw [h])

/-- A computable function is internal. -/
theorem intFun_of_computable (hf : Computable₂ f) : IntFun f := by
  have h : Internal fun _ (p : ℕ × ℕ) => p.2 = p.1 :=
    internal_of_computablePred (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).computablePred
  refine (h.comp (f := fun n (p : X × Y) => (encode (f n p.1), encode p.2)) ?_).congr'
    fun n p => encode_inj
  exact (Computable.encode.comp (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).pair
    (Computable.encode.comp (Computable.snd.comp Computable.snd))

theorem intFun_id : IntFun fun _ (x : X) => x := intFun_of_computable (by comput)

theorem intFun_const (y : Y) : IntFun fun _ (_ : X) => y := intFun_of_computable (by comput)

/-- The parameter `n` is an internal function. -/
theorem intFun_index : IntFun fun n (_ : X) => n := intFun_of_computable (by comput)

theorem IntFun.comp {h : ℕ → Y → Z} (hh : IntFun h) (hf : IntFun f) :
    IntFun fun n x => h n (f n x) := by
  have h₁ : Internal fun n (q : (X × Z) × Y) => q.1.2 = h n q.2 :=
    Internal.comp hh (f := fun _ (q : (X × Z) × Y) => (q.2, q.1.2)) (by comput)
  have h₂ : IntFun fun n (p : X × Z) => f n p.1 :=
    Internal.comp hf (f := fun _ (q : (X × Z) × Y) => (q.1.1, q.2)) (by comput)
  exact Internal.comp_fun (R := fun n (p : X × Z) y => p.2 = h n y) h₁ h₂

theorem IntFun.pair (hf : IntFun f) (hg : IntFun g) : IntFun fun n x => (f n x, g n x) := by
  have h₁ : Internal fun n (p : X × Y × Z) => p.2.1 = f n p.1 :=
    Internal.comp hf (f := fun _ (p : X × Y × Z) => (p.1, p.2.1)) (by comput)
  have h₂ : Internal fun n (p : X × Y × Z) => p.2.2 = g n p.1 :=
    Internal.comp hg (f := fun _ (p : X × Y × Z) => (p.1, p.2.2)) (by comput)
  refine (h₁.and h₂).congr' fun n p => ?_
  rw [Prod.ext_iff]

theorem IntFun.map {h : Y → Z} (hf : IntFun f) (hh : Computable h) : IntFun fun n x => h (f n x) :=
  (intFun_of_computable (f := fun _ y => h y) (hh.comp Computable.snd)).comp hf

theorem IntFun.map₂ {h : Y → Z → W} (hf : IntFun f) (hg : IntFun g) (hh : Computable₂ h) :
    IntFun fun n x => h (f n x) (g n x) :=
  (hf.pair hg).map (h := fun p : Y × Z => h p.1 p.2) hh

theorem IntFun.fst {f : ℕ → X → Y × Z} (hf : IntFun f) : IntFun fun n x => (f n x).1 :=
  hf.map Computable.fst

theorem IntFun.snd {f : ℕ → X → Y × Z} (hf : IntFun f) : IntFun fun n x => (f n x).2 :=
  hf.map Computable.snd

section Nat

variable {a b : ℕ → X → ℕ} {l : ℕ → X → List ℕ}

theorem IntFun.add (ha : IntFun a) (hb : IntFun b) : IntFun fun n x => a n x + b n x :=
  ha.map₂ hb Primrec.nat_add.to_comp

theorem IntFun.mul (ha : IntFun a) (hb : IntFun b) : IntFun fun n x => a n x * b n x :=
  ha.map₂ hb Primrec.nat_mul.to_comp

theorem IntFun.min (ha : IntFun a) (hb : IntFun b) : IntFun fun n x => min (a n x) (b n x) :=
  ha.map₂ hb Primrec.nat_min.to_comp

omit [Models] in
theorem primrec₂_pow : Primrec₂ fun a b : ℕ => a ^ b := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a (p : ℕ × ℕ) => p.2 * a)
    (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq
    fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (· * a) ih

theorem IntFun.pow (ha : IntFun a) (hb : IntFun b) : IntFun fun n x => a n x ^ b n x :=
  ha.map₂ hb primrec₂_pow.to_comp

theorem IntFun.getD (hl : IntFun l) (ha : IntFun a) : IntFun fun n x => (l n x).getD (a n x) 0 :=
  hl.map₂ ha (Primrec.list_getD 0).to_comp

theorem IntFun.tuples (ha : IntFun a) (hb : IntFun b) : IntFun fun n x => tuples (a n x) (b n x) :=
  ha.map₂ hb primrec₂_tuples.to_comp

theorem IntFun.range (ha : IntFun a) : IntFun fun n x => List.range (a n x) :=
  ha.map Primrec.list_range.to_comp

theorem IntFun.length {l : ℕ → X → List Y} (hl : IntFun l) : IntFun fun n x => (l n x).length :=
  hl.map Primrec.list_length.to_comp

theorem IntFun.ofFn {m : ℕ} {a : Fin m → ℕ → X → ℕ} (h : ∀ i, IntFun (a i)) :
    IntFun fun n x => List.ofFn fun i => a i n x := by
  induction m with
  | zero => simpa using intFun_const (X := X) ([] : List ℕ)
  | succ m ih =>
    simp only [List.ofFn_succ]
    exact (h 0).map₂ (ih fun i => h i.succ) Primrec.list_cons.to_comp

theorem IntFun.prod {ι : Type*} (s : Finset ι) {a : ι → ℕ → X → ℕ}
    (h : ∀ i ∈ s, IntFun (a i)) : IntFun fun n x => ∏ i ∈ s, a i n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intFun_const (X := X) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IntFun.le (ha : IntFun a) (hb : IntFun b) : Internal fun n x => a n x ≤ b n x :=
  Internal.comp_intFun (R := fun _ (p : ℕ × ℕ) => p.1 ≤ p.2) (internal_of_computablePred
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computablePred) (ha.pair hb)

theorem IntFun.lt (ha : IntFun a) (hb : IntFun b) : Internal fun n x => a n x < b n x :=
  (hb.le ha).not.congr' fun _ _ => not_le

end Nat

theorem IntFun.eq (hf : IntFun f) (hf' : IntFun f') : Internal fun n x => f n x = f' n x :=
  (Internal.comp_fun (R := fun n x y => y = f' n x) hf' hf)

end IntFun

/-! ### Lists, choice and counting -/

section Lists

variable {R : ℕ → X → Y → Prop} {L : ℕ → X → List Y}

omit [Models] [Primcodable Y] in
theorem exists_mem_iff_getD [Inhabited Y] {l : List Y} {p : Y → Prop} :
    (∃ y ∈ l, p y) ↔ ∃ i < l.length, p (l.getD i default) := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    exact ⟨i, hi, by simpa [List.getD, hi] using h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨l[i], List.getElem_mem hi, by simpa [List.getD, hi] using h⟩

/-- **Quantifiers over internal lists.** -/
theorem Internal.exists_mem [Inhabited Y] (h : Internal fun n (p : X × Y) => R n p.1 p.2)
    (hL : IntFun L) : Internal fun n x => ∃ y ∈ L n x, R n x y := by
  have h₁ : Internal fun n (q : (X × List Y) × ℕ) => R n q.1.1 (q.1.2.getD q.2 default) :=
    h.comp (f := fun _ (q : (X × List Y) × ℕ) => (q.1.1, q.1.2.getD q.2 default)) (by comput)
  have h₂ : Internal fun n (q : X × List Y) => ∃ y ∈ q.2, R n q.1 y :=
    ((Internal.exists_lt (R := fun n (q : X × List Y) i => R n q.1 (q.2.getD i default)) h₁).comp
      (f := fun _ (q : X × List Y) => (q, q.2.length)) (by comput)).congr'
        fun n q => exists_mem_iff_getD.symm
  exact Internal.comp_fun (R := fun n x l => ∃ y ∈ l, R n x y) h₂ hL

theorem Internal.forall_mem [Inhabited Y] (h : Internal fun n (p : X × Y) => R n p.1 p.2)
    (hL : IntFun L) : Internal fun n x => ∀ y ∈ L n x, R n x y :=
  (Internal.exists_mem (R := fun n x y => ¬ R n x y) h.not hL).not.congr' fun n x => by simp

/-- **Internal choice.** If for almost all `n` and for every `x` there is some `y` with `R n x y`,
then an internal function chooses such elements `y`. -/
theorem Internal.exists_intFun [Inhabited Y] (h : Internal fun n (p : X × Y) => R n p.1 p.2)
    (hex : ∀ᶠ n in 𝒰, ∀ x, ∃ y, R n x y) :
    ∃ f : ℕ → X → Y, IntFun f ∧ ∀ᶠ n in 𝒰, ∀ x, R n x (f n x) := by
  classical
  let S : ℕ → X → ℕ → Prop := fun n x c => ∃ y, encode y = c ∧ R n x y
  have hS : Internal fun n (p : X × ℕ) => S n p.1 p.2 := by
    refine (h.code.comp (f := fun _ (p : X × ℕ) => Nat.pair (encode p.1) p.2) ?_).congr' ?_
    · exact Primrec₂.natPair.to_comp.comp (Computable.encode.comp (Computable.fst.comp
        Computable.snd)) (Computable.snd.comp Computable.snd)
    · rintro n ⟨x, c⟩
      constructor
      · rintro ⟨⟨x', y⟩, hc, hy⟩
        simp only [encode_prod_val, Nat.pair_eq_pair, encode_inj] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨y, rfl, hy⟩
      · rintro ⟨y, rfl, hy⟩
        exact ⟨(x, y), rfl, hy⟩
  -- the element with the least code
  have hmin : ∀ n x, (∃ y, R n x y) → ∃ y, R n x y ∧ ∀ i < encode y, ¬ S n x i := by
    rintro n x ⟨y, hy⟩
    have hex : ∃ c, S n x c := ⟨_, y, rfl, hy⟩
    obtain ⟨y', hc, hy'⟩ := Nat.find_spec hex
    exact ⟨y', hy', fun i hi => Nat.find_min hex (hc ▸ hi)⟩
  choose! f hf using hmin
  refine ⟨f, ?_, hex.mono fun n h x => (hf n x (h x)).1⟩
  have h₁ : Internal fun n (p : X × Y) => ∃ i < encode p.2, S n p.1 i :=
    hS.exists_lt.comp (f := fun _ (p : X × Y) => (p.1, encode p.2)) (by comput)
  refine (h.and h₁.not).congr ?_
  filter_upwards [hex] with n hn ⟨x, y⟩
  obtain ⟨h₂, h₃⟩ := hf n x (hn x)
  constructor
  · rintro ⟨h₄, h₅⟩
    push Not at h₅
    obtain h | h | h := lt_trichotomy (encode y) (encode (f n x))
    · exact absurd ⟨y, rfl, h₄⟩ (h₃ _ h)
    · exact encode_injective h
    · exact absurd ⟨_, rfl, h₂⟩ (h₅ _ h)
  · intro h
    obtain rfl : y = f n x := h
    exact ⟨h₂, fun ⟨i, hi, h⟩ => h₃ i hi h⟩

omit [Models] [Primcodable Y] in
/-- A list of the numbers `0` and `1` that says which elements of `l` have the property `p`. Its sum
is the number of these elements. -/
theorem sum_eq_countP [Inhabited Y] (l : List Y) (p : Y → Prop) [DecidablePred p] (c : ℕ) :
    (∃ w ∈ tuples 2 l.length, (∀ i ∈ List.range l.length,
      (w.getD i 0 = 1 ↔ p (l.getD i default))) ∧ c = w.sum) ↔ c = l.countP fun y => p y := by
  let w₀ : List ℕ := l.map fun y => if p y then 1 else 0
  have hsum : w₀.sum = l.countP fun y => p y := by
    simp only [w₀]
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
      by_cases h : p y <;> simp [h, add_comm]
  have hget : ∀ i < l.length, (w₀.getD i 0 = 1 ↔ p (l.getD i default)) := by
    intro i hi
    simp [w₀, List.getD, hi]
  constructor
  · rintro ⟨w, hw, h, rfl⟩
    rw [mem_tuples] at hw
    rw [← hsum]
    congr 1
    refine List.ext_getElem (by simp [w₀, hw.1]) fun i h₁ h₂ => ?_
    have hi : i < l.length := hw.1 ▸ h₁
    have h₃ := (h i (List.mem_range.2 hi)).trans (hget i hi).symm
    have h₄ := hw.2 _ (List.getElem_mem h₁)
    have h₅ : w₀[i] < 2 := by simp only [w₀, List.getElem_map]; split_ifs <;> omega
    simp only [List.getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      Option.getD_some] at h₃
    omega
  · rintro rfl
    refine ⟨w₀, mem_tuples.2 ⟨by simp [w₀], fun a ha => ?_⟩,
      fun i hi => hget i (List.mem_range.1 hi), hsum.symm⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> omega

/-- **Counting.** The number of the elements of an internal list with an internal property is an
internal function. -/
theorem IntFun.countP [Inhabited Y] [∀ n x, DecidablePred (R n x)]
    (h : Internal fun n (p : X × Y) => R n p.1 p.2) (hL : IntFun L) :
    IntFun fun n x => (L n x).countP fun y => R n x y := by
  have hL₁ : IntFun fun n (p : X × ℕ) => L n p.1 := hL.comp (intFun_of_computable (by comput))
  have hL₂ : IntFun fun n (p : (X × ℕ) × List ℕ) => L n p.1.1 :=
    hL.comp (intFun_of_computable (by comput))
  have hL₃ : IntFun fun n (p : ((X × ℕ) × List ℕ) × ℕ) => L n p.1.1.1 :=
    hL.comp (intFun_of_computable (by comput))
  have h₁ : Internal fun n (p : ((X × ℕ) × List ℕ) × ℕ) =>
      (p.1.2.getD p.2 0 = 1 ↔ R n p.1.1.1 ((L n p.1.1.1).getD p.2 default)) := by
    refine (IntFun.eq (intFun_of_computable (by comput)) (intFun_const 1)).iff ?_
    exact h.comp_intFun ((intFun_of_computable (by comput)).pair
      (hL₃.map₂ (intFun_of_computable (by comput)) (Primrec.list_getD default).to_comp))
  have h₂ := Internal.forall_mem (R := fun n (p : (X × ℕ) × List ℕ) (i : ℕ) =>
    (p.2.getD i 0 = 1 ↔ R n p.1.1 ((L n p.1.1).getD i default))) h₁ hL₂.length.range
  have h₃ : Internal fun n (p : (X × ℕ) × List ℕ) => p.1.2 = p.2.sum :=
    IntFun.eq (intFun_of_computable (by comput)) ((intFun_of_computable
      (f := fun _ (p : (X × ℕ) × List ℕ) => p.2) (by comput)).map
        (Primrec.list_sum Primrec.id).to_comp)
  exact (Internal.exists_mem (R := fun n (p : X × ℕ) (w : List ℕ) => _) (h₂.and h₃)
    ((intFun_const 2).tuples hL₁.length)).congr' fun n p => sum_eq_countP (L n p.1) (R n p.1) p.2

end Lists

end P0092.Main
