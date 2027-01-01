module

public import Formalized.Common.CorrelatedArrays.Arithmetic
public import Formalized.Common.PeanoMathlib.SetLang
public import Formalized.P0033.Defs

/-!
# P0033: an expansion of the standard model without conservative extensions

Let `S` be a family of sets of natural numbers. The expansion of the standard model of Peano
arithmetic by `S` is the structure `ℕ` with `0`, `1`, `+`, `·`, `<` and with a predicate for every
member of `S`. A proper elementary extension `N` of it is *conservative* if the set `D ∩ ℕ` is
definable in the expansion for every subset `D` of `N` that is definable in `N`. Here definable
means definable with parameters. By a theorem of H. Gaifman and R. G. Phillips, there is a
conservative extension if `S` is countable. A. Blass asked the following question (Question 7 in
R. Kossak and J. H. Schmerl, *The Structure of Models of Peano Arithmetic*, 2006).

Is there a family `S` such that the expansion has no conservative elementary extension?

The answer is yes, by the following theorem.

* A. Enayat, *A standard model of Peano arithmetic with no conservative elementary extension*, Ann.
  Pure Appl. Logic 156 (2008), 308–318, Theorem A: there is such a family of cardinality `ℵ₁`, and
  it can be taken arithmetically closed.

S. Shelah, *Models of expansions of ℕ with no end extensions*, Math. Log. Q. 57 (2011), 341–365,
Theorem 3.6 and Proposition 5.6 (Theorem 1.6 and Proposition 3.7 in arXiv:0808.2960v2), proves that
there is a perfect set of sets of natural numbers such that, for every uncountable subset `A` of it,
there is no ultrafilter of a certain kind on the arithmetic closure of `A`. By Lemma 2.1 of the
article of Enayat this means that the expansion by the arithmetic closure of `A` has no conservative
elementary extension. So there are such families in every cardinality from `ℵ₁` to `2 ^ ℵ₀`.

The theorems are due to A. Enayat and S. Shelah. Here is a formal proof, which is different from the
ones in these articles. The arrays from which the family is constructed come from E. Glazer, *Two
counterexamples to Scott's problem*, version 3 (2026), Section 3, and the two ideas for the use of
Baire category are in research notes of E. Glazer (2026); see
`Formalized.Common.CorrelatedArrays.Meagre` and `Formalized.Common.CorrelatedArrays.Family`. One of
these notes, *Realized Scott sets without an amenable ultrafilter at prescribed cardinalities*,
constructs families of any uncountable cardinality without conservative extensions from similar
arrays, in forcing extensions of the universe.

## The notions in Lean

* `PA.lang.sum (PA.setLang S)` is the language with the symbols `0`, `1`, `+`, `·`, `<` and with a
  predicate for every member of `S`. In `ℕ` the symbols have their usual meaning, and the predicate
  of `A` is true for the members of `A`.
* `ℕ ↪ₑ[L] N` consists of the elementary embeddings of `ℕ` into the structure `N`. So `N` is an
  elementary extension, if `ℕ` is identified with its image. It is proper if and only if the
  embedding is not surjective.
* `PA.IsConservative j` says that the extension given by `j` is conservative.
* `PA.ArithmeticallyClosed S` says that the family `S` is arithmetically closed: it contains every
  set that is definable in the expansion by `S`.
* `#S` is the cardinality of `S`, `ℵ₁` is the first uncountable cardinal, and `𝔠` is the cardinality
  `2 ^ ℵ₀` of the continuum.

## Main results

* `P0033.answer`: **the answer to the question**, with an arithmetically closed family of
  cardinality `ℵ₁`.
* `P0033.exists_forall_not_isConservative`: there is such a family in every cardinality
  `κ` with `ℵ₁ ≤ κ ≤ 2 ^ ℵ₀`.

## The proof

Let `D` be a subset of the Cantor space of cardinality `κ`, and let `S` be the family over `D` of
`Formalized.Common.CorrelatedArrays.Arithmetic`, with arrays `G i`, for `i` in `D`, and finite
supports. Let `N` be a proper elementary extension of the expansion by `S`, and let `h` be an
element of `N` that is not in `ℕ`. Then `h` is larger than all natural numbers. Let `q i` be the set
of all natural numbers `s` such that the entry of the array `G i`, continued in `N`, at the place
`(s, h)` is `1`. Suppose that `N` is conservative. Then `q i` belongs to `S`, since this family is
arithmetically closed. So it has a finite support.

Let `i ≠ j`, and let `s` be a common row of the arrays `i` and `j`. In `ℕ`, the sum of the two rows
is constant from some place `r` on. This can be said by a formula with the parameters `s` and `r`,
so it is true in `N` as well, and in particular at the place `h`. Hence the sum of `q i` and `q j`
is equal to these constants in all common rows, and so `j` belongs to the support of `q i`, or `i`
belongs to the support of `q j`. This is impossible for all pairs `i ≠ j`, because `D` is
uncountable and the supports are finite (`P0033.exists_notMem_of_uncountable`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal
open PA (IsConservative ArithmeticallyClosed lang setLang)
open CorrelatedArrays (IsCorrelated exists_cantorFamily)

namespace P0033

/-! ### Formulas -/

section

variable {S : Set (Set ℕ)}

/-- The formula `x < y`. -/
def ltFormula (S : Set (Set ℕ)) : (lang.sum (setLang S)).Formula (Fin 2) :=
  Relations.formula₂ (Sum.inl PA.Rel.lt : (lang.sum (setLang S)).Relations 2)
    (Term.var 0) (Term.var 1)

theorem realize_ltFormula {v : Fin 2 → ℕ} : (ltFormula S).Realize v ↔ v 0 < v 1 :=
  Formula.realize_rel₂

/-- The formula that says that the code of the pair `(x, y)` belongs to `B`. -/
def pairFormula (B : S) : (lang.sum (setLang S)).Formula (Fin 2) :=
  let add (t t' : (lang.sum (setLang S)).Term (Fin 2)) : (lang.sum (setLang S)).Term (Fin 2) :=
    Functions.apply₂ (Sum.inl PA.Func.add) t t'
  let mul (t t' : (lang.sum (setLang S)).Term (Fin 2)) : (lang.sum (setLang S)).Term (Fin 2) :=
    Functions.apply₂ (Sum.inl PA.Func.mul) t t'
  let mem (t : (lang.sum (setLang S)).Term (Fin 2)) : (lang.sum (setLang S)).Formula (Fin 2) :=
    Relations.formula₁ (Sum.inr (PA.SetRel.mem B)) t
  let x : (lang.sum (setLang S)).Term (Fin 2) := Term.var 0
  let y : (lang.sum (setLang S)).Term (Fin 2) := Term.var 1
  (ltFormula S ⊓ mem (add (mul y y) x)) ⊔ (∼(ltFormula S) ⊓ mem (add (add (mul x x) x) y))

theorem realize_pairFormula {B : S} {v : Fin 2 → ℕ} :
    (pairFormula B).Realize v ↔ Nat.pair (v 0) (v 1) ∈ (B : Set ℕ) := by
  have h1 : (pairFormula B).Realize v ↔
      (v 0 < v 1 ∧ v 1 * v 1 + v 0 ∈ (B : Set ℕ)) ∨
        (¬ v 0 < v 1 ∧ v 0 * v 0 + v 0 + v 1 ∈ (B : Set ℕ)) := by
    rw [pairFormula, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf,
      Formula.realize_not, realize_ltFormula]
    exact Iff.rfl
  rw [h1, Nat.pair]
  split_ifs with h <;> simp [h]

end

/-! ### Transfer to an elementary extension -/

theorem elim_comp₁ {K : Type*} (a b c : K) :
    (Sum.elim ![a, b] fun _ : Fin 1 => c) ∘ ![.inl 0, .inr 0] = ![a, c] := by
  funext k
  fin_cases k <;> rfl

theorem elim_comp₂ {K : Type*} (a b c : K) :
    (Sum.elim ![a, b] fun _ : Fin 1 => c) ∘ ![.inr 0, .inl 1] = ![c, b] := by
  funext k
  fin_cases k <;> rfl

section

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N)

/-- If all elements `x` of `M` satisfy a formula with the parameters `a` and `b` from `M`, then so
do all elements of an elementary extension. -/
theorem forall_realize (θ : L.Formula (Fin 2 ⊕ Fin 1)) (a b : M)
    (h : ∀ x : M, θ.Realize (Sum.elim ![a, b] fun _ => x)) (y : N) :
    θ.Realize (Sum.elim ![j a, j b] fun _ => y) := by
  have h1 : (θ.iAlls (Fin 1)).Realize ![a, b] := Formula.realize_iAlls.2 fun i => by
    have hi : (fun _ : Fin 1 => i 0) = i := funext fun k => congrArg i (Subsingleton.elim _ _)
    exact hi ▸ h (i 0)
  have h2 := Formula.realize_iAlls.1 ((j.map_formula _ _).2 h1) fun _ => y
  have h3 : (j ∘ ![a, b]) = ![j a, j b] := by
    funext k
    fin_cases k <;> rfl
  rwa [h3] at h2

end

section

variable {S : Set (Set ℕ)} {N : Type*} [(lang.sum (setLang S)).Structure N]
  (j : ℕ ↪ₑ[lang.sum (setLang S)] N)

/-- An element that does not belong to `ℕ` is larger than all natural numbers. -/
theorem not_lt_of_notMem_range {h : N} (hh : h ∉ Set.range j) (r : ℕ) :
    ¬ (ltFormula S).Realize ![h, j r] := by
  induction r with
  | zero =>
    have h1 := forall_realize j (∼((ltFormula S).relabel ![.inr 0, .inl 0])) 0 0
      (fun x => by simp [Formula.realize_relabel, realize_ltFormula]) h
    rw [Formula.realize_not, Formula.realize_relabel] at h1
    refine fun h2 => h1 ((congrArg (ltFormula S).Realize (funext fun k => ?_)).mp h2)
    fin_cases k <;> rfl
  | succ r ih =>
    have h1 := forall_realize j (((ltFormula S).relabel ![.inr 0, .inl 1]).imp
      (((ltFormula S).relabel ![.inr 0, .inl 0]) ⊔
        (Term.var (.inr 0)).equal (Term.var (.inl 0)))) r (r + 1)
      (fun x => by
        simp only [Formula.realize_imp, Formula.realize_sup, Formula.realize_relabel,
          realize_ltFormula, Formula.realize_equal, Term.realize_var]
        exact fun h => Nat.lt_succ_iff_lt_or_eq.1 h) h
    intro h2
    rw [Formula.realize_imp, Formula.realize_sup, Formula.realize_relabel,
      Formula.realize_relabel, Formula.realize_equal] at h1
    obtain h3 | h3 := h1 ((congrArg (ltFormula S).Realize (funext fun k => by
      fin_cases k <;> rfl)).mp h2)
    · refine ih ((congrArg (ltFormula S).Realize (funext fun k => ?_)).mp h3)
      fin_cases k <;> rfl
    · exact hh ⟨r, h3.symm⟩

/-- If two formulas `φ (s, k)` and `ψ (s, k)` are equivalent for almost all natural numbers `k`,
then they are equivalent for every `h` that does not belong to `ℕ`, in the place of `k`. -/
theorem realize_iff_realize (φ ψ : (lang.sum (setLang S)).Formula (Fin 2)) {h : N}
    (hh : h ∉ Set.range j) {s : ℕ}
    (hev : ∀ᶠ k in atTop, (φ.Realize ![s, k] ↔ ψ.Realize ![s, k])) :
    φ.Realize ![j s, h] ↔ ψ.Realize ![j s, h] := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 hev
  have h1 := forall_realize j ((∼((ltFormula S).relabel ![.inr 0, .inl 1])).imp
    ((φ.relabel ![.inl 0, .inr 0]).iff (ψ.relabel ![.inl 0, .inr 0]))) s r
    (fun x => by
      rw [Formula.realize_imp, Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
        Formula.realize_relabel, Formula.realize_relabel, elim_comp₁, elim_comp₂, realize_ltFormula]
      exact fun h => hr x (not_lt.1 h)) h
  rw [Formula.realize_imp, Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
    Formula.realize_relabel, Formula.realize_relabel, elim_comp₁, elim_comp₂] at h1
  exact h1 (not_lt_of_notMem_range j hh r)

end

/-! ### The theorem -/

/-- Let a finite subset `F i` of an uncountable set `I` be given for every `i` in `I`. Then there
are two different elements `i` and `j` such that `j` is not in `F i` and `i` is not in `F j`. -/
theorem exists_notMem_of_uncountable {I : Type*} [Uncountable I] (F : I → Finset I) :
    ∃ i j, i ≠ j ∧ j ∉ F i ∧ i ∉ F j := by
  let e : ℕ ↪ I := Infinite.natEmbedding I
  have h1 : (Set.range e ∪ ⋃ n, (F (e n) : Set I)).Countable :=
    (Set.countable_range e).union (Set.countable_iUnion fun n => (F (e n)).countable_toSet)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range e ∪ ⋃ n, (F (e n) : Set I) := by
    by_contra! h
    exact Set.not_countable_univ (h1.mono fun j _ => h j)
  obtain ⟨n, hn⟩ : ∃ n, e n ∉ F j := by
    by_contra! h
    refine Set.infinite_range_of_injective e.injective ((F j).finite_toSet.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact h n
  exact ⟨e n, j, fun h => hj (.inl ⟨n, h⟩), fun h => hj (.inr (Set.mem_iUnion.2 ⟨n, h⟩)), hn⟩

/-- **Correlated arrays and conservative extensions.** Let `S` be an arithmetically closed family
with correlated arrays `G i`, for `i` in `I`, and finite supports. If `I` is uncountable, then no
proper elementary extension of the expansion of the standard model by all members of `S` is
conservative. -/
theorem not_isConservative_of_isCorrelated {I : Type*} [Uncountable I] {S : Set (Set ℕ)}
    {A : I → Set ℕ} {G : I → ℕ → ℕ → Prop} {F : Set ℕ → Finset I} (hG : IsCorrelated S A G F)
    (hS : ArithmeticallyClosed S) {N : Type*} [(lang.sum (setLang S)).Structure N]
    (j : ℕ ↪ₑ[lang.sum (setLang S)] N) (hsurj : ¬ Function.Surjective j) :
    ¬ IsConservative j := by
  intro hj
  obtain ⟨h, hh⟩ : ∃ h, h ∉ Set.range j := by simpa [Function.Surjective] using hsurj
  let φ (i : I) : (lang.sum (setLang S)).Formula (Fin 2) := pairFormula ⟨_, hG.array_mem i⟩
  have hφ (i : I) (s k : ℕ) : (φ i).Realize ![s, k] ↔ G i s k := by
    simp [φ, realize_pairFormula]
  -- the column with the number `h`, in the array `i` of the extension
  let q (i : I) : Set ℕ := {s | (φ i).Realize ![j s, h]}
  have hq (i : I) : q i ∈ S := by
    refine hS _ (hj {x | (φ i).Realize ![x, h]} (Set.definable_iff_exists_formula_sum.2
      ⟨(φ i).relabel ![.inr 0, .inl ⟨h, trivial⟩], Set.ext fun v => ?_⟩))
    refine (iff_of_eq (congrArg (φ i).Realize (funext fun k => ?_))).trans
      Formula.realize_relabel.symm
    fin_cases k <;> rfl
  obtain ⟨i, i', hne, h1, h2⟩ := exists_notMem_of_uncountable fun i => F (q i)
  refine (hG.mem_or_mem i i' hne _ (hq i) _ (hq i') fun s hi hi' => ?_).elim h1 h2
  obtain hev | hev := hG.eventually_const i i' s hi hi'
  · have h3 := realize_iff_realize j (φ i) (φ i') hh (hev.mono fun k hk => by rwa [hφ, hφ])
    exact hev.mono fun k hk => iff_of_true h3 hk
  · have h3 := realize_iff_realize j (∼(φ i)) (φ i') hh (hev.mono fun k hk => by
      rw [Formula.realize_not, hφ, hφ]
      exact not_iff.1 hk)
    exact hev.mono fun k hk => iff_of_false (not_iff.2 h3) hk

universe u

/-- **Expansions without conservative extensions, in every cardinality.** Let `κ` be a cardinal with
`ℵ₁ ≤ κ ≤ 2 ^ ℵ₀`. Then there is an arithmetically closed family `S` of cardinality `κ` such that
no proper elementary extension of the expansion of the standard model of Peano arithmetic by all
members of `S` is conservative. -/
theorem exists_forall_not_isConservative {κ : Cardinal.{0}} (h₁ : ℵ₁ ≤ κ) (hκ : κ ≤ 𝔠) :
    ∃ S : Set (Set ℕ), ArithmeticallyClosed S ∧ #S = κ ∧
      ∀ (N : Type u) [(lang.sum (setLang S)).Structure N] (j : ℕ ↪ₑ[lang.sum (setLang S)] N),
        ¬ Function.Surjective j → ¬ IsConservative j := by
  obtain ⟨z, A, G, X, -, -, -, hX⟩ := exists_cantorFamily (K := Empty) (n := Empty.elim)
    (φ := fun k => k.elim) fun k => k.elim
  obtain ⟨D, rfl⟩ : ∃ D : Set (ℕ → Bool), #D = κ := le_mk_iff_exists_set.1 (by simpa using hκ)
  have : Uncountable D := aleph0_lt_mk_iff.1 (aleph0_lt_aleph_one.trans_le h₁)
  have hD : D.Infinite := Set.infinite_coe_iff.1 inferInstance
  obtain ⟨⟨⟨-, hS, -⟩, -⟩, hcard, hF⟩ := hX D hD.nonempty
  obtain ⟨F, hG, -⟩ := hF D subset_rfl
  have hS := PA.arithmeticallyClosed_iff.2 hS
  exact ⟨X D, hS, hcard hD, fun N _ j => not_isConservative_of_isCorrelated hG hS j⟩

/-- **The answer.** There is an uncountable arithmetically closed family `S` of sets of natural
numbers, of cardinality `ℵ₁`, such that no proper elementary extension of the expansion of the
standard model of Peano arithmetic by all members of `S` is conservative. -/
theorem answer : ∃ S : Set (Set ℕ), ArithmeticallyClosed S ∧ #S = ℵ₁ ∧
    ∀ (N : Type u) [(lang.sum (setLang S)).Structure N] (j : ℕ ↪ₑ[lang.sum (setLang S)] N),
      ¬ Function.Surjective j → ¬ IsConservative j :=
  exists_forall_not_isConservative le_rfl aleph_one_le_continuum

end P0033
