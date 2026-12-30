module

public import Formalized.P0095.CutPos
public import Formalized.P0095.Structures
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.PiecewiseCore
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import PaperLib.ModelTheory.Interpretation.PiecewiseComplexity
import PaperLib.ModelTheory.SequentialTheory.TheoryTN

/-!
# P0095: cofinal families of finite sets, and arithmetic

Let `K` be a field with additional structure (`P0095.DefinesRing`) that is not locally finite
(`P0095.IsLocallyFinite`). That is, some finite subset of `K` generates an infinite subfield. Every
field of characteristic zero has this property (`P0095.not_isLocallyFinite_of_charZero`). Suppose
that some uniformly definable family of finite subsets of `K` is *cofinal*: every finite subset of
`K` is contained in a member of the family (`P0095.HasCofinalFamily`). We show the following.

1. The family of all finite subsets of `K` is uniformly definable
   (`P0095.isUniformlyDefinable_finite`).
2. If `K` has characteristic zero, then the set of natural numbers is definable in `K`
   (`P0095.definable_range_natCast`). If an element `θ` of `K` is transcendental over the prime
   field, then the set of its powers `θ ^ n` is definable in `K` (`P0095.definable_range_pow`).
3. A structure that is isomorphic to `(ℕ, +, ·)` is definable in `K` (`P0095.definesNat`).
4. If the symbols of the language are numbered in a computable way, for example if there are only
   finitely many of them, then the theory of `K` is undecidable
   (`P0095.isUndecidable_completeTheory`).

The first three statements together are `P0095.arithmetic_of_hasCofinalFamily`. They follow from the
cutting theorem (`P0095.cutStatement_of_not_isLocallyFinite`).

## The proof

* **Finite sets.** Let `A` be a finite subset of `K`. It is contained in a member `B` of the given
  family. By the cutting theorem, `A` is the set of all `x` in `B` that some fractional linear
  transformation maps into another member of the family. So a finite subset of `K` is described by
  the parameters of two members of the family and by the four coefficients of the transformation.
  From now on, formulas may contain quantifiers over finite subsets of `K`.
* **Iterates.** The natural numbers are the iterates of `0` under `x ↦ x + 1`, and the powers of `θ`
  are the iterates of `1` under `x ↦ θ * x`. See `P0095.definableMap_exists_iterate`.
* **Multiplication.** In characteristic zero, the natural numbers with the restrictions of the field
  operations are a structure as in statement 3. In characteristic `p`, the power `θ ^ n` stands for
  the number `n`, and the addition of numbers is the multiplication of `K`. The element
  `x ^ 2 + θ * y ^ 2` encodes the pair of two powers `x` and `y` of `θ`. The product `a * b` is
  defined by means of a finite set of codes of pairs, which records the computation of `0 * a`,
  `1 * a`, …, `b * a` (`P0095.definesNat_of_transcendental`).
* **Undecidability.** Robinson's arithmetic is a theory with finitely many axioms, and every
  consistent theory that contains it is undecidable. Let `c` be the parameters that define a copy of
  `(ℕ, +, ·)`. We consider all tuples `w` of parameters for which the same formulas define a model
  of Robinson's arithmetic. This condition on `w` is given by a formula, and it holds for `c`. The
  sentences that hold in all these models form a consistent theory that contains Robinson's
  arithmetic. This theory could be decided if the theory of `K` could be decided. The argument works
  for definable models of every theory with these two properties
  (`P0095.isUndecidable_completeTheory_of_definable`). The facts on Robinson's arithmetic and on the
  translation of formulas are taken from PaperLib
  (<https://github.com/google-deepmind/formal-papers>).

The set of natural numbers, or the set of all powers of `θ`, is infinite and has an infinite
complement (`P0095.exists_definable_infinite_compl_infinite`). So a field `K` as above is not
minimal.

The proof is the one of the paper *Minimal fields are algebraically closed*. There are two
differences in the statements. In the paper, `K` may also be a sort of a larger structure. Here the
universe of the structure is `K`, as in a minimal field; the general case is in
`Formalized.P0095.Sorts`. The paper proves undecidability for finite languages. Here it is proved
for all languages with a computable numbering of the symbols.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Set

universe u v w w'

namespace P0095

/-! ### All finite sets are uniformly definable -/

section Finite

/-- The structure `M` has a uniformly definable family of finite subsets of `M` that is *cofinal*,
that is, every finite subset of `M` is contained in a member of the family. -/
def HasCofinalFamily (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ 𝓕 : Set (Set M), IsUniformlyDefinable L 𝓕 ∧ (∀ S ∈ 𝓕, S.Finite) ∧
    ∀ A : Set M, A.Finite → ∃ S ∈ 𝓕, A ⊆ S

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- **All finite sets are uniformly definable.** Let `K` be a field with additional structure that
is not locally finite. If some uniformly definable family of finite subsets of `K` is cofinal, then
the family of all finite subsets of `K` is uniformly definable. -/
theorem isUniformlyDefinable_finite (hK : ¬IsLocallyFinite K) (h : HasCofinalFamily L K) :
    IsUniformlyDefinable L {S : Set K | S.Finite} := by
  classical
  obtain ⟨𝓕, h𝓕, hfin, hcof⟩ := h
  obtain ⟨n, Y, Φ, hY, hΦ, h𝓕⟩ := h𝓕.exists_definableMap
  -- We consider the sets of all `x` in a member of the family that a fractional linear
  -- transformation `g` maps into another member. By the cutting theorem, every finite subset of `K`
  -- has this form. The parameters are the two members and the coefficients of `g`.
  let Y' (w : (Fin n ⊕ Fin n) ⊕ Fin 4 → K) : Prop :=
    Y (fun i => w (.inl (.inl i))) ∧ Y fun i => w (.inl (.inr i))
  let Φ' (w : (Fin n ⊕ Fin n) ⊕ Fin 4 → K) : Set K :=
    {x | x ∈ Φ (fun i => w (.inl (.inl i))) ∧ w (.inr 2) * x + w (.inr 3) ≠ 0 ∧
      ∃ z, z * (w (.inr 2) * x + w (.inr 3)) = w (.inr 0) * x + w (.inr 1) ∧
        z ∈ Φ fun i => w (.inl (.inr i))}
  have hY' : L.DefinableMap K Y' := by fun_prop
  have hΦ' : L.DefinableMap K Φ' := by fun_prop
  convert isUniformlyDefinable_of_definableMap hY' hΦ' using 1
  ext A
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hA
    obtain ⟨S, hS, hAS⟩ := hcof A hA
    obtain ⟨c, hc, rfl⟩ := (h𝓕 S).1 hS
    obtain ⟨D, hD, a, b, c₀, d, -, hpole, hiff⟩ := cutStatement_of_not_isLocallyFinite K hK
      {D | (D : Set K) ∈ 𝓕} (fun F => by
        obtain ⟨S, hS, hFS⟩ := hcof F F.finite_toSet
        exact ⟨(hfin S hS).toFinset, by simpa using hS, fun x hx => by simpa using hFS hx⟩)
      hA.toFinset (hfin _ hS).toFinset (by simpa using hAS)
    obtain ⟨c', hc', hD⟩ := (h𝓕 D).1 hD
    simp only [← Finset.mem_coe, hD, Set.Finite.coe_toFinset] at hpole hiff
    refine ⟨Sum.elim (Sum.elim c c') ![a, b, c₀, d], ⟨hc, hc'⟩, ?_⟩
    ext x
    simp only [Φ', Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
    constructor
    · intro hx
      exact ⟨hAS hx, hpole x (hAS hx), _, div_mul_cancel₀ _ (hpole x (hAS hx)),
        (hiff x (hAS hx)).1 hx⟩
    · rintro ⟨hx, hx', z, hz, hz'⟩
      rwa [hiff x hx, ← (eq_div_iff hx').2 hz]
  · rintro ⟨w, ⟨hw, -⟩, rfl⟩
    exact (hfin _ ((h𝓕 _).2 ⟨_, hw, rfl⟩)).subset fun x hx => hx.1

end Finite

/-! ### The natural numbers and the powers of an element -/

section Numbers

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- Let `K` be a field of characteristic zero with additional structure, and suppose that the family
of all finite subsets of `K` is uniformly definable. Then the set of natural numbers is definable
in `K`. -/
theorem definable_range_natCast [CharZero K] (h : IsUniformlyDefinable L {S : Set K | S.Finite}) :
    (univ : Set K).Definable₁ L (range (Nat.cast : ℕ → K)) := by
  have hs (n : ℕ) : (fun x : K => x + 1)^[n] 0 = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
  have hN := definableMap_exists_iterate h (s := fun x : K => x + 1) (by fun_prop) (e := 0)
    (by simpa only [hs] using Nat.cast_injective)
  simp only [hs] at hN
  exact definableMap_iff_definable₁.1 hN

/-- Let `K` be a field with additional structure, and suppose that the family of all finite subsets
of `K` is uniformly definable. If `θ` is an element of `K` whose powers are distinct, then the set
of these powers is definable in `K`. -/
theorem definable_range_pow (h : IsUniformlyDefinable L {S : Set K | S.Finite}) {θ : K}
    (hθ : Function.Injective fun n : ℕ => θ ^ n) :
    (univ : Set K).Definable₁ L (range fun n : ℕ => θ ^ n) := by
  have hs (n : ℕ) : (fun x : K => θ * x)^[n] 1 = θ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have hP := definableMap_exists_iterate h (s := fun x : K => θ * x) (by fun_prop) (e := 1)
    (by simpa only [hs] using hθ)
  simp only [hs] at hP
  exact definableMap_iff_definable₁.1 hP

/-- If `θ` is transcendental over a subfield, then the powers of `θ` are distinct. -/
theorem injective_pow_of_transcendental {k : Subfield K} {θ : K} (hθ : Transcendental k θ) :
    Function.Injective fun n : ℕ => θ ^ n := by
  intro m n hmn
  have h : (Polynomial.X ^ m : Polynomial k) = Polynomial.X ^ n :=
    transcendental_iff_injective.1 hθ (by simpa using hmn)
  simpa using congrArg Polynomial.natDegree h

end Numbers

/-! ### Definable copies of the structure of the natural numbers -/

section Nat

/-- A structure that is isomorphic to `(ℕ, +, ·)` is definable in the structure `M`: there is an
injective map `e` from `ℕ` to `M` such that the image of `e` is definable, and also the graphs of
the two operations on the image that correspond to the addition and the multiplication of natural
numbers. -/
def DefinesNat (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ e : ℕ → M, Function.Injective e ∧ (univ : Set M).Definable₁ L (range e) ∧
    (univ : Set M).Definable L {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a + b)} ∧
    (univ : Set M).Definable L {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a * b)}

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- Let `K` have characteristic zero, and suppose that the family of all finite subsets of `K` is
uniformly definable. Then the natural numbers with the restrictions of the field operations are a
definable structure. -/
theorem definesNat_of_charZero [CharZero K] (h : IsUniformlyDefinable L {S : Set K | S.Finite}) :
    DefinesNat L K :=
  ⟨Nat.cast, Nat.cast_injective, definable_range_natCast h,
    definable_graph_of_comp (definable_range_natCast h) (by fun_prop) Nat.cast_add,
    definable_graph_of_comp (definable_range_natCast h) (by fun_prop) Nat.cast_mul⟩

/-- Pairs of powers of a transcendental element `θ` are encoded by elements of the field: the
element `x ^ 2 + θ * y ^ 2` determines the powers `x` and `y` of `θ`. -/
theorem pairing_injective {k : Subfield K} {θ : K} (hθ : Transcendental k θ) {i j i' j' : ℕ}
    (h : (θ ^ i) ^ 2 + θ * (θ ^ j) ^ 2 = (θ ^ i') ^ 2 + θ * (θ ^ j') ^ 2) : i = i' ∧ j = j' := by
  have h' : (Polynomial.X ^ (2 * i) + Polynomial.X ^ (2 * j + 1) : Polynomial k) =
      Polynomial.X ^ (2 * i') + Polynomial.X ^ (2 * j' + 1) :=
    transcendental_iff_injective.1 hθ (by
      simp only [map_add, map_pow, Polynomial.aeval_X]
      linear_combination h)
  have hi : i = i' := by
    have hcoeff := congrArg (fun q : Polynomial k => q.coeff (2 * i)) h'
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow] at hcoeff
    by_contra hne
    simp [show 2 * i ≠ 2 * j + 1 by omega, show 2 * i ≠ 2 * j' + 1 by omega,
      show 2 * i ≠ 2 * i' by omega] at hcoeff
  subst hi
  refine ⟨rfl, ?_⟩
  simpa using congrArg Polynomial.natDegree (add_left_cancel h')

/-- Let `θ` be an element of `K` that is transcendental over a subfield, and suppose that the family
of all finite subsets of `K` is uniformly definable. Then a structure that is isomorphic to
`(ℕ, +, ·)` is definable in `K`. The power `θ ^ n` stands for the number `n`. The addition of
numbers is the multiplication of `K`, and the multiplication of numbers is defined by means of
finite sets that record a computation. -/
theorem definesNat_of_transcendental {k : Subfield K} {θ : K} (hθ : Transcendental k θ)
    (h : IsUniformlyDefinable L {S : Set K | S.Finite}) : DefinesNat L K := by
  have hinj := injective_pow_of_transcendental hθ
  -- `P x` says that `x` is a power of `θ`.
  let P (x : K) : Prop := ∃ n : ℕ, θ ^ n = x
  have hP : L.DefinableMap K P := definableMap_iff_definable₁.2 (definable_range_pow h hinj)
  -- `C E u v z` says that the finite set `E` records a computation of `0 * a`, `1 * a`, …, `b * a`
  -- if `u = θ ^ a` and `v = θ ^ b`, with the result `z`.
  let C (E : Set K) (u v z : K) : Prop := 1 ^ 2 + θ * 1 ^ 2 ∈ E ∧
    (∀ x y, P x → P y → x ^ 2 + θ * y ^ 2 ∈ E → x ≠ v → (θ * x) ^ 2 + θ * (u * y) ^ 2 ∈ E) ∧
    (∀ x y y', P x → P y → P y' → x ^ 2 + θ * y ^ 2 ∈ E → x ^ 2 + θ * y' ^ 2 ∈ E → y = y') ∧
    v ^ 2 + θ * z ^ 2 ∈ E
  have key (a b : ℕ) (z : K) (hz : P z) :
      z = θ ^ (a * b) ↔ ∃ E : Set K, E.Finite ∧ C E (θ ^ a) (θ ^ b) z := by
    constructor
    · rintro rfl
      refine ⟨(fun i => (θ ^ i) ^ 2 + θ * (θ ^ (i * a)) ^ 2) '' Iic b, (finite_Iic b).image _,
        ⟨0, by simp, by simp⟩, ?_, ?_, ⟨b, by simp, by simp only [mul_comm b a]⟩⟩
      · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, hk, hkij⟩ hne
        obtain ⟨rfl, rfl⟩ := pairing_injective hθ hkij
        have hlt : k < b := lt_of_le_of_ne hk fun h => hne (h ▸ rfl)
        exact ⟨k + 1, hlt, by ring⟩
      · rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨j', rfl⟩ ⟨k, -, hk⟩ ⟨k', -, hk'⟩
        obtain ⟨rfl, rfl⟩ := pairing_injective hθ hk
        obtain ⟨rfl, rfl⟩ := pairing_injective hθ hk'
        rfl
    · rintro ⟨E, -, h₀, hstep, huniq, hz'⟩
      have hall (i : ℕ) (hi : i ≤ b) : (θ ^ i) ^ 2 + θ * (θ ^ (i * a)) ^ 2 ∈ E := by
        induction i with
        | zero => simpa using h₀
        | succ i ih =>
          have hi' := hstep _ _ ⟨i, rfl⟩ ⟨i * a, rfl⟩ (ih (Nat.le_of_succ_le hi))
            fun h => (Nat.lt_of_succ_le hi).ne (hinj h)
          convert hi' using 1
          ring
      rw [mul_comm a b]
      exact huniq _ _ _ ⟨b, rfl⟩ hz ⟨b * a, rfl⟩ hz' (hall b le_rfl)
  refine ⟨fun n => θ ^ n, hinj, definable_range_pow h hinj,
    definable_graph_of_comp (definable_range_pow h hinj) (op' := fun x y => x * y) (by fun_prop)
      (pow_add θ), ?_⟩
  have h₁ (v : Fin 3 → K) : (∃ a b : ℕ, v 0 = θ ^ a ∧ v 1 = θ ^ b ∧ v 2 = θ ^ (a * b)) ↔
      P (v 0) ∧ P (v 1) ∧ P (v 2) ∧ ∃ E : Set K, E.Finite ∧ C E (v 0) (v 1) (v 2) := by
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      refine ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩, ⟨a * b, hab.symm⟩, ?_⟩
      rw [ha, hb]
      exact (key a b _ ⟨a * b, hab.symm⟩).1 hab
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hz, hE⟩
      rw [← ha, ← hb] at hE
      exact ⟨a, b, ha.symm, hb.symm, (key a b _ hz).2 hE⟩
  simp only [h₁]
  have hC : L.DefinableMap K fun v : Fin 3 → K =>
      ∃ E : Set K, E.Finite ∧ C E (v 0) (v 1) (v 2) :=
    definableMap_exists_finite h (P := fun (v : Fin 3 → K) E => C E (v 0) (v 1) (v 2))
      (by fun_prop)
  exact definableMap_iff_definable.1 (by fun_prop)

end Nat

/-! ### Fields that are not locally finite -/

section NotLocallyFinite

/-- If a field is not locally finite, then it has characteristic zero, or it contains an element
that is transcendental over the prime field. The prime field is the smallest subfield `⊥`. -/
theorem charZero_or_exists_transcendental {K : Type w} [Field K] (hK : ¬IsLocallyFinite K) :
    CharZero K ∨ ∃ θ : K, Transcendental (⊥ : Subfield K) θ := by
  obtain ⟨p, _⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · refine Or.inr (by_contra fun hθ => hK fun X => ?_)
    have : Fact p.Prime := ⟨hp⟩
    have := Subfield.fintypeBot K p
    simp only [Transcendental, not_exists, not_not] at hθ
    -- The subfield that is generated by `X` over the prime field has finite degree over it.
    have hfin : FiniteDimensional (⊥ : Subfield K) (IntermediateField.adjoin (⊥ : Subfield K)
        (X : Set K)) := IntermediateField.finiteDimensional_adjoin fun x _ => (hθ x).isIntegral
    have hfin' : Finite (IntermediateField.adjoin (⊥ : Subfield K) (X : Set K)) :=
      Module.finite_of_finite (⊥ : Subfield K)
    refine Set.Finite.subset (Set.toFinite (IntermediateField.adjoin (⊥ : Subfield K)
      (X : Set K) : Set K)) ?_
    exact Subfield.closure_le (t := (IntermediateField.adjoin (⊥ : Subfield K)
      (X : Set K)).toSubfield).2 (IntermediateField.subset_adjoin _ _)
  · exact Or.inl (CharP.charP_to_charZero K)

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- Under the hypotheses of the theorem on arithmetic, some definable subset of `K` is infinite and
has an infinite complement. So `K` is not minimal. -/
theorem exists_definable_infinite_compl_infinite (hK : ¬IsLocallyFinite K)
    (h : HasCofinalFamily L K) :
    ∃ D : Set K, (univ : Set K).Definable₁ L D ∧ D.Infinite ∧ Dᶜ.Infinite := by
  have h' := isUniformlyDefinable_finite hK h
  rcases charZero_or_exists_transcendental hK with _ | ⟨θ, hθ⟩
  · -- The complement of the set of natural numbers contains the negative integers.
    refine ⟨_, definable_range_natCast h', infinite_range_of_injective Nat.cast_injective,
      (infinite_range_of_injective (f := fun n : ℕ => -((n : K) + 1))
        fun m n hmn => by simpa using hmn).mono ?_⟩
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have h₁ : ((m + n + 1 : ℕ) : K) = 0 := by push_cast; linear_combination hm
    exact absurd h₁ (Nat.cast_ne_zero.2 (by omega))
  · -- The complement of the set of all powers of `θ` contains the powers with negative exponents.
    have hinj := injective_pow_of_transcendental hθ
    have hθ₀ : θ ≠ 0 := by
      rintro rfl
      exact absurd (hinj (a₁ := 1) (a₂ := 2) (by simp)) (by simp)
    refine ⟨_, definable_range_pow h' hinj, infinite_range_of_injective hinj,
      (infinite_range_of_injective (f := fun n : ℕ => (θ ^ (n + 1))⁻¹)
        fun m n hmn => by simpa using hinj (inv_injective hmn)).mono ?_⟩
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have h₁ : θ ^ (m + (n + 1)) = θ ^ 0 := by
      rw [pow_add, pow_zero]
      exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hθ₀)).1 (by simpa using hm)
    exact absurd (hinj h₁) (by omega)

end NotLocallyFinite

/-! ### Undecidable theories -/

section Undecidable

variable {L L' : Language.{0, 0}} {n : ℕ}

/-- An interpretation of structures for `L'` in structures for `L`, given by formulas with `n`
parameters. The formula `χ` is a condition on the parameters, `D` defines the domain, which is a set
of elements and not of tuples, and `F` and `R` define the functions and the relations. The equality
is not changed. -/
def formulaInterpretation (χ : L.Formula (Fin n)) (D : L.Formula (Fin n ⊕ Fin 1))
    (F : ∀ p : Σ m, L'.Functions m, L.Formula (Fin n ⊕ (Fin p.1 ⊕ Fin 1)))
    (R : ∀ p : Σ m, L'.Relations m, L.Formula (Fin n ⊕ Fin p.1)) :
    L.PiecewiseInterpretation L' where
  numPieces := 1
  dim _ := 1
  paramDim := n
  paramFormula := χ
  domFormula _ := D
  eqFormula _ _ := Term.bdEqual (.var (.inl (.inr (.inl 0)))) (.var (.inl (.inr (.inr 0))))
  funFormula {m} f _ _ := (F ⟨m, f⟩).relabel (Sum.map id (Sum.map (fun i => ⟨i, 0⟩) id))
  relFormula {m} r _ := (R ⟨m, r⟩).relabel (Sum.map id fun i => ⟨i, 0⟩)

variable {χ : L.Formula (Fin n)} {D : L.Formula (Fin n ⊕ Fin 1)}
  {F : ∀ p : Σ m, L'.Functions m, L.Formula (Fin n ⊕ (Fin p.1 ⊕ Fin 1))}
  {R : ∀ p : Σ m, L'.Relations m, L.Formula (Fin n ⊕ Fin p.1)} {M : Type w} [L.Structure M]
  {w : Fin n → M}

theorem mem_domSet_iff {x : (formulaInterpretation χ D F R).PieceTuple M} :
    x ∈ (formulaInterpretation χ D F R).domSet M w ↔
      D.Realize (Sum.elim w fun _ => x.2 (0 : Fin 1)) :=
  iff_of_eq (congrArg (fun u : Fin 1 → M => D.Realize (Sum.elim w u))
    (funext fun i => congrArg x.2 (Subsingleton.elim (α := Fin 1) i 0)))

theorem realize_eqFormula_iff {x y : (formulaInterpretation χ D F R).PieceTuple M} :
    ((formulaInterpretation χ D F R).eqFormula x.1 y.1).Realize (Sum.elim w (Sum.elim x.2 y.2))
      default ↔ x.2 (0 : Fin 1) = y.2 (0 : Fin 1) :=
  Iff.rfl

theorem realize_funFormula_iff {m : ℕ} (f : L'.Functions m)
    (zs : Fin m → (formulaInterpretation χ D F R).PieceTuple M)
    (y : (formulaInterpretation χ D F R).PieceTuple M) :
    ((formulaInterpretation χ D F R).funFormula f (fun i => (zs i).1) y.1).Realize
      (Sum.elim w (Sum.elim (fun a => (zs a.1).2 a.2) y.2)) default ↔
      (F ⟨m, f⟩).Realize (Sum.elim w (Sum.elim (fun i => (zs i).2 (0 : Fin 1)) y.2)) := by
  refine (Formula.realize_relabel (φ := F ⟨m, f⟩)).trans (iff_of_eq (congrArg _ ?_))
  ext (i | i | i) <;> rfl

theorem realize_relFormula_iff {m : ℕ} (r : L'.Relations m)
    (zs : Fin m → (formulaInterpretation χ D F R).PieceTuple M) :
    ((formulaInterpretation χ D F R).relFormula r (fun i => (zs i).1)).Realize
      (Sum.elim w fun a => (zs a.1).2 a.2) default ↔
      (R ⟨m, r⟩).Realize (Sum.elim w fun i => (zs i).2 (0 : Fin 1)) := by
  refine (Formula.realize_relabel (φ := R ⟨m, r⟩)).trans (iff_of_eq (congrArg _ ?_))
  ext (i | i) <;> rfl

/-- The parameters `w` define a structure: the domain is not empty, and the formulas for the
function symbols define functions on it. -/
def DefinesStructure (D : L.Formula (Fin n ⊕ Fin 1))
    (F : ∀ p : Σ m, L'.Functions m, L.Formula (Fin n ⊕ (Fin p.1 ⊕ Fin 1))) (w : Fin n → M) : Prop :=
  (∃ x : Fin 1 → M, D.Realize (Sum.elim w x)) ∧
    ∀ (p : Σ m, L'.Functions m) (xs : Fin p.1 → M), (∀ i, D.Realize (Sum.elim w fun _ => xs i)) →
      ∃! y : Fin 1 → M, D.Realize (Sum.elim w y) ∧ (F p).Realize (Sum.elim w (Sum.elim xs y))

/-- The condition that the parameters define a structure is given by a formula. -/
theorem exists_formula_definesStructure [Finite (Σ m, L'.Functions m)]
    (D : L.Formula (Fin n ⊕ Fin 1))
    (F : ∀ p : Σ m, L'.Functions m, L.Formula (Fin n ⊕ (Fin p.1 ⊕ Fin 1))) :
    ∃ ψ : L.Formula (Fin n), ∀ w : Fin n → M, ψ.Realize w ↔ DefinesStructure D F w := by
  refine ⟨D.iExs (Fin 1) ⊓ Formula.iInf fun p : Σ m, L'.Functions m => Formula.iAlls (Fin p.1)
    ((Formula.iInf fun i : Fin p.1 => D.relabel (Sum.elim Sum.inl fun _ => Sum.inr i)).imp
      (Formula.iExsUnique (Fin 1) (D.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⊓
        (F p).relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))))),
    fun w => ?_⟩
  simp only [DefinesStructure, Formula.realize_inf, Formula.realize_iExs, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExsUnique,
    Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rfl

/-- If the parameters define a structure, then the interpretation is valid for them. -/
theorem DefinesStructure.validAt (h : DefinesStructure D F w) :
    (formulaInterpretation χ D F R).ValidAt M w := by
  obtain ⟨⟨x, hx⟩, hF⟩ := h
  refine ⟨⟨⟨(0 : Fin 1), x⟩, hx⟩, ⟨fun x => rfl, fun h => h.symm, fun h h' => h.trans h'⟩,
    ?_, ?_, ?_, ?_⟩
  · intro m f zs hzs
    obtain ⟨y, ⟨hy, hy'⟩, -⟩ := hF ⟨m, f⟩ (fun i => (zs i).2 (0 : Fin 1))
      fun i => mem_domSet_iff.1 (hzs i)
    exact ⟨⟨(0 : Fin 1), y⟩, hy, (realize_funFormula_iff f zs ⟨(0 : Fin 1), y⟩).2 hy'⟩
  · intro m f zs hzs y₁ y₂ hy₁ hy₂ h₁ h₂
    have h := (hF ⟨m, f⟩ (fun i => (zs i).2 (0 : Fin 1))
      fun i => mem_domSet_iff.1 (hzs i)).unique
        ⟨hy₁, (realize_funFormula_iff f zs y₁).1 h₁⟩
        ⟨hy₂, (realize_funFormula_iff f zs y₂).1 h₂⟩
    exact congrFun h (0 : Fin 1)
  · intro m f zs₁ zs₂ y₁ y₂ _ _ hy₁ hy₂ hzs hy h
    have h₁ : (fun i => (zs₁ i).2 (0 : Fin 1)) = fun i => (zs₂ i).2 (0 : Fin 1) := funext hzs
    have h₂ : (y₁.2 : Fin 1 → M) = y₂.2 :=
      funext ((Fin.forall_fin_one (p := fun i => (y₁.2 : Fin 1 → M) i = (y₂.2 : Fin 1 → M) i)).2 hy)
    refine (realize_funFormula_iff f zs₂ y₂).2 ?_
    have h := (realize_funFormula_iff f zs₁ y₁).1 h
    rwa [h₁, h₂] at h
  · intro m r zs₁ zs₂ _ _ hzs h
    have h₁ : (fun i => (zs₁ i).2 (0 : Fin 1)) = fun i => (zs₂ i).2 (0 : Fin 1) := funext hzs
    refine (realize_relFormula_iff r zs₂).2 ?_
    have h := (realize_relFormula_iff r zs₁).1 h
    rwa [h₁] at h

/-- **Undecidability from a definable model.** Let `U` be a theory with finitely many axioms in a
finite language. Suppose that `U` is essentially undecidable: it is satisfiable, and every
satisfiable theory in the same language that contains `U` is undecidable. If a structure that is
isomorphic to a model `N` of `U` is definable in the structure `M` with parameters, then the theory
of `M` is undecidable. Here the isomorphism is an injective map `e` from `N` to `M`, and its image,
the images of the graphs of the functions of `N` and the images of the relations of `N` are
definable. The symbols of both languages are numbered in a computable way. -/
theorem isUndecidable_completeTheory_of_definable {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ m, L'.Functions m)] [Finite (Σ m, L'.Relations m)]
    {U : L'.Theory} (hU : U.IsEssentiallyUndecidable) (hUfin : U.Finite) {M : Type w}
    [L.Structure M] {N : Type w'} [L'.Structure N] [Nonempty N] (hN : N ⊨ U) {e : N → M}
    (he : Function.Injective e)
    (hdom : (univ : Set M).Definable L {v : Fin 1 → M | ∃ a, v = fun _ => e a})
    (hfun : ∀ {m : ℕ} (f : L'.Functions m), (univ : Set M).Definable L
      {v : Fin m ⊕ Fin 1 → M | ∃ a, v = Sum.elim (e ∘ a) fun _ => e (Structure.funMap f a)})
    (hrel : ∀ {m : ℕ} (r : L'.Relations m), (univ : Set M).Definable L
      {v : Fin m → M | ∃ a, v = e ∘ a ∧ Structure.RelMap r a}) :
    (L.completeTheory M).IsUndecidable := by
  -- All these sets can be defined by formulas with the same tuple `c` of parameters.
  let α : Option ((Σ m, L'.Functions m) ⊕ (Σ m, L'.Relations m)) → Type
    | none => Fin 1
    | some (.inl p) => Fin p.1 ⊕ Fin 1
    | some (.inr p) => Fin p.1
  let S : ∀ j, Set (α j → M)
    | none => {v : Fin 1 → M | ∃ a, v = fun _ => e a}
    | some (.inl p) => {v : Fin p.1 ⊕ Fin 1 → M |
        ∃ a, v = Sum.elim (e ∘ a) fun _ => e (Structure.funMap p.2 a)}
    | some (.inr p) => {v : Fin p.1 → M | ∃ a, v = e ∘ a ∧ Structure.RelMap p.2 a}
  obtain ⟨n, c, φ, hφ⟩ := exists_formula_of_definable (L := L) (S := S) (by
    rintro (_ | p | p)
    · exact hdom
    · exact hfun p.2
    · exact hrel p.2)
  let D : L.Formula (Fin n ⊕ Fin 1) := φ none
  let F (p : Σ m, L'.Functions m) : L.Formula (Fin n ⊕ (Fin p.1 ⊕ Fin 1)) := φ (some (.inl p))
  let R (p : Σ m, L'.Relations m) : L.Formula (Fin n ⊕ Fin p.1) := φ (some (.inr p))
  have hD (v : Fin 1 → M) : D.Realize (Sum.elim c v) ↔ ∃ a, v = fun _ => e a := (hφ none v).symm
  have hF (p : Σ m, L'.Functions m) (v : Fin p.1 ⊕ Fin 1 → M) : (F p).Realize (Sum.elim c v) ↔
      ∃ a, v = Sum.elim (e ∘ a) fun _ => e (Structure.funMap p.2 a) :=
    (hφ (some (.inl p)) v).symm
  have hR (p : Σ m, L'.Relations m) (v : Fin p.1 → M) : (R p).Realize (Sum.elim c v) ↔
      ∃ a, v = e ∘ a ∧ Structure.RelMap p.2 a := (hφ (some (.inr p)) v).symm
  -- The parameters `c` define a structure that is isomorphic to `N`.
  have hc : DefinesStructure D F c := by
    refine ⟨⟨_, (hD _).2 ⟨Classical.arbitrary N, rfl⟩⟩, fun p xs hxs => ?_⟩
    choose a ha using fun i => (hD _).1 (hxs i)
    obtain rfl : xs = e ∘ a := funext fun i => congrFun (ha i) 0
    refine ⟨fun _ => e (Structure.funMap p.2 a), ⟨(hD _).2 ⟨_, rfl⟩, (hF p _).2 ⟨a, rfl⟩⟩, ?_⟩
    rintro y ⟨-, hy⟩
    obtain ⟨a', ha'⟩ := (hF p _).1 hy
    obtain rfl : a = a' := funext fun i => he (congrFun ha' (.inl i))
    exact funext fun i => congrFun ha' (.inr i)
  have hInt (χ : L.Formula (Fin n)) : (formulaInterpretation χ D F R).InterpretsAt M N c
      fun x => Function.invFun e (x.2 (0 : Fin 1)) := by
    have hmem {x : (formulaInterpretation χ D F R).PieceTuple M}
        (hx : x ∈ (formulaInterpretation χ D F R).domSet M c) :
        ∃ b, (x.2 : Fin 1 → M) = fun _ => e b := (hD _).1 hx
    have hinv {x : (formulaInterpretation χ D F R).PieceTuple M} {b : N}
        (hx : (x.2 : Fin 1 → M) = fun _ => e b) : Function.invFun e (x.2 (0 : Fin 1)) = b :=
      (congrArg _ (congrFun hx (0 : Fin 1))).trans (Function.leftInverse_invFun he b)
    refine ⟨fun b => ⟨⟨(0 : Fin 1), fun _ => e b⟩, (hD _).2 ⟨b, rfl⟩,
      Function.leftInverse_invFun he b⟩, ?_, ?_, ?_⟩
    · intro x y hx hy
      obtain ⟨b, hb⟩ := hmem hx
      obtain ⟨b', hb'⟩ := hmem hy
      change _ ↔ Function.invFun e (x.2 (0 : Fin 1)) = Function.invFun e (y.2 (0 : Fin 1))
      rw [hinv hb, hinv hb', realize_eqFormula_iff, congrFun hb (0 : Fin 1),
        congrFun hb' (0 : Fin 1), he.eq_iff]
    · intro m f zs y hzs hy
      choose a ha using fun i => hmem (hzs i)
      obtain ⟨b, hb⟩ := hmem hy
      change _ ↔ Structure.funMap f (fun i => Function.invFun e ((zs i).2 (0 : Fin 1))) =
        Function.invFun e (y.2 (0 : Fin 1))
      rw [hinv hb, funext fun i => hinv (ha i)]
      refine (realize_funFormula_iff f zs y).trans ((hF ⟨m, f⟩ _).trans ?_)
      rw [funext fun i => congrFun (ha i) (0 : Fin 1), hb]
      constructor
      · rintro ⟨a', h⟩
        obtain rfl : a = a' := funext fun i => he (congrFun h (.inl i))
        exact (he (congrFun h (.inr 0))).symm
      · rintro rfl
        exact ⟨a, rfl⟩
    · intro m r zs hzs
      choose a ha using fun i => hmem (hzs i)
      change _ ↔ Structure.RelMap r (fun i => Function.invFun e ((zs i).2 (0 : Fin 1)))
      rw [funext fun i => hinv (ha i)]
      refine (realize_relFormula_iff r zs).trans ((hR ⟨m, r⟩ _).trans ?_)
      rw [funext fun i => congrFun (ha i) (0 : Fin 1)]
      constructor
      · rintro ⟨a', h, h'⟩
        obtain rfl : a = a' := funext fun i => he (congrFun h i)
        exact h'
      · exact fun h => ⟨a, rfl, h⟩
  -- The formula `χ w` says that the parameters `w` define a structure that satisfies the axioms of
  -- the theory `U`.
  obtain ⟨ψ, hψ⟩ := exists_formula_definesStructure (M := M) D F
  have := hUfin.to_subtype
  let β (σ : U) : L.Formula (Fin n) := (formulaInterpretation ⊤ D F R).translateSentenceBody σ
  let χ : L.Formula (Fin n) := ψ ⊓ Formula.iInf β
  have hχ (w : Fin n → M) : χ.Realize w ↔ DefinesStructure D F w ∧
      ∀ σ ∈ U, ((formulaInterpretation ⊤ D F R).translateSentenceBody σ).Realize w default := by
    rw [Formula.realize_inf, hψ, Formula.realize_iInf]
    exact and_congr Iff.rfl ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ σ.2⟩
  have hχc : χ.Realize c := (hχ c).2 ⟨hc, fun σ hσ =>
    ((formulaInterpretation ⊤ D F R).realize_translateSentenceBody_iff (hInt ⊤) σ).2
      (hN.realize_of_mem σ hσ)⟩
  let I := formulaInterpretation χ D F R
  have hVal : I.ValidIn M := ⟨⟨c, hχc⟩, fun w hw => ((hχ w).1 hw).1.validAt⟩
  have : Nonempty M := ⟨e (Classical.arbitrary N)⟩
  refine hU.undecidable_of_piecewiseInterprets (completeTheory.isSatisfiable L M)
    ⟨I, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · exact Theory.models_sentence_of_mem
      (((I.models_validityTheory_iff M).2 hVal).realize_of_mem σ hσ)
  · refine Theory.models_sentence_of_mem ((I.realize_forallParam_iff M _).2 fun w hw => ?_)
    obtain ⟨hw₁, hw₂⟩ := (hχ w).1 hw
    let hV : I.ValidAt M w := hw₁.validAt
    let _ := hV.quotientStructure
    have h : I.InterpretsAt M _ w hV.proj := hV.interpretsAt_quotient
    have h₀ : (formulaInterpretation ⊤ D F R).InterpretsAt M _ w hV.proj := h
    exact (I.realize_translateSentenceBody_iff h σ).2
      (((formulaInterpretation ⊤ D F R).realize_translateSentenceBody_iff h₀ σ).1 (hw₂ σ hσ))

/-- If a structure that is isomorphic to `(ℕ, +, ·)` is definable in `M` with parameters, then the
theory of `M` is undecidable. The symbols of the language are numbered in a computable way. -/
theorem DefinesNat.isUndecidable_completeTheory {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] (h : DefinesNat L M) : (L.completeTheory M).IsUndecidable := by
  obtain ⟨e, he, hdom, hadd, hmul⟩ := h
  have hQ : Arithmetic.robinsonQ.IsEssentiallyUndecidable :=
    Theory.isEssentiallyUndecidable_of_interprets_theoryR (Theory.Model.isSatisfiable ℕ)
      ⟨_, Arithmetic.robinsonQ_interpretsVia_theoryR⟩
  have : Finite (Σ m, Language.arithmetic.Functions m) :=
    Finite.of_injective (β := Language.arithmetic.Symbols) Sum.inl Sum.inl_injective
  have : Finite (Σ m, Language.arithmetic.Relations m) :=
    Finite.of_injective (β := Language.arithmetic.Symbols) Sum.inr Sum.inr_injective
  -- The image of the graph of a binary operation, as a set of triples in two forms.
  have hop {op : ℕ → ℕ → ℕ} (hop : (univ : Set M).Definable L
      {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)}) :
      (univ : Set M).Definable L {v : Fin 2 ⊕ Fin 1 → M |
        ∃ a : Fin 2 → ℕ, v = Sum.elim (e ∘ a) fun _ => e (op (a 0) (a 1))} := by
    convert hop.preimage_comp (![.inl 0, .inl 1, .inr 0] : Fin 3 → Fin 2 ⊕ Fin 1) using 1
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a 0, a 1, rfl, rfl, rfl⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      refine ⟨![a, b], funext ?_⟩
      rintro (i | i)
      · fin_cases i
        · exact ha
        · exact hb
      · fin_cases i
        exact hab
  -- The value of a constant.
  have hconst (b : M) : (univ : Set M).Definable L
      {v : Fin 0 ⊕ Fin 1 → M | ∃ a : Fin 0 → ℕ, v = Sum.elim (e ∘ a) fun _ => b} := by
    convert definableMap_iff_definable.1 (DefinableMap.eq (L := L) (X := Fin 0 ⊕ Fin 1 → M)
      (.apply (.inr 0)) (.const b)) using 1
    ext v
    refine ⟨fun ⟨a, ha⟩ => congrFun ha (.inr 0), fun hv => ⟨Fin.elim0, funext ?_⟩⟩
    rintro (i | i)
    · exact i.elim0
    · fin_cases i
      exact hv
  refine isUndecidable_completeTheory_of_definable hQ Arithmetic.robinsonQ_finite
    Nat.models_robinsonQ he ?_ (fun f => ?_) fun r => ?_
  · have h₁ : {v : Fin 1 → M | ∃ a, v = fun _ => e a} = {v | v 0 ∈ range e} := by
      ext v
      exact ⟨fun ⟨a, ha⟩ => ⟨a, (congrFun ha 0).symm⟩, fun ⟨a, ha⟩ => ⟨a, funext fun i => by
        rw [Subsingleton.elim i 0, ← ha]⟩⟩
    exact h₁ ▸ hdom
  · match f with
    | .inl .zero => exact hconst (e 0)
    | .inl .one => exact hconst (e 1)
    | .inl .add => exact hop hadd
    | .inl .mul => exact hop hmul
  · match r with
    | .inr .le =>
      have hle : L.DefinableMap M fun v : Fin 2 → M => ∃ z, ∃ a b : ℕ,
          z = e a ∧ v 0 = e b ∧ v 1 = e (a + b) :=
        .exists_elem ((definableMap_iff_definable.2 hadd).comp
          (g := fun x : (Fin 2 → M) × M => ![x.2, x.1 0, x.1 1]) (by fun_prop))
      convert definableMap_iff_definable.1 hle using 1
      ext v
      constructor
      · rintro ⟨a, rfl, ha : a 0 ≤ a 1⟩
        exact ⟨_, a 1 - a 0, a 0, rfl, rfl, congrArg e (Nat.sub_add_cancel ha).symm⟩
      · rintro ⟨_, a, b, -, hb, hab⟩
        refine ⟨![b, a + b], funext fun i => ?_, Nat.le_add_left b a⟩
        fin_cases i
        · exact hb
        · exact hab

end Undecidable

/-! ### The theorem on arithmetic -/

section Main

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinesRing L K]

/-- Let `K` be a field with additional structure that is not locally finite. If some uniformly
definable family of finite subsets of `K` is cofinal, then a structure that is isomorphic to
`(ℕ, +, ·)` is definable in `K`. -/
theorem definesNat (hK : ¬IsLocallyFinite K) (h : HasCofinalFamily L K) : DefinesNat L K := by
  have h' := isUniformlyDefinable_finite hK h
  rcases charZero_or_exists_transcendental hK with _ | ⟨θ, hθ⟩
  · exact definesNat_of_charZero h'
  · exact definesNat_of_transcendental hθ h'

/-- **Cofinal families of finite sets, and arithmetic.** Let `K` be a field that is not locally
finite: some finite subset of `K` generates an infinite subfield. Let `K` have additional structure,
that is, `K` is a structure for a language `L` in which the field operations are definable with
parameters. Suppose that some uniformly definable family of finite subsets of `K` is cofinal: every
finite subset of `K` is contained in a member of the family. Then

1. the family of all finite subsets of `K` is uniformly definable;
2. if `K` has characteristic zero, then the set of natural numbers is definable in `K`, and if `θ`
   is an element of `K` that is transcendental over the prime field `⊥`, then the set of all powers
   `θ ^ n` is definable in `K`;
3. a structure that is isomorphic to `(ℕ, +, ·)` is definable in `K`.

The theory of `K` is undecidable, too; see `P0095.isUndecidable_completeTheory`. -/
theorem arithmetic_of_hasCofinalFamily (hK : ¬IsLocallyFinite K) (h : HasCofinalFamily L K) :
    IsUniformlyDefinable L {S : Set K | S.Finite} ∧
      ((CharZero K → (univ : Set K).Definable₁ L (range (Nat.cast : ℕ → K))) ∧
        ∀ θ : K, Transcendental (⊥ : Subfield K) θ →
          (univ : Set K).Definable₁ L (range fun n : ℕ => θ ^ n)) ∧
      DefinesNat L K := by
  have h' := isUniformlyDefinable_finite hK h
  exact ⟨h', ⟨fun _ => definable_range_natCast h',
    fun θ hθ => definable_range_pow h' (injective_pow_of_transcendental hθ)⟩, definesNat hK h⟩

/-- **Undecidability.** Let `K` be a field with additional structure that is not locally finite, and
suppose that some uniformly definable family of finite subsets of `K` is cofinal. Then the theory of
`K` is undecidable: there is no algorithm that decides which sentences of the language `L` are true
in `K`. Here the symbols of `L` are numbered in a computable way. Every finite language has such a
numbering (`FirstOrder.Language.ComputableLanguage.ofFinite`). If `K` is a structure for a larger
language, then the theorem can be applied to every finite part `L` of this language in which the
field operations and the given family are definable. -/
theorem isUndecidable_completeTheory {L : Language.{0, 0}} [ComputableLanguage L] [L.Structure K]
    [DefinesRing L K] (hK : ¬IsLocallyFinite K) (h : HasCofinalFamily L K) :
    (L.completeTheory K).IsUndecidable :=
  (definesNat hK h).isUndecidable_completeTheory

end Main

end P0095
