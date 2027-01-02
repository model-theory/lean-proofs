module

public import Formalized.P0025.Transfer
public import Mathlib.Computability.RE
public import Mathlib.Computability.RecursiveIn
import Formalized.P0025.Code
import Formalized.P0025.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic
import PaperLib.ModelTheory.Arithmetic.GalaxyOrder
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RecursiveIn

/-!
# P0025: the operations of a nonstandard model compute every recursively enumerable set

Let `M` be a nonstandard model of the theory `∀E₁(ℕ)` whose elements are coded by natural numbers,
and let `A` be a recursively enumerable set of natural numbers. We show that `A` is computable from
the addition of `M` (`P0025.computableIn_indicator_of_add`), and also from the multiplication of `M`
(`P0025.computableIn_indicator_of_mul`).

* The model `M` has an element `x` that is larger than all standard numbers. The relation `Θ` of
  `P0025.exists_code_of_rePred` is bounded Diophantine, and so the true statements about it that we
  need are sentences in `∀E₁(ℕ)`. They hold in `M`, and we obtain a code `c` for `x` in `M`. For
  every standard number `p`, there are a `q` in `M` and a standard number `r < 2 ^ (p + 1)` with
  `c = 2 ^ (p + 1) * q + r`, and the binary digit of every such number `r` with the index `p` tells
  whether `p ∈ A` (`P0025.exists_code_add`).
* For the multiplication, we use the number `d = 2 ^ c` in place of `c`. It is available in `M` by
  `P0025.exists_exp`. There are a `u` in `M` and a number `r` as above with
  `d = u ^ 2 ^ (p + 1) * 2 ^ r` (`P0025.exists_code_mul`).
* If the addition of `M` is given, then `2 ^ (p + 1) * q + r` can be computed by repeated addition.
  So we can search for `q` and `r` and read off the digit of `r`. The multiplication is treated in
  the same way (`P0025.computableIn_indicator_of_search`).

Both existence statements follow from a general lemma, `P0025.exists_code_model`, which transfers
such codes from `ℕ` to `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

/-! ### Quantifier-free formulas -/

/-- The formula `t₁ ≤ t₂`. -/
def leFormula {α : Type} (t₁ t₂ : Language.arithmetic.Term α) : Language.arithmetic.Formula α :=
  Term.le (t₁.relabel Sum.inl) (t₂.relabel Sum.inl)

/-- The meaning of the formula `t₁ ≤ t₂`. -/
theorem realize_leFormula {N : Type*} [LE N] [Language.arithmetic.Structure N]
    [Language.arithmetic.OrderedStructure N] {α : Type} (t₁ t₂ : Language.arithmetic.Term α)
    (v : α → N) : (leFormula t₁ t₂).Realize v ↔ t₁.realize v ≤ t₂.realize v := by
  rw [leFormula, Formula.Realize, Term.realize_le, Term.realize_relabel, Term.realize_relabel,
    Sum.elim_comp_inl]

/-- The formula `t₁ ≤ t₂` is quantifier-free. -/
theorem isQF_leFormula {α : Type} (t₁ t₂ : Language.arithmetic.Term α) :
    BoundedFormula.IsQF (leFormula t₁ t₂) := .of_isAtomic (.rel _ _)

/-- The formula `t₁ = t₂` is quantifier-free. -/
theorem isQF_equal {α : Type} (t₁ t₂ : Language.arithmetic.Term α) :
    BoundedFormula.IsQF (t₁.equal t₂) := .of_isAtomic (.equal _ _)

section Terms

/-- The term `2 ^ (p + 1) * q + r` with the variables `q` and `r`. -/
def addTerm (p : ℕ) : Language.arithmetic.Term (Fin 2) :=
  ((2 ^ (p + 1) : ℕ) : Language.arithmetic.Term (Fin 2)) * .var 0 + .var 1

/-- The term `u ^ 2 ^ (p + 1) * v` with the variables `u` and `v`. -/
def mulTerm (p : ℕ) : Language.arithmetic.Term (Fin 2) := .var 0 ^ 2 ^ (p + 1) * .var 1

variable {M : Type*} [CommSemiring M] [LE M] [Arithmetic.CompatibleArithmetic M]

/-- The value of the term `P0025.addTerm p`. -/
theorem realize_addTerm (p : ℕ) (q r : M) :
    (addTerm p).realize ![q, r] = 2 ^ (p + 1) * q + r := by
  rw [addTerm, Arithmetic.realize_add, Arithmetic.realize_mul, Arithmetic.realize_natCast,
    Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- The value of the term `P0025.mulTerm p`. -/
theorem realize_mulTerm (p : ℕ) (u v : M) :
    (mulTerm p).realize ![u, v] = u ^ 2 ^ (p + 1) * v := by
  rw [mulTerm, Arithmetic.realize_mul, Arithmetic.realize_pow]
  rfl

end Terms

/-! ### Codes in a nonstandard model -/

section Model

variable {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M] [Arithmetic.CompatibleArithmetic M]

/-- **The transfer of codes.** Let `Φ` be a bounded Diophantine relation such that `Φ x c` implies
`c ≤ x`, and such that every large number `x` has a number `c` with `Φ x c`. Let `x` be an element
of the model `M` that is larger than all standard numbers. Then `M` has an element `c` with the
following property. Let `T(q, r)` be a term, `B` a number and `D` a property of natural numbers.
Suppose that for all large `x` and all `c` with `Φ x c` in `ℕ`
* there are `q ≤ c` and `r < B` with `c = T(q, r)`;
* `D r` holds for all `q` and `r < B` with `c = T(q, r)`.

Then there are a `q` in `M` and a standard number `r < B` with `c = T(q, r)`, and `D r` holds for
all such `q` and `r`. -/
theorem exists_code_model (hM : M ⊨ trueForallE₁) {Φ : ℕ → ℕ → Prop}
    (hΦ : BDioph {v : Fin 2 → ℕ | Φ (v 0) (v 1)}) {X₀ : ℕ} (hle : ∀ x c, Φ x c → c ≤ x)
    (hex : ∀ x, X₀ ≤ x → ∃ c, Φ x c) {x : M} (hx : ∀ n : ℕ, (n : M) ≤ x) :
    ∃ c : M, ∀ (T : Language.arithmetic.Term (Fin 2)) (B g : ℕ) (D : ℕ → Prop),
      (∀ x c, g ≤ x → Φ x c → ∃ q r, q ≤ c ∧ r < B ∧ c = T.realize ![q, r]) →
      (∀ x c q r, g ≤ x → Φ x c → r < B → c = T.realize ![q, r] → D r) →
      (∃ (q : M) (r : ℕ), r < B ∧ c = T.realize ![q, (r : M)]) ∧
        ∀ (q : M) (r : ℕ), r < B → c = T.realize ![q, (r : M)] → D r := by
  obtain ⟨β, _, p, N, d, h₁, h₂⟩ := hΦ
  obtain ⟨s, t, hst⟩ := exists_terms p
  have hp : ∀ v : Fin 2 ⊕ β → ℕ, p v = 0 ↔ s.realize v = t.realize v := fun v => by
    rw [hst, sub_eq_zero, Int.natCast_inj]
  -- a solution of the equation `s = t` in the model whose first component is `x`
  obtain ⟨a, hax, ha⟩ : ∃ a : Fin 2 ⊕ β → M, a (.inl 0) = x ∧ s.realize a = t.realize a := by
    have hN : ∀ v : Unit → ℕ, ∃ u : Fin 2 ⊕ β → ℕ,
        (∀ k, u k ≤ (.var () + ((N : ℕ) : Language.arithmetic.Term Unit) *
          (1 + (.var () + .var ())) ^ d : Language.arithmetic.Term Unit).realize v) ∧
        ((leFormula ((X₀ : ℕ) : Language.arithmetic.Term _) (.var (.inl ()))).imp
          ((Term.equal (.var (.inr (.inl 0))) (.var (.inl ()))) ⊓
            (s.relabel .inr).equal (t.relabel .inr))).Realize (Sum.elim v u) := by
      intro v
      by_cases hv : X₀ ≤ v ()
      · obtain ⟨c, hc⟩ := hex _ hv
        obtain ⟨w, hw, hpw⟩ := h₂ ![v (), c] hc
        have hcv := hle _ _ hc
        refine ⟨Sum.elim ![v (), c] w, ?_, ?_⟩
        · have hb : ∀ j, w j ≤ N * (1 + (v () + v ())) ^ d := fun j => by
            refine (hw j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ d))
            simpa [Fin.sum_univ_two] using hcv
          rintro (j | j)
          · fin_cases j
            · simp
            · simpa using hcv.trans (Nat.le_add_right _ _)
          · simpa using (hb j).trans (Nat.le_add_left _ _)
        · rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
            Formula.realize_equal, Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inr]
          exact fun _ => ⟨rfl, (hp _).1 hpw⟩
      · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
        rw [Formula.realize_imp, realize_leFormula, Arithmetic.realize_natCast]
        exact fun h => absurd h hv
    obtain ⟨u, -, hu⟩ := transfer hM
      ((isQF_leFormula _ _).imp ((isQF_equal _ _).inf (isQF_equal _ _))) _ hN fun _ => x
    rw [Formula.realize_imp, realize_leFormula, Formula.realize_inf, Formula.realize_equal,
      Formula.realize_equal, Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inr,
      Arithmetic.realize_natCast] at hu
    exact ⟨u, hu (hx X₀)⟩
  -- the relation `Φ` for the solutions in `ℕ`
  have hsol : ∀ v : Fin 2 ⊕ β → ℕ, s.realize v = t.realize v → Φ (v (.inl 0)) (v (.inl 1)) :=
    fun v hv => h₁ (v ∘ .inl) (v ∘ .inr) (by rw [Sum.elim_comp_inl_inr]; exact (hp v).2 hv)
  refine ⟨a (.inl 1), fun T B g D h₃ h₄ => ⟨?_, fun q r hr hc => ?_⟩⟩
  · -- existence of the quotient and of the remainder
    have hN : ∀ v : Fin 2 ⊕ β → ℕ, ∃ u : Fin 2 → ℕ,
        (∀ k, u k ≤ (.var (.inl 1) + ((B : ℕ) : Language.arithmetic.Term (Fin 2 ⊕ β)) :
          Language.arithmetic.Term (Fin 2 ⊕ β)).realize v) ∧
        ((leFormula ((g : ℕ) : Language.arithmetic.Term _) (.var (.inl (.inl 0)))).imp
          (((s.relabel .inl).equal (t.relabel .inl)).imp
            (leFormula (.var (.inr 1) + 1) ((B : ℕ) : Language.arithmetic.Term _) ⊓
              Term.equal (.var (.inl (.inl 1))) (T.relabel .inr)))).Realize (Sum.elim v u) := by
      intro v
      simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_leFormula,
        Term.realize_relabel, Sum.elim_comp_inr, Sum.elim_comp_inl, Arithmetic.realize_natCast,
        Arithmetic.realize_add, Arithmetic.realize_one, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, Nat.cast_id]
      by_cases hv : g ≤ v (.inl 0) ∧ s.realize v = t.realize v
      · obtain ⟨q, r, hq, hr, hT⟩ := h₃ _ _ hv.1 (hsol v hv.2)
        refine ⟨![q, r], fun k => ?_, fun _ _ => ⟨hr, hT⟩⟩
        fin_cases k
        · exact hq.trans (Nat.le_add_right _ _)
        · exact hr.le.trans (Nat.le_add_left _ _)
      · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun h h' => absurd ⟨h, h'⟩ hv⟩
    obtain ⟨u, -, hu⟩ := transfer hM ((isQF_leFormula _ _).imp ((isQF_equal _ _).imp
      ((isQF_leFormula _ _).inf (isQF_equal _ _)))) _ hN a
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_leFormula,
      Term.realize_relabel, Sum.elim_comp_inr, Sum.elim_comp_inl, Arithmetic.realize_natCast,
      Arithmetic.realize_add, Arithmetic.realize_one, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr] at hu
    obtain ⟨huB, huT⟩ := hu (hax ▸ hx g) ha
    have huB' : u 1 < (B : M) := Order.add_one_le_iff.1 huB
    obtain ⟨r, hr⟩ := Arithmetic.mem_range_natCast_of_le_natCast huB'.le
    refine ⟨u 0, r, Nat.cast_lt.1 (hr.trans_lt huB'), huT.trans (congrArg (T.realize ·) ?_)⟩
    rw [hr]
    exact funext fun k => by fin_cases k <;> rfl
  · -- the digit is correct for every quotient and remainder
    by_contra hD
    have hN : ∀ v : (Fin 2 ⊕ β) ⊕ Fin 2 → ℕ, ∃ u : Empty → ℕ,
        (∀ k, u k ≤ (0 : Language.arithmetic.Term ((Fin 2 ⊕ β) ⊕ Fin 2)).realize v) ∧
        ((leFormula ((g : ℕ) : Language.arithmetic.Term _) (.var (.inl (.inl (.inl 0))))).imp
          (((s.relabel (.inl ∘ .inl)).equal (t.relabel (.inl ∘ .inl))).imp
            ((Term.equal (.var (.inl (.inr 1))) ((r : ℕ) : Language.arithmetic.Term _)).imp
              ((Term.equal (.var (.inl (.inl (.inl 1)))) (T.relabel (.inl ∘ .inr))).imp
                ⊥)))).Realize (Sum.elim v u) := by
      intro v
      refine ⟨nofun, nofun, ?_⟩
      simp only [Formula.realize_imp, Formula.realize_equal, realize_leFormula, Formula.realize_bot,
        Term.realize_relabel, ← Function.comp_assoc, Sum.elim_comp_inl, Arithmetic.realize_natCast,
        Term.realize_var, Sum.elim_inl, Nat.cast_id]
      intro hg hst hvr hvc
      refine hD (h₄ _ _ (v (.inr 0)) r hg (hsol (v ∘ .inl) hst) hr
        (hvc.trans (congrArg (T.realize ·) ?_)))
      exact funext fun k => by
        fin_cases k
        · rfl
        · exact hvr
    obtain ⟨u, -, hu⟩ := transfer hM ((isQF_leFormula _ _).imp ((isQF_equal _ _).imp
      ((isQF_equal _ _).imp ((isQF_equal _ _).imp .falsum)))) _ hN (Sum.elim a ![q, (r : M)])
    simp only [Formula.realize_imp, Formula.realize_equal, realize_leFormula, Term.realize_relabel,
      ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr, Arithmetic.realize_natCast,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr] at hu
    exact hu (hax ▸ hx g) ha rfl hc

/-- **Codes for the addition.** In a nonstandard model `M` every recursively enumerable set `A` has
a code `c`. For every standard number `p` there are a `q` in `M` and a standard number
`r < 2 ^ (p + 1)` with `c = 2 ^ (p + 1) * q + r`, and the binary digit of every such number `r` with
the index `p` tells whether `p ∈ A`. -/
theorem exists_code_add (hM : M ⊨ trueForallE₁) {x : M} (hx : ∀ n : ℕ, (n : M) ≤ x) {A : Set ℕ}
    (hA : REPred (· ∈ A)) : ∃ c : M, ∀ p : ℕ,
      (∃ (q : M) (r : ℕ), r < 2 ^ (p + 1) ∧ c = 2 ^ (p + 1) * q + r) ∧
      ∀ (q : M) (r : ℕ), r < 2 ^ (p + 1) → c = 2 ^ (p + 1) * q + r →
        (r.testBit p = true ↔ p ∈ A) := by
  obtain ⟨Θ, X₀, hΘ, hle, hex, hdig⟩ := exists_code_of_rePred hA 0
  obtain ⟨c, hc⟩ := exists_code_model hM hΘ (fun x c h => hle x c h) hex hx
  refine ⟨c, fun p => ?_⟩
  obtain ⟨g, hg⟩ := hdig p
  have h := hc (addTerm p) (2 ^ (p + 1)) g (fun r => r.testBit p = true ↔ p ∈ A) ?_ ?_
  · simpa only [realize_addTerm] using h
  · intro x c _ _
    refine ⟨c / 2 ^ (p + 1), c % 2 ^ (p + 1), Nat.div_le_self _ _,
      Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    rw [realize_addTerm, Nat.div_add_mod]
  · intro x c q r hgx hxc hr hcq
    rw [realize_addTerm] at hcq
    rw [← hg x c hgx hxc, hcq, Nat.testBit_two_pow_mul_add _ hr, ite_eq_left (Nat.lt_succ_self p)]

/-- **Codes for the multiplication.** In a nonstandard model `M` every recursively enumerable set
`A` has a code `d`, namely the number `2 ^ c` for a code `c` as in `P0025.exists_code_add`. For
every standard number `p` there are a `u` in `M` and a standard number `r < 2 ^ (p + 1)` with
`d = u ^ 2 ^ (p + 1) * 2 ^ r`, and the binary digit of every such number `r` with the index `p`
tells whether `p ∈ A`. -/
theorem exists_code_mul (hM : M ⊨ trueForallE₁) {x : M} (hx : ∀ n : ℕ, (n : M) ≤ x) {A : Set ℕ}
    (hA : REPred (· ∈ A)) : ∃ d : M, ∀ p : ℕ,
      (∃ (u : M) (r : ℕ), r < 2 ^ (p + 1) ∧ d = u ^ 2 ^ (p + 1) * 2 ^ r) ∧
      ∀ (u : M) (r : ℕ), r < 2 ^ (p + 1) → d = u ^ 2 ^ (p + 1) * 2 ^ r →
        (r.testBit p = true ↔ p ∈ A) := by
  obtain ⟨E, s, hE, hE₁, hE₂⟩ := exists_exp
  obtain ⟨Θ, X₀, hΘ, hle, hex, hdig⟩ := exists_code_of_rePred hA (s + 2)
  -- the relation `d = 2 ^ c` for a code `c`
  have hΦ : BDioph {v : Fin 2 → ℕ | ∃ w : Fin 2 → ℕ,
      Θ (v 0) (w 0) ∧ w 1 = 2 ∧ E (v 0) (w 1) (w 0) (v 1)} := by
    refine BDioph.exists (R := fun (v w : Fin 2 → ℕ) =>
      Θ (v 0) (w 0) ∧ w 1 = 2 ∧ E (v 0) (w 1) (w 0) (v 1)) ?_ 2 1 fun v w hw => ⟨w, fun j => ?_, hw⟩
    · have h₁ := hΘ.reindex (γ := Fin 2 ⊕ Fin 2) ![.inl 0, .inr 0]
      have h₂ := hE.reindex (γ := Fin 2 ⊕ Fin 2) ![.inl 0, .inr 1, .inr 0, .inl 1]
      exact h₁.and (BDioph.and (by bdioph) h₂)
    · have h₁ := le_polyBound v 0
      have h₂ : polyBound 1 1 v ≤ polyBound 2 1 v := polyBound_mono (by omega) le_rfl v
      have h₃ : 2 ≤ polyBound 2 1 v := by
        rw [polyBound, pow_one]
        omega
      have h₄ : w 0 ≤ v 0 := (Nat.le_add_right _ _).trans ((le_tower _ _).trans (hle _ _ hw.1))
      have h₅ := hw.2.1
      fin_cases j
      · exact (h₄.trans h₁).trans h₂
      · exact h₅.trans_le h₃
  have hΦ' : BDioph {v : Fin 2 → ℕ | ∃ c, Θ (v 0) c ∧ E (v 0) 2 c (v 1)} :=
    hΦ.congr fun v => ⟨fun ⟨w, h₁, h₂, h₃⟩ => ⟨w 0, h₁, by rwa [h₂] at h₃⟩,
      fun ⟨c, h₁, h₂⟩ => ⟨![c, 2], h₁, rfl, h₂⟩⟩
  have hex' : ∀ x, X₀ ≤ x → ∃ d c, Θ x c ∧ E x 2 c d := fun x hx => by
    obtain ⟨c, hc⟩ := hex x hx
    refine ⟨2 ^ c, c, hc, hE₂ x 2 c le_rfl (le_trans ?_ (hle x c hc))⟩
    exact (tower_le_tower (Nat.le_add_right s 2) _).trans (tower_mono (by omega))
  obtain ⟨d, hd⟩ := exists_code_model (Φ := fun x d => ∃ c, Θ x c ∧ E x 2 c d) hM hΦ'
    (fun x d ⟨c, _, h⟩ => (hE₁ x 2 c d h).2) hex' hx
  refine ⟨d, fun p => ?_⟩
  obtain ⟨g, hg⟩ := hdig p
  have hP : 2 ^ (p + 1) ≠ 0 := (Nat.two_pow_pos _).ne'
  have h := hd (mulTerm p) (2 ^ 2 ^ (p + 1)) g
    (fun v => ∃ r < 2 ^ (p + 1), v = 2 ^ r ∧ (r.testBit p = true ↔ p ∈ A)) ?_ ?_
  · -- the quotients and remainders in the model
    simp only [realize_mulTerm] at h
    obtain ⟨⟨u, v, hv, huv⟩, h'⟩ := h
    refine ⟨?_, fun u r hr hur => ?_⟩
    · obtain ⟨r, hr, rfl, -⟩ := h' u v hv huv
      exact ⟨u, r, hr, by rwa [Nat.cast_pow, Nat.cast_ofNat] at huv⟩
    · obtain ⟨r', -, hrr', hdr⟩ := h' u (2 ^ r) (Nat.pow_lt_pow_right (by omega) hr)
        (by rwa [Nat.cast_pow, Nat.cast_ofNat])
      rwa [Nat.pow_right_injective le_rfl hrr']
  · -- existence in `ℕ`
    rintro x _ - ⟨c, -, hc⟩
    obtain ⟨rfl, -⟩ := hE₁ _ _ _ _ hc
    refine ⟨2 ^ (c / 2 ^ (p + 1)), 2 ^ (c % 2 ^ (p + 1)),
      Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _),
      Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _)), ?_⟩
    rw [realize_mulTerm, ← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]
  · -- the digits in `ℕ`
    rintro x _ u v hgx ⟨c, hxc, hc⟩ hv huv
    obtain ⟨rfl, -⟩ := hE₁ _ _ _ _ hc
    rw [realize_mulTerm] at huv
    obtain ⟨r, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ huv.symm)
    obtain ⟨q, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
      ((dvd_pow_self u hP).trans (Dvd.intro _ huv.symm))
    have hr : r < 2 ^ (p + 1) := (Nat.pow_lt_pow_iff_right (by omega)).1 hv
    refine ⟨r, hr, rfl, ?_⟩
    rw [← pow_mul, ← pow_add] at huv
    have hcq : c = 2 ^ (p + 1) * q + r := by
      rw [Nat.pow_right_injective le_rfl huv, mul_comm]
    rw [← hg x c hgx hxc, hcq, Nat.testBit_two_pow_mul_add _ hr, ite_eq_left (Nat.lt_succ_self p)]

end Model

/-! ### The search for a digit -/

section Search

variable {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}

/-- If the functions `f`, `g` and `F` are computable with the oracles `O`, then so is the function
that maps `a` to the result of `f a` applications of `F` to `g a`. -/
theorem computableIn_iterate {β : Type*} [Primcodable β] {f : α → ℕ} {g : α → β} {F : β → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g) (hF : ComputableIn O F) :
    ComputableIn O fun a => F^[f a] (g a) := by
  have h := ComputableIn.nat_rec (h := fun _ s => F s.2) hf hg
    (hF.comp (Primrec.snd.comp Primrec.snd).computableIn)
  have e : ∀ (n : ℕ) (y : β),
      Nat.rec (motive := fun _ => β) y (fun _ z => F z) n = F^[n] y := fun n y => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]
  simpa only [e] using h

/-- Suppose that for every `p` there are `q` and `r < 2 ^ (p + 1)` with `c = F (p, q, r)`, and that
the binary digit of every such number `r` with the index `p` tells whether `p ∈ A`. Then `A` can be
computed with all oracles that compute the function `F`. -/
theorem computableIn_indicator_of_search {A : Set ℕ} {c : α} {F : ℕ × α × ℕ → α}
    (hF : ComputableIn O F) (h : ∀ p : ℕ, (∃ (q : α) (r : ℕ), r < 2 ^ (p + 1) ∧ c = F (p, q, r)) ∧
      ∀ (q : α) (r : ℕ), r < 2 ^ (p + 1) → c = F (p, q, r) → (r.testBit p = true ↔ p ∈ A)) :
    ComputableIn O (A.indicator 1 : ℕ → ℕ) := by
  classical
  obtain ⟨d, hd, hde⟩ : ∃ d : ℕ → α × ℕ, Primrec d ∧ ∀ a, d (Encodable.encode a) = a :=
    ⟨fun n => (Encodable.decode n).getD (c, 0),
      Primrec.option_getD.comp Primrec.decode (Primrec.const _), fun a => by simp⟩
  let P : ℕ → ℕ → Bool := fun p n => decide ((d n).2 < 2 ^ (p + 1)) && (c == F (p, d n))
  have hPiff : ∀ p n, P p n = true ↔ (d n).2 < 2 ^ (p + 1) ∧ c = F (p, d n) := fun p n => by
    simp only [P, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hP : ComputableIn₂ O P := by
    have h₁ : Primrec fun a : (ℕ × ℕ) × α => decide ((d a.1.2).2 < 2 ^ (a.1.1 + 1)) :=
      (Primrec.nat_lt.comp (Primrec.snd.comp (hd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_pow.comp (Primrec.const 2)
          (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))).decide
    have h₂ : Primrec fun a : (ℕ × ℕ) × α => c == a.2 :=
      Primrec.beq.comp (Primrec.const c) Primrec.snd
    have h₃ : ComputableIn O fun a : ℕ × ℕ => F (a.1, d a.2) :=
      hF.comp (Primrec.fst.pair (hd.comp Primrec.snd)).computableIn
    exact (Primrec.and.comp h₁ h₂).computableIn.comp (ComputableIn.pair Primrec.id.computableIn h₃)
  have hex : ∀ p, ∃ n, P p n = true := fun p => by
    obtain ⟨⟨q, r, hr, hc⟩, -⟩ := h p
    exact ⟨Encodable.encode (q, r), (hPiff _ _).2 (by rw [hde]; exact ⟨hr, hc⟩)⟩
  have h₁ : ComputableIn O fun p => Nat.find (hex p) :=
    ComputableIn.find (P := fun p n => P p n = true) (by simpa only [Bool.decide_eq_true] using hP)
      hex
  have h₂ : Primrec fun a : ℕ × ℕ => bif (d a.2).2.testBit a.1 then 1 else 0 :=
    Primrec.cond (Primrec.nat_testBit.comp (Primrec.snd.comp (hd.comp Primrec.snd)) Primrec.fst)
      (Primrec.const 1) (Primrec.const 0)
  have h₃ := h₂.computableIn.comp (ComputableIn.pair Primrec.id.computableIn h₁)
  refine RecursiveIn.of_eq h₃ fun p => congrArg Part.some ?_
  obtain ⟨h₄, h₅⟩ := (hPiff p _).1 (Nat.find_spec (hex p))
  have h₆ := (h p).2 _ _ h₄ h₅
  by_cases hp : p ∈ A
  · simp [hp, h₆.2 hp]
  · simp [hp, mt h₆.1 hp]

end Search

/-! ### The operations of a nonstandard model compute every recursively enumerable set -/

section Compute

variable {M : Type*} [CommSemiring M] [Primcodable M] {O : Set (ℕ →. ℕ)}

/-- The function `2 ^ (p + 1) * q + r` can be computed by repeated addition. -/
theorem computableIn_add_search (h : ComputableIn₂ O fun x y : M => x + y) :
    ComputableIn O fun a : ℕ × M × ℕ => 2 ^ (a.1 + 1) * a.2.1 + (a.2.2 : M) := by
  have h₁ : ComputableIn O fun y : M => y + y :=
    h.comp (Primrec.id.pair Primrec.id).computableIn
  have h₂ : ComputableIn O fun y : M => y + 1 :=
    h.comp (Primrec.id.pair (Primrec.const 1)).computableIn
  have h₃ := computableIn_iterate (Primrec.snd.comp Primrec.snd).computableIn
    (computableIn_iterate (α := ℕ × M × ℕ) (Primrec.succ.comp Primrec.fst).computableIn
      (Primrec.fst.comp Primrec.snd).computableIn h₁) h₂
  have e₁ : ∀ (n : ℕ) (y : M), (fun y : M => y + y)^[n] y = 2 ^ n * y := fun n y => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_two, add_mul]
  have e₂ : ∀ (n : ℕ) (y : M), (fun y : M => y + 1)^[n] y = y + n := fun n y => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_assoc]
  simpa only [e₁, e₂] using h₃

/-- The function `u ^ 2 ^ (p + 1) * 2 ^ r` can be computed by repeated multiplication. -/
theorem computableIn_mul_search (h : ComputableIn₂ O fun x y : M => x * y) :
    ComputableIn O fun a : ℕ × M × ℕ => a.2.1 ^ 2 ^ (a.1 + 1) * (2 : M) ^ a.2.2 := by
  have h₁ : ComputableIn O fun y : M => y * y :=
    h.comp (Primrec.id.pair Primrec.id).computableIn
  have h₂ : ComputableIn O fun y : M => y * 2 :=
    h.comp (Primrec.id.pair (Primrec.const 2)).computableIn
  have h₃ := computableIn_iterate (Primrec.snd.comp Primrec.snd).computableIn
    (computableIn_iterate (α := ℕ × M × ℕ) (Primrec.succ.comp Primrec.fst).computableIn
      (Primrec.fst.comp Primrec.snd).computableIn h₁) h₂
  have e₁ : ∀ (n : ℕ) (y : M), (fun y : M => y * y)^[n] y = y ^ 2 ^ n := fun n y => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul, pow_two]
  have e₂ : ∀ (n : ℕ) (y : M), (fun y : M => y * 2)^[n] y = y * 2 ^ n := fun n y => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_assoc]
  simpa only [e₁, e₂] using h₃

variable [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]
  [Arithmetic.CompatibleArithmetic M]

/-- The addition of `M` computes every recursively enumerable set. Here the operations and the order
of `M` are given as an ordered semiring. -/
theorem computableIn_indicator_of_add_aux (hM : M ⊨ trueForallE₁) {x : M}
    (hx : ∀ n : ℕ, (n : M) ≤ x)
    (h : ComputableIn₂ O fun x y : M => x + y) {A : Set ℕ} (hA : REPred (· ∈ A)) :
    ComputableIn O (A.indicator 1 : ℕ → ℕ) := by
  obtain ⟨c, hc⟩ := exists_code_add hM hx hA
  exact computableIn_indicator_of_search (computableIn_add_search h) hc

/-- The multiplication of `M` computes every recursively enumerable set. Here the operations and the
order of `M` are given as an ordered semiring. -/
theorem computableIn_indicator_of_mul_aux (hM : M ⊨ trueForallE₁) {x : M}
    (hx : ∀ n : ℕ, (n : M) ≤ x)
    (h : ComputableIn₂ O fun x y : M => x * y) {A : Set ℕ} (hA : REPred (· ∈ A)) :
    ComputableIn O (A.indicator 1 : ℕ → ℕ) := by
  obtain ⟨d, hd⟩ := exists_code_mul hM hx hA
  exact computableIn_indicator_of_search (computableIn_mul_search h) hd

end Compute

section Structure

variable {M : Type*} [Language.arithmetic.Structure M]

/-- A nonstandard model of `PA⁻` contains an element that is larger than all standard numbers. -/
theorem exists_forall_natCast_le [M ⊨ Arithmetic.paMinusTheory]
    (hns : IsEmpty (ℕ ≃[Language.arithmetic] M)) :
    let _ := Arithmetic.commSemiringOfPaMinus M
    let _ := Arithmetic.linearOrderOfPaMinus M
    ∃ x : M, ∀ n : ℕ, (n : M) ≤ x := by
  intro _ _
  let _ := Arithmetic.compatibleArithmeticOfPaMinus M
  have := Arithmetic.isStrictOrderedRingOfPaMinus M
  have := Arithmetic.canonicallyOrderedAddOfPaMinus M
  let _ := Arithmetic.succAddOrderOfPaMinus M
  have hsurj := mt (Arithmetic.nonempty_equiv_nat_iff_surjective_standardEmbedding M).2
    (not_nonempty_iff.2 hns)
  simp only [Function.Surjective, not_forall] at hsurj
  obtain ⟨x, hx⟩ := hsurj
  have hx' : x ∉ Set.range (Nat.cast : ℕ → M) := fun ⟨n, hn⟩ =>
    hx ⟨n, (Arithmetic.standardEmbedding_apply n).trans hn⟩
  exact ⟨x, fun n => (Arithmetic.natCast_lt_of_notMem_range hx' n).le⟩

/-- **The addition.** Let `M` be a nonstandard model of the theory `∀E₁(ℕ)` whose elements are coded
by natural numbers. Then every recursively enumerable set can be computed with all oracles that
compute the addition of `M`. -/
theorem computableIn_indicator_of_add [Primcodable M] (hM : M ⊨ trueForallE₁)
    (hns : IsEmpty (ℕ ≃[Language.arithmetic] M)) {O : Set (ℕ →. ℕ)}
    (h : ComputableIn₂ O fun x y : M => funMap Arithmetic.addFunc ![x, y]) {A : Set ℕ}
    (hA : REPred (· ∈ A)) : ComputableIn O (A.indicator 1 : ℕ → ℕ) := by
  have := models_paMinusTheory hM
  let _ := Arithmetic.commSemiringOfPaMinus M
  let _ := Arithmetic.linearOrderOfPaMinus M
  let _ := Arithmetic.compatibleArithmeticOfPaMinus M
  have := Arithmetic.isStrictOrderedRingOfPaMinus M
  have := Arithmetic.canonicallyOrderedAddOfPaMinus M
  let _ := Arithmetic.succAddOrderOfPaMinus M
  obtain ⟨x, hx⟩ := exists_forall_natCast_le hns
  exact computableIn_indicator_of_add_aux hM hx h hA

/-- **The multiplication.** Let `M` be a nonstandard model of the theory `∀E₁(ℕ)` whose elements are
coded by natural numbers. Then every recursively enumerable set can be computed with all oracles
that compute the multiplication of `M`. -/
theorem computableIn_indicator_of_mul [Primcodable M] (hM : M ⊨ trueForallE₁)
    (hns : IsEmpty (ℕ ≃[Language.arithmetic] M)) {O : Set (ℕ →. ℕ)}
    (h : ComputableIn₂ O fun x y : M => funMap Arithmetic.mulFunc ![x, y]) {A : Set ℕ}
    (hA : REPred (· ∈ A)) : ComputableIn O (A.indicator 1 : ℕ → ℕ) := by
  have := models_paMinusTheory hM
  let _ := Arithmetic.commSemiringOfPaMinus M
  let _ := Arithmetic.linearOrderOfPaMinus M
  let _ := Arithmetic.compatibleArithmeticOfPaMinus M
  have := Arithmetic.isStrictOrderedRingOfPaMinus M
  have := Arithmetic.canonicallyOrderedAddOfPaMinus M
  let _ := Arithmetic.succAddOrderOfPaMinus M
  obtain ⟨x, hx⟩ := exists_forall_natCast_le hns
  exact computableIn_indicator_of_mul_aux hM hx h hA

end Structure

end P0025
