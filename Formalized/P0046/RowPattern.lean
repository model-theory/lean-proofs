module

public import Formalized.Common.ResilienceTransfer
import Formalized.Common.IndiscernibleLimits

/-!
# Finite sequences of parameters that divide over each other

Let `T` be an NTP₂ theory. If the formulas `φ(x; b₀), …, φ(x; bᵣ₋₁)` have a common solution and `r`
is large, then one of these formulas does not `k`-divide over the other parameters. The number `r`
depends only on `φ(x; y)` and `k`. The proof uses that NTP₂ theories are resilient.

* `FirstOrder.Language.exists_seq_of_forall_exists_dividesWith`: from finite sequences of all
  lengths that contradict the statement we get an infinite indiscernible sequence, indexed by `ℤ`.
* `FirstOrder.Language.Theory.IsNTP2.exists_forall_not_dividesWith`: **the result**.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] {n m : ℕ}

include κ

/-- Suppose that for every number `r` there are tuples `b₀, …, bᵣ₋₁` such that the formulas
`φ(x; bᵢ)` have a common solution and each of them `k`-divides over the other parameters. Then there
is an indiscernible sequence of tuples `eᵢ`, for `i ∈ ℤ`, such that the formulas `φ(x; eᵢ)` have a
common solution and `φ(x; e₀)` `k`-divides over the entries of all `eᵢ` with `i ≠ 0`. This is true
in every theory. -/
theorem exists_seq_of_forall_exists_dividesWith [Nonempty 𝕄] {φ : L.Formula (Fin n ⊕ Fin m)}
    {k : ℕ} (h : ∀ r : ℕ, ∃ b : Fin r → Fin m → 𝕄,
      (∃ a : Fin n → 𝕄, ∀ i, φ.Realize (Sum.elim a (b i))) ∧
        ∀ i, φ.DividesWith k (b i) (entries b {i}ᶜ)) :
    ∃ e : ℤ → Fin m → 𝕄, L.IsIndiscernibleSeq ∅ e ∧
      (∃ a : Fin n → 𝕄, ∀ i, φ.Realize (Sum.elim a (e i))) ∧
        φ.DividesWith k (e 0) (entries e {0}ᶜ) := by
  classical
  choose b hb hdiv using h
  choose a ha using hb
  -- the given sequences, continued in an arbitrary way, and an indiscernible limit of them
  let x (r j : ℕ) : Fin m → 𝕄 := if h : j < r then b r ⟨j, h⟩ else fun _ => Classical.arbitrary 𝕄
  have hx {r j : ℕ} (h : j < r) : x r j = b r ⟨j, h⟩ := dite_eq_left h
  obtain ⟨e, 𝒱, he, h𝒱, hlim⟩ := exists_isIndiscernibleSeq_realizesLimit (L := L) x ℤ
  refine ⟨e, he, ?_, Formula.dividesWith_of_forall_finite fun C₀ hC₀ hfin => ?_⟩
  · -- the limit of the common solutions
    obtain ⟨c, hc⟩ := hlim.exists_sumElim fun p => a p.2.1
    refine ⟨c, fun i => ?_⟩
    have := (hc.realize_formula_iff (φ.relabel (Sum.elim .inr fun l => .inl (i, l)))).2 (by
      refine Filter.eventually_map.2 ((h𝒱 {i}).mono fun p hp => ?_)
      have hi : p.2.2 i < p.2.1 := hp.2.2 i (hp.1 (Finset.mem_singleton_self i))
      rw [Formula.realize_relabel, Sum.comp_elim]
      have := ha _ ⟨_, hi⟩
      rwa [← hx hi] at this)
    rw [Formula.realize_relabel, Sum.comp_elim] at this
    exact this
  · -- a finite set of parameters is contained in the entries of finitely many tuples
    obtain ⟨t, ht, htfin, hC₀t⟩ := exists_finite_subset_entries hC₀ hfin
    refine (Formula.DividesWith.of_realizesLimit hlim (f := fun l => (0, l))
      (s := {q | q.1 ∈ t}) (Filter.eventually_map.2 ?_)).mono ?_
    · refine (h𝒱 (insert 0 htfin.toFinset)).mono fun p hp => ?_
      have h₀ : (0 : ℤ) ∈ p.1 := hp.1 (Finset.mem_insert_self _ _)
      have := hdiv p.2.1 ⟨_, hp.2.2 0 h₀⟩
      rw [← hx] at this
      refine this.mono ?_
      rintro _ ⟨⟨i, l⟩, hi, rfl⟩
      have hi' : i ∈ p.1 := hp.1 (Finset.mem_insert_of_mem (htfin.mem_toFinset.2 hi))
      exact ⟨⟨_, hp.2.2 i hi'⟩, fun h => ht hi (hp.2.1.injOn hi' h₀ (congrArg Fin.val h)), l,
        (congr_fun (hx _) l).symm⟩
    · intro z hz
      obtain ⟨i, hi, l, rfl⟩ := hC₀t hz
      exact ⟨(i, l), hi, rfl⟩

/-- **Parameters that divide over each other.** Let `𝕄` be a monster model of the NTP₂ theory `T`.
For every formula `φ(x; y)` and every number `k` there is a number `r` with the following property.
If the formulas `φ(x; b₀), …, φ(x; bᵣ₋₁)` have a common solution, then there is an `i` such that
`φ(x; bᵢ)` does not `k`-divide over the entries of the other tuples. -/
theorem Theory.IsNTP2.exists_forall_not_dividesWith (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) :
    ∃ r : ℕ, ∀ b : Fin r → Fin m → 𝕄, (∃ a : Fin n → 𝕄, ∀ i, φ.Realize (Sum.elim a (b i))) →
      ∃ i, ¬ φ.DividesWith k (b i) (entries b {i}ᶜ) := by
  by_contra! h
  obtain ⟨e, he, ⟨a, ha⟩, hdiv⟩ := exists_seq_of_forall_exists_dividesWith (κ := κ) h
  obtain ⟨f, hf, h₀, hk⟩ := hdiv.exists_isIndiscernibleSeq
  obtain ⟨x, hx⟩ := hT.exists_forall_realize_of_entries h₀ he hf (fun s => ⟨a, fun i _ => ha i⟩)
    (Finset.range k)
  exact hk _ (Finset.card_range k) ⟨x, hx⟩

end FirstOrder.Language
