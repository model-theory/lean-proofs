module

public import Formalized.Common.NTP2
public import Formalized.P0103.Defs
import Formalized.Common.ElementarilyEquivalentTuples
import Formalized.Common.Indiscernible
import Formalized.P0103.Compactness
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A criterion for the resilience of all conjunctions of a formula

Let `N` be a structure and `φ(x; y)` a formula. We consider two conditions.

1. *(Helly property)* If any two of finitely many formulas `φ(x; yᵢ)` have a common solution in `N`,
   then all of them have a common solution.
2. *(Pairs)* There are a number `n` and finitely many formulas `μₜ(x; z)` with the following
   property. Let `y₀, …, y_{n-1}` and `y'₀, …, y'_{n-1}` be two sequences of tuples, each without
   repetitions, such that all formulas `φ(x; yᵢ)` and `φ(x; y'ᵢ)` have a common solution. Then for
   some `i` and `t` and for some tuple `z` that consists of tuples `yⱼ` and `y'ⱼ` with `j ≠ i` the
   set `μₜ(N; z)` is not empty and is contained in `φ(N; yᵢ)` and in `φ(N; y'ᵢ)`.

Then all formulas `φ(x; y₁) ∧ … ∧ φ(x; yₜ)` are resilient in the theory of `N`.

* `FirstOrder.Language.isResilientFor_conjCopies`

For the proof let `M` be a model of the theory of `N`. The first condition, for a given number of
formulas, and the second one are expressed by sentences, so they are true in `M`. Let
`aᵢ = (aᵢ¹, …, aᵢᵗ)`, for `i ∈ ℤ`, be an indiscernible sequence in `M` for which the conjunctions
are consistent, and let `(bⱼ)` be a sequence with `b₀ = a₀` that is indiscernible over the other
`aᵢ`. By the first condition it is enough that any two formulas `φ(x; bⱼᵉ)` and `φ(x; bⱼ'ᵉ')` are
consistent. If the sequence `(aᵢᵉ)` is constant, then `bⱼᵉ = a₁ᵉ`, and the claim follows from the
case `j' = 0`. The same argument applies if `(aᵢᵉ')` is constant. Otherwise the second condition for
the sequences `(aᵢᵉ)` and `(aᵢᵉ')` and indiscernibility give a nonempty set that is contained in
`φ(M; a₀ᵉ)` and in `φ(M; a₀ᵉ')` and is defined from tuples `aᵢ` with `i ≠ 0`. Then it is contained
in `φ(M; bⱼᵉ)` and in `φ(M; bⱼᵉ')` for all `j`.
-/

@[expose] public section

universe u v w w'

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α β : Type} [Finite α] {φ : L.Formula (α ⊕ β)}

/-- There is a formula which says that the set defined by `μ(x; z)` is not empty and is contained in
the sets defined by `φ(x; y₀)` and `φ(x; y₁)`. -/
theorem Formula.exists_forall_realize_iff_subset {γ : Type} (φ : L.Formula (α ⊕ β))
    (μ : L.Formula (α ⊕ γ)) : ∃ θ : L.Formula (γ ⊕ (Fin 2 × β)),
      ∀ (M : Type w) [L.Structure M] (z : γ → M) (y : Fin 2 × β → M),
        θ.Realize (Sum.elim z y) ↔ (∃ x : α → M, μ.Realize (Sum.elim x z)) ∧
          ∀ x : α → M, μ.Realize (Sum.elim x z) →
            ∀ s, φ.Realize (Sum.elim x fun l => y (s, l)) := by
  let μ' : L.Formula ((γ ⊕ (Fin 2 × β)) ⊕ α) := μ.relabel (Sum.elim .inr fun p => .inl (.inl p))
  let φ' : L.Formula ((γ ⊕ (Fin 2 × β)) ⊕ α) :=
    (φ.conjCopies (Fin 2)).relabel (Sum.elim .inr fun p => .inl (.inr p))
  refine ⟨μ'.iExs α ⊓ (μ'.imp φ').iAlls α, fun M _ z y => ?_⟩
  have h₁ (x : α → M) : μ'.Realize (Sum.elim (Sum.elim z y) x) ↔ μ.Realize (Sum.elim x z) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    rfl
  have h₂ (x : α → M) : φ'.Realize (Sum.elim (Sum.elim z y) x) ↔
      ∀ s, φ.Realize (Sum.elim x fun l => y (s, l)) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    exact Formula.realize_conjCopies
  rw [Formula.realize_inf, Formula.realize_iExs, Formula.realize_iAlls]
  exact and_congr (exists_congr h₁)
    (forall_congr' fun x => Formula.realize_imp.trans (imp_congr (h₁ x) (h₂ x)))

/-- The formula which says that `φ(x; c i)` and `φ(x; c j)` have a common solution. -/
theorem Formula.realize_commonSolution_pair {K : Type} {M : Type w} [L.Structure M] (c : K × β → M)
    (i j : K) : ((φ.commonSolution (Fin 2)).relabel fun q => (![i, j] q.1, q.2)).Realize c ↔
      ∃ x : α → M, φ.Realize (Sum.elim x fun l => c (i, l)) ∧
        φ.Realize (Sum.elim x fun l => c (j, l)) := by
  refine Formula.realize_relabel.trans (Formula.realize_commonSolution.trans
    (exists_congr fun x => ?_))
  rw [Fin.forall_fin_two]
  rfl

/-- The Helly property passes to elementarily equivalent structures. -/
theorem ElementarilyEquivalent.exists_forall_realize_of_pairs {N : Type w} {M : Type w'}
    [L.Structure N] [L.Structure M] (e : N ≅[L] M) {K : Type} [Finite K]
    (h : ∀ y : K → β → N,
      (∀ i j, ∃ x : α → N, φ.Realize (Sum.elim x (y i)) ∧ φ.Realize (Sum.elim x (y j))) →
        ∃ x : α → N, ∀ i, φ.Realize (Sum.elim x (y i))) [Finite β] (y : K → β → M)
    (hy : ∀ i j, ∃ x : α → M, φ.Realize (Sum.elim x (y i)) ∧ φ.Realize (Sum.elim x (y j))) :
    ∃ x : α → M, ∀ i, φ.Realize (Sum.elim x (y i)) := by
  let ψ : (K × K) ⊕ Unit → L.Formula (K × β) := Sum.elim
    (fun p => (φ.commonSolution (Fin 2)).relabel fun q => (![p.1, p.2] q.1, q.2))
    fun _ => φ.commonSolution K
  obtain ⟨d, hd⟩ := e.exists_forall_realize_iff ψ fun p => y p.1 p.2
  exact Formula.realize_commonSolution.1 ((hd (.inr ())).1 (Formula.realize_commonSolution.2
    (h (fun i l => d (i, l)) fun i j => (Formula.realize_commonSolution_pair d i j).1
      ((hd (.inl (i, j))).2
        ((Formula.realize_commonSolution_pair (fun p => y p.1 p.2) i j).2 (hy i j))))))

/-- **A criterion for resilience.** Let `N` be a structure with the following two properties.

1. If any two of finitely many formulas `φ(x; y)` have a common solution, then all of them have a
   common solution.
2. For any two sequences of `n` different tuples `y 0 i` and `y 1 i` such that all formulas
   `φ(x; y s i)` have a common solution there are an index `i`, a number `t` and indices
   `k s l ≠ i` such that the set defined by `μ t (x; z)`, where `z` consists of the tuples
   `y s (k s l)`, is not empty and is contained in the sets defined by `φ(x; y 0 i)` and
   `φ(x; y 1 i)`.

Then all formulas `φ(x; y₁) ∧ … ∧ φ(x; yₜ)` are resilient in the theory of `N`. -/
theorem isResilientFor_conjCopies [Finite β] {N : Type (max u v)} [L.Structure N] [Nonempty N]
    (helly : ∀ (K : Type) [Finite K] (y : K → β → N),
      (∀ i j, ∃ x : α → N, φ.Realize (Sum.elim x (y i)) ∧ φ.Realize (Sum.elim x (y j))) →
        ∃ x : α → N, ∀ i, φ.Realize (Sum.elim x (y i)))
    {ι κ : Type} [Finite ι] [Finite κ] (μ : ι → L.Formula (α ⊕ ((Fin 2 × κ) × β))) {n : ℕ}
    (h : ∀ y : Fin 2 → Fin n → β → N, (∀ s, Function.Injective (y s)) →
      (∃ x : α → N, ∀ s i, φ.Realize (Sum.elim x (y s i))) →
        ∃ (t : ι) (i : Fin n) (k : Fin 2 → κ → Fin n), (∀ s l, k s l ≠ i) ∧
          (∃ x : α → N, (μ t).Realize (Sum.elim x fun p => y p.1.1 (k p.1.1 p.1.2) p.2)) ∧
            ∀ x : α → N, (μ t).Realize (Sum.elim x fun p => y p.1.1 (k p.1.1 p.1.2) p.2) →
              ∀ s, φ.Realize (Sum.elim x (y s i)))
    (ι' : Type) [Finite ι'] : (L.completeTheory N).IsResilientFor (φ.conjCopies ι') := by
  classical
  intro M _ _ _ a b h₀ ha hb hcons
  have e := (completeTheory.isComplete L N).elementarilyEquivalent N M
  choose θ hθ using fun t => φ.exists_forall_realize_iff_subset (μ t)
  -- the second condition in the structure `M`
  have hM (y : Fin 2 → Fin n → β → M) (hy : ∀ s, Function.Injective (y s))
      (hx : ∃ x : α → M, ∀ s i, φ.Realize (Sum.elim x (y s i))) :
      ∃ (t : ι) (i : Fin n) (k : Fin 2 → κ → Fin n), (∀ s l, k s l ≠ i) ∧
        (θ t).Realize (Sum.elim (fun p => y p.1.1 (k p.1.1 p.1.2) p.2) fun p => y p.1 i p.2) := by
    let K := (Fin 2 × Fin n × Fin n) ⊕ Unit ⊕ (ι × Fin n × (Fin 2 → κ → Fin n))
    let ψ : K → L.Formula ((Fin 2 × Fin n) × β) := Sum.elim
      (fun p => Formula.iInf fun l : β =>
        (Term.var ((p.1, p.2.1), l)).equal (Term.var ((p.1, p.2.2), l)))
      (Sum.elim (fun _ => φ.commonSolution (Fin 2 × Fin n)) fun p => (θ p.1).relabel
        (Sum.elim (fun q => ((q.1.1, p.2.2 q.1.1 q.1.2), q.2)) fun q => ((q.1, p.2.1), q.2)))
    obtain ⟨d, hd⟩ := e.exists_forall_realize_iff ψ fun p => y p.1.1 p.1.2 p.2
    obtain ⟨t, i, k, hk, h'⟩ := h (fun s i l => d ((s, i), l)) (by
      intro s i j hij
      refine hy s (funext ?_)
      have := (hd (.inl (s, i, j))).1 (by
        simp only [ψ, Sum.elim_inl, Formula.realize_iInf, Formula.realize_equal, Term.realize_var]
        exact fun l => congr_fun hij l)
      simpa only [ψ, Sum.elim_inl, Formula.realize_iInf, Formula.realize_equal,
        Term.realize_var] using this) (by
      obtain ⟨x, hx⟩ := Formula.realize_commonSolution.1 ((hd (.inr (.inl ()))).2
        (Formula.realize_commonSolution.2 (hx.imp fun x hx i => hx i.1 i.2)))
      exact ⟨x, fun s i => hx (s, i)⟩)
    refine ⟨t, i, k, hk, ?_⟩
    have := (hd (.inr (.inr (t, i, k)))).1 (Formula.realize_relabel.2 (by
      rw [Sum.comp_elim]
      exact (hθ t N _ _).2 h'))
    replace this := Formula.realize_relabel.1 this
    rwa [Sum.comp_elim] at this
  -- a pair of formulas
  have hpair (e e' : ι') (j j' : ℕ) : ∃ x : α → M, φ.Realize (Sum.elim x fun l => b j (e, l)) ∧
      φ.Realize (Sum.elim x fun l => b j' (e', l)) := by
    -- the case that one of the two sequences is constant
    have hconst (e e' : ι') (he : (fun l => a 0 (e, l)) = fun l => a 1 (e, l)) (j j' : ℕ) :
        ∃ x : α → M, φ.Realize (Sum.elim x fun l => b j (e, l)) ∧
          φ.Realize (Sum.elim x fun l => b j' (e', l)) := by
      have hbj : (fun l => b j (e, l)) = fun l => a 1 (e, l) := by
        funext l
        have := ((hb.sameTypeOver (J := Unit) (e := fun _ => 0) (e' := fun _ => j)
          (by simp)).realize_iff ((Term.var (.inl ((), (e, l)))).equal (Term.var (.inr ())))
            (fun _ : Unit => a 1 (e, l)) fun _ => ⟨1, by simp, (e, l), rfl⟩).1
        simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at this
        exact this (by rw [h₀]; exact congr_fun he l)
      obtain ⟨x, hx⟩ := hcons {0, 1}
      have hx₀ := Formula.realize_conjCopies.1 (hx 0 (by simp)) e'
      have hx₁ := Formula.realize_conjCopies.1 (hx 1 (by simp)) e
      have := ((hb.sameTypeOver (J := Unit) (e := fun _ => 0) (e' := fun _ => j')
        (by simp)).realize_iff ((φ.commonSolution (Fin 2)).relabel fun q : Fin 2 × β =>
          if q.1 = 0 then .inr q.2 else .inl ((), (e', q.2)))
            (fun l => a 1 (e, l)) fun l => ⟨1, by simp, (e, l), rfl⟩).1
      simp only [Formula.realize_relabel, Formula.realize_commonSolution, Function.comp_def,
        Fin.forall_fin_two, show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false, Sum.elim_inl,
        Sum.elim_inr] at this
      rw [hbj]
      exact this ⟨x, hx₁, by rw [h₀]; exact hx₀⟩
    by_cases he : (fun l => a 0 (e, l)) = fun l => a 1 (e, l)
    · exact hconst e e' he j j'
    by_cases he' : (fun l => a 0 (e', l)) = fun l => a 1 (e', l)
    · exact (hconst e' e he' j' j).imp fun x hx => hx.symm
    -- both sequences have no repetitions
    let E : Fin 2 → ι' := ![e, e']
    have hinj (s : Fin 2) : Function.Injective fun (i : Fin n) l => a ((i : ℕ) : ℤ) (E s, l) := by
      have hE : (fun l => a 0 (E s, l)) ≠ fun l => a 1 (E s, l) := by
        fin_cases s
        exacts [he, he']
      have key {i j : ℤ} (hij : i < j) : (fun l => a i (E s, l)) ≠ fun l => a j (E s, l) := by
        intro h'
        have := ((ha.sameTypeOver (J := Fin 2) (e := ![i, j]) (e' := ![0, 1]) (by
          intro k l
          fin_cases k <;> fin_cases l <;> simp [hij, hij.le])).realize_formula_iff
            (Formula.iInf fun l : β =>
              (Term.var (0, (E s, l))).equal (Term.var (1, (E s, l))))).1
        simp only [Formula.realize_iInf, Formula.realize_equal, Term.realize_var] at this
        exact hE (funext (this fun l => congr_fun h' l))
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      exacts [key (Int.ofNat_lt.2 h') hij, key (Int.ofNat_lt.2 h') hij.symm]
    obtain ⟨t, i, k, hk, h₁⟩ := hM (fun s i l => a ((i : ℕ) : ℤ) (E s, l)) hinj (by
      obtain ⟨x, hx⟩ := hcons (Finset.univ.image fun i : Fin n => ((i : ℕ) : ℤ))
      exact ⟨x, fun s i => Formula.realize_conjCopies.1
        (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (E s)⟩)
    -- we move the index `i` to `0`
    let k' (p : Fin 2 × κ) : ℤ := (k p.1 p.2 : ℕ) - (i : ℕ)
    have h₂ : (θ t).Realize (Sum.elim (fun p => a (k' p.1) (E p.1.1, p.2))
        fun p => a 0 (E p.1, p.2)) := by
      have := ((ha.sameTypeOver
        (e := fun o : Option (Fin 2 × κ) => (((o.elim i fun p => k p.1 p.2 : Fin n) : ℕ) : ℤ))
        (e' := fun o => o.elim 0 k') (by
          rintro (_ | l) (_ | l') <;> simp only [k', Option.elim_none, Option.elim_some] <;>
            omega)).realize_formula_iff ((θ t).relabel
          (Sum.elim (fun p => (some p.1, (E p.1.1, p.2))) fun p => (none, (E p.1, p.2))))).1
      simp only [Formula.realize_relabel, Sum.comp_elim] at this
      exact this h₁
    -- we replace `a 0 = b 0` by `b j`
    have h₃ (j : ℕ) : (θ t).Realize (Sum.elim (fun p => a (k' p.1) (E p.1.1, p.2))
        fun p => b j (E p.1, p.2)) := by
      have := ((hb.sameTypeOver (J := Unit) (e := fun _ => 0) (e' := fun _ => j)
        (by simp)).realize_iff ((θ t).relabel
          (Sum.elim .inr fun p => .inl ((), (E p.1, p.2))))
            (fun p : (Fin 2 × κ) × β => a (k' p.1) (E p.1.1, p.2)) fun p =>
              ⟨k' p.1, fun h => hk p.1.1 p.1.2 (Fin.ext (by
                have : ((k p.1.1 p.1.2 : ℕ) : ℤ) - (i : ℕ) = 0 := h
                omega)), (E p.1.1, p.2), rfl⟩).1
      simp only [Formula.realize_relabel, Sum.comp_elim] at this
      exact this (by rw [h₀]; exact h₂)
    obtain ⟨x, hx⟩ := ((hθ t M _ _).1 h₂).1
    exact ⟨x, ((hθ t M _ _).1 (h₃ j)).2 x hx 0, ((hθ t M _ _).1 (h₃ j')).2 x hx 1⟩
  -- the first condition in the structure `M`
  intro s
  obtain ⟨x, hx⟩ := e.exists_forall_realize_of_pairs (helly (s × ι')) (fun p l => b p.1 (p.2, l))
    fun p q => hpair p.2 q.2 p.1 q.1
  exact ⟨x, fun j hj => Formula.realize_conjCopies.2 fun e => hx (⟨j, hj⟩, e)⟩

end FirstOrder.Language
