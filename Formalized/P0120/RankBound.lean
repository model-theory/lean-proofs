module

public import Formalized.Common.DividesWith
public import Formalized.Common.Simple.LocalRank
public import Formalized.Common.Simple.RankNonforking
public import Formalized.P0120.AtomicTypes
import Formalized.Common.Simple.Calculus
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A bound for the SU-rank from small bases

Let `𝕄` be a monster model of a simple theory with finitely many types of `l`-tuples for every `l`.
Let `m` be a number such that for every `k`-tuple `a` and every nonempty finite set `B` there is a
tuple `c` of length `m` such that `a` is independent from `B` over `c` and from `c` over `B`. Then
there is a bound for the SU-rank of all types of `k`-tuples.

The proof compares the SU-rank with a local rank. If `a` depends on `c` over `e`, where `c` and `e`
are tuples of length `m`, then the type of `a` over `(e, c)` contains a formula that divides over
`e`. Since there are only finitely many types of triples `(a, e, c)`, finitely many formulas `φᵢ`
are enough for all of them, and there is a number `K` such that they all `K`-divide. Now each step
of a chain of forking extensions of types of `k`-tuples can be replaced by a step that is given by
one of the formulas `φᵢ`. So the SU-rank is at most the local rank for these formulas and for `K`,
and in a simple theory the local rank is finite.
-/

@[expose] public section

universe u v w u₁

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

/-- The entries of the concatenation of two tuples. -/
theorem range_finAppend {X : Type u₁} {m n : ℕ} (a : Fin m → X) (b : Fin n → X) :
    range (Fin.append a b) = range a ∪ range b := by
  refine Subset.antisymm (range_subset_iff.2 fun i => ?_)
    (union_subset (range_subset_iff.2 fun i => ?_) (range_subset_iff.2 fun i => ?_))
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact .inl ⟨i, (Fin.append_left a b i).symm⟩
    · exact .inr ⟨i, (Fin.append_right a b i).symm⟩
  · exact ⟨_, Fin.append_left a b i⟩
  · exact ⟨_, Fin.append_right a b i⟩

/-- A formula that `k`-divides also `l`-divides, for all `l ≥ k`. -/
theorem Formula.DividesWith.of_le {n m k l : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄}
    {C : Set 𝕄} (h : φ.DividesWith k b C) (hkl : k ≤ l) : φ.DividesWith l b C := by
  obtain ⟨c, hc, hk⟩ := h
  exact ⟨c, hc, Formula.not_exists_of_card_le hkl hk⟩

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- Let `φ(x; d)` `K`-divide over `E`, and let `B` be independent from `d` over `E`. Then `φ(x; d)`
also `K`-divides over `E ∪ B`. -/
theorem Formula.DividesWith.union_of_forkIndep {k l K : ℕ} {φ : L.Formula (Fin k ⊕ Fin l)}
    {d : Fin l → 𝕄} {E B : Set 𝕄} [SmallerThan κ E] [SmallerThan κ B] (h : φ.DividesWith K d E)
    (hB : L.ForkIndep E B (range d)) : φ.DividesWith K d (E ∪ B) := by
  obtain ⟨c, hc, rfl, hK⟩ := h.exists_isIndiscernibleSeq
  obtain ⟨σ, hσ, hσc⟩ := hB.exists_fixes_isIndiscernibleSeq hc
  have h₀ : σ ∘ c 0 = c 0 := hσ.comp_eq fun i => .inr (mem_range_self i)
  refine ⟨fun i => σ ∘ c i, fun i => h₀ ▸ hσc.conjOver 0 i, fun s hs ⟨a, ha⟩ => ?_⟩
  exact hK s hs ⟨σ.symm ∘ a, fun i hi => (σ.realize_sumElim_symm a _).2 (ha i hi)⟩

variable [IsSimpleIn L 𝕄]

/-- Let `d` be a tuple whose entries contain the set `E`. If the tuple `a` depends on `d` over `E`,
then its type over `d` contains a formula `φ(x; d)` that divides over `E`. -/
theorem exists_dividesWith_of_not_forkIndep {k l : ℕ} {a : Fin k → 𝕄} {d : Fin l → 𝕄} {E : Set 𝕄}
    (hE : E ⊆ range d) (h : ¬ L.ForkIndep E (range a) (range d)) :
    ∃ (φ : L.Formula (Fin k ⊕ Fin l)) (K : ℕ), φ.Realize (Sum.elim a d) ∧ φ.DividesWith K d E := by
  have : SmallerThan κ E := .of_subset hE
  rw [forkIndep_iff_kimIndepSet] at h
  simp only [KimIndepSet, IndepOf, not_forall, not_not] at h
  obtain ⟨n, m, φ, a', b, ha', hb, hφ, c, hc, rfl, hdiv⟩ := h
  choose f hf using ha'
  choose g hg using fun i => (union_subset hE Subset.rfl) (hb i)
  obtain rfl : a ∘ f = a' := funext hf
  obtain ⟨K, hK⟩ := hc.1.exists_card hdiv
  choose σ hσ hσc using fun i => hc.1.conjOver 0 i
  refine ⟨φ.relabel (Sum.map f g), K, ?_, fun i => σ i ∘ d, fun i => ⟨σ i, hσ i, rfl⟩,
    fun s hs ⟨x, hx⟩ => hK s hs ⟨x ∘ f, fun i hi => ?_⟩⟩
  · rw [Formula.realize_relabel, Sum.elim_comp_map]
    rwa [show d ∘ g = c 0 from funext hg]
  · have := hx i hi
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc,
      show d ∘ g = c 0 from funext hg, hσc] at this
    exact this

/-- **Finitely many dividing formulas.** Suppose that there are only finitely many types of triples
`(a, e, c)`, where `a` is a `k`-tuple and `e` and `c` are `m`-tuples. Then there are a finite family
of formulas `φᵢ(x; y, z)` and a number `K` such that the following holds: if `a` depends on `c` over
`e`, then `a` satisfies one of the formulas `φᵢ(x; e, c)`, and this formula `K`-divides over `e`. -/
theorem exists_finite_dividesWith {k m : ℕ} {D : Type u₁} [Finite D]
    (t : (Fin k ⊕ (Fin m ⊕ Fin m) → 𝕄) → D) (ht : ∀ x y, t x = t y → L.SameType x y) :
    ∃ (φ : D → L.Formula (Fin k ⊕ Fin (m + m))) (K : ℕ), ∀ (a : Fin k → 𝕄) (e c : Fin m → 𝕄),
      ¬ L.ForkIndep (range e) (range a) (range c) →
        ∃ i, (φ i).Realize (Sum.elim a (Fin.append e c)) ∧
          (φ i).DividesWith K (Fin.append e c) (range e) := by
  have h (q : D) : ∃ p : L.Formula (Fin k ⊕ Fin (m + m)) × ℕ, ∀ (a : Fin k → 𝕄) (e c : Fin m → 𝕄),
      t (Sum.elim a (Sum.elim e c)) = q → ¬ L.ForkIndep (range e) (range a) (range c) →
        p.1.Realize (Sum.elim a (Fin.append e c)) ∧
          p.1.DividesWith p.2 (Fin.append e c) (range e) := by
    by_cases hq : ∃ (a : Fin k → 𝕄) (e c : Fin m → 𝕄), t (Sum.elim a (Sum.elim e c)) = q ∧
      ¬ L.ForkIndep (range e) (range a) (range c)
    · obtain ⟨a, e, c, rfl, hf⟩ := hq
      have hd := range_finAppend e c
      obtain ⟨φ, K, hφ, hK⟩ := exists_dividesWith_of_not_forkIndep (d := Fin.append e c)
        (hd ▸ subset_union_left) fun h => hf (h.mono_right (hd ▸ subset_union_right))
      refine ⟨(φ, K), fun a' e' c' h' _ => ?_⟩
      -- the triples of the same type are conjugate
      obtain ⟨σ, -, hσ⟩ := (conjOver_iff_sameTypeOver (C := ∅)).2
        (sameTypeOver_empty_iff.2 (ht _ _ h'.symm))
      obtain rfl : σ ∘ a = a' := congrArg (· ∘ Sum.inl) hσ
      obtain rfl : σ ∘ e = e' := congrArg (· ∘ Sum.inr ∘ Sum.inl) hσ
      obtain rfl : σ ∘ c = c' := congrArg (· ∘ Sum.inr ∘ Sum.inr) hσ
      have hec : Fin.append (σ ∘ e) (σ ∘ c) = σ ∘ Fin.append e c := by
        refine funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Function.comp_apply, Fin.append_left, Fin.append_left, Function.comp_apply]
        · rw [Function.comp_apply, Fin.append_right, Fin.append_right, Function.comp_apply]
      rw [hec, ← Sum.comp_elim, StrongHomClass.realize_formula, range_comp]
      exact ⟨hφ, hK.image σ⟩
    · exact ⟨(⊥, 0), fun a e c h hf => absurd ⟨a, e, c, h, hf⟩ hq⟩
  choose p hp using h
  cases nonempty_fintype D
  refine ⟨fun q => (p q).1, Finset.univ.sup fun q => (p q).2, fun a e c hf => ?_⟩
  obtain ⟨h₁, h₂⟩ := hp _ a e c rfl hf
  exact ⟨_, h₁, h₂.of_le (Finset.le_sup (f := fun q => (p q).2) (Finset.mem_univ _))⟩

/-- **The SU-rank is at most the local rank.** Let `m` be a number such that every `k`-tuple `a`
has, for every nonempty finite set `B`, a base `c` of length `m` as in
`FirstOrder.Language.exists_forall_exists_base`. Let the formulas `φᵢ` and the number `K` be as in
`FirstOrder.Language.exists_finite_dividesWith`. If the type of `a` over the nonempty finite set `B`
has SU-rank at least `n`, then it has rank at least `n` with respect to these formulas. -/
theorem localRankGE_of_forkRankGE {k m : ℕ}
    (hm : ∀ (a : Fin k → 𝕄) (B : Set 𝕄), B.Finite → B.Nonempty → ∃ c : Fin m → 𝕄,
      L.ForkIndep (range c) (range a) B ∧ L.ForkIndep B (range a) (range c))
    {ι : Type u₁} {φ : ι → L.Formula (Fin k ⊕ Fin (m + m))} {K : ℕ}
    (hφ : ∀ (a : Fin k → 𝕄) (e c : Fin m → 𝕄), ¬ L.ForkIndep (range e) (range a) (range c) →
      ∃ i, (φ i).Realize (Sum.elim a (Fin.append e c)) ∧
        (φ i).DividesWith K (Fin.append e c) (range e))
    {n : ℕ} {a : Fin k → 𝕄} {B : Set 𝕄} (hB : B.Finite) (hB' : B.Nonempty)
    (h : L.ForkRankGE κ n (range a) B) : LocalRankGE φ K n {x | L.ConjOver B a x} := by
  induction n generalizing B with
  | zero => exact ⟨a, .refl B a⟩
  | succ n ih =>
    have : Finite B := hB.to_subtype
    -- a small base `e` for the type of `a` over `B`
    obtain ⟨e, he, he'⟩ := hm a B hB hB'
    obtain ⟨D, hD, heD, hf, hr⟩ := (h.of_forkIndep he').mono (subset_union_right (s := B))
    -- finitely many elements of `D` suffice, and they can be replaced by an `m`-tuple
    obtain ⟨D₀, hD₀, hfin, hf₀⟩ : ∃ D₀ ⊆ D, D₀.Finite ∧ ¬ L.ForkIndep (range e) (range a) D₀ := by
      by_contra! h'
      exact hf (.of_forall_finite_right h')
    have : Finite D₀ := hfin.to_subtype
    have hne : D₀.Nonempty := ne_empty_iff_nonempty.1 fun h' =>
      hf₀ (h' ▸ HasExistenceIn.forkIndep_empty _ _)
    obtain ⟨c, hc, hc'⟩ := hm a (range e ∪ D₀) ((finite_range e).union hfin) hne.inr
    have hrc : L.ForkRankGE κ n (range a) (range e ∪ range c) :=
      ((hr.mono (union_subset heD hD₀)).of_forkIndep hc').mono
        (union_subset_union_left _ subset_union_left)
    have hfc : ¬ L.ForkIndep (range e) (range a) (range c) := fun h' =>
      hf₀ (by indep only [h', hc])
    -- we move `c` over `e` and `a`, so that it becomes independent from `B`
    obtain ⟨σ, hσ, hσB⟩ := exists_fixes_forkIndep L (range e ∪ range a) (range c) B
    have hσe : σ '' range e = range e := (hσ.mono subset_union_left).image_eq
    have hσa : σ '' range a = range a := (hσ.mono subset_union_right).image_eq
    have hσc : σ '' range c = range (σ ∘ c) := (range_comp σ c).symm
    replace hrc := hrc.map σ
    rw [image_union, hσe, hσa, hσc] at hrc
    replace hfc : ¬ L.ForkIndep (range e) (range a) (range (σ ∘ c)) := fun h' =>
      hfc ((IndepOf.image_iff forkSmall_isInvariant σ).1 (by rwa [hσe, hσa, hσc]))
    rw [hσc] at hσB
    generalize σ ∘ c = c' at hrc hfc hσB
    -- now a formula that divides over `e` and `B`
    obtain ⟨i, hi, hdiv⟩ := hφ a e c' hfc
    have hd := range_finAppend e c'
    obtain ⟨s, hs, hsK⟩ := hdiv.union_of_forkIndep (B := B) (by
      rw [hd]
      indep only [he, hσB])
    have hr' := ih (B := range e ∪ range c' ∪ B)
      (((finite_range e).union (finite_range c')).union hB) hB'.inr
      (hrc.of_forkIndep (by indep only [he, hσB]))
    refine (LocalRankGE.succ_of_conjOver (C := range e ∪ B) (i := i) (d := Fin.append e c')
      (X := {x | L.ConjOver (range e ∪ B) a x}) (fun τ hτ x hx => hx.trans ⟨τ, hτ, rfl⟩) hs hsK
      (hr'.mono fun x hx => ⟨hx.mono ?_, ?_⟩)).mono fun x hx => hx.mono subset_union_right
    · exact union_subset_union_left B subset_union_left
    · refine (hx.realize_iff (φ i) fun j => ?_).1 hi
      exact .inl (hd ▸ mem_range_self j)

/-- **A bound for the SU-rank.** Suppose that there are only finitely many types of tuples of every
finite length, and that for some number `m` every `k`-tuple `a` has, for every nonempty finite set
`B`, a base `c` of length `m` as in `FirstOrder.Language.exists_forall_exists_base`. Then there is a
number `n` such that no type of a `k`-tuple over a small set has SU-rank at least `n`. -/
theorem exists_forall_not_forkRankGE [Nonempty 𝕄] {k m : ℕ}
    (hT : ∀ l : ℕ, Finite ((L.completeTheory 𝕄).CompleteType (Fin l)))
    (hm : ∀ (a : Fin k → 𝕄) (B : Set 𝕄), B.Finite → B.Nonempty → ∃ c : Fin m → 𝕄,
      L.ForkIndep (range c) (range a) B ∧ L.ForkIndep B (range a) (range c)) :
    ∃ n, ∀ (a : Fin k → 𝕄) (B : Set 𝕄), SmallerThan κ B → ¬ L.ForkRankGE κ n (range a) B := by
  let e : Fin k ⊕ (Fin m ⊕ Fin m) ≃ Fin (k + (m + m)) :=
    (Equiv.sumCongr (_root_.Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  have := hT (k + (m + m))
  obtain ⟨φ, K, hφ⟩ := exists_finite_dividesWith (L := L) (𝕄 := 𝕄) (k := k) (m := m)
    (fun x => (L.completeTheory 𝕄).typeOf (x ∘ e.symm)) fun x y h => by
      simpa [Function.comp_assoc] using (Theory.typeOf_eq_typeOf_iff_sameType.1 h).comp e
  obtain ⟨n, hn⟩ := (IsSimpleIn.isSimple (L := L) (𝕄 := 𝕄)).exists_not_localRankGE (M := 𝕄) φ K
  refine ⟨n, fun a B hB h => ?_⟩
  -- a single element that is independent from `a`
  obtain ⟨σ, -, hσ⟩ := exists_fixes_forkIndep L ∅ {Classical.arbitrary 𝕄} (range a)
  have h₁ := (h.mono (empty_subset B)).of_forkIndep hσ.symm
  rw [image_singleton, empty_union] at h₁
  exact hn ((localRankGE_of_forkRankGE hm hφ (finite_singleton _) (singleton_nonempty _) h₁).mono
    (subset_univ _))

end FirstOrder.Language
