module

public import Formalized.P0091.Thick
import Formalized.Common.IndiscernibleLimits
import Formalized.Common.NTP2Models
import Mathlib.Data.List.Infix
import Mathlib.Data.Rat.Encodable

/-!
# An indiscernible sequence that one formula cuts into two parts

Suppose that the formula `φ(x; y)` has the tree property in a monster model. Then there are an
indiscernible sequence `(e q)`, for `q ∈ ℚ`, and a tuple `b` such that `φ(x; b)` `k`-divides over
the part of the sequence with `q < 0`, but `φ(e q; b)` is true for all `q > 0`.

We climb a tree that shows the tree property, and we choose the parameters `a₀, a₁, …` on a branch
and solutions `c₀, c₁, …` together. When `a₀, c₀, …, aᵣ₋₁, cᵣ₋₁` have been chosen, we consider the
infinitely many subtrees above the last node. We take a limit of their types over the tuples that
have been chosen so far. It is the type of a new tree. Its root is `aᵣ`. As the parameters at the
successors of a node are `k`-inconsistent, `φ(x; aᵣ)` avoids the tuples `c₀, …, cᵣ₋₁`. Then `cᵣ` is
a common solution of `φ(x; a₀), …, φ(x; aᵣ)`. (For a branch that is fixed in advance, `φ(x; aᵣ)`
need not divide over the earlier solutions.) In the end we pass to an indiscernible limit of the
pairs `(cᵢ, aᵢ)`.

* `FirstOrder.Language.exists_limitTree`: the limit of the subtrees.
* `FirstOrder.Language.exists_climb`: the parameters and solutions.
* `FirstOrder.Language.Formula.HasTreePropertyIn.exists_cut`: the indiscernible sequence and `b`.
-/

@[expose] public section

universe u v w

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] {n m k r : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}

include κ

/-- **The limit of the subtrees.** Let `A` be a tree of parameters such that at the successors of
every node the formulas `φ(x; A t)` are `k`-inconsistent, but on every branch they are consistent
together with `φ(x; a₀), …, φ(x; aᵣ₋₁)`. Then there is a tree `A'` with the same properties, where
now the root belongs to all branches, such that `φ(x; A' [])` avoids the given small set `D`. -/
theorem exists_limitTree {A : List ℕ → Fin m → 𝕄}
    (hA : ∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ x : Fin n → 𝕄, ∀ i ∈ I, φ.Realize (Sum.elim x (A (s ++ [i])))) (a : ℕ → Fin m → 𝕄)
    (hc : ∀ s : List ℕ, ∃ x : Fin n → 𝕄, (∀ i < r, φ.Realize (Sum.elim x (a i))) ∧
      ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim x (A t))) (D : Set 𝕄) [SmallerThan κ D] :
    ∃ A' : List ℕ → Fin m → 𝕄, (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
        ¬ ∃ x : Fin n → 𝕄, ∀ i ∈ I, φ.Realize (Sum.elim x (A' (s ++ [i])))) ∧
      (∀ s : List ℕ, ∃ x : Fin n → 𝕄, (∀ i < r, φ.Realize (Sum.elim x (a i))) ∧
        ∀ t, t <+: s → φ.Realize (Sum.elim x (A' t))) ∧ φ.Avoids k (A' []) D := by
  classical
  let z (l : ℕ) (p : List ℕ × Fin m) : 𝕄 := A (l :: p.1) p.2
  obtain ⟨z', hz⟩ := exists_realizesLimit L (seqLimit z)
    (D ∪ range fun p : ℕ × Fin m => a p.1 p.2)
  refine ⟨fun t j => z' (t, j), fun s I hI h => ?_, fun s => ?_, fun p θ N hθ d hd hb => ?_⟩
  · -- the successors of a node
    have h₁ := (hz.realize_iff (δ := Fin 0) (b := Fin.elim0)
      ((φ.commonSolution I).relabel fun p => Sum.inl (s ++ [(p.1 : ℕ)], p.2))
      fun i => i.elim0).1 (by
        rw [Formula.realize_relabel, Formula.realize_commonSolution]
        exact h.imp fun x hx i => hx i i.2)
    obtain ⟨l, -, hl⟩ := exists_of_eventually_seqLimit h₁ 0
    rw [Formula.realize_relabel, Formula.realize_commonSolution] at hl
    exact hA (l :: s) I hI (hl.imp fun x hx i hi => hx ⟨i, hi⟩)
  · -- the branches
    let g : (Fin r ⊕ {t // t ∈ s.inits.toFinset}) × Fin m → (List ℕ × Fin m) ⊕ (ℕ × Fin m)
      | (.inl i, j) => .inr (i, j)
      | (.inr t, j) => .inl (t, j)
    have h₁ := (hz.realize_iff (δ := ℕ × Fin m) (b := fun p => a p.1 p.2)
      ((φ.commonSolution (Fin r ⊕ {t // t ∈ s.inits.toFinset})).relabel g)
      fun i => .inr ⟨i, rfl⟩).2 (eventually_seqLimit 0 fun l _ => by
        rw [Formula.realize_relabel, Formula.realize_commonSolution]
        obtain ⟨x, hx, hx'⟩ := hc (l :: s)
        refine ⟨x, ?_⟩
        rintro (i | t)
        · exact hx i i.2
        · exact hx' (l :: t) (List.cons_prefix_cons.2
            ⟨rfl, (List.mem_inits _ _).1 (List.mem_toFinset.1 t.2)⟩) (List.cons_ne_nil _ _))
    rw [Formula.realize_relabel, Formula.realize_commonSolution] at h₁
    obtain ⟨x, hx⟩ := h₁
    exact ⟨x, fun i hi => hx (.inl ⟨i, hi⟩),
      fun t ht => hx (.inr ⟨t, List.mem_toFinset.2 ((List.mem_inits _ _).2 ht)⟩)⟩
  · -- the root
    have h₁ := (hz.realize_iff (θ.relabel (Sum.map (fun j => (([] : List ℕ), j)) id))
      fun i => .inl (hd i)).1 (by
        rw [Formula.realize_relabel, Sum.elim_comp_map]
        exact hb)
    have hinf : {l : ℕ | θ.Realize (Sum.elim (A [l]) d)}.Infinite := by
      refine Set.infinite_of_not_bddAbove fun ⟨K, hK⟩ => ?_
      obtain ⟨l, hl, hl'⟩ := exists_of_eventually_seqLimit h₁ (K + 1)
      rw [Formula.realize_relabel, Sum.elim_comp_map] at hl'
      exact absurd (hK (show l ∈ _ from hl')) (by omega)
    obtain ⟨I, hI, -, x, hx⟩ := hθ.exists_finset (y := fun l => A [l])
      ((Fin.valEmbedding.trans (hinf.natEmbedding _)).trans (.subtype _)) (z := d)
      fun i => (hinf.natEmbedding _ i).2
    exact hA [] I hI ⟨x, hx⟩

/-- **The climb.** In a tree that shows the tree property for `φ(x; y)` with the number `k` we find
parameters `a₀, …, aᵣ₋₁` and solutions `c₀, …, cᵣ₋₁` such that `φ(cⱼ; aᵢ)` is true for `i ≤ j`, and
`φ(x; aᵢ)` avoids the tuples `cⱼ` with `j < i`. -/
theorem exists_climb {A : List ℕ → Fin m → 𝕄}
    (hA : ∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ x : Fin n → 𝕄, ∀ i ∈ I, φ.Realize (Sum.elim x (A (s ++ [i]))))
    (hc : ∀ s : List ℕ, ∃ x : Fin n → 𝕄, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim x (A t)))
    (r : ℕ) : ∃ (c : ℕ → Fin n → 𝕄) (a : ℕ → Fin m → 𝕄),
      (∀ i j, i ≤ j → j < r → φ.Realize (Sum.elim (c j) (a i))) ∧
      ∀ i < r, φ.Avoids k (a i) (entries c (Iio i)) := by
  suffices h : ∃ (c : ℕ → Fin n → 𝕄) (a : ℕ → Fin m → 𝕄) (A' : List ℕ → Fin m → 𝕄),
      (∀ i j, i ≤ j → j < r → φ.Realize (Sum.elim (c j) (a i))) ∧
      (∀ i < r, φ.Avoids k (a i) (entries c (Iio i))) ∧
      (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
        ¬ ∃ x : Fin n → 𝕄, ∀ i ∈ I, φ.Realize (Sum.elim x (A' (s ++ [i])))) ∧
      ∀ s : List ℕ, ∃ x : Fin n → 𝕄, (∀ i < r, φ.Realize (Sum.elim x (a i))) ∧
        ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim x (A' t)) by
    obtain ⟨c, a, -, h₁, h₂, -⟩ := h
    exact ⟨c, a, h₁, h₂⟩
  induction r with
  | zero =>
    obtain ⟨x, -⟩ := hc []
    exact ⟨fun _ => x, fun _ => A [], A, fun i j _ hj => (Nat.not_lt_zero j hj).elim,
      fun i hi => (Nat.not_lt_zero i hi).elim, hA, fun s => (hc s).imp fun x hx =>
        ⟨fun i hi => (Nat.not_lt_zero i hi).elim, hx⟩⟩
  | succ r ih =>
    obtain ⟨c, a, A', h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨A₁, h₅, h₆, h₇⟩ := exists_limitTree h₃ a h₄ (entries c (Iio r))
    obtain ⟨x, hx, hx'⟩ := h₆ []
    refine ⟨Function.update c r x, Function.update a r (A₁ []), A₁, fun i j hij hj => ?_,
      fun i hi => ?_, h₅, fun s => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
      · rw [Function.update_self]
        rcases hij.eq_or_lt with rfl | hij
        · rw [Function.update_self]
          exact hx' [] List.prefix_rfl
        · rw [Function.update_of_ne hij.ne]
          exact hx i hij
      · rw [Function.update_of_ne hj.ne, Function.update_of_ne (hij.trans_lt hj).ne]
        exact h₁ i j hij hj
    · rw [entries_update_of_le c x (Nat.lt_succ_iff.1 hi)]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi.ne]
        exact h₂ i hi
    · obtain ⟨y, hy, hy'⟩ := h₆ s
      refine ⟨y, fun i hi => ?_, fun t ht _ => hy' t ht⟩
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
      · rw [Function.update_self]
        exact hy' [] List.nil_prefix
      · rw [Function.update_of_ne hi.ne]
        exact hy i hi

/-- **A sequence that is cut into two parts.** If `φ(x; y)` has the tree property in the monster
model, then there are a number `k`, an indiscernible sequence `(e q)`, for `q ∈ ℚ`, and a tuple `b`
such that `φ(x; b)` avoids the tuples `e q` with `q < 0`, and `φ(e q; b)` is true for all `q > 0`.
-/
theorem Formula.HasTreePropertyIn.exists_cut [Nonempty 𝕄] (h : φ.HasTreePropertyIn 𝕄) :
    ∃ (k : ℕ) (e : ℚ → Fin n → 𝕄) (b : Fin m → 𝕄), L.IsIndiscernibleSeq ∅ e ∧
      φ.Avoids k b (entries e (Iio 0)) ∧ ∀ q, 0 < q → φ.Realize (Sum.elim (e q) b) := by
  classical
  obtain ⟨k, A, hA, hc⟩ := h
  choose c a h₁ h₂ using exists_climb hA hc
  obtain ⟨d, 𝒱, hd, h𝒱, hlim⟩ := exists_isIndiscernibleSeq_realizesLimit (L := L)
    (fun r j => Sum.elim (c r j) (a r j)) ℚ
  refine ⟨k, fun q => d q ∘ Sum.inl, d 0 ∘ Sum.inr, hd.comp_right Sum.inl,
    fun p θ N hθ s hs hb => ?_, fun q hq => ?_⟩
  · choose q hq y hy using hs
    obtain rfl : (fun i => d (q i) (.inl (y i))) = s := funext hy
    obtain ⟨p, hp, hp'⟩ := ((eventually_map.1 ((hlim.realize_formula_iff (θ.relabel
      (Sum.elim (fun j => (0, .inr j)) fun i => (q i, .inl (y i))))).1 (by
        rw [Formula.realize_relabel, Sum.comp_elim]
        exact hb))).and (h𝒱 (insert 0 (Finset.univ.image q)))).exists
    rw [Formula.realize_relabel, Sum.comp_elim] at hp
    have h₀ : (0 : ℚ) ∈ p.1 := hp'.1 (Finset.mem_insert_self _ _)
    refine h₂ p.2.1 _ (hp'.2.2 0 h₀) _ θ N hθ _ (fun i => ?_) hp
    exact ⟨_, hp'.2.1 (hp'.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q
      (Finset.mem_univ i)))) h₀ (hq i), y i, rfl⟩
  · have := (hlim.realize_formula_iff (φ.relabel
      (Sum.elim (fun i => (q, .inl i)) fun j => (0, .inr j)))).2 (eventually_map.2
        ((h𝒱 {0, q}).mono fun p hp => by
          rw [Formula.realize_relabel, Sum.comp_elim]
          have h₀ : (0 : ℚ) ∈ p.1 := hp.1 (by simp)
          have hq' : q ∈ p.1 := hp.1 (by simp)
          exact h₁ p.2.1 _ _ (hp.2.1 h₀ hq' hq).le (hp.2.2 q hq')))
    rw [Formula.realize_relabel, Sum.comp_elim] at this
    exact this

end FirstOrder.Language
