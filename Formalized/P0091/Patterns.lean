module

public import Formalized.P0091.StrictOrder
public import Formalized.Common.NTP2MutuallyIndiscernible
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Indiscernible witnesses for the strict order property and for TP₂

Let `T` be a theory in a countable language. If a formula has the strict order property or the tree
property of the second kind in a model of `T`, then there are witnesses with a high degree of
symmetry. In both cases, one starts with an indiscernible family that has more than `2 ^ ℵ₀`
members. There are at most `2 ^ ℵ₀` types over a finite tuple, and so infinitely many members have
the same type over this tuple.

* `FirstOrder.Language.Theory.HasStrictOrderProperty.exists_four`: four members `a₀, a₁, a₂, a₃` of
  an increasing sequence `φ(M; a₀) ⊂ φ(M; a₁) ⊂ …`, and a tuple `b` that enters this sequence
  between `a₁` and `a₂`, such that `a₀` and `a₁` have the same type over `b`, and so do `a₂`
  and `a₃`.
* `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_rows`: an array of tuples that witnesses the
  tree property of the second kind, and a tuple `a` that satisfies the first formula of every row,
  such that all rows have the same type over `a`.
-/

@[expose] public section

namespace FirstOrder.Language.Theory

open Cardinal

variable {L : Language.{0, 0}} {T : L.Theory} {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)}

/-- A countable language has at most `2 ^ ℵ₀` types in countably many variables. -/
theorem mk_set_formula_le (hL : L.card ≤ ℵ₀) (α : Type) [Countable α] :
    #(Set (L.Formula α)) ≤ 2 ^ ℵ₀ := by
  have : Countable L.Symbols := mk_le_aleph0_iff.1 hL
  rw [mk_set]
  exact power_le_power_left two_ne_zero (mk_le_aleph0_iff.2 inferInstance)

theorem strictMono_pair {I : Type*} [Preorder I] {i j : I} (h : i < j) : StrictMono ![i, j] :=
  Fin.strictMono_iff_lt_succ.2 fun x => by
    obtain rfl := Subsingleton.elim x 0
    exact h

/-- In a family with more than `2 ^ ℵ₀` members, two members have the same type over `b`. -/
theorem exists_lt_sameType (hL : L.card ≤ ℵ₀) {N : Type*} [L.Structure N] {α β : Type} [Countable α]
    [Countable β] {K : Type} [LinearOrder K] (hK : 2 ^ ℵ₀ < #K) (b : α → N) (a : K → β → N) :
    ∃ k k', k < k' ∧ L.SameType (Sum.elim b (a k)) (Sum.elim b (a k')) := by
  let t (k : K) : Set (L.Formula (α ⊕ β)) := {θ | θ.Realize (Sum.elim b (a k))}
  have ht : ¬ Function.Injective t := fun h =>
    ((mk_le_of_injective h).trans (mk_set_formula_le hL _)).not_gt hK
  obtain ⟨k, k', h, hne⟩ := Function.not_injective_iff.1 ht
  have hs : L.SameType (Sum.elim b (a k)) (Sum.elim b (a k')) := fun θ =>
    iff_of_eq (congrArg (θ ∈ ·) h)
  exact hne.lt_or_gt.elim (fun h' => ⟨k, k', h', hs⟩) fun h' => ⟨k', k, h', hs.symm⟩

/-- **Four members of a strictly increasing sequence of definable sets.** If the formula `φ(x; y)`
has the strict order property in a model of `T`, and the language is countable, then there are
tuples `a₀, a₁, a₂, a₃` and `b` in a model `N` of `T` with the following properties: all pairs
`(aᵢ, aⱼ)` with `i < j` have the same type; the pairs `(b, a₀)` and `(b, a₁)` have the same type,
and so do `(b, a₂)` and `(b, a₃)`; the formula `φ(b; a₂)` is true, but `φ(b; a₀)` is not; and
`φ(N; a₀)` is contained in `φ(N; a₁)`. -/
theorem HasStrictOrderProperty.exists_four (hL : L.card ≤ ℵ₀) (h : T.HasStrictOrderProperty φ) :
    ∃ (N : Type) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (b : Fin m → N)
      (a : Fin 4 → Fin n → N),
      (∀ i j, i < j → L.SameType (Sum.elim (a i) (a j)) (Sum.elim (a 0) (a 1))) ∧
      L.SameType (Sum.elim b (a 0)) (Sum.elim b (a 1)) ∧
      L.SameType (Sum.elim b (a 2)) (Sum.elim b (a 3)) ∧
      ¬ φ.Realize (Sum.elim b (a 0)) ∧ φ.Realize (Sum.elim b (a 2)) ∧
      ∀ x : Fin m → N, φ.Realize (Sum.elim x (a 0)) → φ.Realize (Sum.elim x (a 1)) := by
  obtain ⟨M, _, _, hM, b₀, hb₀⟩ := h
  -- an indiscernible sequence that is indexed by four copies of a large linear order
  let K : Type := (Order.succ ((2 : Cardinal.{0}) ^ ℵ₀)).ord.ToType
  have hK : 2 ^ ℵ₀ < #K := by
    rw [mk_ord_toType]
    exact Order.lt_succ _
  have : Nonempty K := mk_ne_zero_iff.1 (zero_le.trans_lt hK).ne'
  let I : Type := Fin 4 ×ₗ K
  let κ : Cardinal.{0} := Order.succ (max ℵ₀ #(I × Fin n))
  have hκ : ℵ₀ ≤ κ := (le_max_left _ _).trans (Order.lt_succ _).le
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ := exists_isMonster.{0, 0, 0, 0} (L := L) M κ
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have h𝕄' : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 hM
  obtain ⟨c, hc, -, hc'⟩ := h𝕄.isSaturated.exists_isIndiscernibleSeq' hκ (I := I)
    f.elementarilyEquivalent b₀ (by simp [κ])
  have hpair {i j i' j' : I} (hij : i < j) (hij' : i' < j') :
      L.SameType (Sum.elim (c i) (c j)) (Sum.elim (c i') (c j')) := by
    have h₁ := (isIndiscernibleSeq_empty_iff.1 hc 2 _ _ (strictMono_pair hij)
      (strictMono_pair hij')).comp (Sum.elim (fun y => (0, y)) fun y => (1, y))
    convert h₁ using 1 <;>
    · funext x
      cases x <;> rfl
  have hsub {i j : I} (hij : i < j) :
      {x : Fin m → 𝕄 | φ.Realize (Sum.elim x (c i))} ⊂ {x | φ.Realize (Sum.elim x (c j))} := by
    let ψ : L.Formula (Fin 2 × Fin n) :=
      φ.ssubset.relabel (Sum.elim (fun y => (0, y)) fun y => (1, y))
    have hψ {M' : Type} [L.Structure M'] (d : Fin 2 → Fin n → M') :
        ψ.Realize (fun x => d x.1 x.2) ↔ {x : Fin m → M' | φ.Realize (Sum.elim x (d 0))} ⊂
          {x | φ.Realize (Sum.elim x (d 1))} := by
      rw [Formula.realize_relabel, ← Formula.realize_ssubset]
      refine iff_of_eq (congrArg _ (funext fun x => ?_))
      cases x <;> rfl
    exact (hψ fun x => c (![i, j] x)).1 (hc' 2 ψ
      (fun g hg => (hψ fun x => b₀ (g x)).2 (hb₀ _ _ (hg Fin.zero_lt_one))) _ (strictMono_pair hij))
  -- a tuple `b` that enters the sequence between the second and the third copy
  have hlt {i j : Fin 4} (hij : i < j) (k k' : K) : (toLex (i, k) : I) < toLex (j, k') :=
    Prod.Lex.toLex_lt_toLex.2 (.inl hij)
  have hlt' (i : Fin 4) {k k' : K} (hk : k < k') : (toLex (i, k) : I) < toLex (i, k') :=
    Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, hk⟩)
  let k₀ : K := Classical.arbitrary K
  obtain ⟨b, hb₂, hb₁⟩ := Set.exists_of_ssubset (hsub (hlt (show 1 < 2 by decide) k₀ k₀))
  obtain ⟨k₁, k₂, hk, hs⟩ := exists_lt_sameType hL hK b fun k => c (toLex (0, k))
  obtain ⟨k₃, k₄, hk', hs'⟩ := exists_lt_sameType hL hK b fun k => c (toLex (3, k))
  let g : Fin 4 → I := ![toLex (0, k₁), toLex (0, k₂), toLex (3, k₃), toLex (3, k₄)]
  have hg : StrictMono g := Fin.strictMono_iff_lt_succ.2 fun x => by
    match x with
    | 0 => exact hlt' 0 hk
    | 1 => exact hlt (show 0 < 3 by decide) k₂ k₃
    | 2 => exact hlt' 3 hk'
  refine ⟨𝕄, inferInstance, inferInstance, h𝕄', b, fun i => c (g i),
    fun i j hij => hpair (hg hij) (hg Fin.zero_lt_one), hs, hs', fun h => hb₁ ?_, ?_, ?_⟩
  · exact (hsub (hlt (show 0 < 1 by decide) k₁ k₀)).subset h
  · exact (hsub (hlt (show 2 < 3 by decide) k₀ k₃)).subset hb₂
  · exact fun x hx => (hsub (hlt' 0 hk)).subset hx

/-- **Rows with the same type over a solution.** If the formula `φ(x; y)` has the tree property of
the second kind in a model of `T`, and the language is countable, then there are an array of tuples
`c i j` and a tuple `a` in a model `N` of `T` with the following properties: all paths
`(c 0 (σ 0), c 1 (σ 1), …)` through the array have the same type; in the row `0` all pairs with
increasing indices have the same type; all rows have the same type over `a`; the formula
`φ(a; c 0 0)` is true; and for some `k` there is no tuple that satisfies the first `k` formulas of
the row `0`. -/
theorem HasTreePropertyTwo.exists_rows (hL : L.card ≤ ℵ₀) (h : T.HasTreePropertyTwo φ) :
    ∃ (N : Type) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (a : Fin m → N)
      (c : ℕ → ℕ → Fin n → N) (k : ℕ),
      (∀ σ τ : ℕ → ℕ, L.SameType (fun x : ℕ × Fin n => c x.1 (σ x.1) x.2)
        fun x : ℕ × Fin n => c x.1 (τ x.1) x.2) ∧
      (∀ i j, i < j → L.SameType (Sum.elim (c 0 i) (c 0 j)) (Sum.elim (c 0 0) (c 0 1))) ∧
      (∀ i, L.SameType (Sum.elim a fun x : ℕ × Fin n => c i x.1 x.2)
        (Sum.elim a fun x : ℕ × Fin n => c 0 x.1 x.2)) ∧
      φ.Realize (Sum.elim a (c 0 0)) ∧
      ¬ ∃ x : Fin m → N, ∀ j < k, φ.Realize (Sum.elim x (c 0 j)) := by
  obtain ⟨M, _, _, hM, hφ⟩ := h
  have hI : (2 : Cardinal.{0}) ^ ℵ₀ < #(Set (Set ℕ)) := by
    rw [mk_set, mk_set, mk_nat]
    exact cantor _
  obtain ⟨N, _, f, k, b, hb, hinc, hpath⟩ := hφ.exists_mutuallyIndiscernible (Set (Set ℕ)) ℕ
  have : Nonempty N := Nonempty.map f inferInstance
  obtain ⟨a, ha⟩ := hpath fun _ => 0
  -- infinitely many rows with the same type over `a`
  let t (i : Set (Set ℕ)) : Set (L.Formula (Fin m ⊕ ℕ × Fin n)) :=
    {θ | θ.Realize (Sum.elim a fun x => b i x.1 x.2)}
  obtain ⟨s, hs⟩ := exists_infinite_fiber t ((mk_set_formula_le hL _).trans_lt hI)
  let e : ℕ ↪ t ⁻¹' {s} := Infinite.natEmbedding _
  have he : Function.Injective fun i => (e i : Set (Set ℕ)) :=
    Subtype.val_injective.comp e.injective
  refine ⟨N, inferInstance, inferInstance, f.elementarilyEquivalent.theory_model_iff.1 hM, a,
    fun i j => b (e i) j, k, fun σ τ => ?_, fun i j hij => ?_, fun i θ => ?_, ha _, ?_⟩
  · have h := (sameTypeOver_empty_iff.1 (hb.sameTypeOver (K := Unit)
      (e := fun i _ => Function.extend (fun i => (e i : Set (Set ℕ))) σ 0 i)
      (e' := fun i _ => Function.extend (fun i => (e i : Set (Set ℕ))) τ 0 i)
      fun _ _ _ => by simp)).comp fun x : ℕ × Fin n => ((e x.1 : Set (Set ℕ)), (), x.2)
    convert h using 1 <;>
    · funext x
      exact congrArg (b (e x.1) · x.2) (he.extend_apply _ 0 x.1).symm
  · have h := (sameTypeOver_empty_iff.1 (hb.sameTypeOver (K := Fin 2) (e := fun _ => ![i, j])
      (e' := fun _ => ![0, 1]) fun _ k k' => ((strictMono_pair hij).lt_iff_lt).trans
        (strictMono_pair Nat.zero_lt_one).lt_iff_lt.symm)).comp
      (Sum.elim (fun y => ((e 0 : Set (Set ℕ)), 0, y)) fun y => ((e 0 : Set (Set ℕ)), 1, y))
    convert h using 1 <;>
    · funext x
      cases x <;> rfl
  · exact iff_of_eq (congrArg (θ ∈ ·) ((e i).2.trans (e 0).2.symm))
  · rintro ⟨x, hx⟩
    exact hinc (e 0) (Finset.range k) (Finset.card_range k)
      ⟨x, fun j hj => hx j (Finset.mem_range.1 hj)⟩

end FirstOrder.Language.Theory
