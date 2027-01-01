module

public import Formalized.Common.CorrelatedArrays.Family
public import Formalized.P0027.Definable
public import Formalized.P0027.Step

/-!
# Arithmetically closed families with correlated arrays and finite supports

This file contains the final form of the construction of this folder. Let countably many Borel
functions of finitely many sets of natural numbers be given. There is a continuous one-to-one
function `z` from the Cantor space into itself such that the following is true for every nonempty
subset `D` of the Cantor space (`CorrelatedArrays.exists_cantorFamily`). Here sets of natural
numbers are identified with sequences of zeros and ones. Let `X` be the least arithmetically closed
family that contains the sets `z i`, for `i` in `D`, and is closed under the given functions. Then
`X` contains an array `G i` of zeros and ones for every `i` in `D`, and the following is true
(`CorrelatedArrays.IsCorrelated`).

* In the rows that two arrays have in common, their sum modulo two is constant from some place on.
* Every `q` in `X` has a finite support in `D`. Let `i ≠ j`, and suppose that the sum of the
  characteristic functions of `q` and `q'` is equal to these constants in all common rows of the
  arrays `i` and `j`. Then `j` belongs to the support of `q`, or `i` to the support of `q'`. If a
  subset `D₀` of `D` is given, then the supports can be chosen such that the support of `q` is
  contained in `D₀` for all `q` in the family over `D₀`.

If `D` is the whole Cantor space, then `X` is a countable union of closed subsets of the Cantor
space.

The theorem has two applications, and both begin in the same way. Let `M` be a model that contains
the natural numbers and in which the arrays `G i` are continued, and let `h` be an element of `M`
that is larger than all natural numbers. The column of the array `G i` at the place `h` is a set
`q i` of natural numbers: the set of all `s` such that the entry at the place `(s, h)` is `1`. If
the arrays `i` and `j` behave in `M` as they do in `ℕ`, then the sum of `q i` and `q j` is equal to
the constants above. If all sets `q i` belong to `X`, then `j` is in the support of `q i`, or `i` is
in the support of `q j`. This is impossible for all pairs `i ≠ j`, because the supports are finite.
In `Formalized.P0030` this is used for Scott sets that are not standard systems of models of Peano
arithmetic, and in `Formalized.P0033` for expansions of the standard model without conservative
extensions.
-/

@[expose] public section

open Set Filter Cardinal
open P0027 (PrimrecClosed ArithClosed In)

namespace CorrelatedArrays

/-- **Correlated arrays with finite supports.** Let `X` be a family of sets of natural numbers. For
every `i` in `I` let `A i` be a set of natural numbers, and let `G i` be an array of zeros and ones.
For every `q` in `X` let `F q` be a finite subset of `I`, the *support* of `q`. We demand the
following.

* The sets `A i` and the codes of the arrays `G i` belong to `X`.
* Let `s` belong to `A i` and to `A j`. Then the sum, modulo two, of the rows `s` of `G i` and `G j`
  is constant from some place on. Let `ε i j s` be this constant.
* Let `i ≠ j`, and let `q` and `q'` be members of `X` such that the sum, modulo two, of their
  characteristic functions has the value `ε i j s` at every `s` in `A i ∩ A j`. Then `j` belongs to
  the support of `q`, or `i` belongs to the support of `q'`. -/
structure IsCorrelated {I : Type*} (X : Set (Set ℕ)) (A : I → Set ℕ) (G : I → ℕ → ℕ → Prop)
    (F : Set ℕ → Finset I) : Prop where
  rows_mem : ∀ i, A i ∈ X
  array_mem : ∀ i, {m : ℕ | G i m.unpair.1 m.unpair.2} ∈ X
  eventually_const : ∀ i j, ∀ s ∈ A i, s ∈ A j →
    (∀ᶠ k in atTop, (G i s k ↔ G j s k)) ∨ ∀ᶠ k in atTop, ¬(G i s k ↔ G j s k)
  mem_or_mem : ∀ i j, i ≠ j → ∀ q ∈ X, ∀ q' ∈ X,
    (∀ s ∈ A i, s ∈ A j → ∀ᶠ k in atTop, ((s ∈ q ↔ s ∈ q') ↔ (G i s k ↔ G j s k))) →
      j ∈ F q ∨ i ∈ F q'

theorem IsCorrelated.in_array {I : Type*} {X : Set (Set ℕ)} [PrimrecClosed X] {A : I → Set ℕ}
    {G : I → ℕ → ℕ → Prop} {F : Set ℕ → Finset I} (hG : IsCorrelated X A G F) (i : I) :
    In X fun p : ℕ × ℕ => G i p.1 p.2 :=
  ((P0027.in_mem.2 (hG.array_mem i)).comp (f := fun p : ℕ × ℕ => Nat.pair p.1 p.2)
    Primrec₂.natPair).congr fun p => by simp

/-- Finitely many members of an arithmetically closed family are the columns of one member. -/
theorem exists_columns {X : Set (Set ℕ)} [PrimrecClosed X] (x : ℕ → Set ℕ) (n : ℕ)
    (hx : ∀ i < n, x i ∈ X) : {m : ℕ | m.unpair.1 < n ∧ m.unpair.2 ∈ x m.unpair.1} ∈ X := by
  refine P0027.in_mem.1 ?_
  induction n with
  | zero =>
    have h : PrimrecPred fun m : ℕ => m ≠ m := (Primrec.eq.comp Primrec.id Primrec.id).not
    exact (In.prim h).congr fun m => by simp
  | succ n ih =>
    have h1 : Primrec fun m : ℕ => m.unpair.1 := Primrec.fst.comp Primrec.unpair
    have h2 : Primrec fun m : ℕ => m.unpair.2 := Primrec.snd.comp Primrec.unpair
    have h3 : In X fun m : ℕ => m.unpair.1 = n ∧ m.unpair.2 ∈ x n :=
      (In.prim (Primrec.eq.comp h1 (Primrec.const n))).and
        ((P0027.in_mem.2 (hx n n.lt_succ_self)).comp h2)
    refine ((ih fun i hi => hx i (hi.trans n.lt_succ_self)).or h3).congr fun m => ?_
    simp only [mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨h | h, h'⟩
      exacts [.inl ⟨h, h'⟩, .inr ⟨h, h ▸ h'⟩]
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      exacts [⟨.inl h, h'⟩, ⟨.inr h, h ▸ h'⟩]

/-- **Arithmetically closed families over a Cantor set.** Let countably many Borel functions `φ k`
be given, where `φ k` is a function of `n k` sets of natural numbers. Then there is a continuous
one-to-one function `z` from the Cantor space into itself with the following properties. For every
nonempty subset `D` of the Cantor space let `X D` be the least family of sets of natural numbers
that is arithmetically closed, closed under all functions `φ k`, and contains the set `z i` for
every `i` in `D`.

* If `D` is infinite, then the family `X D` has the same cardinality as `D`. It has correlated
  arrays `G i`, for `i` in `D`, with finite supports. The arrays do not depend on `D`. If `D₀` is a
  subset of `D`, then there are such supports for `X D` with the additional property that the
  members of `X D₀` have their supports in `D₀`.
* If `D` is the whole Cantor space, then `X D` is a countable union of closed subsets of the Cantor
  space. -/
theorem exists_cantorFamily {K : Type} [Countable K] {n : K → ℕ}
    {φ : ∀ k, (Fin (n k) → Set ℕ) → Set ℕ} (hφ : ∀ k, Measurable (φ k)) :
    ∃ (z A : (ℕ → Bool) → Set ℕ) (G : (ℕ → Bool) → ℕ → ℕ → Prop)
      (X : Set (ℕ → Bool) → Set (Set ℕ)),
      Continuous (fun i => seq (z i)) ∧ Function.Injective z ∧
      (∃ T : ℕ → Set (ℕ → Bool), (∀ l, IsClosed (T l)) ∧ ⋃ l, T l = seq '' X Set.univ) ∧
      ∀ D : Set (ℕ → Bool), D.Nonempty →
        IsLeast {Y | z '' D ⊆ Y ∧ ArithClosed Y ∧
          ∀ k (x : Fin (n k) → Set ℕ), (∀ i, x i ∈ Y) → φ k x ∈ Y} (X D) ∧
        (D.Infinite → #(X D) = #D) ∧
        ∀ D₀ ⊆ D, ∃ F : Set ℕ → Finset D,
          IsCorrelated (X D) (fun i : D => A i) (fun i : D => G i) F ∧
            ∀ q ∈ X D₀, ∀ i ∈ F q, (i : ℕ → Bool) ∈ D₀ := by
  classical
  have hV : Countable {V : ℕ → ℕ → Prop // PrimrecRel V} := P0027.countable_primrecRel.to_subtype
  let Φ : K ⊕ Bool ⊕ {V : ℕ → ℕ → Prop // PrimrecRel V} → Set ℕ → Set ℕ → Set ℕ := fun o p q =>
    match o with
    | .inl k => φ k fun i => {m | Nat.pair i m ∈ p}
    | .inr (.inl true) => pᶜ
    | .inr (.inl false) => p ∩ q
    | .inr (.inr V) => {n | ∃ v ∈ p, V.1 n v}
  have hp (m : ℕ) : Measurable fun p : Set ℕ × Set ℕ => m ∈ p.1 :=
    measurable_set_iff.1 measurable_fst m
  have hq (m : ℕ) : Measurable fun p : Set ℕ × Set ℕ => m ∈ p.2 :=
    measurable_set_iff.1 measurable_snd m
  have hΦ (o) : Measurable fun p : Set ℕ × Set ℕ => Φ o p.1 p.2 := by
    rcases o with k | (_ | _) | V
    · exact (hφ k).comp (measurable_pi_iff.2 fun i => measurable_set_iff.2 fun m => hp _)
    · exact measurable_set_iff.2 fun m => (hp m).and (hq m)
    · exact measurable_set_iff.2 fun m => (hp m).not
    · exact measurable_set_iff.2 fun m =>
        Measurable.exists fun v => (hp v).and measurable_const
  obtain ⟨C, t, g, hC, hg, key, T, hT, hTU⟩ := exists_points hΦ
  let z (i : ℕ → Bool) : Set ℕ := code C t (g i)
  let X (D : Set (ℕ → Bool)) : Set (Set ℕ) :=
    Set.range fun c : Expr (K ⊕ Bool ⊕ {V : ℕ → ℕ → Prop // PrimrecRel V}) D =>
      c.eval Φ fun i : D => z i
  have hz : Function.Injective z := by
    intro i j h
    by_contra hij
    refine (key i j hij (.var i) (.var j) fun s hi hj => ?_).elim
      (fun h => hij (Finset.mem_singleton.1 h).symm) fun h => hij (Finset.mem_singleton.1 h)
    obtain ⟨k, hk⟩ := (eventually_row_iff_row (t := t) hi hj).exists
    refine iff_of_true (iff_of_eq (congrArg (s ∈ ·) h)) (hk.1 ?_)
    rw [← two_mul_pair_add_one_mem_code, ← two_mul_pair_add_one_mem_code]
    exact iff_of_eq (congrArg (2 * Nat.pair s k + 1 ∈ ·) h)
  refine ⟨z, fun i => {s | (g i).1 ∈ C s}, fun i => row C t (g i), X, ?_, hz, ⟨T, hT, ?_⟩,
    fun D hD => ?_⟩
  · refine continuous_pi fun n => (continuous_bool_rng true).2 ?_
    have h := isClopen_setOf_mem_code hC (continuous_const (y := t)) hg n
    refine (congrArg IsClopen (Set.ext fun i => ?_)).mp h
    simp [z]
  · rw [hTU, ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact ⟨c.map fun i => ⟨i, trivial⟩, congrArg seq (Expr.eval_map Φ _ _ c)⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨c.map Subtype.val, congrArg seq (Expr.eval_map Φ _ _ c)⟩
  -- the closure properties of `X D`
  have hX (o) (p) (hp : p ∈ X D) (q) (hq : q ∈ X D) : Φ o p q ∈ X D := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨d, rfl⟩ := hq
    exact ⟨.app o c d, rfl⟩
  have hzX (i : D) : z i ∈ X D := ⟨.var i, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hD
  have hcompl (A) (hA : A ∈ X D) : Aᶜ ∈ X D := hX (.inr (.inl true)) A hA A hA
  have hinter (A) (hA : A ∈ X D) (B) (hB : B ∈ X D) : A ∩ B ∈ X D :=
    hX (.inr (.inl false)) A hA B hB
  have himage (V) (hV : PrimrecRel V) (A) (hA : A ∈ X D) : {n | ∃ v ∈ A, V n v} ∈ X D :=
    hX (.inr (.inr ⟨V, hV⟩)) A hA A hA
  have huniv : Set.univ ∈ X D := by
    have h := hcompl _ (hinter _ (hzX ⟨i₀, hi₀⟩) _ (hcompl _ (hzX ⟨i₀, hi₀⟩)))
    rwa [inter_compl_self, compl_empty] at h
  have hPX : PrimrecClosed (X D) := by
    refine ⟨fun A hA => ?_, hcompl, hinter, himage⟩
    have h := himage (fun n _ => n ∈ A) (hA.comp Primrec.fst) _ huniv
    simpa using h
  refine ⟨⟨⟨?_, hPX.arithClosed, fun k x hx => ?_⟩, ?_⟩, fun hD => le_antisymm ?_ ?_,
    fun D₀ hD₀ => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact hzX ⟨i, hi⟩
  · have h := exists_columns (X := X D) (fun i => if h : i < n k then x ⟨i, h⟩ else ∅) (n k)
      fun i hi => by simpa [hi] using hx ⟨i, hi⟩
    have h1 := hX (.inl k) _ h _ h
    have h2 : (fun i : Fin (n k) => {m | Nat.pair i m ∈ {m : ℕ | m.unpair.1 < n k ∧
        m.unpair.2 ∈ if h : m.unpair.1 < n k then x ⟨m.unpair.1, h⟩ else ∅}}) = x := by
      funext i
      ext m
      simp
    change φ k _ ∈ X D at h1
    rwa [h2] at h1
  · -- it is the least family with these properties
    rintro Y ⟨hzY, hY, hφY⟩ _ ⟨c, rfl⟩
    have hPY := hY.primrecClosed
    induction c with
    | var i => exact hzY ⟨i, i.2, rfl⟩
    | app o c d hc hd =>
      rcases o with k | (_ | _) | V
      · refine hφY k _ fun i => P0027.in_mem.1 ((P0027.in_mem.2 hc).comp
          (f := fun m : ℕ => Nat.pair i m) ?_)
        exact Primrec₂.natPair.comp (Primrec.const _) Primrec.id
      · exact hPY.inter _ hc _ hd
      · exact hPY.compl _ hc
      · exact hPY.image V.1 V.2 _ hc
  · have := hD.to_subtype
    exact mk_range_le.trans (Expr.mk_le.trans (max_le le_rfl (aleph0_le_mk D)))
  · exact mk_le_of_injective (f := fun i : D => (⟨z i, hzX i⟩ : X D)) fun i j h =>
      Subtype.ext (hz (congrArg Subtype.val h))
  · -- the correlated arrays
    have hF (q : Set ℕ) : ∃ S : Finset D, (q ∈ X D →
        ∃ c : Expr _ D, c.eval Φ (fun i : D => z i) = q ∧ c.supp = S) ∧
          (q ∈ X D₀ → ∀ i ∈ S, (i : ℕ → Bool) ∈ D₀) := by
      by_cases hq₀ : q ∈ X D₀
      · obtain ⟨c, rfl⟩ := hq₀
        refine ⟨_, fun _ => ⟨c.map (inclusion hD₀), Expr.eval_map Φ _ _ c, rfl⟩,
          fun _ i hi => ?_⟩
        rw [Expr.supp_map] at hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        exact j.2
      · by_cases hq : q ∈ X D
        · obtain ⟨c, hc⟩ := hq
          exact ⟨c.supp, fun _ => ⟨c, hc, rfl⟩, fun h => absurd h hq₀⟩
        · exact ⟨∅, fun h => absurd h hq, fun h => absurd h hq₀⟩
    choose F hF hF₀ using hF
    refine ⟨F, ⟨fun i => ?_, fun i => ?_, fun i j s hi hj => ?_, fun i j hij q hq q' hq' h => ?_⟩,
      hF₀⟩
    · have h : Primrec fun s : ℕ => 2 * s := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
      refine P0027.in_mem.1 (((P0027.in_mem.2 (hzX i)).comp h).congr fun s => ?_)
      exact two_mul_mem_code.symm
    · have h : Primrec fun m : ℕ => 2 * m + 1 :=
        Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      refine P0027.in_mem.1 (((P0027.in_mem.2 (hzX i)).comp h).congr fun m => ?_)
      have h1 := two_mul_pair_add_one_mem_code (C := C) (t := t) (y := g i) (s := m.unpair.1)
        (k := m.unpair.2)
      rw [Nat.pair_unpair] at h1
      exact h1.symm
    · have h := eventually_row_iff_row (t := t) hi hj
      by_cases hl : ((g i).2 s).lim = ((g j).2 s).lim
      · exact .inl (h.mono fun k hk => hk.2 hl)
      · exact .inr (h.mono fun k hk h' => hl (hk.1 h'))
    · obtain ⟨c, rfl, hc⟩ := hF q hq
      obtain ⟨d, rfl, hd⟩ := hF q' hq'
      rw [← hc, ← hd]
      have h1 := key i j (fun h => hij (Subtype.ext h)) (c.map Subtype.val) (d.map Subtype.val)
        fun s hi hj => ?_
      · simpa [Expr.supp_map] using h1
      · obtain ⟨k, h1, h2⟩ := ((h s hi hj).and (eventually_row_iff_row (t := t) hi hj)).exists
        rw [Expr.eval_map, Expr.eval_map]
        exact h1.trans h2

end CorrelatedArrays
