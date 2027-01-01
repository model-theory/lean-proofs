module

public import Formalized.Common.Forking
public import Formalized.P0045.Theory
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# P0045: the theory of the example is NTP₂

Let `A` be a generic coloured ultrametric space, and let `Φ` be a relation between `n`-tuples and
`l`-tuples of elements of `A` that is preserved by the finite partial isomorphisms that preserve
colours (`P0045.Space.Invariant`). We show that `Φ` does not have the tree property of the second
kind (`P0045.Space.IsSpace.not_exists_array`). Every formula `φ(x; y)` defines such a relation, and
so the theory `P0045.T` is NTP₂ (`P0045.isNTP2_T`).

The proof is a count, as in the paper. Let `b i j` be an array such that no tuple `x` satisfies
`Φ x (b i j)` for `k` indices `j` in the same row `i`. Consider the first `r` rows and the first `m`
columns, and let `V` be a finite closed set that contains all entries of this part of the array.

* The *colourless type* of a tuple over `V` describes its position in the space without the
  colours. In Lean, two tuples have the same colourless type over `V` if some finite partial
  isomorphism that is the identity on `V` maps one to the other (`P0045.Space.SameOver`). The
  number of colourless types of `n`-tuples over `V` is bounded by a polynomial in the size of `V`,
  and its degree depends only on `n` (`P0045.Space.IsSpace.exists_representatives`).
* Fix the colourless type of `x` over `V`, and a row `i`. Whether `Φ x (b i j)` holds depends only
  on the colours of a bounded number of balls. If we colour all balls at random, except those whose
  colour is determined by `V`, then we get again a tuple in `A`, because `A` is generic. If
  `Φ x (b i j)` is possible for this colourless type at all, then its probability is not less than
  a positive number `2 ^ (-D)`, which does not depend on `m`. But no tuple satisfies `Φ x (b i j)`
  for `k` indices `j`. So this relation is possible for at most `k * 2 ^ D` indices `j`
  (`P0045.Space.IsSpace.card_possible_le`). In Lean, the random colouring is replaced by a count
  over all colourings of a finite set (`P0045.card_le_of_forall_colouring`).
* So for every colourless type there are at most `(k * 2 ^ D) ^ r` functions `η` such that some `x`
  with this type satisfies `Φ x (b i (η i))` for all `i < r`. If `Φ` had the tree property of the
  second kind, then every one of the `m ^ r` functions `η` would occur for some type. This is
  impossible if `r` is larger than the degree of the polynomial and `m` is large.

The paper first applies a theorem of Chernikov, by which it suffices to consider a single variable
`x`, and then three rows are enough. Here `x` is a tuple, and more rows are used instead.
-/

@[expose] public section

namespace P0045

/-! ### Counting colourings -/

section Colouring

open Finset

/-- **Counting colourings.** For every `j` in the finite set `s` let a set `F j` of at most `D`
elements and a colouring `c j` of `F j` with two colours be given. If every colouring `χ` of the
whole set `W` agrees with at most `k` of them, then `s` has at most `k * 2 ^ D` elements. The reason
is that a random colouring agrees with `c j` on `F j` with probability at least `2 ^ (-D)`. -/
theorem card_le_of_forall_colouring {W : Type*} [DecidableEq W] (s : Finset ℕ) (F : ℕ → Finset W)
    (c : ℕ → W → Bool) (D k : ℕ) (hF : ∀ j ∈ s, #(F j) ≤ D)
    (h : ∀ χ : W → Bool, #{j ∈ s | ∀ w ∈ F j, χ w = c j w} ≤ k) : #s ≤ k * 2 ^ D := by
  -- only the elements of the finite set `W₀` matter
  set W₀ := s.biUnion F with hW₀
  let r : (W₀ → Bool) → ℕ → Prop := fun χ j => ∀ w : W₀, (w : W) ∈ F j → χ w = c j w
  have h₁ : ∀ χ : W₀ → Bool, #{j ∈ s | r χ j} ≤ k := fun χ => by
    refine (card_le_card fun j hj => ?_).trans
      (h fun w => if hw : w ∈ W₀ then χ ⟨w, hw⟩ else false)
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun w hw => ?_⟩
    have hw' : w ∈ W₀ := mem_biUnion.2 ⟨j, hj.1, hw⟩
    rw [dite_eq_left hw']
    exact hj.2 ⟨w, hw'⟩ hw
  -- the number of colourings of `W₀` that agree with `c j`
  have h₂ : ∀ j ∈ s, 2 ^ #W₀ ≤ #{χ : W₀ → Bool | r χ j} * 2 ^ D := fun j hj => by
    have e : ({χ : W₀ → Bool | r χ j} : Finset (W₀ → Bool)) =
        Fintype.piFinset fun w : W₀ => if (w : W) ∈ F j then {c j w} else univ := by
      ext χ
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, r]
      refine forall_congr' fun w => ?_
      split_ifs with hw <;> simp [hw]
    rw [e, Fintype.card_piFinset]
    calc 2 ^ #W₀ = ∏ w : W₀, (#(if (w : W) ∈ F j then {c j w} else univ : Finset Bool) *
          if (w : W) ∈ F j then 2 else 1) := by
          rw [prod_congr rfl (g := fun _ => 2) (fun w _ => by split_ifs <;> simp), prod_const,
            card_univ, Fintype.card_coe]
      _ ≤ _ := by
          rw [prod_mul_distrib]
          refine Nat.mul_le_mul_left _ ?_
          rw [prod_ite, prod_const, prod_const_one, mul_one]
          refine Nat.pow_le_pow_right two_pos (le_trans ?_ (hF j hj))
          exact card_le_card_of_injOn (fun w => (w : W)) (fun w hw => (mem_filter.1 hw).2)
            Subtype.val_injective.injOn
  have h₃ : ∑ j ∈ s, #{χ : W₀ → Bool | r χ j} = ∑ χ : W₀ → Bool, #{j ∈ s | r χ j} :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
  have h₄ : #s * 2 ^ #W₀ ≤ k * 2 ^ D * 2 ^ #W₀ := by
    calc #s * 2 ^ #W₀ = ∑ _j ∈ s, 2 ^ #W₀ := by rw [sum_const_nat fun _ _ => rfl]
      _ ≤ ∑ j ∈ s, #{χ : W₀ → Bool | r χ j} * 2 ^ D := sum_le_sum h₂
      _ = (∑ χ : W₀ → Bool, #{j ∈ s | r χ j}) * 2 ^ D := by rw [← sum_mul, h₃]
      _ ≤ (∑ _χ : W₀ → Bool, k) * 2 ^ D := Nat.mul_le_mul_right _ (sum_le_sum fun χ _ => h₁ χ)
      _ = k * 2 ^ D * 2 ^ #W₀ := by
          rw [sum_const_nat fun _ _ => rfl, card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe]
          ring
  exact Nat.le_of_mul_le_mul_right h₄ (by positivity)

end Colouring

namespace Space

variable {X : Type*} {A : Space X}

/-! ### Representatives of the colourless types -/

/-- The tuples `a` and `a'` have the same colourless type over `V`: a partial isomorphism that is
the identity on `V` maps `a` to `a'`. -/
def SameOver (A : Space X) (V : Set X) {ι : Type*} (a a' : ι → X) : Prop :=
  ∃ G, PIso A A G ∧ (∀ x ∈ V, (x, x) ∈ G) ∧ ∀ i, (a i, a' i) ∈ G

/-- The position of a height `x` with respect to a finite set `V` is that of an element of `V`, or
`x` lies below all heights of `V`; the second case is expressed by a point `w₀`. -/
theorem IsSpace.exists_position (hA : A.IsSpace) {w₀ : X} (hw₀ : ¬ A.le w₀ w₀) (x : X)
    (V : Finset X) : ∃ v, (v = w₀ ∨ v ∈ V) ∧ ∀ u ∈ V, (A.le u x ↔ A.le u v) := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨w₀, .inl rfl, by simp⟩
  | insert u V _ ih =>
    obtain ⟨v, hv, h⟩ := ih
    by_cases huv : A.le u x ↔ A.le u v
    · refine ⟨v, hv.imp_right (Finset.mem_insert_of_mem ·), fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact huv
      · exact h w hw
    -- now `v < u ≤ x`
    have hux : A.le u x := by
      by_contra hn
      have huv' : A.le u v := by tauto
      rcases hv with rfl | hv
      · exact hw₀ (hA.right huv')
      · exact hn (hA.trans huv' ((h v hv).2 (hA.right huv')))
    have hvu : ¬ A.le u v := by tauto
    refine ⟨u, .inr (Finset.mem_insert_self _ _), fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact iff_of_true hux (hA.left hux)
    · rw [h w hw]
      refine ⟨fun hwv => ?_, fun hwu => (h w hw).1 (hA.trans hwu hux)⟩
      exact hA.trans hwv ((hA.total (hA.left hux) (hA.right hwv)).resolve_left hvu)

/-- **Representatives for one element.** For a finite closed set `V` there is a finite closed set
`V'`, of bounded size, that contains an element of every colourless type over `V`. -/
theorem IsSpace.exists_representatives_one (hA : A.IsSpace) (hA' : A.IsGeneric) (V : Finset X)
    (hV : A.Closed V) : ∃ V' : Finset X, V ⊆ V' ∧ A.Closed V' ∧ V'.card ≤ 32 * (V.card + 1) ^ 4 ∧
      ∀ x, ∃ x₀ ∈ V', ∃ G, PIso A A G ∧ (∀ v ∈ V, (v, v) ∈ G) ∧ (x₀, x) ∈ G := by
  classical
  obtain ⟨w₀, hw₀⟩ := hA'.exists_point
  -- the height `h v` lies directly above `v`, and `h w₀` lies below all heights of `V`
  have hh : ∀ v, ∃ t, A.le t t ∧ (∀ u ∈ V, A.le u v → ¬ A.le t u) ∧
      ∀ u ∈ V, A.le u u → ¬ A.le u v → ¬ A.le u t := fun v => by
    obtain ⟨t, ht, h₁, h₂, -⟩ := hA'.exists_height {u ∈ (V : Set X) | A.le u v}
      {u ∈ (V : Set X) | A.le u u ∧ ¬ A.le u v} ∅ ∅ (V.finite_toSet.sep _) (V.finite_toSet.sep _)
      Set.finite_empty Set.finite_empty (fun _ h => hA.left h.2) (fun _ h => h.2.1)
      (fun s hs t ht hts => ht.2.2 (hA.trans hts hs.2)) (by simp) (by simp)
    exact ⟨t, ht, fun u hu huv => h₁ u ⟨hu, huv⟩, fun u hu hu' huv => h₂ u ⟨hu, hu', huv⟩⟩
  choose h hht h₁ h₂ using hh
  -- the point `w (a, s)` separates from `a` at `s`, and it is not closer to another point of `V`
  have hw : ∀ p : X × X, ∃ w, ¬ A.le p.1 p.1 → A.le p.2 p.2 → ¬ A.le w w ∧
      (∀ t, A.le t t → ¬ A.le p.2 t → A.E t w p.1) ∧ ∀ v ∈ V, ¬ A.E p.2 w v := fun p => by
    by_cases hp : ¬ A.le p.1 p.1 ∧ A.le p.2 p.2
    · obtain ⟨w, hw, hw₁, hw₂, -⟩ := hA'.exists_near p.1 p.2 hp.1 hp.2 V ∅ ∅ V.finite_toSet
        Set.finite_empty Set.finite_empty (by simp) (by simp) (by simp)
      exact ⟨w, fun _ _ => ⟨hw, hw₁, hw₂⟩⟩
    · exact ⟨w₀, fun h₁ h₂ => (hp ⟨h₁, h₂⟩).elim⟩
  choose w hw using hw
  set S := insert w₀ V with hS
  set H := S ∪ S.image h with hH
  set V₁ := H ∪ (S ×ˢ H).image w with hV₁
  have hScard : S.card ≤ V.card + 1 := Finset.card_insert_le _ _
  have hHcard : H.card ≤ 2 * (V.card + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := S) (f := h)
    omega
  have hV₁card : V₁.card ≤ 4 * (V.card + 1) ^ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₃ := Finset.card_image_le (s := S ×ˢ H) (f := w)
    rw [Finset.card_product] at h₃
    have h₄ := Nat.mul_le_mul hScard hHcard
    nlinarith
  obtain ⟨V', hV₁V', hV', hcard, -⟩ := hA.exists_closed V₁
  have hSV' : S ⊆ V' := (Finset.subset_union_left.trans Finset.subset_union_left).trans hV₁V'
  have hHV' : H ⊆ V' := Finset.subset_union_left.trans hV₁V'
  refine ⟨V', (Finset.subset_insert _ _).trans hSV', hV', ?_, fun x => ?_⟩
  · have h₅ : 1 ≤ 4 * (V.card + 1) ^ 2 := by nlinarith
    calc V'.card ≤ V₁.card + V₁.card ^ 2 := hcard
      _ ≤ 4 * (V.card + 1) ^ 2 + (4 * (V.card + 1) ^ 2) ^ 2 := by gcongr
      _ ≤ 32 * (V.card + 1) ^ 4 := by nlinarith
  have hdiag : PIso A A (diag (V : Set X)) := PIso.diag V.finite_toSet hV
  by_cases hxV : x ∈ V
  · exact ⟨x, hSV' (by simp [hS, hxV]), diag (V : Set X), hdiag, fun v hv => mem_diag hv,
      mem_diag hxV⟩
  -- the position of a height
  have hheight : ∀ s, A.le s s → ∃ s₀ ∈ H, PIso A A (insert (s₀, s) (diag (V : Set X))) := by
    intro s hs
    by_cases hsV : s ∈ V
    · refine ⟨s, by simp [hH, hS, hsV], ?_⟩
      rwa [Set.insert_eq_of_mem (mem_diag hsV)]
    obtain ⟨v, hv, hpos⟩ := hA.exists_position hw₀ s V
    refine ⟨h v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_),
      hdiag.insert_height hA hA (hht v) hs ?_⟩
    · rcases hv with rfl | hv
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hv
    · rintro _ ⟨u, hu, rfl⟩ hu'
      by_cases hus : A.le u s
      · have h₃ := h₁ v u hu ((hpos u hu).1 hus)
        exact ⟨iff_of_true ((hA.total (hht v) hu').resolve_left h₃) hus,
          iff_of_false h₃ fun hsu => hsV (hA.antisymm hus hsu ▸ hu)⟩
      · have h₃ := h₂ v u hu hu' fun h => hus ((hpos u hu).2 h)
        exact ⟨iff_of_false h₃ hus, iff_of_true ((hA.total (hht v) hu').resolve_right h₃)
          ((hA.total hs hu').resolve_right hus)⟩
  have hsub : ∀ (p : X × X), ∀ v ∈ V, (v, v) ∈ insert p (diag (V : Set X)) := fun p v hv =>
    Set.mem_insert_of_mem _ (mem_diag hv)
  by_cases hx : A.le x x
  · obtain ⟨s₀, hs₀, hG⟩ := hheight x hx
    exact ⟨s₀, hHV' hs₀, _, hG, hsub _, Set.mem_insert _ _⟩
  by_cases hpt : ∀ p ∈ diag (V : Set X), A.le p.1 p.1
  · exact ⟨w₀, hSV' (Finset.mem_insert_self _ _), _,
      hdiag.insert_point_of_forall_height hA hA hw₀ hx hpt, hsub _, Set.mem_insert _ _⟩
  push Not at hpt
  obtain ⟨_, ⟨a₀, ha₀, rfl⟩, ha₀'⟩ := hpt
  obtain ⟨a, ⟨ha, hap⟩, s, hs, hn⟩ :=
    hA.exists_nearest (F := {a ∈ (V : Set X) | ¬ A.le a a}) (b := x) (V.finite_toSet.sep _)
      ⟨a₀, ha₀, ha₀'⟩ (fun _ h => h.2) hx fun h => hxV h.1
  obtain ⟨s₀, hs₀, hG⟩ := hheight s hs.1
  have hsG : (s₀, s) ∈ insert (s₀, s) (diag (V : Set X)) := Set.mem_insert _ _
  have hs₀' : A.le s₀ s₀ := (hG.le_iff _ hsG _ hsG).2 hs.1
  obtain ⟨hw₁, hw₂, hw₃⟩ := hw (a, s₀) hap hs₀'
  refine ⟨w (a, s₀), hV₁V' (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_product.2 ⟨Finset.mem_insert_of_mem ha, hs₀⟩))), _,
    hG.insert_point hA hA hw₁ hx (a := (a, a)) (s := (s₀, s)) (hsub _ a ha) hsG hap
      (hA.isSep_of_near hs₀' hw₂ (hw₃ a ha)) hs ?_ ?_,
    fun v hv => Set.mem_insert_of_mem _ (hsub _ v hv), Set.mem_insert _ _⟩
  · rintro _ (rfl | ⟨v, hv, rfl⟩) hE
    · exact hA.E_point' hE hs₀'
    · exact hw₃ v hv hE
  · rintro _ (rfl | ⟨v, hv, rfl⟩) hE
    · exact hA.E_point' hE hs.1
    · exact hn v ⟨hv, hA.E_point' hE⟩ hE

/-- **Representatives for tuples.** For a finite closed set `V` there is a finite closed set `V'`
that contains a representative of every colourless type of `n`-tuples over `V`. The size of `V'` is
bounded by a polynomial in the size of `V`. -/
theorem IsSpace.exists_representatives (hA : A.IsSpace) (hA' : A.IsGeneric) (n : ℕ) :
    ∃ c e : ℕ, ∀ V : Finset X, A.Closed V → ∃ V' : Finset X, V ⊆ V' ∧ A.Closed V' ∧
      V'.card ≤ c * (V.card + 1) ^ e ∧
      ∀ a : Fin n → X, ∃ a₀ : Fin n → X, (∀ i, a₀ i ∈ V') ∧ A.SameOver V a₀ a := by
  induction n with
  | zero =>
    exact ⟨1, 1, fun V hV => ⟨V, subset_rfl, hV, by rw [pow_one]; omega, fun a =>
      ⟨a, fun i => i.elim0, diag (V : Set X), PIso.diag V.finite_toSet hV, fun x hx => mem_diag hx,
        fun i => i.elim0⟩⟩⟩
  | succ n ih =>
    obtain ⟨c, e, ih⟩ := ih
    refine ⟨32 * (c + 1) ^ 4, e * 4, fun V hV => ?_⟩
    obtain ⟨V₁, hVV₁, hV₁, hcard₁, h₁⟩ := ih V hV
    obtain ⟨V₂, hV₁V₂, hV₂, hcard₂, h₂⟩ := hA.exists_representatives_one hA' V₁ hV₁
    refine ⟨V₂, hVV₁.trans hV₁V₂, hV₂, hcard₂.trans ?_, fun a => ?_⟩
    · have h₃ : V₁.card + 1 ≤ (c + 1) * (V.card + 1) ^ e := by
        have := Nat.one_le_pow e (V.card + 1) (by omega)
        nlinarith
      calc 32 * (V₁.card + 1) ^ 4 ≤ 32 * ((c + 1) * (V.card + 1) ^ e) ^ 4 := by gcongr
        _ = 32 * (c + 1) ^ 4 * (V.card + 1) ^ (e * 4) := by ring
    · obtain ⟨a₁, ha₁, G, hG, hGV, hGa⟩ := h₁ (Fin.init a)
      obtain ⟨G₁, hGG₁, hG₁, -, x', hx'⟩ := hG.symm.forth hA hA hA' (a (Fin.last n))
      obtain ⟨x₀, hx₀, G₂, hG₂, hG₂V, hG₂x⟩ := h₂ x'
      have hG₁' : ∀ {x y : X}, (x, y) ∈ G → (x, y) ∈ Prod.swap ⁻¹' G₁ := fun {x y} h =>
        hGG₁ (show (y, x) ∈ Prod.swap ⁻¹' G from h)
      refine ⟨Fin.snoc (α := fun _ => X) a₁ x₀, fun i => ?_, relComp G₂ (Prod.swap ⁻¹' G₁),
        hG₂.comp hA hG₁.symm, fun x hx => ⟨x, hG₂V x (hVV₁ hx), hG₁' (hGV x hx)⟩, fun i => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hx₀
        · simpa using hV₁V₂ (ha₁ i)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · exact ⟨x', by simpa using hG₂x, hx'⟩
        · exact ⟨a₁ i, by simpa using hG₂V _ (ha₁ i), hG₁' (hGa i)⟩

/-! ### Changing the colours -/

/-- The relation `Φ` between tuples is **invariant**: the finite partial isomorphisms that preserve
colours preserve it. -/
def Invariant (A : Space X) {ι κ : Type*} (Φ : (ι → X) → (κ → X) → Prop) : Prop :=
  ∀ G, PIso A A G → Coloured A A G → ∀ a a' b b', (∀ i, (a i, a' i) ∈ G) →
    (∀ i, (b i, b' i) ∈ G) → Φ a b → Φ a' b'

/-- The space `A` with new colours. -/
def recolour (A : Space X) (R' : X → X → Prop) : Space X := { A with R := R' }

/-- A space with new colours is a coloured ultrametric space if the new colours are colours of
balls. -/
theorem IsSpace.recolour (hA : A.IsSpace) {R' : X → X → Prop}
    (h₁ : ∀ {u t}, R' u t → A.E t u u) (h₂ : ∀ {t u v}, A.E t u v → R' u t → R' v t) :
    (A.recolour R').IsSpace :=
  { hA with
    R_point := fun h => hA.E_point (h₁ h)
    R_height := fun h => hA.E_height (h₁ h)
    R_congr := h₂ }

/-- The condition on a partial isomorphism does not depend on the colours. -/
theorem PIso.recolour {G : Set (X × X)} (h : PIso A A G) (R' : X → X → Prop) :
    PIso (A.recolour R') A G :=
  ⟨h.finite, h.eq_iff, h.le_iff, h.E_iff, h.sep⟩

/-- The ball of height `t` around `u`, together with its height. -/
def ball (A : Space X) (t u : X) : X × Set X := (t, {v | A.E t u v})

/-- Two points in the same ball of height `t` give the same ball. -/
theorem IsSpace.ball_congr (hA : A.IsSpace) {t u v : X} (h : A.E t u v) :
    A.ball t u = A.ball t v :=
  Prod.ext rfl (Set.ext fun _ => ⟨hA.E_trans (hA.E_symm h), hA.E_trans h⟩)

/-- New colours for the space `A`: a ball keeps its colour if it has a height in `V` and contains a
point of `V`. All other balls get the colour that is given by `χ`. -/
def mixedColour (A : Space X) (V : Set X) (χ : X × Set X → Bool) (u t : X) : Prop :=
  A.E t u u ∧ ((t ∈ V ∧ ∃ v ∈ V, A.E t u v) → A.R u t) ∧
    (¬ (t ∈ V ∧ ∃ v ∈ V, A.E t u v) → χ (A.ball t u) = true)

/-- The space with the colours `P0045.Space.mixedColour` is a coloured ultrametric space. -/
theorem IsSpace.mixedColour (hA : A.IsSpace) (V : Set X) (χ : X × Set X → Bool) :
    (A.recolour (A.mixedColour V χ)).IsSpace :=
  hA.recolour (fun h => h.1) fun {t u v} h ⟨_, h₁, h₂⟩ => by
    have key : (t ∈ V ∧ ∃ x ∈ V, A.E t u x) ↔ (t ∈ V ∧ ∃ x ∈ V, A.E t v x) :=
      and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ =>
        ⟨hA.E_trans (hA.E_symm h), hA.E_trans h⟩
    refine ⟨hA.E_trans (hA.E_symm h) h, fun h₃ => hA.R_congr h (h₁ (key.2 h₃)), fun h₃ => ?_⟩
    rw [← hA.ball_congr h]
    exact h₂ fun h₄ => h₃ (key.1 h₄)

/-- Let `b` be a tuple from `V`, let `x` satisfy `Φ x b`, and let `a` have the same colourless type
over `V` as `x`. Then there are a set `F` of at most `((n + l) + (n + l) ^ 2) ^ 2` balls and a
colouring `c` of these balls with the following property. Suppose that `A` gets new colours, given
by a function `χ` that agrees with `c` on `F`. If `a` in the space with the new colours corresponds
to the tuple `y` in `A`, over `V`, then `Φ y b` holds. -/
theorem IsSpace.exists_balls (hA : A.IsSpace) {n l : ℕ} {Φ : (Fin n → X) → (Fin l → X) → Prop}
    (hΦ : A.Invariant Φ) {V : Set X} {a x : Fin n → X} {b : Fin l → X} (hb : ∀ i, b i ∈ V)
    (hx : A.SameOver V a x) (hxb : Φ x b) :
    ∃ (F : Finset (X × Set X)) (c : X × Set X → Bool), F.card ≤ (n + l + (n + l) ^ 2) ^ 2 ∧
      ∀ χ : X × Set X → Bool, (∀ w ∈ F, χ w = c w) → ∀ (G' : Set (X × X)) (y : Fin n → X),
        PIso (A.recolour (A.mixedColour V χ)) A G' →
        Coloured (A.recolour (A.mixedColour V χ)) A G' → (∀ v ∈ V, (v, v) ∈ G') →
        (∀ i, (a i, y i) ∈ G') → Φ y b := by
  classical
  obtain ⟨G, hG, hGV, hGa⟩ := hx
  -- the closure `V₁` of the set of the entries of `a` and `b` lies in the domain of `G`
  obtain ⟨V₁, hV₁, hV₁', hcard, hmem⟩ :=
    hA.exists_closed (Finset.univ.image a ∪ Finset.univ.image b)
  have hcard₀ : (Finset.univ.image a ∪ Finset.univ.image b).card ≤ n + l := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
      exact Finset.card_image_le.trans (by simp)
  have hdom₀ : ∀ u ∈ Finset.univ.image a ∪ Finset.univ.image b, ∃ u₁, (u, u₁) ∈ G := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    · exact ⟨_, hGa i⟩
    · exact ⟨_, hGV _ (hb i)⟩
  have hdom : ∀ u ∈ V₁, ∃ u₁, (u, u₁) ∈ G := by
    intro d hd
    rcases hmem d hd with hd | ⟨u, hu, v, hv, hu', hv', huv, hs⟩
    · exact hdom₀ d hd
    · obtain ⟨u₁, hu₁⟩ := hdom₀ u hu
      obtain ⟨v₁, hv₁⟩ := hdom₀ v hv
      obtain ⟨⟨d', d₁⟩, hd₁, hs', -⟩ := hG.sep _ hu₁ _ hv₁ hu' hv' huv
      obtain rfl : d = d' := hs.unique hA hs'
      exact ⟨d₁, hd₁⟩
  refine ⟨(V₁ ×ˢ V₁).image fun p => A.ball p.1 p.2,
    fun w => decide (∃ p ∈ G, ∃ q ∈ G, w = A.ball q.1 p.1 ∧ A.R p.2 q.2), ?_,
    fun χ hχ G' y hG' hc hG'V hG'a => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, ← sq]
    refine Nat.pow_le_pow_left (hcard.trans ?_) 2
    exact Nat.add_le_add hcard₀ (Nat.pow_le_pow_left hcard₀ 2)
  -- the restriction of `G` to `V₁` preserves the new colours
  have hG₁ := (hG.restrict hA hV₁').recolour (A.mixedColour V χ)
  have hc₁ : Coloured (A.recolour (A.mixedColour V χ)) A {p ∈ G | p.1 ∈ V₁} := by
    rintro ⟨u, u₁⟩ ⟨hu, huV⟩ ⟨t, t₁⟩ ⟨ht, htV⟩
    change A.mixedColour V χ u t ↔ A.R u₁ t₁
    have hE : A.E t u u ↔ A.E t₁ u₁ u₁ := hG.E_iff _ ht _ hu _ hu
    by_cases htu : A.E t u u
    swap
    · refine iff_of_false (fun h => htu h.1) fun h => htu (hE.2 ?_)
      exact hA.E_refl (hA.R_height h) (hA.R_point h)
    by_cases hV : t ∈ V ∧ ∃ v ∈ V, A.E t u v
    · have h₁ : A.mixedColour V χ u t ↔ A.R u t :=
        ⟨fun h => h.2.1 hV, fun h => ⟨htu, fun _ => h, fun h' => (h' hV).elim⟩⟩
      obtain ⟨htV, v, hv, huv⟩ := hV
      obtain rfl : t = t₁ := (hG.eq_iff _ (hGV t htV) _ ht).1 rfl
      have huv' : A.E t u₁ v := (hG.E_iff _ ht _ hu _ (hGV v hv)).1 huv
      rw [h₁]
      exact ⟨fun h => hA.R_congr (hA.E_trans huv (hA.E_symm huv')) h,
        fun h => hA.R_congr (hA.E_trans huv' (hA.E_symm huv)) h⟩
    · have h₁ : A.mixedColour V χ u t ↔ χ (A.ball t u) = true :=
        ⟨fun h => h.2.2 hV, fun h => ⟨htu, fun h' => (hV h').elim, fun _ => h⟩⟩
      rw [h₁, hχ _ (Finset.mem_image.2 ⟨(t, u), Finset.mem_product.2 ⟨htV, huV⟩, rfl⟩),
        decide_eq_true_iff]
      refine ⟨?_, fun h => ⟨_, hu, _, ht, rfl, h⟩⟩
      rintro ⟨⟨u', u₁'⟩, hu', ⟨t', t₁'⟩, ht', hb', hR⟩
      obtain rfl : t = t' := congrArg Prod.fst hb'
      obtain rfl : t₁ = t₁' := (hG.eq_iff _ ht _ ht').1 rfl
      have huu : u ∈ (A.ball t u').2 := hb' ▸ htu
      exact hA.R_congr ((hG.E_iff _ ht _ hu' _ hu).1 huu) hR
  have hsp := hA.mixedColour V χ
  have haV : ∀ i, a i ∈ V₁ := fun i => hV₁ (Finset.mem_union_left _ (by simp))
  have hbV : ∀ i, b i ∈ V₁ := fun i => hV₁ (Finset.mem_union_right _ (by simp))
  exact hΦ _ (hG₁.symm.comp hsp hG') (hc₁.symm.comp hc) x y b b
    (fun i => ⟨a i, ⟨hGa i, haV i⟩, hG'a i⟩) (fun i => ⟨b i, ⟨hGV _ (hb i), hbV i⟩, hG'V _ (hb i)⟩)
    hxb

/-- **Possible columns.** Let `Φ` be an invariant relation in a generic space, let `V` be a finite
closed set, and let `b j` be tuples from `V` such that no tuple `y` satisfies `Φ y (b j)` for `k`
indices `j`. Let `a` be a tuple. Then the number of indices `j` for which some tuple `x` with the
same colourless type over `V` as `a` satisfies `Φ x (b j)` is bounded by a number that depends only
on `k` and on the lengths of the tuples. -/
theorem IsSpace.card_possible_le (hA : A.IsSpace) (hA' : A.IsGeneric) {n l : ℕ}
    {Φ : (Fin n → X) → (Fin l → X) → Prop} (hΦ : A.Invariant Φ) {V : Finset X} (hV : A.Closed V)
    {s : Finset ℕ} {b : ℕ → Fin l → X} (hb : ∀ j ∈ s, ∀ i, b j i ∈ V) {k : ℕ}
    (hk : ∀ J : Finset ℕ, J.card = k → ¬ ∃ y, ∀ j ∈ J, Φ y (b j)) {a : Fin n → X}
    (ha : ∀ j ∈ s, ∃ x, A.SameOver V a x ∧ Φ x (b j)) :
    s.card ≤ k * 2 ^ (n + l + (n + l) ^ 2) ^ 2 := by
  classical
  have key : ∀ j, ∃ (F : Finset (X × Set X)) (c : X × Set X → Bool), j ∈ s →
      F.card ≤ (n + l + (n + l) ^ 2) ^ 2 ∧ ∀ χ : X × Set X → Bool, (∀ w ∈ F, χ w = c w) →
        ∀ (G' : Set (X × X)) (y : Fin n → X), PIso (A.recolour (A.mixedColour V χ)) A G' →
          Coloured (A.recolour (A.mixedColour V χ)) A G' → (∀ v ∈ (V : Set X), (v, v) ∈ G') →
          (∀ i, (a i, y i) ∈ G') → Φ y (b j) := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨x, hx, hxb⟩ := ha j hj
      obtain ⟨F, c, h⟩ := hA.exists_balls hΦ (hb j hj) hx hxb
      exact ⟨F, c, fun _ => h⟩
    · exact ⟨∅, fun _ => false, fun h => (hj h).elim⟩
  choose F c h using key
  refine card_le_of_forall_colouring s F c _ k (fun j hj => (h j hj).1) fun χ => ?_
  -- a tuple `y` in `A` that corresponds to `a` in the space with the colours that are given by `χ`
  have hc : Coloured (A.recolour (A.mixedColour V χ)) A (diag (V : Set X)) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨t, ht, rfl⟩
    refine ⟨fun h => h.2.1 ⟨ht, u, hu, h.1⟩, fun h => ?_⟩
    have hE := hA.E_refl (hA.R_height h) (hA.R_point h)
    exact ⟨hE, fun _ => h, fun h' => (h' ⟨ht, u, hu, hE⟩).elim⟩
  obtain ⟨G', hVG', hG', hc', y, hy⟩ := ((PIso.diag V.finite_toSet hV).recolour
    (A.mixedColour V χ)).forth_tuple (hA.mixedColour V χ) hA hA' a
  by_contra hlt
  obtain ⟨J, hJ, hJk⟩ := Finset.exists_subset_card_eq (not_le.1 hlt).le
  refine hk J hJk ⟨y, fun j hj => ?_⟩
  obtain ⟨hjs, hjχ⟩ := Finset.mem_filter.1 (hJ hj)
  exact (h j hjs).2 χ hjχ G' y hG' (hc' hc) (fun v hv => hVG' (mem_diag hv)) hy

/-! ### There are no arrays -/

/-- **An invariant relation `Φ` in a generic space does not have the tree property of the second
kind.** There is no array of tuples `b i j` such that no tuple satisfies `Φ a (b i j)` for `k`
indices `j` in one row `i`, but for every choice of one column in each row some tuple satisfies the
chosen relations of the first `m` rows. -/
theorem IsSpace.not_exists_array (hA : A.IsSpace) (hA' : A.IsGeneric) {n l : ℕ}
    {Φ : (Fin n → X) → (Fin l → X) → Prop} (hΦ : A.Invariant Φ) {k : ℕ} {b : ℕ → ℕ → Fin l → X}
    (hrow : ∀ (i : ℕ) (J : Finset ℕ), J.card = k → ¬ ∃ a, ∀ j ∈ J, Φ a (b i j)) :
    ¬ ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a, ∀ i < m, Φ a (b i (f i)) := by
  classical
  intro hpath
  obtain ⟨c, e, hrep⟩ := hA.exists_representatives hA' n
  set K := k * 2 ^ (n + l + (n + l) ^ 2) ^ 2 with hK
  -- the numbers of rows and columns
  set r := 2 * e * n + 1 with hr
  set C := r * l + (r * l) ^ 2 + 1 with hC
  have key : ∀ m, 1 ≤ m → m ^ r ≤ K ^ r * (c * (C * m ^ 2) ^ e) ^ n := by
    intro m hm
    -- a closed set `V` that contains all entries of the array
    obtain ⟨V, hEV, hV, hVcard, -⟩ := hA.exists_closed
      ((Finset.range r ×ˢ Finset.range m ×ˢ (Finset.univ : Finset (Fin l))).image
        fun p => b p.1 p.2.1 p.2.2)
    have hEcard : ((Finset.range r ×ˢ Finset.range m ×ˢ (Finset.univ : Finset (Fin l))).image
        fun p => b p.1 p.2.1 p.2.2).card ≤ r * l * m := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      ring
    have hbV : ∀ i < r, ∀ j < m, ∀ t, b i j t ∈ V := fun i hi j hj t => hEV
      (Finset.mem_image.2 ⟨(i, j, t), by simp [hi, hj], rfl⟩)
    have hVcard' : V.card + 1 ≤ C * m ^ 2 := by
      have h₁ : m ≤ m ^ 2 := by nlinarith
      calc V.card + 1 ≤ r * l * m + (r * l * m) ^ 2 + 1 := by
            refine Nat.add_le_add_right (hVcard.trans ?_) 1
            exact Nat.add_le_add hEcard (Nat.pow_le_pow_left hEcard 2)
        _ ≤ r * l * m ^ 2 + (r * l) ^ 2 * m ^ 2 + 1 * m ^ 2 := by
            rw [mul_pow]
            gcongr
            omega
        _ = C * m ^ 2 := by rw [hC]; ring
    obtain ⟨V', -, -, hV'card, hV'⟩ := hrep V hV
    have hV'card' : V'.card ≤ c * (C * m ^ 2) ^ e := hV'card.trans (by gcongr)
    -- for every path `η` a tuple that satisfies the relations on the path, and its representative
    have hη : ∀ η : Fin r → Fin m, ∃ a₀ : Fin n → V', ∃ x,
        A.SameOver (V : Set X) (fun i => (a₀ i : X)) x ∧ ∀ i : Fin r, Φ x (b i (η i)) := by
      intro η
      obtain ⟨x, hx⟩ := hpath (fun i => if h : i < r then η ⟨i, h⟩ else 0) r
      obtain ⟨a₀, ha₀, h⟩ := hV' x
      exact ⟨fun i => ⟨a₀ i, ha₀ i⟩, x, h, fun i => by simpa using hx i i.2⟩
    choose g hg using hη
    have hcount := Finset.card_le_mul_card_image_of_maps_to (f := g) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (K ^ r) fun a₀ _ => by
        -- the paths with the representative `a₀`
        refine (Finset.card_le_card (t := Fintype.piFinset fun i : Fin r =>
          {j : Fin m | ∃ x, A.SameOver (V : Set X) (fun i => (a₀ i : X)) x ∧ Φ x (b i j)})
          fun η hη => ?_).trans ?_
        · rw [Finset.mem_filter] at hη
          simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨x, hx, hx'⟩ := hg η
          rw [hη.2] at hx
          exact fun i => ⟨x, hx, hx' i⟩
        · rw [Fintype.card_piFinset]
          refine (Finset.prod_le_pow_card _ _ K fun i _ => ?_).trans (by simp)
          refine le_trans ?_ (hA.card_possible_le hA' hΦ hV (s := {j ∈ Finset.range m |
            ∃ x, A.SameOver (V : Set X) (fun i => (a₀ i : X)) x ∧ Φ x (b i j)})
            (fun j hj => hbV i i.2 j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)) (hrow i)
            fun j hj => (Finset.mem_filter.1 hj).2)
          refine Finset.card_le_card_of_injOn (fun j => (j : ℕ)) (fun j hj => ?_)
            Fin.val_injective.injOn
          have hj' := (Finset.mem_filter.1 hj).2
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 j.2, hj'⟩
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcount
    exact hcount.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV'card' n))
  -- for large `m` this is false
  set B := K ^ r * c ^ n * C ^ (e * n) with hB
  have h₁ := key (B + 1) (by omega)
  have h₂ : ∀ M, K ^ r * (c * (C * M ^ 2) ^ e) ^ n =
      K ^ r * c ^ n * C ^ (e * n) * M ^ (2 * e * n) := fun M => by
    simp only [mul_pow, ← pow_mul, mul_assoc]
  rw [h₂, ← hB, hr, pow_succ, mul_comm] at h₁
  have h₃ := Nat.le_of_mul_le_mul_right h₁ (by positivity)
  omega

end Space

open FirstOrder in
/-- **The theory `T` is NTP₂.** -/
theorem isNTP2_T : T.IsNTP2 := by
  rintro n l φ ⟨U, _, _, _, k, b, hrow, hpath⟩
  have hU := isSpace_of_model U
  have hU' := isGeneric_of_model U
  refine hU.not_exists_array hU' (Φ := fun a b => φ.Realize (Sum.elim a b)) ?_ hrow hpath
  intro G hG hc a a' b b' ha hb h
  exact (hG.realize_boundedFormula_iff hU hU' hU hU' φ hc _ _ _ _ (Sum.rec ha hb)
    fun i => i.elim0).1 h

end P0045
