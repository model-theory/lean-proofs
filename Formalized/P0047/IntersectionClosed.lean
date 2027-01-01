module

public import Formalized.Common.IndependenceProperty
public import Formalized.P0047.Uniform
import Formalized.Common.IndependenceSentence
import Mathlib.Data.Fintype.Lattice

/-!
# P0047: families of subgroups that are closed under intersections

Let `Γ` be a group that is definable in a model `𝕄` of an NTP₂ theory, or in `𝕄^eq`, and let
`φ(x; y)` be a formula such that all formulas `φ(x; a)` define subgroups of `Γ`. Suppose that the
intersection of any two of these subgroups is again one of them. Then the formula `φ` does not have
the independence property.

T. Clausen proved this for normal subgroups (*Dp-minimal profinite groups and valuations on the
integers*, 2020, arXiv:2008.08797v1, Proposition 6.13). There `x` is a single variable, and `x` and
`y` range over the group. Question 6.14 of the same paper is whether the statement is true without
any assumption on normality. The theorems of this file show that it is.

* `P0047.exists_forall_exists_iInf_le`: there is a number `r` such that among any `r` members of
  such a family one contains the intersection of all the others. The number `r` depends only on the
  theory and on the formulas. This is the condition of J. T. Baldwin and J. Saxl (*Logical stability
  in group theory*, J. Austral. Math. Soc. Ser. A 21 (1976), 267–276): every intersection of
  finitely many members is already the intersection of fewer than `r` of them.
* `P0047.not_hasIndependenceProperty`: the formula `φ` does not have the independence property in
  the theory of `𝕄`.
* `P0047.not_hasIndependenceProperty_of_definable`: the same for a definable set of tuples with a
  definable group operation.

## The proof

By the chain condition (`P0047.exists_forall_encard_lt`) there is a number `n ≥ 2` with the
following property. If `H₁, …, Hₙ` are members of the family, then there is an `i` such that the
intersection of all `Hₗ` has index less than `n` in the intersection of all `Hₗ` with `l ≠ i`. We
put `r = n²`.

Suppose that `Nᵢⱼ`, for `i, j ≤ n`, are members of the family and that none of them contains the
intersection of all the others. Then there are elements `gᵢⱼ` such that `gᵢⱼ` does not belong to
`Nᵢⱼ`, but to all the others. Let `Hᵢ` be the intersection of `Nᵢ₁, …, Nᵢₙ`. It belongs to the
family. We fix `i`. The elements `gᵢ₁, …, gᵢₙ` belong to all `Hₗ` with `l ≠ i`. Let `j ≠ k`. Then
`gᵢⱼ` belongs to `Nᵢₖ`, but `gᵢₖ` does not. So these two elements lie in different left cosets of
`Nᵢₖ`, and hence in different left cosets of the intersection of all `Hₗ`. Therefore this
intersection has index at least `n` in the intersection of all `Hₗ` with `l ≠ i`. This is true for
every `i`, a contradiction.

If `φ` has the independence property, then there are `r` members of the family such that for each of
them some element of the group belongs to all the others, but not to this one. This contradicts what
we have just proved.
-/

@[expose] public section

universe u v w w' w''

open FirstOrder FirstOrder.Language Set

namespace P0047

variable {L : Language.{u, v}} {T : L.Theory}

/-- If `K'` contains `n` elements that belong to different left cosets of `K`, then the index of
`K ∩ K'` in `K'` is infinite or at least `n`. This is the converse of
`P0047.exists_forall_inv_mul_notMem`. -/
theorem relIndex_eq_zero_or_le {Γ : Type*} [Group Γ] {K K' : Subgroup Γ} {n : ℕ} {b : Fin n → Γ}
    (hb : ∀ j, b j ∈ K') (hb' : ∀ j j', j ≠ j' → (b j)⁻¹ * b j' ∉ K) :
    K.relIndex K' = 0 ∨ n ≤ K.relIndex K' := by
  refine or_iff_not_imp_left.2 fun h => ?_
  have : (K.subgroupOf K').FiniteIndex := ⟨h⟩
  let f (j : Fin n) : K' ⧸ K.subgroupOf K' := QuotientGroup.mk ⟨b j, hb j⟩
  have hf : Function.Injective f := fun j j' hj => by
    by_contra hjj'
    exact hb' j j' hjj' (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hj))
  exact (Nat.card_fin n).symm.trans_le (Nat.card_le_card_of_injective f hf)

/-- **The condition of Baldwin and Saxl.** Let `T` be an NTP₂ theory, let `F` be formulas for a
group, and let `φ(x; y)` be a formula, all in finitely many variables. Then there is a number
`r ≥ 2` with the following property. Let `Γ` be a group that is defined by the formulas `F` with
some parameters in a model of `T`, and let `H i`, for `i ∈ I`, be subgroups of `Γ` that are defined
by the formulas `φ(x; a i)`. Suppose that the intersection of any two of them is again one of them.
Then among any `r` of these subgroups there is one that contains the intersection of all the
others. -/
theorem exists_forall_exists_iInf_le (hT : T.IsNTP2) {κ π β : Type*} [Finite κ] [Finite π]
    [Finite β] (F : L.GroupFormulas κ π) (φ : L.Formula (κ ⊕ β)) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : π → M)
      (Γ : Type w') [Group Γ] (proj : (κ → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → β → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        (∀ i i', ∃ k, H k = H i ⊓ H i') →
        ∀ b : Fin r → I, ∃ j, (⨅ i ≠ j, H (b i)) ≤ H (b j) := by
  obtain ⟨n, hn, key⟩ := exists_forall_encard_lt.{u, v, w, w', 0} hT F φ
  refine ⟨n * n, by nlinarith, fun M _ _ _ c Γ _ proj hF I a H hH hinf b => ?_⟩
  by_contra! hb
  -- the subgroups `N (i, j)` and the elements `g (i, j)`
  let N (l : Fin n × Fin n) : Subgroup Γ := H (b (finProdFinEquiv l))
  have hN (l : Fin n × Fin n) : ∃ g, (∀ l' ≠ l, g ∈ N l') ∧ g ∉ N l := by
    obtain ⟨g, hg, hg'⟩ := not_le_iff_exists_mem_notMem.1 (hb (finProdFinEquiv l))
    simp only [Subgroup.mem_iInf] at hg
    exact ⟨g, fun l' hl => hg _ (finProdFinEquiv.injective.ne hl), hg'⟩
  choose g hg hg' using hN
  -- the intersection of `N (i, j)` for all `j` belongs to the family
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hD (i : Fin n) : ∃ k, H k = ⨅ j, N (i, j) := by
    rw [← Finset.inf_univ_eq_iInf, ← Finset.inf'_eq_inf Finset.univ_nonempty]
    refine Finset.inf'_induction (p := (· ∈ range H)) _ _ ?_ fun j _ => mem_range_self _
    rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩
    exact hinf i i'
  choose k hk using hD
  have hg₁ (i j l : Fin n) (hl : l ≠ i) : g (i, j) ∈ H (k l) := by
    rw [hk, Subgroup.mem_iInf]
    exact fun j' => hg _ _ fun h => hl (congrArg Prod.fst h)
  have hg₂ (i j j' : Fin n) (hj : j ≠ j') : (g (i, j))⁻¹ * g (i, j') ∉ H (k i) := by
    rw [hk, Subgroup.mem_iInf]
    have : g (i, j) ∈ N (i, j') := hg _ _ fun h => hj (congrArg Prod.snd h).symm
    exact fun h => hg' (i, j') (((N (i, j')).mul_mem_cancel_left (inv_mem this)).1 (h j'))
  -- all `n` indices are large for the family of these intersections
  refine (key M c Γ proj hF (Fin n) (fun i => a (k i)) (fun i => H (k i)) fun i => hH _).not_ge ?_
  rw [show {i | _} = (univ : Set (Fin n)) from eq_univ_of_forall fun i =>
    relIndex_eq_zero_or_le (b := fun j => g (i, j)) (fun j => ?_) fun j j' hj h =>
      hg₂ i j j' hj (Subgroup.mem_iInf.1 h i)]
  · simp
  · simp only [Subgroup.mem_iInf]
    exact fun l hl => hg₁ i j l hl

/-- **Families that are closed under intersections: the subgroups need not be normal.** Let `𝕄` be a
model of an NTP₂ theory, let `Γ` be a group that is definable in `𝕄` or in `𝕄^eq`, and let `φ(x; y)`
be a formula. Suppose that for every tuple `a` the formula `φ(x; a)` defines a subgroup `H a` of
`Γ`: a tuple `x` satisfies it if and only if `x` represents an element of `H a`. Suppose that the
intersection of any two of these subgroups is again one of them. Then `φ` does not have the
independence property in the theory of `𝕄`. -/
theorem not_hasIndependenceProperty (hT : T.IsNTP2) {𝕄 : Type w} [L.Structure 𝕄] [Nonempty 𝕄]
    [𝕄 ⊨ T] {Γ : Type w'} [Group Γ] (G : L.InterpGroup 𝕄 Γ) {m : ℕ}
    (φ : L.Formula (Fin G.n ⊕ Fin m)) (H : (Fin m → 𝕄) → Subgroup Γ)
    (hH : ∀ a x, φ.Realize (Sum.elim x a) ↔ x ∈ G.carrier ∧ G.proj x ∈ H a)
    (hinf : ∀ a b, ∃ c, H c = H a ⊓ H b) : ¬ (L.completeTheory 𝕄).HasIndependenceProperty φ := by
  intro h
  obtain ⟨k, c, F, hF, hFG⟩ := G.exists_defines
  obtain ⟨r, hr, key⟩ := exists_forall_exists_iInf_le.{u, v, w, w', w} hT F φ
  -- the independence property for `r` tuples is expressed by a sentence, and so it holds in `𝕄`
  obtain ⟨b, hb⟩ : φ.HasIndependencePropertyAt 𝕄 r := by
    obtain ⟨N, _, _, _, hN⟩ := h r
    rw [← φ.realize_independenceSentence, realize_iff_of_model_completeTheory 𝕄 N] at hN
    exact (φ.realize_independenceSentence r 𝕄).1 hN
  obtain ⟨j, hj⟩ := key 𝕄 c Γ G.proj hF _ id H
    (fun a x hx => ⟨fun hxH => (hH a x).2 ⟨(hFG x).1 hx, hxH⟩, fun hφ => ((hH a x).1 hφ).2⟩) hinf b
  -- a tuple that satisfies `φ(x; b i)` for all `i ≠ j`, but not for `i = j`
  obtain ⟨x, hx⟩ := hb {i | i ≠ j}
  have hx' (i : Fin r) (hi : i ≠ j) : x ∈ G.carrier ∧ G.proj x ∈ H (b i) :=
    (hH _ _).1 ((hx i).2 hi)
  obtain ⟨i, hi⟩ : ∃ i, i ≠ j :=
    have := Fin.nontrivial_iff_two_le.2 hr
    exists_ne j
  refine (hx j).1 ((hH _ _).2 ⟨(hx' i hi).1, hj ?_⟩) rfl
  simp only [Subgroup.mem_iInf]
  exact fun i hi => (hx' i hi).2

/-- **The same for definable groups in the literal sense.** Let `G` be a definable set of `n`-tuples
from a model `𝕄` of an NTP₂ theory, with a group operation that has a definable graph. Let `φ(x; y)`
be a formula such that for every tuple `a` the set `φ(𝕄; a)` is a subgroup `H a` of `G`. Suppose
that the intersection of any two of these subgroups is again one of them. Then `φ` does not have the
independence property in the theory of `𝕄`. -/
theorem not_hasIndependenceProperty_of_definable (hT : T.IsNTP2) {𝕄 : Type w} [L.Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ T] {n m : ℕ} {G : Set (Fin n → 𝕄)} [Group G]
    (hG : (univ : Set 𝕄).Definable L G)
    (hmul : (univ : Set 𝕄).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → 𝕄 | ∃ x y : G,
      z ∘ Sum.inl ∘ Sum.inl = x ∧ z ∘ Sum.inl ∘ Sum.inr = y ∧ z ∘ Sum.inr = (x * y : G)})
    (φ : L.Formula (Fin n ⊕ Fin m)) (H : (Fin m → 𝕄) → Subgroup G)
    (hH : ∀ a, {x | φ.Realize (Sum.elim x a)} = ((↑) '' (H a : Set G) : Set (Fin n → 𝕄)))
    (hinf : ∀ a b, ∃ c, H c = H a ⊓ H b) : ¬ (L.completeTheory 𝕄).HasIndependenceProperty φ := by
  refine not_hasIndependenceProperty hT (.ofDefinable hG hmul) φ H (fun a x => ?_) hinf
  have hx : φ.Realize (Sum.elim x a) ↔ x ∈ ((↑) '' (H a : Set G) : Set (Fin n → 𝕄)) := by
    rw [← hH]
    exact Iff.rfl
  refine hx.trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.2, by rwa [InterpGroup.ofDefinable_proj hG hmul g]⟩
  · rintro ⟨hxG, h⟩
    rw [InterpGroup.ofDefinable_proj hG hmul ⟨x, hxG⟩] at h
    exact ⟨_, h, rfl⟩

end P0047
