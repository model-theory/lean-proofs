module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.Simple.Basic
public import Formalized.P0049.LocalCharacter
import Formalized.Common.NSOP1.MorleyExistence
import Formalized.Common.NSOP1.Sequences
import Formalized.Common.Simple.Families
import Formalized.Common.Simple.Sequences
import Formalized.P0049.Closure

/-!
# Incompatible types over a model

Let `𝕄` be a monster model of a simple theory in a countable language, and let `M ⊆ A` be small
models. We bound the number of types over `A` that do not fork over `M`, in two situations.

* `FirstOrder.Language.conjOver_of_forkIndep_of_isNIP`: if the theory is NIP, then a type over `M`
  has only one extension to `A` that does not fork over `M`.
* `FirstOrder.Language.mk_le_two_power_of_incompatible`: let `bᵢ` be tuples that are independent
  from `A` over `M`, and let `Cᵢ ⊆ A` be sets with at most `κ` elements. If the types of `bᵢ` over
  `Cᵢ` are pairwise inconsistent, then there are at most `2 ^ κ` of them.

Both proofs use the independence theorem over models. For the second one we take a subset `N` of `A`
with at most `2 ^ κ` elements that is closed in the following sense: for every subset `E` of `N`
with at most `κ` elements, every type of a tuple `bᵢ` over `E` is also the type of a tuple `bⱼ` such
that `Cⱼ ⊆ N`, where `j` belongs to a set `J` of at most `2 ^ κ` indices. Suppose that there is an
index `i` outside of `J`. Then `Cᵢ` is independent from `N` over a model `E ⊆ N` of size `κ`, and
there is `j ∈ J` such that `bᵢ` and `bⱼ` have the same type over `E` and `Cⱼ ⊆ N`. By the
independence theorem over `E` the types of `bᵢ` over `Cᵢ` and of `bⱼ` over `Cⱼ` have a common
realization.
-/

public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

section NIP

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {κ : Cardinal.{max u v}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]

include κ

/-- In a monster model of a simple NIP theory, a type over a model `M` has at most one nonforking
extension to a small set `A`. Otherwise there are `φ` and `d` such that `φ(x; d)` belongs to one
extension and not to the other. Along a Morley sequence of `d` over `M` both possibilities can be
prescribed independently, by the independence theorem. So `φ` has the independence property. -/
theorem conjOver_of_forkIndep_of_isNIP {T : L.Theory} (hT : T.IsNIP) [Nonempty 𝕄] [𝕄 ⊨ T]
    {M A : Set 𝕄} [IsModelSet L M] [SmallerThan κ M] [SmallerThan κ A] {n : ℕ} {a a' : Fin n → 𝕄}
    (h : L.ConjOver M a a') (ha : L.ForkIndep M (range a) A) (ha' : L.ForkIndep M (range a') A) :
    L.ConjOver (M ∪ A) a a' := by
  refine conjOver_of_forall_realize fun r m φ f d hd hφ => ?_
  by_contra hφ'
  refine hT r m φ fun N => ⟨𝕄, inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨c, hc, rfl⟩ := exists_isMorleySequenceOver L M d
  have hind : L.IndepFam M fun i : Fin N => range (c i) :=
    hc.indepFam.comp_injective Fin.val_injective
  -- automorphisms that move the first member of the sequence to the other ones
  choose σ hσM hσ using fun i => hc.1.conjOver 0 i
  have hdA : range (c 0) ⊆ M ∪ A := range_subset_iff.2 hd
  have hindep {x : Fin n → 𝕄} (hx : L.ForkIndep M (range x) A) (i : ℕ) :
      L.ForkIndep M (range (σ i ∘ x)) (range (c i)) := by
    rw [← hσ i, range_comp, range_comp]
    exact (hx.mono Subset.rfl hdA).image_of_fixes forkSmall_isInvariant (hσM i)
  refine ⟨fun i => c i, fun I => ?_⟩
  classical
  obtain ⟨y, -, hy, -⟩ := hind.exists_conjOver (x₀ := a)
    (x := fun i => σ i ∘ if i ∈ I then a else a')
    (fun i => by
      split_ifs
      exacts [⟨σ i, hσM i, rfl⟩, h.trans ⟨σ i, hσM i, rfl⟩])
    (fun i => by
      split_ifs
      exacts [hindep ha i, hindep ha' i])
  refine ⟨y ∘ f, fun i => ?_⟩
  rw [← ((hy i).comp f).realize_iff φ (d := c i) fun j => .inr (mem_range_self j), ← hσ i,
    Function.comp_assoc, ← Sum.comp_elim, StrongHomClass.realize_formula]
  by_cases hi : i ∈ I
  · simpa [hi] using hφ
  · simpa [hi] using hφ'

end NIP

/-- A nonempty set with at most `|K|` elements is the range of a family that is indexed by `K`. -/
theorem exists_range_eq_of_mk_le {X K : Type w} {E : Set X} (hE : E.Nonempty) (h : #E ≤ #K) :
    ∃ f : K → X, range f = E := by
  obtain ⟨g⟩ := h
  have := hE.to_subtype
  refine ⟨Subtype.val ∘ Function.invFun g, ?_⟩
  rw [range_comp, (Function.invFun_surjective g.injective).range_eq, image_univ,
    Subtype.range_coe]

section Incompatible

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {κ : Cardinal.{max u v}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]

include κ

/-- Let `M ⊆ A` be models of a simple theory in a countable language. Let `bᵢ` be finite tuples that
are independent from `A` over `M`, and let `cᵢ` be families of elements of `A`, indexed by an
infinite set `K` with at least `|M|` elements. If for any two different indices `i` and `j` the type
of `bᵢ` over `cᵢ` and the type of `bⱼ` over `cⱼ` have no common realization, then there are at most
`2 ^ |K|` indices. -/
theorem mk_le_two_power_of_incompatible (hL : L.card ≤ ℵ₀) {M A : Set 𝕄} [IsModelSet L M]
    [IsModelSet L A] [SmallerThan κ A] (hMA : M ⊆ A) {K : Type (max u v)} [Infinite K]
    (hM : #M ≤ #K) {I : Type (max u v)} {n : ℕ} (b : I → Fin n → 𝕄) (c : I → K → 𝕄)
    (hc : ∀ i k, c i k ∈ A) (hb : ∀ i, L.ForkIndep M (range (b i)) A)
    (hinc : ∀ i j, i ≠ j →
      ¬ ∃ x, L.ConjOver (range (c i)) (b i) x ∧ L.ConjOver (range (c j)) (b j) x) :
    #I ≤ 2 ^ #K := by
  by_contra! hI
  have hK : ℵ₀ ≤ #K := aleph0_le_mk K
  have hK2 : ℵ₀ ≤ 2 ^ #K := hK.trans (cantor _).le
  obtain ⟨i₀⟩ : Nonempty I := mk_ne_zero_iff.1 ((zero_le.trans_lt hI).ne')
  have : Nonempty 𝕄 := ⟨c i₀ (Classical.arbitrary K)⟩
  have hMne : M.Nonempty := IsModelSet.nonempty (L := L)
  replace hc (i : I) : range (c i) ⊆ A := range_subset_iff.2 (hc i)
  have hsmall {E : Set 𝕄} (hE : E ⊆ A) : SmallerThan κ E := .of_subset hE
  -- small models that contain given families
  have hhull (f : K → 𝕄) : ∃ E : Set 𝕄, #E ≤ #K ∧
      (range f ⊆ A → IsModelSet L E ∧ range f ⊆ E ∧ E ⊆ A) := by
    by_cases hf : range f ⊆ A
    · obtain ⟨E, h₁, h₂, h₃, h₄⟩ := exists_isModelSet_mk_le hL hf hK mk_range_le
      exact ⟨E, h₂, fun _ => ⟨h₁, h₃, h₄⟩⟩
    · exact ⟨∅, by simp, fun h => (hf h).elim⟩
  choose hull hull_le hull_spec using hhull
  -- representatives of the types of the tuples `b i` over given families
  let τ (f : K → 𝕄) (i : I) : Set (L.Formula (Fin n ⊕ K)) :=
    {φ | φ.Realize (Sum.elim (b i) f)}
  have hrep (f : K → 𝕄) : ∃ J : Set I, #J ≤ 2 ^ #K ∧ ∀ i, ∃ j ∈ J, τ f j = τ f i := by
    refine ⟨range fun t : range (τ f) => t.2.choose, (mk_range_le.trans (mk_set_le _)).trans ?_,
      fun i => ⟨_, ⟨⟨τ f i, i, rfl⟩, rfl⟩, (⟨i, rfl⟩ : ∃ j, τ f j = τ f i).choose_spec⟩⟩
    rw [mk_set]
    refine power_le_power_left two_ne_zero ((mk_formula_le hL _).trans (max_le hK ?_))
    rw [mk_sum, lift_id'.{0, max u v}]
    exact add_le_of_le hK (((lift_lt_aleph0.2 (mk_lt_aleph0 _)).le).trans hK) le_rfl
  choose J J_le J_spec using hrep
  -- a set that is closed under both operations
  obtain ⟨N, hMN, hN, hclosed⟩ := P0049.exists_closed_set (K := K) M
    (hM.trans (cantor _).le) (fun f => hull f ∪ ⋃ j : J f, range (c j)) fun f => by
      refine (mk_union_le _ _).trans (add_le_of_le hK2 ((hull_le f).trans (cantor _).le) ?_)
      refine mk_iUnion_le_sum_mk.trans ((sum_le_mk_mul_iSup _).trans ?_)
      exact mul_le_of_le hK2 (J_le f) (ciSup_le' fun j => mk_range_le.trans (cantor _).le)
  -- an index that is not among the representatives
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ f : K → N, J fun k => f k := by
    by_contra! h
    refine hI.not_ge ?_
    rw [← mk_univ, ← eq_univ_iff_forall.2 h]
    refine mk_iUnion_le_sum_mk.trans ((sum_le_mk_mul_iSup _).trans
      (mul_le_of_le hK2 ?_ (ciSup_le' fun f => J_le _)))
    rw [mk_arrow, lift_id, lift_id]
    calc #N ^ #K ≤ (2 ^ #K) ^ #K := power_le_power_right hN
      _ = 2 ^ #K := by rw [← power_mul, mul_eq_self hK]
  rw [mem_iUnion, not_exists] at hi
  -- `c i` is independent from `N ∩ A` over a small model `E`
  obtain ⟨D, hDN, hD, hind⟩ := exists_mk_le_forkIndep (κ := κ) hL (c i) (N ∩ A)
  obtain ⟨f, hf⟩ := exists_range_eq_of_mk_le (K := K) (E := D ∪ M) (hMne.mono subset_union_right)
    ((mk_union_le _ _).trans (add_le_of_le hK hD hM))
  have hfN : range f ⊆ N := hf ▸ union_subset (hDN.trans inter_subset_left) hMN
  obtain ⟨hE, hfE, hEA⟩ := hull_spec f (hf ▸ union_subset (hDN.trans inter_subset_right) hMA)
  have hEN : hull f ⊆ N := subset_union_left.trans (hclosed f hfN)
  rw [hf] at hfE
  obtain ⟨g, hg⟩ := exists_range_eq_of_mk_le (K := K) (E := hull f) (IsModelSet.nonempty (L := L))
    (hull_le f)
  -- another index with the same type over `E`
  obtain ⟨j, hj, hji⟩ := J_spec g i
  have hgN : range g ⊆ N := hg ▸ hEN
  have hne : i ≠ j := by
    rintro rfl
    exact hi (fun k => ⟨g k, hgN (mem_range_self k)⟩) hj
  have hcj : range (c j) ⊆ N ∩ A := subset_inter
    ((subset_iUnion (fun j : J g => range (c j)) ⟨j, hj⟩).trans
      (subset_union_right.trans (hclosed g hgN))) (hc j)
  have := hsmall hEA
  have := hsmall (hc i)
  have := hsmall (hc j)
  have hconj : L.ConjOver (hull f) (b i) (b j) := by
    have := hsmall (hg.trans_subset hEA)
    rw [← hg, conjOver_iff_sameTypeOver, sameTypeOver_range_iff]
    exact fun φ => (Set.ext_iff.1 hji φ).symm
  -- the independence theorem over `E`
  have hbE (l : I) : L.ForkIndep (hull f) (range (b l)) (range (c l)) :=
    ((hb l).mono_base (subset_union_right.trans hfE) (hEA.trans subset_union_right)).mono_right
      (hc l)
  have hcE : L.ForkIndep (hull f) (range (c i)) (range (c j)) :=
    (hind.mono_base (subset_union_left.trans hfE)
      ((subset_inter hEN hEA).trans subset_union_right)).mono_right hcj
  obtain ⟨x, hx, hx', -⟩ := ForkIndep.exists_conjOver hconj (hbE i) (hbE j) hcE
  exact hinc i j hne ⟨x, hx.mono subset_union_right, hx'.mono subset_union_right⟩

end Incompatible

end FirstOrder.Language
