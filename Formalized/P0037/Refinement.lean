module

public import Formalized.P0037.Weight
import Formalized.Common.DividesWith
import Formalized.Common.OmegaStable.Supersimple
import Formalized.Common.Simple.LocalRank
import Mathlib.Order.Zorn

/-!
# Choosing a base with no further forking refinement

Order admissible bases by forking extensions of the type of a fixed finite tuple. The union
of a chain of small bases is still small. Indeed, for each formula and each inconsistency
bound, choose a member of the chain minimizing the local rank of the orbit. Either those
members are cofinal or any member above all of them is a maximum. This is the local character
argument needed for the weight-one decomposition.
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {A B C D X : Set K} {ι : Type u₁}

/-- Nonforking persists when the base increases along a directed family. -/
theorem indep_iUnion_base [Nonempty ι] {U : ι → Set K} (hd : Directed (· ⊆ ·) U)
    (h : ∀ i, L.ForkIndep (U i) A B) : L.ForkIndep (⋃ i, U i) A B := by
  intro n m φ a b ha hb hf hk
  have hfin := (Set.finite_range b).inter_of_left (⋃ i, U i)
  obtain ⟨i, hi⟩ := hd.exists_mem_subset_of_finset_subset_biUnion (s := hfin.toFinset)
    (by simp)
  have hs : range b ∩ (⋃ i, U i) ⊆ U i := by simpa using hi
  exact h i φ a b ha (fun j => (hb j).imp (fun h' => hs ⟨mem_range_self j, h'⟩) id)
    hf (Formula.Forks.mono hk (subset_iUnion U i))

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K] [Nonempty K]


/-- Among arbitrary bases one minimizes the local rank of the orbit for a given pair
consisting of a formula and a number. -/
private theorem minimize [Nonempty ι] (U : ι → Set K) {n m : ℕ} (a : Fin n → K)
    (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) :
    ∃ i r, (¬ LocalRankGE (fun _ : Unit => φ) k (r+1) {x | L.ConjOver (U i) a x}) ∧
      ∀ j, LocalRankGE (fun _ : Unit => φ) k r {x | L.ConjOver (U j) a x} := by
  classical
  have hs : (L.completeTheory K).IsSimple := IsSimpleIn.isSimple
  let P (r : ℕ) := ∃ i, ¬ LocalRankGE (fun _ : Unit => φ) k r {x | L.ConjOver (U i) a x}
  have hp : ∃ r, P r := by
    obtain ⟨r, hr⟩ := hs.exists_not_localRankGE_single (M := K) φ k
    exact ⟨r, Classical.arbitrary ι, fun h => hr (h.mono (subset_univ _))⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hp
  cases e : Nat.find hp with
  | zero =>
    rw [e] at hi
    exact (hi ⟨a, .refl _ _⟩).elim
  | succ r =>
    rw [e] at hi
    refine ⟨i, r, hi, fun j => ?_⟩
    by_contra h
    exact Nat.find_min hp (e ▸ Nat.lt_succ_self r) ⟨j, h⟩

include κ

/-- A small set of parameters suffices to prevent further forking along a family of bases. -/
private theorem bound [Nonempty ι] (U : ι → Set K) (hu : ∀ i, SmallerThan κ (U i))
    {n : ℕ} (a : Fin n → K) :
    ∃ T : Set K, SmallerThan κ T ∧ T ⊆ ⋃ i, U i ∧
      ∀ i j, T ⊆ U i → U i ⊆ U j → L.ForkIndep (U i) (range a) (U j) := by
  let Q := (Σ m : ℕ, L.Formula (Fin n ⊕ Fin m)) × ℕ
  have hQ : SmallerThan κ Q := by
    refine ⟨(lift_le.2 (mk_formula_prod_nat_le L n)).trans_lt ?_⟩
    rw [lift_max, lift_aleph0]
    exact max_lt (aleph0_lt_lift.2 RegularUncountable.aleph0_lt) (BigMonster.card_lt K)
  choose f r hf hr using fun q : Q => minimize U a q.1.2 q.2
  let T := ⋃ q, U (f q)
  have hsmall : ∀ q, SmallerThan κ (U (f q)) := fun q => hu _
  refine ⟨T, inferInstance, iUnion_subset fun _ => subset_iUnion _ _, fun i j hi hij => ?_⟩
  rw [forkIndep_range_iff, union_eq_self_of_subset_left hij]
  rintro ⟨m, φ, d, hd, hφ, hfork⟩
  obtain ⟨k, c, hc, hk⟩ := Formula.divides_iff_exists_conjOver.1 hfork.divides_of_isSimpleIn
  let q : Q := (⟨m, φ⟩, k)
  have hfi : U (f q) ⊆ U i := (subset_iUnion (fun q => U (f q)) q).trans hi
  refine hf q (LocalRankGE.succ_of_conjOver (C := U (f q)) (i := ()) (d := d) (c := c)
    (fun σ hσ x hx => ConjOver.trans hx ⟨σ, hσ, rfl⟩) (fun l => (hc l).mono hfi) hk ?_)
  refine (hr q j).mono fun x hx => ?_
  change L.ConjOver (U j) a x at hx
  exact ⟨hx.mono (hfi.trans hij), (hx.realize_iff φ hd).1 hφ⟩

/-- The union of a chain of strict forking extensions is small. -/
private theorem small_chain [Nonempty ι] (hx : X.Finite)
    (U : ι → Set K) (hu : ∀ i, SmallerThan κ (U i))
    (h : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i)
    (hf : ∀ i j, U i ⊆ U j → L.ForkIndep (U i) X (U j) → U j ⊆ U i) :
    SmallerThan κ ↥(⋃ i, U i) := by
  obtain ⟨n, a, -, rfl⟩ := hx.fin_param
  obtain ⟨T, ht, hs, hb⟩ := bound (L := L) U hu a
  by_cases h₁ : ∃ i, T ⊆ U i
  · obtain ⟨i, hi⟩ := h₁
    refine SmallerThan.of_subset (B := U i) (iUnion_subset fun j => ?_)
    exact (h i j).elim (fun h' => hf i j h' (hb i j hi h')) id
  choose f hf using fun x : T => mem_iUnion.1 (hs x.2)
  have : ∀ x : T, SmallerThan κ (U (f x)) := fun _ => hu _
  refine SmallerThan.of_subset (B := ⋃ x : T, U (f x)) (iUnion_subset fun i => ?_)
  obtain ⟨x, hx, hn⟩ := not_subset.1 fun hi => h₁ ⟨i, hi⟩
  let y : T := ⟨x, hx⟩
  exact ((h i (f y)).resolve_right fun h' => hn (h' (hf y))).trans
    (subset_iUnion (fun x => U (f x)) y)

/-- For any nonempty class of small bases closed under small directed unions, one can choose
a member admitting no further forking extension in the class for a given finite tuple. -/
theorem maximal_base (hx : X.Finite) (P : Set K → Prop) (hP : ∃ C, P C)
    (hs : ∀ C, P C → SmallerThan κ C)
    (hu : ∀ (I : Type w) [Nonempty I] (U : I → Set K), (∀ i, P (U i)) →
      Directed (· ⊆ ·) U → SmallerThan κ ↥(⋃ i, U i) → P (⋃ i, U i)) :
    ∃ C, P C ∧ ∀ D, P D → C ⊆ D → L.ForkIndep C X D := by
  let S := {C : Set K // P C}
  let R (p q : S) := p.val ⊆ q.val ∧ (p = q ∨ ¬ L.ForkIndep p.val X q.val)
  have : Nonempty S := nonempty_subtype.2 hP
  have trans : ∀ {a b c : S}, R a b → R b c → R a c := by
    rintro a b c ⟨hab, rfl | hf⟩ hbc
    · exact hbc
    exact ⟨hab.trans hbc.1, .inr fun h => hf (h.mono_right hbc.1)⟩
  suffices hm : ∃ m : S, ∀ a, R m a → R a m by
    obtain ⟨m, hm⟩ := hm
    refine ⟨_, m.2, fun D hd hs' => ?_⟩
    by_contra hf
    have he := (hm ⟨D, hd⟩ ⟨hs', .inr hf⟩).1
    have := hs _ m.2
    have := hs _ hd
    have := hx.to_subtype
    exact hf (forkIndep_of_subset he _).symm
  refine exists_maximal_of_nonempty_chains_bounded (r := R) ?_ trans
  intro c hc hn
  have : Nonempty c := hn.to_subtype
  let U (i : c) := i.val.val
  have total (i j : c) : R i.val j.val ∨ R j.val i.val := by
    by_cases he : i.val = j.val
    · exact .inl ⟨he ▸ Subset.rfl, .inl he⟩
    exact hc i.2 j.2 he
  have h (i j : c) : U i ⊆ U j ∨ U j ⊆ U i :=
    (total i j).imp And.left And.left
  have hf (i j : c) (_hij : U i ⊆ U j) (hi : L.ForkIndep (U i) X (U j)) : U j ⊆ U i := by
    rcases total i j with hr | hr
    · have he := hr.2.resolve_right (not_not.2 hi)
      exact (congrArg Subtype.val he).symm.subset
    exact hr.1
  have hd : Directed (· ⊆ ·) U := fun i j =>
    (h i j).elim (fun h' => ⟨j, h', Subset.rfl⟩) fun h' => ⟨i, Subset.rfl, h'⟩
  have hsmall := small_chain hx U (fun i => hs _ i.val.2) h hf
  let z : S := ⟨_, hu c U (fun i => i.val.2) hd hsmall⟩
  refine ⟨z, fun a ha => ⟨subset_iUnion U ⟨a, ha⟩, ?_⟩⟩
  apply or_iff_not_imp_right.2
  intro h'
  have h'' := not_not.1 h'
  let i : c := ⟨a, ha⟩
  refine Subtype.ext (Subset.antisymm (subset_iUnion U i) (iUnion_subset fun j => ?_))
  exact (h i j).elim (fun hij => hf i j hij (h''.mono_right (subset_iUnion U j))) id

end P0037
