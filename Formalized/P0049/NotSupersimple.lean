module

public import Formalized.Common.Supersimple
public import Formalized.P0049.Tree
import Formalized.Common.OmegaStable.Supersimple
import Formalized.P0049.ForkingTree
import Mathlib.Order.Zorn

/-!
# Lower bounds for simple theories that are not supersimple

Let `T` be a complete theory with infinite models in a countable language that is simple, but not
supersimple, and let `κ ≤ λ` be infinite cardinals. We show that `λ ^ ℵ₀ ≤ f_T(κ, λ)`.

There is a tree of formulas with the levels `0, 1, …` and with `λ` children of every node, such that
the formulas on a branch are consistent, but no `kⱼ` of the formulas that belong to children of the
same node at the level `j` have a common solution. We consider the maximal ones among all sets of
nodes that are closed under predecessors and whose formulas are consistent. Any two of them are
inconsistent with each other, since otherwise their union would be larger. Every branch is contained
in such a maximal set. On the other hand, every node has only finitely many children in such a set.
So the set is countable and contains at most `2 ^ ℵ₀` branches. It follows that there are
`λ ^ ℵ₀` maximal sets if `2 ^ ℵ₀ < λ ^ ℵ₀`. In the other case `2 ^ ℵ₀ ≤ f_T(κ, λ)` is enough, which
is true because ω-stable theories are supersimple.

* `FirstOrder.Language.Theory.power_aleph0_le_typeCount_of_not_isSupersimple`: the theorem.
-/

public section

universe u v

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {n : ℕ}

section Subtrees

variable {Λ : Type (max u v)} {𝕄 : Type (max u v)} [L.Structure 𝕄] {m : ULift.{max u v} ℕ → ℕ}
  {φ : ∀ j, L.Formula (Fin n ⊕ Fin (m j))} {k : ULift.{max u v} ℕ → ℕ}
  {d : ∀ v : TreeNode (ULift.{max u v} ℕ) Λ, Fin (m v.1) → 𝕄}

/-- A set of nodes that is closed under predecessors, such that any finitely many formulas that
belong to its nodes have a common solution. -/
structure IsSubtree (φ : ∀ j, L.Formula (Fin n ⊕ Fin (m j)))
    (d : ∀ v : TreeNode (ULift.{max u v} ℕ) Λ, Fin (m v.1) → 𝕄)
    (S : Set (TreeNode (ULift.{max u v} ℕ) Λ)) : Prop where
  closed : ∀ η j, nodeAt η j ∈ S → ∀ i ≤ j, nodeAt η i ∈ S
  solvable : ∀ F : Finset (TreeNode (ULift.{max u v} ℕ) Λ), ↑F ⊆ S →
    Solvable (r := id) (fun v => φ v.1) d F

/-- Every node has only finitely many children in a consistent subtree, and so the subtree is
countable. -/
theorem IsSubtree.countable (hd : IsFormulaTree φ k univ fun η j => d (nodeAt η j))
    {S : Set (TreeNode (ULift.{max u v} ℕ) Λ)} (hS : IsSubtree φ d S) : S.Countable := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, -⟩
  · exact countable_empty
  let x₀ : Λ := v₀.2 ⟨v₀.1, mem_Iic.2 le_rfl⟩
  -- the branch `η` up to the level `N`
  let tr (N : ℕ) (η : ULift.{max u v} ℕ → Λ) (i : ULift.{max u v} ℕ) : Λ :=
    if i.down < N then η i else x₀
  have hnode {η η' : ULift.{max u v} ℕ → Λ} {j : ULift.{max u v} ℕ} (h : ∀ i ≤ j, η i = η' i) :
      nodeAt η j = nodeAt η' j := by
    have : (fun i : Iic j => η i) = fun i : Iic j => η' i := funext fun i => h i i.2
    dsimp only [nodeAt]
    rw [this]
  -- the children that belong to `S`
  have hfin (ζ : ULift.{max u v} ℕ → Λ) (j : ULift.{max u v} ℕ) :
      {x | nodeAt (Function.update ζ j x) j ∈ S}.Finite := by
    by_contra hinf
    obtain ⟨I, hI, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k j)
    obtain ⟨a, ha⟩ := hS.solvable (I.image fun x => nodeAt (Function.update ζ j x) j) (by
      rw [Finset.coe_image]
      rintro _ ⟨x, hx, rfl⟩
      exact hI hx)
    exact hd.not_exists_realize _ ζ (mem_univ j) hcard
      ⟨a, fun x hx => ha _ (Finset.mem_image_of_mem _ hx)⟩
  have key (N : ℕ) : (tr N '' {η | ∀ i : ULift.{max u v} ℕ, i.down < N → nodeAt η i ∈ S}).Countable
      := by
    induction N with
    | zero =>
      refine (countable_singleton fun _ => x₀).mono ?_
      rintro _ ⟨η, -, rfl⟩
      exact funext fun i => by simp [tr]
    | succ N ih =>
      refine (ih.biUnion fun ζ _ => ((hfin ζ ⟨N⟩).image (Function.update ζ ⟨N⟩)).countable).mono ?_
      rintro _ ⟨η, hη, rfl⟩
      have heq : tr (N + 1) η = Function.update (tr N η) ⟨N⟩ (η ⟨N⟩) := by
        funext i
        rcases eq_or_ne i ⟨N⟩ with rfl | hi
        · simp [tr]
        · have hne : i.down ≠ N := fun h => hi (congrArg ULift.up h)
          have : i.down < N + 1 ↔ i.down < N := by omega
          simp only [tr, this, Function.update_of_ne hi]
      refine mem_biUnion (mem_image_of_mem _ fun i hi => hη i (hi.trans N.lt_succ_self))
        ⟨η ⟨N⟩, ?_, heq.symm⟩
      rw [mem_ofPred_eq, ← heq, hnode (η' := η) fun i hi => ?_]
      · exact hη ⟨N⟩ N.lt_succ_self
      · have : i.down < N + 1 := Nat.lt_succ_of_le hi
        simp [tr, this]
  refine (countable_iUnion fun N => (key (N + 1)).image fun ζ => nodeAt ζ ⟨N⟩).mono ?_
  rintro ⟨⟨N⟩, s⟩ hs
  let η (i : ULift.{max u v} ℕ) : Λ := if h : i ≤ ⟨N⟩ then s ⟨i, h⟩ else x₀
  have hη : nodeAt η ⟨N⟩ = ⟨⟨N⟩, s⟩ :=
    Sigma.ext rfl (heq_of_eq (funext fun i => by simp [η, (show (i : ULift ℕ) ≤ ⟨N⟩ from i.2)]))
  refine mem_iUnion.2 ⟨N, _, mem_image_of_mem _ (x := η) fun i hi => ?_, ?_⟩
  · exact hS.closed η ⟨N⟩ (hη ▸ hs) i (Nat.le_of_lt_succ hi)
  · rw [← hη]
    refine hnode fun i hi => ?_
    have : i.down < N + 1 := Nat.lt_succ_of_le hi
    simp [tr, this]

/-- **Maximal subtrees.** If `2 ^ ℵ₀ < |Λ| ^ ℵ₀`, then the maximal consistent subtrees of a tree of
formulas with the values `Λ` show that `|Λ| ^ ℵ₀ ≤ f_T(κ, |Λ|)`. -/
theorem power_aleph0_le_typeCount_of_isFormulaTree [Nonempty 𝕄] [𝕄 ⊨ T]
    (hd : IsFormulaTree φ k univ fun η j => d (nodeAt η j)) {kap : Cardinal.{max u v}}
    (hkap : ℵ₀ ≤ kap) (hΛ : ℵ₀ ≤ #Λ) (h𝕄 : #Λ ≤ #𝕄)
    (hlt : 2 ^ (ℵ₀ : Cardinal.{max u v}) < #Λ ^ (ℵ₀ : Cardinal.{max u v})) :
    #Λ ^ (ℵ₀ : Cardinal.{max u v}) ≤ T.typeCount kap #Λ := by
  classical
  let V := TreeNode (ULift.{max u v} ℕ) Λ
  -- every branch is contained in a maximal subtree
  have hmax (η : ULift.{max u v} ℕ → Λ) :
      ∃ S : Set V, range (nodeAt η) ⊆ S ∧ Maximal (IsSubtree φ d) S := by
    refine zorn_subset_nonempty {S : Set V | IsSubtree φ d S} (fun c hc hchain hne =>
      ⟨⋃₀ c, ⟨fun η j hj i hi => ?_, fun F hF => ?_⟩, fun S hS => subset_sUnion_of_mem hS⟩)
      (range (nodeAt η)) ⟨fun η' j hj i hi => ?_, fun F hF => ?_⟩
    · obtain ⟨S, hS, hjS⟩ := hj
      exact ⟨S, hS, (hc hS).closed η j hjS i hi⟩
    · obtain ⟨S, hS, hFS⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion hne
        (f := id) hchain.directedOn (hF.trans_eq sUnion_eq_biUnion)
      exact (hc hS).solvable F hFS
    · obtain ⟨j', hj'⟩ := hj
      obtain rfl : j' = j := congrArg Sigma.fst hj'
      refine ⟨i, ?_⟩
      have := eq_of_heq (Sigma.mk.inj hj').2
      exact Sigma.ext rfl (heq_of_eq (funext fun l => congrFun this ⟨l, l.2.trans hi⟩))
    · obtain ⟨a, ha⟩ := hd.consistent η (F.image Sigma.fst) (subset_univ _)
      refine ⟨a, fun v hv => ?_⟩
      obtain ⟨j, rfl⟩ := hF hv
      exact ha j (Finset.mem_image_of_mem Sigma.fst hv)
  choose S hS hSmax using hmax
  let 𝓜 : Set (Set V) := range S
  have hsub (X : 𝓜) : IsSubtree φ d X.1 := by
    obtain ⟨_, η, rfl⟩ := X
    exact (hSmax η).prop
  -- the number of nodes
  have hV : #V ≤ #Λ := by
    rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans
      (mul_le_of_le hΛ (by simpa using hΛ) (ciSup_le' fun j => ?_))
    have : Finite (Iic j) := Set.Finite.to_subtype
      (((finite_le_nat j.down).image ULift.up).subset fun i hi => ⟨i.down, hi, rfl⟩)
    rw [mk_arrow, lift_id, lift_id]
    exact pow_le hΛ (mk_lt_aleph0 _)
  -- the maximal subtrees are pairwise inconsistent
  have key : #𝓜 ≤ T.typeCount kap #Λ := by
    refine le_typeCount (T := T) (Q := V) (V := V) (r := id) (Φ := fun v => φ v.1) hΛ h𝕄 hV d
      (fun X : 𝓜 => X.1) (fun X => ((hsub X).countable hd).le_aleph0.trans hkap)
      (fun X F hF => (hsub X).solvable F hF) fun X Y hXY => ?_
    by_contra! h
    obtain ⟨_, η, rfl⟩ := X
    obtain ⟨_, η', rfl⟩ := Y
    have hunion : IsSubtree φ d (S η ∪ S η') := ⟨fun ζ j hj i hi => hj.imp
      (fun hj => (hSmax η).prop.closed ζ j hj i hi) fun hj =>
        (hSmax η').prop.closed ζ j hj i hi, h⟩
    refine hXY (Subtype.ext ?_)
    exact ((hSmax η).eq_of_subset hunion subset_union_left).trans
      ((hSmax η').eq_of_subset hunion subset_union_right).symm
  -- every subtree contains at most `2 ^ ℵ₀` branches
  refine le_trans ?_ key
  by_contra! hlt'
  have hcount : #(ULift.{max u v} ℕ → Λ) ≤ #𝓜 * 2 ^ (ℵ₀ : Cardinal.{max u v}) := by
    refine mk_le_mk_mul_of_mk_preimage_le (fun η => (⟨S η, η, rfl⟩ : 𝓜)) fun X => ?_
    have hX : #X.1 ≤ ℵ₀ := ((hsub X).countable hd).le_aleph0
    refine (mk_le_of_injective (f := fun (η : (fun η => (⟨S η, η, rfl⟩ : 𝓜)) ⁻¹' {X})
      (j : ULift.{max u v} ℕ) => (⟨nodeAt η.1 j, ?_⟩ : X.1)) fun η η' h => ?_).trans ?_
    · have : S η.1 = X.1 := congrArg Subtype.val η.2
      exact this ▸ hS η.1 (mem_range_self j)
    · refine Subtype.ext (funext fun j => ?_)
      have := congrArg Subtype.val (congrFun h j)
      exact congrFun (eq_of_heq (Sigma.mk.inj this).2) ⟨j, mem_Iic.2 le_rfl⟩
    · rw [mk_arrow, lift_id, lift_id, mk_uLift, mk_nat, lift_aleph0]
      exact (power_le_power_right hX).trans_eq (power_self_eq le_rfl)
  rw [mk_arrow, lift_id, lift_id, mk_uLift, mk_nat, lift_aleph0] at hcount
  exact hcount.not_gt (mul_lt_of_lt (hΛ.trans (self_le_power _ one_le_aleph0)) hlt' hlt)

end Subtrees

namespace Theory

/-- If `T` is simple, but not supersimple, then `λ ^ ℵ₀ ≤ f_T(κ, λ)`. -/
theorem power_aleph0_le_typeCount_of_not_isSupersimple (hT : T.IsComplete)
    (hinf : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M)
    (hL : L.card ≤ ℵ₀) (hS : T.IsSimple) (hS' : ¬ T.IsSupersimple) {kap lam : Cardinal.{max u v}}
    (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam) : lam ^ ℵ₀ ≤ T.typeCount kap lam := by
  have hlam := hkap.trans hle
  rcases le_or_gt (lam ^ (ℵ₀ : Cardinal.{max u v})) (2 ^ (ℵ₀ : Cardinal.{max u v})) with h | h
  · exact h.trans (two_power_aleph0_le_typeCount hinf hL (fun h => hS' h.isSupersimple) hkap hle)
  obtain ⟨N, _, _, _, m, K, k, φ, b, hk, hb⟩ := exists_isFormulaTree_of_not_isSupersimple hS hS'
  obtain ⟨𝕄, _, _, _, -, κ, _, _, hκ, h𝕄⟩ :=
    exists_bigMonster_extension hinf N (max lam #(TreeNode (ULift.{max u v} ℕ) lam.out))
  have : SmallerThan κ (TreeNode (ULift.{max u v} ℕ) lam.out) :=
    .of_mk_lt ((le_max_right _ _).trans_lt hκ)
  -- the same tree, where the levels lie in another universe
  let e : ULift.{max u v} ℕ ≃o ℕ := ⟨_root_.Equiv.ulift, Iff.rfl⟩
  have htree := hb.comp_orderIso e
  obtain ⟨d, hd⟩ := exists_isFormulaTree (Θ := ULift.{max u v} ℕ) (Λ := lam.out) hT (𝕄 := 𝕄)
    (κ := κ) (fun j => hk (e j)) fun E => ⟨N, inferInstance, inferInstance, inferInstance, _,
      htree.congr, fun η F _ => htree.consistent η F (subset_univ _),
      fun η j _ => htree.inconsistent η j (mem_univ _)⟩
  have key := power_aleph0_le_typeCount_of_isFormulaTree (T := T) hd hkap (by rwa [mk_out])
    (by rw [mk_out]; exact (le_max_left _ _).trans h𝕄) (by rwa [mk_out])
  rwa [mk_out] at key

end Theory

end FirstOrder.Language
