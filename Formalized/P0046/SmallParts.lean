module

public import Formalized.Common.SetsPattern
public import Formalized.P0046.TypesOverSets

/-!
# Global types and small parts of a model

Let `T` be an NTP₂ theory, `𝕄` a monster model of `T`, and `μ` a singular cardinal such that the
size of `T` is less than the cofinality of `μ`. Let `p` be a global type that does not fork over a
small elementary submodel `M`.

* `FirstOrder.Language.Theory.IsNTP2.exists_le_not_forks`: a formula that does not fork over `M`
  does not fork over some elementary submodel of `M` whose size is at most the size of `T`.
* `FirstOrder.Language.ElementarySubstructure.exists_le_of_card_lt`: every subset of `M` of size
  less than `μ` is contained in an elementary submodel of `M` of size less than `μ`.
* `FirstOrder.Language.GlobalType.NonforkingOver.exists_le_forall_exists_realize`: the same as the
  first statement for the conjunction of finitely many formulas in `p`, stated for solutions.
* `FirstOrder.Language.GlobalType.NonforkingOver.exists_isSetsPattern`: suppose that for every
  subset `B` of `M` of size less than `μ` some formula `φ(x; b)` in `p` with parameters from `A`
  `k`-divides over `B`, where `φ`, `k` and the set `A` of size at most `μ` do not depend on `B`.
  Then there are patterns of all sizes for `φ` and `k`. This is not possible in an NTP₂ theory.
* `FirstOrder.Language.GlobalType.NonforkingOver.exists_le_forall_not_forks`: for every set `A` of
  size at most `μ` there is an elementary submodel `N` of `M` of size less than `μ` such that no
  formula in `p` with parameters from `A` forks over `N`.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ μ ν : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] {n m : ℕ}

include κ

/-- **One formula.** Let `𝕄` be a monster model of the NTP₂ theory `T`, let `M` be a small
elementary substructure, and let `ν` be an infinite cardinal that is not smaller than the size of
the language. If the formula `φ(x; b)` does not fork over `M`, then there is an elementary
substructure `N ≼ M` of size at most `ν` such that `φ(x; b)` does not fork over `N`. -/
theorem Theory.IsNTP2.exists_le_not_forks (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    (M : L.ElementarySubstructure 𝕄) [SmallerThan κ (M : Set 𝕄)] (hν : ℵ₀ ≤ ν)
    (hL : lift.{w} L.card ≤ lift.{max u v} ν) {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄}
    (h : ¬ φ.Forks b M) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N ≤ ν ∧ ¬ φ.Forks b N := by
  -- for each `k` a finite part of `M` shows that the formula does not `k`-divide
  have hfin (k : ℕ) : ∃ A ⊆ (M : Set 𝕄), A.Finite ∧ ¬ φ.DividesWith k b A := by
    by_contra! H
    exact h (Formula.dividesWith_of_forall_finite H).divides.forks
  choose A hAM hA hk using hfin
  obtain ⟨N, hNM, hAN, hN⟩ := M.exists_le_of_card_le (iUnion_subset hAM) hν hL
    ((countable_iUnion fun k => (hA k).countable).le_aleph0.trans hν)
  refine ⟨N, hNM, hN, fun hf => ?_⟩
  have : SmallerThan κ (N : Set 𝕄) := .of_subset (SetLike.coe_subset_coe.2 hNM)
  have : IsModelSet L (N : Set 𝕄) := ⟨N, rfl⟩
  obtain ⟨k, hd⟩ := Formula.divides_iff_exists_dividesWith.1 (hf.divides hT)
  exact hk k (hd.mono ((subset_iUnion A k).trans hAN))

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- Let `μ` be a singular cardinal whose cofinality is larger than the size of the language. Then
every subset `B` of size less than `μ` of an elementary substructure `M` is contained in an
elementary substructure `N ≼ M` of size less than `μ`. -/
theorem ElementarySubstructure.exists_le_of_card_lt (M : L.ElementarySubstructure 𝕄)
    (hμ : μ.IsSingular) (hμ₀ : ℵ₀ < μ.ord.cof) (hL : lift.{w} L.card < lift.{max u v} μ.ord.cof)
    {B : Set 𝕄} (hBM : B ⊆ M) (hB : #B < μ) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ B ⊆ N ∧ #N < μ := by
  obtain ⟨ν, hν, hLν⟩ := lt_lift_iff.1 hL
  obtain ⟨N, hNM, hBN, hN⟩ := M.exists_le_of_card_le hBM (ν := max ℵ₀ (max ν #B))
    (le_max_left _ _) (hLν ▸ lift_le.2 (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_right _ _))
  exact ⟨N, hNM, hBN, hN.trans_lt (max_lt (hμ₀.trans hμ.cof_ord_lt)
    (max_lt (hν.trans hμ.cof_ord_lt) hB))⟩

namespace GlobalType.NonforkingOver

/-- **Finitely many formulas in a global type.** Let the global type `p` not fork over the small
elementary substructure `M`, and let `φ(x; b)`, for `b` in the finite set `H`, be formulas in `p`.
Let `ν` be an infinite cardinal that is not smaller than the size of the language. Then there is an
elementary substructure `N ≼ M` of size at most `ν` with the following property. For every small set
`X` these formulas have a common solution whose type over `N ∪ X` does not fork over `N`. -/
theorem exists_le_forall_exists_realize (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {p : L.GlobalType 𝕄 (Fin n)} {M : L.ElementarySubstructure 𝕄} [SmallerThan κ (M : Set 𝕄)]
    (hp : p.NonforkingOver M) (hν : ℵ₀ ≤ ν) (hL : lift.{w} L.card ≤ lift.{max u v} ν)
    (φ : L.Formula (Fin n ⊕ Fin m)) (H : Finset (Fin m → 𝕄)) (hH : ∀ b ∈ H, p.Contains φ b) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N ≤ ν ∧ ∀ X : Set 𝕄, SmallerThan κ X →
      ∃ a : Fin n → 𝕄, (∀ b ∈ H, φ.Realize (Sum.elim a b)) ∧ L.ForkIndep N (range a) X := by
  -- the conjunction `θ(x; c)` of the formulas
  let e : Fin H.card ≃ H := H.equivFin.symm
  let θ : L.Formula (Fin n ⊕ Fin (H.card * m)) :=
    Formula.iInf fun i => φ.relabel (Sum.map id fun j => finProdFinEquiv (i, j))
  let c : Fin (H.card * m) → 𝕄 :=
    (fun x : Fin H.card × Fin m => (e x.1 : Fin m → 𝕄) x.2) ∘ finProdFinEquiv.symm
  have hc (i : Fin H.card) : (c ∘ fun j => finProdFinEquiv (i, j)) = (e i : Fin m → 𝕄) := by
    simp only [c, Function.comp_def, _root_.Equiv.symm_apply_apply]
  have hθ (a : Fin n → 𝕄) :
      θ.Realize (Sum.elim a c) ↔ ∀ b ∈ H, φ.Realize (Sum.elim a b) := by
    simp only [θ, Formula.realize_iInf, Formula.realize_relabel, Sum.elim_comp_map, hc,
      Function.comp_id]
    exact ⟨fun h b hb => by simpa using h (e.symm ⟨b, hb⟩), fun h i => h _ (e i).2⟩
  -- it belongs to `p`, and so it does not fork over `M`
  have hθp : p.Contains θ c := by
    obtain ⟨a, ha⟩ := p.exists_realizes (BigMonster.isSaturated (L := L) (κ := κ))
      RegularUncountable.aleph0_lt.le (SmallerThan.lift_mk_lt κ (Fin n))
      (SmallerThan.mk_lt κ ↥(range c))
    refine (ha.realize_iff _ _ fun i => ⟨i, rfl⟩).2 ((hθ a).2 fun b hb => ?_)
    refine (ha.realize_iff _ _ fun j => ?_).1 (hH b hb)
    refine ⟨finProdFinEquiv (e.symm ⟨b, hb⟩, j), ?_⟩
    simpa using congrFun (hc (e.symm ⟨b, hb⟩)) j
  obtain ⟨N, hNM, hN, hf⟩ := hT.exists_le_not_forks (κ := κ) M hν hL (hp θ c hθp)
  have : SmallerThan κ (N : Set 𝕄) := .of_subset (SetLike.coe_subset_coe.2 hNM)
  refine ⟨N, hNM, hN, fun X hX => ?_⟩
  obtain ⟨a, ha, hi⟩ := (forkSmall_isIdealAt (L := L) (κ := κ) (N : Set 𝕄)).exists_realize hf X
  exact ⟨a, (hθ a).1 ha, hi.mono_right subset_union_right⟩

/-- **The pattern.** Let the global type `p` not fork over `M`. Let the formula `φ(x; y)` and the
number `k` be such that for every subset `B` of `M` of size less than `μ` there is a tuple `b` from
`A` such that `φ(x; b)` belongs to `p` and `k`-divides over `B`. Then there are patterns of all
finite sizes for `φ(x; y)` and `k`.

The selection lemma gives a tuple `b K` for every set `K` of numbers less than `r`, such that
`φ(x; b K)` `k`-divides over the union of small models `N j` for `j ∉ K`, where the formulas
`φ(x; b K')` with `j ∈ K'` have common solutions that are independent over `N j` from any given
small set. We choose such solutions `a j`, one after the other. -/
theorem exists_isSetsPattern (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] (hμ : μ.IsSingular)
    (hμ₀ : ℵ₀ < μ.ord.cof) (hL : lift.{w} L.card < lift.{max u v} μ.ord.cof)
    {p : L.GlobalType 𝕄 (Fin n)} {M : L.ElementarySubstructure 𝕄} [SmallerThan κ (M : Set 𝕄)]
    (hp : p.NonforkingOver M) {A : Set 𝕄} (hA : #A ≤ μ) {φ : L.Formula (Fin n ⊕ Fin m)} {k : ℕ}
    (h : ∀ B ⊆ (M : Set 𝕄), #B < μ → ∃ b : Fin m → 𝕄, (∀ i, b i ∈ A) ∧ p.Contains φ b ∧
      φ.DividesWith k b B) (r : ℕ) :
    ∃ (a : Fin r → Fin n → 𝕄) (b : Set (Fin r) → Fin m → 𝕄), IsSetsPattern φ k a b := by
  classical
  obtain ⟨ν, hν, hLν⟩ := lt_lift_iff.1 hL
  -- the family of the tuples, and a small model for every finite set of tuples
  let F := {b : Fin m → A // p.Contains φ fun i => (b i : 𝕄)}
  have hF : #F ≤ μ := by
    refine (mk_subtype_le _).trans ?_
    rw [mk_pi, prod_const, mk_fin, lift_uzero, lift_natCast]
    exact (power_le_power_right hA).trans (power_nat_le hμ.aleph0_le)
  choose N hNM hN hreal using fun H : Finset F =>
    hp.exists_le_forall_exists_realize (κ := κ) hT (le_max_left ℵ₀ ν)
      (hLν ▸ lift_le.2 (le_max_right ℵ₀ ν)) φ (H.image fun b i => (b.1 i : 𝕄)) fun b hb => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
        exact b.2
  let S : Finset F → Set 𝕄 := fun H => ⋃ H' : H.powerset, (N H' : Set 𝕄)
  -- select a tuple for every set of indices
  obtain ⟨f, hf⟩ := hμ.exists_forall_erase_mem hF
    (D := fun b => {B : Set 𝕄 | φ.DividesWith k (fun i => (b.1 i : 𝕄)) (B ∩ M)})
    (fun b B hB B' hB' => Formula.DividesWith.mono hB (inter_subset_inter_left _ hB'))
    (fun B hB => by
      obtain ⟨b, hbA, hb, hd⟩ := h (B ∩ M) inter_subset_right
        ((mk_le_mk_of_subset inter_subset_left).trans_lt hB)
      exact ⟨⟨fun i => ⟨b i, hbA i⟩, hb⟩, hd⟩)
    S (fun H => (mk_iUnion_le _).trans (mul_le_of_le hμ₀.le ((mk_lt_aleph0 _).le.trans hμ₀.le)
      (ciSup_le' fun H' => (hN H').trans (max_le hμ₀.le hν.le)))) (Fintype.card (Set (Fin r)))
  let e := Fintype.equivFin (Set (Fin r))
  let b (K : Set (Fin r)) (i : Fin m) : 𝕄 := (f (e K)).1 i
  -- the tuples `b K` for the sets `K` that contain the number `j`
  let H (j : ℕ) : Finset F :=
    (Finset.univ.filter fun K : Set (Fin r) => j ∈ Fin.val '' K).image fun K => f (e K)
  have hH {j : ℕ} {K : Set (Fin r)} (hj : j ∉ Fin.val '' K) :
      (N (H j) : Set 𝕄) ⊆ S ((Finset.univ.erase (e K)).image f) ∩ M := by
    refine subset_inter (subset_iUnion_of_subset ⟨H j, Finset.mem_powerset.2 fun x hx => ?_⟩
      Subset.rfl) (SetLike.coe_subset_coe.2 (hNM _))
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨fun h => hj ?_, Finset.mem_univ _⟩)
    rw [← e.injective h]
    exact (Finset.mem_filter.1 hK').2
  -- the realizations
  obtain ⟨a, ha⟩ := exists_seq_of_forall_smallerThan (κ := κ) (fun z : Fin n → 𝕄 => range z)
    (fun z => inferInstance) (Q := fun j D z =>
      (∀ K, j ∈ Fin.val '' K → φ.Realize (Sum.elim z (b K))) ∧
        L.ForkIndep (N (H j)) (range z) (M ∪ (⋃ K, range (b K)) ∪ D)) fun j D hD => by
      obtain ⟨z, hz, hzD⟩ := hreal (H j) (M ∪ (⋃ K, range (b K)) ∪ D) inferInstance
      refine ⟨z, fun K hK => hz _ (Finset.mem_image_of_mem _ ?_), hzD⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ K, hK⟩)
  refine ⟨fun j => a j, b, fun K => ⟨fun j hj => (ha j).1 K ⟨j, hj, rfl⟩, ?_⟩⟩
  -- we add the tuples `a j` with `j ∉ K` to the base, one after the other
  have : SmallerThan κ ↥(S ((Finset.univ.erase (e K)).image f) ∩ M) :=
    .of_subset inter_subset_right
  refine (Formula.DividesWith.union_entries (κ := κ) (J := (Fin.val '' K)ᶜ) (hf (e K))
    (fun j hj => hH hj) (fun j hj => (ha j).2.mono_right ?_) r).mono ?_
  · refine union_subset_union (union_subset_union inter_subset_right
      (subset_iUnion (fun K => range (b K)) K)) ?_
    rintro _ ⟨i, hi, l, rfl⟩
    exact mem_biUnion hi.2 ⟨l, rfl⟩
  · rintro _ ⟨j, hj, l, rfl⟩
    refine .inr ⟨j, ⟨?_, j.2⟩, l, rfl⟩
    rintro ⟨i, hi, hij⟩
    exact hj (Fin.val_injective hij ▸ hi)

/-- **Formulas with parameters from a set of size at most `μ`.** Let `𝕄` be a monster model of the
NTP₂ theory `T`, and let `μ` be a singular cardinal such that the size of `T` is less than the
cofinality of `μ`. Let the global type `p` not fork over the small elementary substructure `M`, and
let `A` be a set of size at most `μ`. Then there is an elementary substructure `N ≼ M` of size less
than `μ` such that no formula in `p` with parameters from `A` forks over `N`. -/
theorem exists_le_forall_not_forks (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] (hμ : μ.IsSingular)
    (hμ₀ : ℵ₀ < μ.ord.cof) (hL : lift.{w} L.card < lift.{max u v} μ.ord.cof)
    {p : L.GlobalType 𝕄 (Fin n)} {M : L.ElementarySubstructure 𝕄} [SmallerThan κ (M : Set 𝕄)]
    (hp : p.NonforkingOver M) {A : Set 𝕄} (hA : #A ≤ μ) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧
      ∀ ⦃m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄), (∀ i, b i ∈ A) →
        p.Contains φ b → ¬ φ.Forks b N := by
  by_contra! H
  -- one formula and one number for all small subsets of `M`
  obtain ⟨⟨⟨m, φ⟩, k⟩, hφ⟩ := exists_forall_of_lt_cof_ord (A := 𝕄) hμ.aleph0_le
    (lift_mk_formula_prod_nat_lt hμ₀ hL n)
    (P := fun q B => ∃ b : Fin q.1.1 → 𝕄, (∀ i, b i ∈ A) ∧ p.Contains q.1.2 b ∧
      q.1.2.DividesWith q.2 b (B ∩ M))
    (fun q B B' hB ⟨b, hbA, hb, hd⟩ => ⟨b, hbA, hb, hd.mono (inter_subset_inter_left _ hB)⟩)
    fun B hB => by
      obtain ⟨N, hNM, hBN, hN⟩ := M.exists_le_of_card_lt hμ hμ₀ hL (B := B ∩ M) inter_subset_right
        ((mk_le_mk_of_subset inter_subset_left).trans_lt hB)
      obtain ⟨m, φ, b, hbA, hb, hf⟩ := H N hNM hN
      have : SmallerThan κ (N : Set 𝕄) := .of_subset (SetLike.coe_subset_coe.2 hNM)
      have : IsModelSet L (N : Set 𝕄) := ⟨N, rfl⟩
      obtain ⟨k, hk⟩ := Formula.divides_iff_exists_dividesWith.1 (hf.divides hT)
      exact ⟨⟨⟨m, φ⟩, k⟩, b, hbA, hb, hk.mono hBN⟩
  -- there are patterns of all sizes for this formula
  obtain ⟨r, hr⟩ := hT.exists_forall_not_isSetsPattern (𝕄 := 𝕄) (κ := κ) φ k
  obtain ⟨a, b, hab⟩ := hp.exists_isSetsPattern (κ := κ) hT hμ hμ₀ hL hA (φ := φ) (k := k)
    (fun B hBM hB => by simpa only [inter_eq_left.2 hBM] using hφ B hB) r
  exact hr a b hab

end GlobalType.NonforkingOver

end FirstOrder.Language
