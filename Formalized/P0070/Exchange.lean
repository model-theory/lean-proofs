module

public import Formalized.P0070.Leading
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The exchange property

Let `K` be a C-minimal field in which decreasing sequences of nonempty definable subsets of `K` have
a common point. We show that the algebraic closure has the exchange property
(`P0070.mem_acl_of_notMem_acl`).

Let `c` be algebraic over `A ∪ {b}` and let `b` be not algebraic over `A ∪ {c}`. There are finite
sets `D x` with at most `n` elements, for `x ∈ K`, that form a definable family over `A`, such that
`c ∈ D b`. Let `N x` be the set of all `y` with `y ∈ D x'` for all `x'` near `x`. Where the number
of elements of `N x` is as large as possible, `N` is constant. Therefore `N` is locally constant
outside a finite set. By `P0070.finite_range` the functions that send `x` to the product of `t - y`
for `y ∈ N x` take only finitely many values, for all `t ∈ K`. The set `N x` is determined by these
products for `n + 1` different elements `t`. So there are only finitely many sets `N x`, and the
union of these sets is finite. It consists of all `y` such that `y ∈ D x` for infinitely many `x`.
So it is definable over `A`, and it contains `c`.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u

namespace P0070

/-! ### Products over finite sets -/

open Classical in
/-- The product of `t - y` over all elements `y` of the finite set `N`. -/
noncomputable def prodSub {K : Type u} [Field K] (N : Set K) (hN : N.Finite) (t : K) : K :=
  ∏ y ∈ hN.toFinset, (t - y)

/-- A finite set with at most `n` elements is determined by the products `∏ (t - y)` for `n + 1`
different elements `t`. -/
theorem eq_of_prodSub_eq {K : Type u} [Field K] {n : ℕ} {t : Fin (n + 1) → K}
    (ht : Function.Injective t) {N N' : Set K} (hN : N.Finite) (hN' : N'.Finite)
    (h : N.ncard ≤ n) (h' : N'.ncard ≤ n)
    (heq : ∀ i, prodSub N hN (t i) = prodSub N' hN' (t i)) : N = N' := by
  classical
  -- the polynomial with the given zeros
  let P : Finset K → Polynomial K := fun s => ∏ y ∈ s, (Polynomial.X - Polynomial.C y)
  have hP (s : Finset K) (hs : s.card ≤ n) :
      (P s).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Polynomial.degree_prod, Finset.sum_congr rfl fun y _ => Polynomial.degree_X_sub_C y]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hs
  have hP' (s : Finset K) (x : K) : x ∈ s ↔ (P s).eval x = 0 := by
    simp [P, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have h₁ : P hN.toFinset = P hN'.toFinset := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ ht.injOn
      (hP _ (by rwa [← ncard_eq_toFinset_card N hN])) (hP _ (by
        rwa [← ncard_eq_toFinset_card N' hN'])) fun i _ => ?_
    simpa [P, Polynomial.eval_prod, prodSub] using heq i
  ext x
  rw [← hN.mem_toFinset, hP', h₁, ← hP', hN'.mem_toFinset]

section Products

variable {L : Language} {K : Type u} [Field K] [L.Structure K] [DefinableField L K]

@[fun_prop]
theorem def_prod {X I : Type*} [PlotSpace L K X] [Fintype I] {f : I → X → K}
    (hf : ∀ i, Def[L, K] (f i)) : Def[L, K] fun x => ∏ i, f i x := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using DefinableOver.one
  | insert i s hi ih => simpa [Finset.prod_insert hi] using (hf i).mul ih

/-- The product of `t - y` over the elements `y` of the finite sets of a definable family is a
definable function. -/
theorem def_prodSub {N : K → Set K} (hN : Def[L, K] N) {n : ℕ} (hfin : ∀ x, (N x).Finite)
    (hn : ∀ x, (N x).ncard ≤ n) (t : K) : Def[L, K] fun x => prodSub (N x) (hfin x) t := by
  classical
  have h (x z : K) : prodSub (N x) (hfin x) t = z ↔ ∃ j : Fin (n + 1), ∃ y : Fin j → K,
      (∀ i i', y i = y i' → i = i') ∧ (∀ w, w ∈ N x ↔ ∃ i, y i = w) ∧ ∏ i, (t - y i) = z := by
    constructor
    · rintro rfl
      let e := (hfin x).toFinset.equivFin
      refine ⟨⟨(hfin x).toFinset.card, Nat.lt_succ_of_le ?_⟩, fun i => e.symm i, fun i i' h => ?_,
        fun w => ?_, ?_⟩
      · rw [← ncard_eq_toFinset_card (N x) (hfin x)]
        exact hn x
      · exact e.symm.injective (Subtype.ext h)
      · rw [← (hfin x).mem_toFinset]
        exact ⟨fun hw => ⟨e ⟨w, hw⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e.symm i).2⟩
      · exact (e.symm.prod_comp fun y => t - (y : K)).trans
          (Finset.prod_coe_sort (hfin x).toFinset fun y => t - y)
    · rintro ⟨j, y, hy, hN, rfl⟩
      have h₁ : (hfin x).toFinset = Finset.univ.image y := by
        ext w
        simp [hN]
      rw [prodSub, h₁, Finset.prod_image fun i _ i' _ => hy i i']
  refine .of_graph ?_
  simp only [h]
  fun_prop

end Products

/-! ### Definable families of finite sets -/

variable {L : Language} {K : Type u} [L.Structure K]

/-- A set that is defined with the parameter `b` and with parameters from `A` is a member of a
family of sets with one parameter that is definable over `A`. -/
theorem exists_family_insert {A : Set K} {b : K} {S : Set K}
    (hS : L.IsDefinableSetOver (insert b A) S) :
    ∃ E : K → Set K, L.DefinableOver A E ∧ E b = S := by
  classical
  have hS' : L.IsDefinableSetOver (insert b A) {x : Fin 1 → K | x 0 ∈ S} :=
    DefinableOver.comp (f := fun x => x ∈ S) hS (.apply 0)
  obtain ⟨s, c, F, hc, hF, h⟩ := hS'.exists_family
  have hc' : L.DefinableOver A fun x : K => fun i => if c i = b then x else c i := by
    refine .pi fun i => ?_
    by_cases hi : c i = b
    · simpa only [hi, ite_true] using DefinableOver.id
    · simpa only [hi, ite_false] using
        DefinableOver.const ((L.dcl K).le_closure _ ((hc i).resolve_left hi))
  refine ⟨fun x => {y | ![y] ∈ F fun i => if c i = b then x else c i},
    .ofPred (.mem (((hF.mono (empty_subset A)).comp hc').comp .fst) (by fun_prop)), ?_⟩
  have h₁ : (fun i => if c i = b then b else c i) = c := by
    ext i
    split_ifs with hi
    · exact hi.symm
    · rfl
  ext y
  rw [mem_ofPred_eq, h₁, h]
  rfl

variable [Field K] [ValField K] [Ample K] [CMin L K]

/-- Let `D x`, for `x ∈ K`, be finite sets with at most `n` elements that form a definable family.
Then there are only finitely many elements that belong to infinitely many of these sets. -/
theorem finite_infinite (hsat : IsSat L K) {D : K → Set K} (hD : Def[L, K] D) {n : ℕ}
    (hn : ∀ x, (D x).encard ≤ n) : {y | {x | y ∈ D x}.Infinite}.Finite := by
  -- the set of all elements that belong to the sets `D x'` for all `x'` near `x`
  let N : K → Set K := fun x => {y | ∃ δ : Γ K, δ ≠ 0 ∧ ∀ x', v (x' - x) < δ → y ∈ D x'}
  have hN : Def[L, K] N := by fun_prop
  have hND (x : K) : N x ⊆ D x := fun y ⟨δ, hδ, h⟩ =>
    h x (by simpa [pos_iff_ne_zero] using hδ)
  have hfin (x : K) : (N x).Finite := (finite_of_encard_le_coe (hn x)).subset (hND x)
  have hcard (x : K) : (N x).ncard ≤ n := by
    have h := (encard_le_encard (hND x)).trans (hn x)
    rwa [← (hfin x).cast_ncard_eq, Nat.cast_le] at h
  have hsub (x : K) : ∃ δ : Γ K, δ ≠ 0 ∧ ∀ x', v (x' - x) < δ → N x ⊆ N x' := by
    choose! δ hδ h using fun y (hy : y ∈ N x) => hy
    obtain ⟨ε, hε, hε'⟩ := exists_ne_zero_forall_le ((hfin x).image δ) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hδ y hy)
    refine ⟨ε, hε, fun x' hx' y hy => ⟨δ y, hδ y hy, fun z hz => h y hy z (v_sub_lt hz ?_)⟩⟩
    exact hx'.trans_le (hε' _ ⟨y, hy, rfl⟩)
  -- the family `N` is locally constant outside a finite set
  have hloc : {x | ¬ ∃ δ : Γ K, δ ≠ 0 ∧ ∀ x', v (x' - x) < δ → ∀ y, y ∈ N x' ↔ y ∈ N x}.Finite := by
    by_contra hinf
    obtain ⟨p, -, γ, hγ, hp⟩ := exists_ball (L := L) (by fun_prop) hinf
    obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := exists_max_image
      ((fun x => (N x).ncard) '' {x | v (x - p) < γ}) id
      ((finite_le_nat n).subset (by rintro _ ⟨x, -, rfl⟩; exact hcard x))
      ⟨_, p, by simpa [pos_iff_ne_zero] using hγ, rfl⟩
    obtain ⟨δ, hδ, h⟩ := hsub x
    refine hp x hx ⟨min δ γ, by rcases min_choice δ γ with h | h <;> rw [h] <;> assumption,
      fun x' hx' y => ?_⟩
    rw [lt_min_iff] at hx'
    rw [eq_of_subset_of_ncard_le (h x' hx'.1) (hmax _ ⟨x', v_sub_lt hx'.2 hx, rfl⟩) (hfin x')]
  -- so there are only finitely many sets `N x`
  have hprod (t : K) : (range fun x => prodSub (N x) (hfin x) t).Finite := by
    refine finite_range hsat (def_prodSub hN hfin hcard t) (hloc.subset fun x hx => ?_)
    rintro ⟨δ, hδ, h⟩
    refine hx ⟨δ, hδ, fun x' hx' => ?_⟩
    have h₁ : N x' = N x := Set.ext (h x' hx')
    simp only [h₁]
  have hrange : (range N).Finite := by
    have : Infinite K := infinite_univ_iff.1
      (infinite_of_ball (p := 0) one_ne_zero fun _ _ => mem_univ _)
    let t : Fin (n + 1) → K := fun i => Infinite.natEmbedding K i
    have ht : Function.Injective t := (Infinite.natEmbedding K).injective.comp Fin.val_injective
    have h₁ : (range fun x i => prodSub (N x) (hfin x) (t i)).Finite := by
      refine (Finite.pi fun i => hprod (t i)).subset ?_
      rintro _ ⟨x, rfl⟩ i -
      exact ⟨x, rfl⟩
    choose! e he using fun z (hz : z ∈ range fun x i => prodSub (N x) (hfin x) (t i)) => hz
    refine (h₁.image fun z => N (e z)).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, eq_of_prodSub_eq ht (hfin _) (hfin x) (hcard _) (hcard x) fun i => ?_⟩
    exact congrFun (he _ ⟨x, rfl⟩) i
  refine (hrange.sUnion ?_).subset fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact hfin x
  · obtain ⟨p, -, δ, hδ, h⟩ := exists_ball (L := L) (by fun_prop) hy
    exact ⟨N p, ⟨p, rfl⟩, δ, hδ, h⟩

/-- **The exchange property.** If `c` is algebraic over `A ∪ {b}` but not over `A`, then `b` is
algebraic over `A ∪ {c}`. -/
theorem mem_acl_of_notMem_acl (hsat : IsSat L K) {A : Set K} {b c : K}
    (hc : c ∈ L.acl K (insert b A)) (hc' : c ∉ L.acl K A) : b ∈ L.acl K (insert c A) := by
  by_contra hb
  obtain ⟨S, hS, hSfin, hcS⟩ := mem_acl_iff.1 hc
  obtain ⟨E, hE, rfl⟩ := exists_family_insert (isDefinableSetOver_iff_definable₁.2 hS)
  -- we remove the sets with too many elements from the family
  let n := (E b).ncard
  let D : K → Set K := fun x => {y | (E x).encard ≤ n ∧ y ∈ E x}
  have hD : L.DefinableOver A D := by
    have h (x : K) : (E x).encard ≤ n ↔
        ¬ ∃ y : Fin (n + 1) → K, (∀ i j, i ≠ j → y i ≠ y j) ∧ ∀ i, y i ∈ E x :=
      (not_iff_comm.1 encard_gt_iff_exists_fin).symm
    simp only [D, h]
    fun_prop
  have hDn (x : K) : (D x).encard ≤ n := by
    by_cases h : (E x).encard ≤ n
    · exact (encard_le_encard (show D x ⊆ E x from fun y hy => hy.2)).trans h
    · have : D x = ∅ := eq_empty_of_forall_notMem fun y hy => h hy.1
      simp [this]
  have hcD : c ∈ D b := ⟨(hSfin.cast_ncard_eq).ge, hcS⟩
  -- the element `c` belongs to infinitely many of the sets
  have hinf : {x | c ∈ D x}.Infinite := by
    intro hfin
    refine hb (mem_acl_iff.2 ⟨_, isDefinableSetOver_iff_definable₁.1 ?_, hfin, hcD⟩)
    exact (DefinableOver.set_iff.1 (hD.mono (subset_insert c A))).comp (g := fun x => (x, c))
      (.prodMk .id (.const ((L.dcl K).le_closure _ (mem_insert c A))))
  refine hc' (mem_acl_iff.2 ⟨_, isDefinableSetOver_iff_definable₁.1 ?_,
    finite_infinite hsat (hD.mono (subset_univ A)) hDn, hinf⟩)
  have h (y : K) : {x | y ∈ D x}.Infinite ↔
      ∃ p d : K, v (0 : K) < v d ∧ ∀ x, v (x - p) < v d → y ∈ D x := by
    constructor
    · intro hy
      obtain ⟨p, -, δ, hδ, h⟩ := exists_ball (L := L) (P := fun x => y ∈ D x) (by
        have := hD.mono (subset_univ A)
        fun_prop) hy
      obtain ⟨d, rfl⟩ := exists_v_eq δ
      exact ⟨p, d, by simpa [pos_iff_ne_zero] using hδ, h⟩
    · rintro ⟨p, d, hd, h⟩
      exact infinite_of_ball (by simpa [pos_iff_ne_zero] using hd) h
  change L.DefinableOver A fun y => {x | y ∈ D x}.Infinite
  simp only [h]
  fun_prop

/-- In a definable family of subsets of `K` the finite sets have a bounded number of elements. -/
theorem exists_encard_le (hsat : IsSat L K) {α : Type} [Finite α] {E : (α → K) → Set K}
    (hE : Def[L, K] E) : ∃ k : ℕ, ∀ b, (E b).Infinite ∨ (E b).encard ≤ k := by
  by_contra! hno
  obtain ⟨b, hb⟩ := hsat α (fun k b => ¬ (E b).Infinite ∧ ¬ (E b).encard ≤ k)
    (fun k => (def_infinite (P := fun b x => x ∈ E b) (by fun_prop)).not.and hE.encard_le.not)
    (fun k b h => ⟨h.1, fun h' => h.2 (h'.trans (by gcongr; simp))⟩)
    fun k => (hno k).imp fun b hb => ⟨not_infinite.2 hb.1, hb.2.not_ge⟩
  obtain ⟨k, hk⟩ := (not_infinite.1 (hb 0).1).exists_encard_eq_coe
  exact (hb k).2 hk.le

end P0070
