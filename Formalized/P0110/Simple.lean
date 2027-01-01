module

public import Formalized.Common.CountablyCategorical.Reflection
public import Formalized.Common.Supersimple
public import Formalized.P0110.Independence

/-!
# P0110: the theory is supersimple of finite SU-rank

Let `S` be a rich structure, and let `T` be its complete theory. We prove from the definitions that
`T` is simple, and that forking lowers the rank: if a formula `φ(x; b)` forks over a finite tuple
`c` and is satisfied by a tuple `a`, then the rank of `a` over `c` and `b` is smaller than its rank
over `c`. It follows that `T` is supersimple and that its types have finite SU-rank. By the results
of `Formalized.Common.CountablyCategorical.Reflection` it suffices to consider tuples in `S`.

Both proofs use a consequence of the independence theorem (`P0110.Rich.exists_common`). Suppose that
the rank of `a` over `D ∪ b` is the rank of `a` over the strong set `D`. Then for each `k`, among
infinitely many conjugates of `b` over `D` there are `k` conjugates that have a common conjugate of
`a`. So the formulas `φ(x; bᵢ)` for these conjugates `bᵢ` of `b` have a common solution if `φ(a; b)`
is true (`P0110.Rich.exists_common_solution`).

* `P0110.Rich.isSimple`: no formula has the tree property. On a suitable branch of a tree the rank
  of a solution `a` over the parameters would drop at every node, but it is at most `200` times the
  length of `a`.
* `P0110.Rich.rkOver_lt_of_forks`: forking lowers the rank.
* `P0110.Rich.not_forks`: if `φ(a; b)` is true and the rank of `a` and `b` together is the sum of
  their ranks, then `φ(x; b)` does not fork over the empty set.
* `P0110.Rich.not_suRankGE`, `P0110.Rich.isSupersimple`: the SU-rank of an `m`-tuple over any set is
  at most `200 * m`, and `T` is supersimple.
-/

@[expose] public section

namespace P0110

open Finset FirstOrder PLS CountablyCategorical

variable {S : PLS ℕ} {m n : ℕ} {ι : Type*} [Fintype ι]

/-! ### Tuples and ranks -/

/-- The set of the values of a finite tuple. -/
def vals (a : ι → ℕ) : Finset ℕ := univ.image a

theorem mem_vals {a : ι → ℕ} {x : ℕ} : x ∈ vals a ↔ ∃ i, a i = x := by simp [vals]

theorem apply_mem_vals (a : ι → ℕ) (i : ι) : a i ∈ vals a := mem_vals.2 ⟨i, rfl⟩

theorem vals_comp (σ : ℕ → ℕ) (a : ι → ℕ) : vals (σ ∘ a) = (vals a).image σ :=
  (image_image ..).symm

theorem vals_sumElim {J : Type*} [Fintype J] (a : ι → ℕ) (b : J → ℕ) :
    vals (Sum.elim a b) = vals a ∪ vals b := by
  ext x
  simp [mem_vals]

theorem card_vals_le (a : Fin m → ℕ) : #(vals a) ≤ m := card_image_le.trans (by simp)

theorem Rich.rkOver_empty (hS : Rich S) (X : Finset ℕ) : rkOver S X ∅ = S.rk Set.univ X := by
  rw [rkOver, empty_union, hS.good.rk_empty, sub_zero]

theorem Rich.rkOver_empty_le (hS : Rich S) (a : Fin m → ℕ) : rkOver S (vals a) ∅ ≤ 200 * m := by
  have h₁ := hS.good.rk_le_card (Set.subset_univ (vals a : Set ℕ))
  have h₂ := card_vals_le a
  rw [hS.rkOver_empty]
  omega

/-- The rank over `Y ∪ Z` does not change if `Y` is replaced by its closure. -/
theorem Rich.rkOver_cl_union (hS : Rich S) (X Y Z : Finset ℕ) :
    rkOver S X (S.cl Set.univ Y ∪ Z) = rkOver S X (Y ∪ Z) := by
  rw [← rkOver_cl hS.good, hS.good.cl_cl_union (Set.subset_univ _) (Set.subset_univ _),
    rkOver_cl hS.good]

/-- Automorphisms preserve the truth of formulas. -/
theorem realize_perm_iff {D : Set ℕ} {σ : Equiv.Perm ℕ} (hσ : σ ∈ S.autFix D) {α : Type*}
    (φ : Lang.Formula α) (v : α → S.Carrier) :
    φ.Realize (M := S.Carrier) (fun i => σ (v i)) ↔ φ.Realize v :=
  Language.StrongHomClass.realize_formula (equivOfMem hσ) φ

theorem realize_sum_perm_iff {D : Set ℕ} {σ : Equiv.Perm ℕ} (hσ : σ ∈ S.autFix D)
    (φ : Lang.Formula (Fin m ⊕ Fin n)) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    φ.Realize (M := S.Carrier) (Sum.elim (fun x => σ (a x)) fun x => σ (b x)) ↔
      φ.Realize (M := S.Carrier) (Sum.elim a b) := by
  have e : (Sum.elim (fun x => σ (a x)) fun x => σ (b x) : Fin m ⊕ Fin n → S.Carrier) =
      fun x => σ (Sum.elim a b x) := by
    funext x
    rcases x with x | x <;> rfl
  rw [e]
  exact realize_perm_iff hσ φ _

/-! ### Common solutions -/

/-- Let `φ(a; b)` be true, and suppose that the rank of `a` over `D ∪ b` is the rank of `a` over the
strong set `D`. Then for every infinite sequence `τ₀ b, τ₁ b, …` of conjugates of `b` over `D` and
every `k` there are `k` indices `i` such that the formulas `φ(x; τᵢ b)` have a common solution. -/
theorem Rich.exists_common_solution (hS : Rich S) {D : Finset ℕ} (hD : S.StrongIn Set.univ D)
    {a : Fin m → S.Carrier} {b : Fin n → S.Carrier}
    (h : rkOver S (vals a) (D ∪ vals b) = rkOver S (vals a) D) {τ : ℕ → Equiv.Perm ℕ}
    (hτ : ∀ i, τ i ∈ S.autFix D) {φ : Lang.Formula (Fin m ⊕ Fin n)}
    (hφ : φ.Realize (Sum.elim a b)) (k : ℕ) :
    ∃ s : Finset ℕ, #s = k ∧ ∃ a' : Fin m → S.Carrier, ∀ i ∈ s,
      φ.Realize (M := S.Carrier) (Sum.elim a' fun j => τ i (b j)) := by
  obtain ⟨s, hs, σ, hσ, hσ'⟩ := hS.exists_common hD h τ hτ k
  refine ⟨s, hs, ?_⟩
  obtain rfl | ⟨i₀, hi₀⟩ := s.eq_empty_or_nonempty
  · exact ⟨a, by simp⟩
  refine ⟨fun j => σ i₀ (a j), fun i hi => ?_⟩
  have h₁ : (fun j => σ i₀ (a j)) = fun j => σ i (a j) :=
    funext fun j => hσ' i₀ hi₀ i hi _ (apply_mem_vals a j)
  have h₂ : (fun j => τ i (b j)) = fun j => σ i (b j) :=
    funext fun j => ((hσ i hi).2 _ (apply_mem_vals b j)).symm
  rw [h₁, h₂]
  exact (realize_sum_perm_iff (hσ i hi).1 φ a b).2 hφ

/-- Let `b₀, b₁, …` be tuples such that no tuple satisfies `k` of the formulas `φ(x; bᵢ)`, and let
`J` be an infinite set of indices such that the tuples `bᵢ` for `i ∈ J` are conjugate over the
strong set `D`. If `a` satisfies one of the formulas `φ(x; bᵢ)` with `i ∈ J`, then the rank of `a`
over `D ∪ bᵢ` is smaller than the rank of `a` over `D`. -/
theorem Rich.rkOver_lt (hS : Rich S) {D : Finset ℕ} (hD : S.StrongIn Set.univ D)
    {b : ℕ → Fin n → S.Carrier} {J : Set ℕ} (hJ : J.Infinite)
    (hb : ∀ i ∈ J, ∀ j ∈ J, ∃ σ ∈ S.autFix D, ∀ x, σ (b i x) = b j x)
    {φ : Lang.Formula (Fin m ⊕ Fin n)} {k : ℕ}
    (hk : ∀ s : Finset ℕ, #s = k → ¬ ∃ a : Fin m → S.Carrier, ∀ i ∈ s, φ.Realize (Sum.elim a (b i)))
    {i : ℕ} (hi : i ∈ J) {a : Fin m → S.Carrier} (ha : φ.Realize (Sum.elim a (b i))) :
    rkOver S (vals a) (D ∪ vals (b i)) < rkOver S (vals a) D := by
  refine lt_of_le_of_ne (rkOver_anti hS.good subset_union_left) fun h => ?_
  let e := hJ.natEmbedding
  choose τ hτ hτ' using fun j => hb i hi (e j) (e j).2
  obtain ⟨s, hs, a', ha'⟩ := hS.exists_common_solution hD h hτ ha k
  refine hk (s.map (e.trans (.subtype _))) (by simpa using hs) ⟨a', fun j hj => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_map.1 hj
  have := ha' l hl
  simp only [hτ'] at this
  exact this

/-! ### Simplicity -/

/-- Let `bₛ` be the tuples of a tree of formulas `φ(x; bₛ)` as in the definition of the tree
property. For every node `s`, every strong set `D` and every `N` there is a node `t` above `s` such
that every common solution of the formulas between `s` and `t` has rank at least `N` over `D`. -/
theorem Rich.exists_le_rkOver (hS : Rich S) {φ : Lang.Formula (Fin m ⊕ Fin n)} {k : ℕ}
    {b : List ℕ → Fin n → S.Carrier}
    (hk : ∀ (s : List ℕ) (I : Finset ℕ), #I = k →
      ¬ ∃ a : Fin m → S.Carrier, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) (N : ℕ) :
    ∀ (s : List ℕ) (D : Finset ℕ), S.StrongIn Set.univ D → ∃ t, s <+: t ∧
      ∀ a : Fin m → S.Carrier, (∀ u, s <+: u → u <+: t → u ≠ s → φ.Realize (Sum.elim a (b u))) →
        N ≤ rkOver S (vals a) D := by
  induction N with
  | zero => exact fun s D _ => ⟨s, List.prefix_rfl, fun a _ => by
      simpa using rkOver_nonneg hS.good⟩
  | succ N ih =>
    intro s D hD
    obtain ⟨J, -, hJ, hb⟩ := hS.exists_infinite_conj D Set.infinite_univ fun i => b (s ++ [i])
    obtain ⟨i, hi⟩ := hJ.nonempty
    obtain ⟨t, hst, ht⟩ := ih (s ++ [i]) (S.cl Set.univ (D ∪ vals (b (s ++ [i]))))
      (hS.good.strongIn_cl (Set.subset_univ _))
    refine ⟨t, (List.prefix_append _ _).trans hst, fun a ha => ?_⟩
    have h₁ := ht a fun u hu hut hne => ha u ((List.prefix_append _ _).trans hu) hut ?_
    · have h₂ := hS.rkOver_lt hD hJ hb (hk s) hi (ha _ (List.prefix_append _ _) hst (by simp))
      rw [rkOver_cl hS.good] at h₁
      push_cast
      omega
    · rintro rfl
      simpa using hu.length_le

/-- **Simplicity.** The complete theory of a rich structure is simple. -/
theorem Rich.isSimple (hS : Rich S) : (Lang.completeTheory S.Carrier).IsSimple := by
  intro m n φ h
  obtain ⟨k, b, hk, hb⟩ := hasTreePropertyIn_of_hasTreeProperty hS.hasFinitelyManyOrbits h
  obtain ⟨t, -, ht⟩ := hS.exists_le_rkOver hk (200 * m + 1) [] ∅ hS.good.strongIn_empty
  obtain ⟨a, ha⟩ := hb t
  have h₁ := ht a fun u _ hut hu => ha u hut hu
  have h₂ := hS.rkOver_empty_le a
  push_cast at h₁
  omega

/-! ### Forking lowers the rank -/

/-- Let `σ₀, σ₁, …` be automorphisms that fix the finite tuple `c`, such that no tuple satisfies `k`
of the formulas `ψ(x; σᵢ d)`. If `ψ(a; d)` is true, then the rank of `a` over `c` and `d` is smaller
than the rank of `a` over `c`. -/
theorem Rich.rkOver_lt_of_perm (hS : Rich S) {c : ι → ℕ} {a : Fin m → ℕ} {d : Fin n → ℕ}
    {ψ : Lang.Formula (Fin m ⊕ Fin n)} (ha : ψ.Realize (M := S.Carrier) (Sum.elim a d)) {k : ℕ}
    {σ : ℕ → Equiv.Perm ℕ} (hσ : ∀ i, σ i ∈ S.autFix ∅) (hc : ∀ i x, σ i (c x) = c x)
    (hk : ∀ s : Finset ℕ, #s = k → ¬ ∃ a : Fin m → S.Carrier, ∀ i ∈ s,
      ψ.Realize (M := S.Carrier) (Sum.elim a fun x => σ i (d x))) :
    rkOver S (vals a) (vals c ∪ vals d) < rkOver S (vals a) (vals c) := by
  -- infinitely many of the tuples `σᵢ d` are conjugate over the closure of `c`
  obtain ⟨J, -, hJ, hb⟩ := hS.exists_infinite_conj (S.cl Set.univ (vals c)) Set.infinite_univ
    fun i x => σ i (d x)
  obtain ⟨i, hi⟩ := hJ.nonempty
  have key := hS.rkOver_lt (hS.good.strongIn_cl (Set.subset_univ _)) hJ hb hk hi
    ((realize_sum_perm_iff (hσ i) ψ a d).2 ha)
  have hc' : (vals c).image (σ i) = vals c := by
    rw [← vals_comp]
    exact congrArg vals (funext (hc i))
  have ha'' : vals (fun x => σ i (a x)) = (vals a).image (σ i) := vals_comp (σ i) a
  have hd : vals (fun x => σ i (d x)) = (vals d).image (σ i) := vals_comp (σ i) d
  rw [rkOver_cl hS.good, hS.rkOver_cl_union, ha'', hd, ← hc', ← image_union,
    rkOver_image hS.good (hσ i), rkOver_image hS.good (hσ i)] at key
  exact key

/-- **Forking lowers the rank.** If `φ(a; b)` is true and `φ(x; b)` forks over the finite tuple `c`,
then the rank of `a` over `c` and `b` is smaller than the rank of `a` over `c`. -/
theorem Rich.rkOver_lt_of_forks (hS : Rich S) {c : ι → S.Carrier} {a : Fin m → S.Carrier}
    {b : Fin n → S.Carrier} {φ : Lang.Formula (Fin m ⊕ Fin n)} (ha : φ.Realize (Sum.elim a b))
    (hφ : φ.Forks b (Set.range c)) :
    rkOver S (vals a) (vals c ∪ vals b) < rkOver S (vals a) (vals c) := by
  obtain ⟨r, m', ψ, d, hψ, hd⟩ := exists_of_forks hS.hasFinitelyManyOrbits hφ
  -- we may assume that `a` is independent from the parameters `dₗ` over `c` and `b`
  have hD := hS.good.strongIn_cl (Set.subset_univ ((vals c ∪ vals b : Finset ℕ) : Set ℕ))
  have hcb := hS.good.subset_cl (Set.subset_univ ((vals c ∪ vals b : Finset ℕ) : Set ℕ))
  obtain ⟨σ, hσ, h⟩ := hS.exists_free_rk hD (vals a) (univ.biUnion fun l => vals (d l))
  have hσb : (fun x => σ (b x)) = b := funext fun x =>
    apply_of_mem_autFix hσ (hcb (mem_union_right _ (apply_mem_vals b x)))
  have hσc : (vals c).image σ = vals c :=
    image_eq_of_mem_autFix hσ (subset_union_left.trans hcb)
  obtain ⟨l, hl⟩ := hψ (fun x => σ (a x)) (by
    have := (realize_sum_perm_iff hσ φ a b).2 ha
    rwa [hσb] at this)
  obtain ⟨k, τ, hτ, hk⟩ := hd l
  have hσa : (vals a).image σ = vals fun x => σ (a x) := (vals_comp σ a).symm
  calc rkOver S (vals a) (vals c ∪ vals b)
      = rkOver S ((vals a).image σ) (S.cl Set.univ (vals c ∪ vals b) ∪
          univ.biUnion fun l => vals (d l)) := by rw [h, rkOver_cl hS.good]
    _ ≤ rkOver S ((vals a).image σ) (vals c ∪ vals (d l)) :=
        rkOver_anti hS.good (union_subset_union (subset_union_left.trans hcb)
          (subset_biUnion_of_mem (fun l => vals (d l)) (mem_univ l)))
    _ < rkOver S ((vals a).image σ) (vals c) := by
        rw [hσa]
        exact hS.rkOver_lt_of_perm hl (fun i => toEquiv_mem_autFix (τ i))
          (fun i x => congrFun (hτ i) x) hk
    _ = rkOver S (vals a) (vals c) := by
        conv_lhs => rw [← hσc]
        exact rkOver_image hS.good hσ _ _

/-- If the rank of the tuples `a` and `b` together is the sum of their ranks, then no formula
`φ(x; b)` that is satisfied by `a` forks over the empty set. -/
theorem Rich.not_forks (hS : Rich S) {a : Fin m → S.Carrier} {b : Fin n → S.Carrier}
    (h : S.rk Set.univ (vals a ∪ vals b) = S.rk Set.univ (vals a) + S.rk Set.univ (vals b))
    {φ : Lang.Formula (Fin m ⊕ Fin n)} (hφ : φ.Realize (Sum.elim a b)) : ¬ φ.Forks b ∅ := by
  intro hf
  have key := hS.rkOver_lt_of_forks (c := (Fin.elim0 : Fin 0 → S.Carrier)) hφ
    (by rwa [Set.range_eq_empty])
  have h₀ : vals (Fin.elim0 : Fin 0 → S.Carrier) = ∅ := image_empty _
  rw [h₀, hS.rkOver_empty, empty_union, rkOver, union_comm, h] at key
  omega

/-! ### The SU-rank -/

/-- **The SU-rank is at most the rank.** Let `a` be a tuple and let `C` be a set in a model `M` of
the complete theory of a rich structure `S`. Let `c` be a finite tuple from `C`, and let `a₀` and
`c₀` be tuples of `S` such that `a₀, c₀` has the same type as `a, c`. If the type of `a` over `C`
has SU-rank at least `n`, then the rank of `a₀` over `c₀` is at least `n`. -/
theorem Rich.le_rkOver_of_suRankGE (hS : Rich S) {a₀ : Fin m → S.Carrier} (n : ℕ) :
    ∀ {M : Type} [Lang.Structure M] [Nonempty M] {a : Fin m → M} {C : Set M} {ι : Type} [Fintype ι]
      {c : ι → M} {c₀ : ι → S.Carrier}, Lang.SURankGE n a C → (∀ i, c i ∈ C) →
      Lang.SameType (Sum.elim a₀ c₀) (Sum.elim a c) → (n : ℤ) ≤ rkOver S (vals a₀) (vals c₀) := by
  induction n with
  | zero => exact fun _ _ _ => by simpa using rkOver_nonneg hS.good
  | succ n ih =>
    intro M _ _ a C ι _ c c₀ h hc h₀
    obtain ⟨N, _, e, a', B, hB, ha', ⟨l, φ, b, hb, hφa, hφ⟩, hr⟩ := h
    have : Nonempty N := Nonempty.map e inferInstance
    have hce : Set.range (e ∘ c) ⊆ e '' C := by
      rintro _ ⟨i, rfl⟩
      exact Set.mem_image_of_mem e (hc i)
    -- there is an elementary embedding of `S` whose image contains `a'`, `c` and `b`
    have h₁ : Lang.SameType (Sum.elim a₀ c₀) (Sum.elim a' (e ∘ c)) := by
      have := Language.sameTypeOver_range_iff.1 (ha'.mono hce).symm
      rw [← Sum.comp_elim] at this
      exact (h₀.trans (e.sameType _)).trans this
    obtain ⟨g, hg, hg'⟩ := exists_elementaryEmbedding hS.hasFinitelyManyOrbits h₁
      (Set.countable_range b)
    choose b₀ hb₀ using fun i => hg ⟨i, rfl⟩
    obtain rfl : g ∘ b₀ = b := funext hb₀
    obtain rfl : g ∘ a₀ = a' := congrArg (· ∘ Sum.inl) hg'
    have hgc : g ∘ c₀ = e ∘ c := congrArg (· ∘ Sum.inr) hg'
    -- forking lowers the rank
    rw [← Sum.comp_elim, g.map_formula] at hφa
    have h₂ := hS.rkOver_lt_of_forks (c := c₀) hφa
      (Language.Formula.Forks.of_comp g (hφ.mono (by rwa [← Set.range_comp, hgc])))
    have h₃ := ih hr (c := Sum.elim (e ∘ c) (g ∘ b₀)) (c₀ := Sum.elim c₀ b₀)
      (Sum.rec (fun i => hB (Set.mem_image_of_mem e (hc i))) hb) (by
        rw [← hgc, ← Sum.comp_elim, ← Sum.comp_elim]
        exact g.sameType _)
    have h₄ : vals (Sum.elim c₀ b₀ : ι ⊕ Fin l → S.Carrier) = vals c₀ ∪ vals b₀ :=
      vals_sumElim c₀ b₀
    rw [h₄] at h₃
    push_cast
    omega

/-- The SU-rank of the type of an `m`-tuple over a set is at most `200 * m`. -/
theorem Rich.not_suRankGE (hS : Rich S) {M : Type} [Lang.Structure M] [Nonempty M]
    [M ⊨ Lang.completeTheory S.Carrier] (a : Fin m → M) (C : Set M) :
    ¬ Lang.SURankGE (200 * m + 1) a C := by
  intro h
  obtain ⟨g, hg, -⟩ := exists_elementaryEmbedding hS.hasFinitelyManyOrbits
    (sameType_of_isEmpty (Fin.elim0 : Fin 0 → S.Carrier) (Fin.elim0 : Fin 0 → M))
    (Set.countable_range a)
  choose a₀ ha₀ using fun i => hg ⟨i, rfl⟩
  obtain rfl : g ∘ a₀ = a := funext ha₀
  have key := hS.le_rkOver_of_suRankGE (a₀ := a₀) (c₀ := (Fin.elim0 : Fin 0 → S.Carrier)) _ h
    (c := g ∘ Fin.elim0) (fun i => i.elim0) (by
      rw [← Sum.comp_elim]
      exact g.sameType _)
  have h₀ : vals (Fin.elim0 : Fin 0 → S.Carrier) = ∅ := image_empty _
  have h₁ := hS.rkOver_empty_le a₀
  rw [h₀] at key
  push_cast at key
  omega

/-- The complete theory of a rich structure has finite SU-rank. -/
theorem Rich.hasFiniteSURank (hS : Rich S) : (Lang.completeTheory S.Carrier).HasFiniteSURank :=
  fun _ _ _ _ _ a C => ⟨_, hS.not_suRankGE a C⟩

/-- The complete theory of a rich structure is supersimple. -/
theorem Rich.isSupersimple (hS : Rich S) : (Lang.completeTheory S.Carrier).IsSupersimple :=
  hS.isSimple.isSupersimple hS.hasFiniteSURank

end P0110
