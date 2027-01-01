module

public import Formalized.Common.IndependenceSentence
public import Formalized.P0056.Graph

/-!
# Homogeneous subsequences in NIP structures

Let `φ(x₁, x₂; z)` be a formula in a NIP structure `M`, where `x₁` and `x₂` are tuples of the same
length. For a parameter `b` and a finite sequence of tuples `a i` in `M`, we join two indices
`i < j` by an edge if `φ(a i, a j; b)` is true. The formula need not be symmetric. We show that one
number bounds the VC-dimensions of all these graphs (`P0056.exists_vcDim_orderGraph_le`). Let `S` be
a set of `k₁ + k₂` indices. Every index `i` lies after all of the first `k₁` elements of `S` or
before all of the last `k₂` elements. In the first case, the formula `φ(x₁, a i; b)` decides which
of the first `k₁` elements are neighbours of `i`, and in the second case `φ(a i, x₂; b)` decides
this for the last `k₂` elements. So if the formula `φ`, with `x₁` or with `x₂` as the variable for
the points, does not shatter sets of these sizes, then the neighbourhoods do not shatter `S`.

With the theorem on graphs in `Formalized.P0056.Graph` we get large homogeneous subsequences
(`P0056.exists_homogeneous`).
-/

@[expose] public section

open Finset FirstOrder Language

namespace P0056

universe u v w

/-! ### The graph of a relation on a linear order -/

section OrderGraph

variable {I : Type u} [LinearOrder I]

/-- The graph on a linear order `I` in which two elements `i < j` are adjacent if `E i j` is true.
The relation `E` need not be symmetric. -/
def orderGraph (E : I → I → Prop) : SimpleGraph I where
  Adj i j := i < j ∧ E i j ∨ j < i ∧ E j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by simp at h⟩

variable {E : I → I → Prop} {i j : I}

theorem orderGraph_adj_of_lt (h : i < j) : (orderGraph E).Adj i j ↔ E i j := by
  simp [orderGraph, h, h.not_gt]

theorem orderGraph_adj_of_gt (h : j < i) : (orderGraph E).Adj i j ↔ E j i := by
  simp [orderGraph, h, h.not_gt]

/-- If the sets `{j | E j i}` do not shatter any `k₁` points and the sets `{j | E i j}` do not
shatter any `k₂` points, then the graph of `E` has VC-dimension at most `k₁ + k₂`. Every element `i`
lies after all of the first `k₁` elements or before all of the last `k₂` elements of a set with
`k₁ + k₂` elements. -/
theorem vcDim_orderGraph_le [Fintype I] {k₁ k₂ : ℕ}
    (h₁ : ∀ p : Fin k₁ → I, ∃ T : Set (Fin k₁), ∀ i, ¬ ∀ j, E (p j) i ↔ j ∈ T)
    (h₂ : ∀ p : Fin k₂ → I, ∃ T : Set (Fin k₂), ∀ i, ¬ ∀ j, E i (p j) ↔ j ∈ T) :
    vcDim (orderGraph E) ≤ k₁ + k₂ := by
  classical
  refine vcDim_le_iff.2 fun S hS => ?_
  by_contra hlt
  have hle : k₁ + k₂ ≤ #S := (not_le.1 hlt).le
  let e : Fin (k₁ + k₂) ↪o I := S.orderEmbOfCardLe hle
  have he (i : Fin (k₁ + k₂)) : e i ∈ S := S.orderEmbOfCardLe_mem hle i
  obtain ⟨T₁, hT₁⟩ := h₁ fun j => e (Fin.castAdd k₂ j)
  obtain ⟨T₂, hT₂⟩ := h₂ fun j => e (Fin.natAdd k₁ j)
  obtain ⟨i, -, hi⟩ := hS {x ∈ S | (∃ j ∈ T₁, e (Fin.castAdd k₂ j) = x) ∨
    ∃ j ∈ T₂, e (Fin.natAdd k₁ j) = x} (filter_subset _ _)
  by_cases hc : ∀ j, e (Fin.castAdd k₂ j) < i
  · refine hT₁ i fun j => ?_
    rw [← orderGraph_adj_of_gt (E := E) (hc j), hi _ (he _), mem_filter, and_iff_right (he _)]
    simp only [e.injective.eq_iff, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    refine ⟨?_, fun h => Or.inl ⟨j, h, rfl⟩⟩
    rintro (⟨j', hj', h⟩ | ⟨j', -, h⟩)
    · rwa [← Fin.ext h]
    · omega
  · obtain ⟨j₀, hj₀⟩ := not_forall.1 hc
    refine hT₂ i fun j => ?_
    have hlt : i < e (Fin.natAdd k₁ j) := (not_lt.1 hj₀).trans_lt (e.lt_iff_lt.2 (by
      rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega))
    rw [← orderGraph_adj_of_lt (E := E) hlt, hi _ (he _), mem_filter, and_iff_right (he _)]
    simp only [e.injective.eq_iff, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    refine ⟨?_, fun h => Or.inr ⟨j, h, rfl⟩⟩
    rintro (⟨j', -, h⟩ | ⟨j', hj', h⟩)
    · omega
    · rwa [← Fin.ext (Nat.add_left_cancel h)]

end OrderGraph

/-! ### NIP structures -/

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If the structure `M` is NIP, then for every formula `φ(x; y)` there is a number `k` such that
`M` does not contain `k` tuples for which all sets of indices are of the form `{i | φ(a; bᵢ)}`. -/
theorem exists_not_hasIndependencePropertyAt [Nonempty M] (hM : (L.completeTheory M).IsNIP)
    {α β : Type} [Finite α] [Finite β] (φ : L.Formula (α ⊕ β)) :
    ∃ k, ¬ φ.HasIndependencePropertyAt M k := by
  by_contra! h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨n, ⟨e'⟩⟩ := Finite.exists_equiv_fin β
  obtain ⟨N⟩ := completeTheory.isSatisfiable L M
  have hMN : M ≅[L] N :=
    elementarilyEquivalent_iff.2 fun σ => (realize_iff_of_model_completeTheory M N σ).symm
  refine hM m n (φ.relabel (Sum.map e e')) fun k =>
    ⟨N, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← hMN.hasIndependencePropertyAt_iff]
  obtain ⟨b, hb⟩ := h k
  refine ⟨fun i => b i ∘ e'.symm, fun I => ?_⟩
  obtain ⟨a, ha⟩ := hb I
  refine ⟨a ∘ e.symm, fun i => ?_⟩
  rw [← ha i, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext x
  rcases x with x | x <;> simp

/-- A structure `M` is NIP, in the sense that its complete theory is NIP, if and only if for every
formula `φ(x; y)` in finitely many variables there is a number `k` such that `M` does not contain
`k` tuples `b₁, …, bₖ` for which all sets of indices are of the form `{i | φ(a; bᵢ)}`. -/
theorem isNIP_completeTheory_iff [Nonempty M] : (L.completeTheory M).IsNIP ↔
    ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ∃ k, ¬ φ.HasIndependencePropertyAt M k :=
  ⟨fun h _ _ φ => exists_not_hasIndependencePropertyAt h φ, Theory.isNIP_completeTheory⟩

/-- **Graphs that are defined on sequences.** Let `φ(x₁, x₂; z)` be a formula in a NIP structure
`M`. One number bounds the VC-dimensions of all graphs that we get as follows: we take a parameter
`b` and a finite sequence of tuples `a i` in `M`, and we join `i < j` if `φ(a i, a j; b)` is true.
The formula need not be symmetric. -/
theorem exists_vcDim_orderGraph_le [Nonempty M] (hM : (L.completeTheory M).IsNIP) {d m : ℕ}
    (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ k, ∀ (b : Fin m → M) (N : ℕ) (a : Fin N → Fin d → M),
      vcDim (orderGraph fun i j => φ.Realize (Sum.elim (Sum.elim (a i) (a j)) b)) ≤ k := by
  -- the points are the values of `x₁`, and the parameters are those of `x₂` and `z`
  obtain ⟨k₁, h₁⟩ := exists_not_hasIndependencePropertyAt hM
    (φ.relabel (Sum.elim (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) (Sum.inl ∘ Sum.inr)) :
      L.Formula ((Fin d ⊕ Fin m) ⊕ Fin d))
  -- the points are the values of `x₂`, and the parameters are those of `x₁` and `z`
  obtain ⟨k₂, h₂⟩ := exists_not_hasIndependencePropertyAt hM
    (φ.relabel (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)) :
      L.Formula ((Fin d ⊕ Fin m) ⊕ Fin d))
  refine ⟨k₁ + k₂, fun b N a => vcDim_orderGraph_le (fun p => ?_) fun p => ?_⟩
  · by_contra! h
    refine h₁ ⟨fun j => a (p j), fun T => ?_⟩
    obtain ⟨i, hi⟩ := h T
    refine ⟨Sum.elim (a i) b, fun j => ?_⟩
    rw [← hi j, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with (x | x) | x <;> rfl
  · by_contra! h
    refine h₂ ⟨fun j => a (p j), fun T => ?_⟩
    obtain ⟨i, hi⟩ := h T
    refine ⟨Sum.elim (a i) b, fun j => ?_⟩
    rw [← hi j, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with (x | x) | x <;> rfl

/-- **Large homogeneous subsequences.** Let `φ(x₁, x₂; z)` be a formula in a NIP structure `M`.
There is a number `δ > 0` such that, for all parameters `b`, every sequence of `N` tuples `a i` in
`M` has a subsequence with at least `N ^ δ` members such that the truth value of `φ(a i, a j; b)` is
the same for all `i < j` in the subsequence. -/
theorem exists_homogeneous [Nonempty M] (hM : (L.completeTheory M).IsNIP) {d m : ℕ}
    (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : Fin m → M) (N : ℕ) (a : Fin N → Fin d → M),
      ∃ S : Finset (Fin N), (N : ℝ) ^ δ ≤ #S ∧
        ((∀ i ∈ S, ∀ j ∈ S, i < j → φ.Realize (Sum.elim (Sum.elim (a i) (a j)) b)) ∨
          ∀ i ∈ S, ∀ j ∈ S, i < j → ¬ φ.Realize (Sum.elim (Sum.elim (a i) (a j)) b)) := by
  obtain ⟨c, hc, h⟩ := exists_forall_rpow_le_max_cliqueNum_indepNum.{0}
  obtain ⟨k, hk⟩ := exists_vcDim_orderGraph_le hM φ
  have hk1 : (0 : ℝ) < (max 1 k : ℕ) := by
    exact_mod_cast Nat.lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨c / (max 1 k : ℕ), by positivity, fun b N a => ?_⟩
  have h1 := h (Fin N) _ k (hk b N a)
  rw [Fintype.card_fin] at h1
  set G := orderGraph fun i j => φ.Realize (Sum.elim (Sum.elim (a i) (a j)) b)
  rcases max_cases G.cliqueNum G.indepNum with h2 | h2
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    refine ⟨S, by rwa [hS.card_eq, ← h2.1], Or.inl fun i hi j hj hij => ?_⟩
    exact (orderGraph_adj_of_lt hij).1 (hS.isClique hi hj hij.ne)
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    refine ⟨S, by rwa [hS.card_eq, ← h2.1], Or.inr fun i hi j hj hij h3 => ?_⟩
    exact hS.isIndepSet hi hj hij.ne ((orderGraph_adj_of_lt hij).2 h3)

end P0056
