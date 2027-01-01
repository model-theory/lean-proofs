module

public import Formalized.P0049.Lower
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Basic

/-!
# Trees of formulas

Let `Θ` be a linear order, whose elements are called levels, and let `Λ` be a set. The branches of
the tree are the functions `η : Θ → Λ`, and a node at the level `j` is a function from the levels
`i ≤ j` to `Λ`. We consider formulas `φⱼ(x; y)`, for `j ∈ Θ`, and parameters for all nodes such that
the formulas that belong to the nodes on a branch are consistent, but no `kⱼ` formulas that belong
to nodes at the level `j` with the same predecessors have a common solution.

* `FirstOrder.Language.IsFormulaTree`: trees of formulas.
* `FirstOrder.Language.exists_isFormulaTree`: in a monster model there are large trees if there are
  trees for finitely many levels and for `Λ = ℕ`, by compactness.
* `FirstOrder.Language.le_typeCount_of_isFormulaTree`: if `kⱼ = 2` for all levels, then different
  branches give inconsistent partial types.
-/

public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {n : ℕ}

/-- The parameters `b η j`, for a function `η : Θ → Λ` and a level `j`, form a **tree** for the
formulas `φⱼ` and the numbers `kⱼ`, where the conditions are only required for the levels in `E`.
The parameters `b η j` depend only on the values of `η` up to `j`. For every `η` the formulas
`φⱼ(x; b η j)` are consistent. No tuple satisfies `kⱼ` of the formulas at the level `j` that belong
to functions which agree below `j`. -/
structure IsFormulaTree {M : Type*} [L.Structure M] {Θ Λ : Type*} [LinearOrder Θ] {m : Θ → ℕ}
    (φ : ∀ j, L.Formula (Fin n ⊕ Fin (m j))) (k : Θ → ℕ) (E : Set Θ)
    (b : (Θ → Λ) → ∀ j, Fin (m j) → M) : Prop where
  congr : ∀ η η' j, (∀ i ≤ j, η i = η' i) → b η j = b η' j
  consistent : ∀ η (F : Finset Θ), ↑F ⊆ E →
    ∃ a : Fin n → M, ∀ j ∈ F, (φ j).Realize (Sum.elim a (b η j))
  inconsistent : ∀ η, ∀ j ∈ E, ∀ I : Finset Λ, I.card = k j → ¬ ∃ a : Fin n → M, ∀ i ∈ I,
    (φ j).Realize (Sum.elim a (b (Function.update η j i) j))

/-- The third condition does not depend on the way in which the equality of levels is decided. -/
theorem IsFormulaTree.not_exists_realize {M : Type*} [L.Structure M] {Θ Λ : Type*} [LinearOrder Θ]
    {m : Θ → ℕ} {φ : ∀ j, L.Formula (Fin n ⊕ Fin (m j))} {k : Θ → ℕ} {E : Set Θ}
    {b : (Θ → Λ) → ∀ j, Fin (m j) → M} (hb : IsFormulaTree φ k E b) (dec : DecidableEq Θ)
    (η : Θ → Λ) {j : Θ} (hj : j ∈ E) {I : Finset Λ} (hI : I.card = k j) :
    ¬ ∃ a : Fin n → M, ∀ i ∈ I, (φ j).Realize (Sum.elim a (b (Function.update η j i) j)) := by
  convert hb.inconsistent η j hj I hI

/-- A tree can be transported along an isomorphism of the orders of the levels. -/
theorem IsFormulaTree.comp_orderIso {M : Type*} [L.Structure M] {Θ Θ' Λ : Type*} [LinearOrder Θ]
    [LinearOrder Θ'] {m : Θ' → ℕ} {φ : ∀ j, L.Formula (Fin n ⊕ Fin (m j))} {k : Θ' → ℕ}
    {b : (Θ' → Λ) → ∀ j, Fin (m j) → M} (hb : IsFormulaTree φ k univ b) (e : Θ ≃o Θ') :
    IsFormulaTree (fun j => φ (e j)) (fun j => k (e j)) univ
      fun (η : Θ → Λ) j => b (η ∘ e.symm) (e j) := by
  refine ⟨fun η η' j h => hb.congr _ _ _ fun i hi => h _ (e.symm_apply_le.2 hi), fun η F _ => ?_,
    fun η j _ I hI => ?_⟩
  · obtain ⟨a, ha⟩ := hb.consistent (η ∘ e.symm) (F.map e.toEquiv.toEmbedding) (subset_univ _)
    exact ⟨a, fun j hj => ha (e j) (Finset.mem_map_of_mem _ hj)⟩
  · have h (i : Λ) : Function.update η j i ∘ e.symm = Function.update (η ∘ e.symm) (e j) i :=
      Function.update_comp_equiv η e.symm.toEquiv j i
    simpa only [h] using hb.inconsistent (η ∘ e.symm) (e j) (mem_univ _) I hI

/-- The nodes of the tree with the levels `Θ` and the values `Λ`. -/
abbrev TreeNode (Θ : Type w) (Λ : Type w) [LinearOrder Θ] : Type w := Σ j : Θ, (Iic j → Λ)

/-- The node at the level `j` of the branch `η`. -/
abbrev nodeAt {Θ Λ : Type w} [LinearOrder Θ] (η : Θ → Λ) (j : Θ) : TreeNode Θ Λ := ⟨j, fun i => η i⟩

variable {Θ Λ : Type (max u v)} [LinearOrder Θ] {m : Θ → ℕ}
  {φ : ∀ j, L.Formula (Fin n ⊕ Fin (m j))} {k : Θ → ℕ}

/-- **Compactness for trees.** If for every finite set `E` of levels there is a tree with the values
`ℕ` in some model of the complete theory `T` whose levels in `E` satisfy the conditions, then in a
monster model there is a tree with the values `Λ` all of whose levels satisfy the conditions. -/
theorem exists_isFormulaTree (hT : T.IsComplete) {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
    [𝕄 ⊨ T] {κ : Cardinal.{max u v}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [SmallerThan κ (TreeNode Θ Λ)] (hk : ∀ j, k j ≠ 0) (h : ∀ E : Finset Θ,
      ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
        (b : (Θ → ℕ) → ∀ j, Fin (m j) → N), IsFormulaTree φ k ↑E b) :
    ∃ d : ∀ v : TreeNode Θ Λ, Fin (m v.1) → 𝕄,
      IsFormulaTree φ k univ fun (η : Θ → Λ) j => d (nodeAt η j) := by
  classical
  obtain ⟨d, hd, hd'⟩ := exists_params (Q := TreeNode Θ Λ) (V := TreeNode Θ Λ)
    (m := fun v => m v.1) (r := id) (Φ := fun v => φ v.1) hT (𝕄 := 𝕄)
    {F | ∃ η, ∀ v ∈ F, v = nodeAt η v.1}
    {F | ∃ (η : Θ → Λ) (j : Θ) (I : Finset Λ), I.card = k j ∧
      F = I.image fun i => nodeAt (Function.update η j i) j} fun 𝒜₀ ℬ₀ h𝒜₀ hℬ₀ => by
    -- the levels and the values that occur
    obtain ⟨E, hE⟩ : ∃ E : Finset Θ, ∀ F ∈ 𝒜₀ ∪ ℬ₀, ∀ v ∈ F, v.1 ∈ E :=
      ⟨(𝒜₀ ∪ ℬ₀).biUnion fun F => F.image Sigma.fst, fun F hF v hv =>
        Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_image_of_mem Sigma.fst hv⟩⟩
    obtain ⟨code, hcode⟩ := Theory.exists_injOn_nat
      (ℬ₀.biUnion fun F => F.image fun v => v.2 ⟨v.1, le_rfl⟩)
    obtain ⟨N, _, _, _, b, hb⟩ := h E
    let ext (v : TreeNode Θ Λ) (i : Θ) : ℕ := if h : i ≤ v.1 then code (v.2 ⟨i, h⟩) else 0
    have hext (η : Θ → Λ) (j : Θ) : b (ext (nodeAt η j)) j = b (code ∘ η) j :=
      hb.congr _ _ j fun i hi => by simp [ext, hi]
    refine ⟨N, inferInstance, inferInstance, inferInstance, fun v => b (ext v) v.1,
      fun F hF => ?_, fun F hF => ?_⟩
    · obtain ⟨η, hη⟩ := h𝒜₀ hF
      obtain ⟨a, ha⟩ := hb.consistent (code ∘ η) (F.image Sigma.fst) fun j hj => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
        exact hE F (Finset.mem_union_left _ hF) v hv
      refine ⟨a, fun v hv => ?_⟩
      have := ha v.1 (Finset.mem_image_of_mem Sigma.fst hv)
      rw [← hext, ← hη v hv] at this
      exact this
    · obtain ⟨η, j, I, hI, rfl⟩ := hℬ₀ hF
      rintro ⟨a, ha⟩
      obtain ⟨i₀, hi₀⟩ : I.Nonempty := Finset.card_ne_zero.1 (hI ▸ hk j)
      have hj : j ∈ E := hE _ (Finset.mem_union_right _ hF) _
        (Finset.mem_image_of_mem (fun i => nodeAt (Function.update η j i) j) hi₀)
      have hinj : InjOn code I := hcode.mono fun i hi => Finset.mem_biUnion.2
        ⟨_, hF, Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem
          (fun i => nodeAt (Function.update η j i) j) hi, by simp⟩⟩
      refine hb.inconsistent (code ∘ η) j hj (I.image code)
        (by rw [Finset.card_image_of_injOn hinj, hI]) ⟨a, fun l hl => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
      have : (φ j).Realize (Sum.elim a (b (ext (nodeAt (Function.update η j i) j)) j)) :=
        ha _ (Finset.mem_image_of_mem (fun i => nodeAt (Function.update η j i) j) hi)
      rwa [hext, Function.comp_update] at this
  refine ⟨d, ⟨fun η η' j h => ?_, fun η F _ => ?_, fun η j _ I hI ⟨a, ha⟩ => ?_⟩⟩
  · have e : (fun i : Iic j => η i) = fun i : Iic j => η' i := funext fun i => h i i.2
    dsimp only [nodeAt]
    rw [e]
  · obtain ⟨a, ha⟩ := hd (F.image (nodeAt η)) ⟨η, fun v hv => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      rfl⟩
    exact ⟨a, fun j hj => ha _ (Finset.mem_image_of_mem _ hj)⟩
  · refine hd' _ ⟨η, j, I, hI, rfl⟩ ⟨a, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact ha i hi

/-- If any two formulas that belong to different nodes with the same predecessors are inconsistent,
then the size of every set `𝓑` of branches is a lower bound for `f_T(κ, λ)`, where `κ` is at least
the number of levels and `λ` is at least the number of nodes on the branches in `𝓑`. -/
theorem le_typeCount_of_isFormulaTree [WellFoundedLT Θ] {𝕄 : Type (max u v)} [L.Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ T] {kap lam : Cardinal.{max u v}} (hlam : ℵ₀ ≤ lam) (h𝕄 : lam ≤ #𝕄)
    (hΘ : #Θ ≤ kap) {d : ∀ v : TreeNode Θ Λ, Fin (m v.1) → 𝕄}
    (hd : IsFormulaTree φ (fun _ => 2) univ fun (η : Θ → Λ) j => d (nodeAt η j))
    (𝓑 : Set (Θ → Λ)) (hV : #{v : TreeNode Θ Λ | ∃ η ∈ 𝓑, ∃ j, nodeAt η j = v} ≤ lam) :
    #𝓑 ≤ T.typeCount kap lam := by
  classical
  let V₀ : Set (TreeNode Θ Λ) := {v | ∃ η ∈ 𝓑, ∃ j, nodeAt η j = v}
  let node (η : 𝓑) (j : Θ) : V₀ := ⟨nodeAt η.1 j, η.1, η.2, j, rfl⟩
  refine le_typeCount (T := T) (Q := V₀) (V := V₀) (m := fun v => m v.1.1) (r := id)
    (Φ := fun v => φ v.1.1) hlam h𝕄 hV (fun v => d v.1) (fun η => range (node η))
    (fun η => mk_range_le.trans hΘ) (fun η F hF => ?_) fun η ν hην => ?_
  · obtain ⟨a, ha⟩ := hd.consistent η.1 (F.image fun v => v.1.1) (subset_univ _)
    refine ⟨a, fun v hv => ?_⟩
    obtain ⟨j, rfl⟩ := hF hv
    exact ha j (Finset.mem_image_of_mem (fun v : V₀ => v.1.1) hv)
  · -- the first level at which the branches are different
    have hne : {j | η.1 j ≠ ν.1 j}.Nonempty := Function.ne_iff.1 (Subtype.coe_ne_coe.2 hην)
    let j := wellFounded_lt.min _ hne
    have hj : η.1 j ≠ ν.1 j := wellFounded_lt.min_mem _ hne
    have hlt (i : Θ) (hi : i < j) : η.1 i = ν.1 i := by
      by_contra h
      exact wellFounded_lt.not_lt_min _ h hi
    refine ⟨{node η j, node ν j}, ?_, fun ⟨a, ha⟩ => hd.inconsistent η.1 j (mem_univ _)
      {η.1 j, ν.1 j} (Finset.card_pair hj) ⟨a, fun i hi => ?_⟩⟩
    · rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_eq_self]
        exact ha (node η j) (by simp)
      · rw [Finset.mem_singleton.1 hi,
          hd.congr (Function.update η.1 j (ν.1 j)) ν.1 j fun i hi => ?_]
        · exact ha (node ν j) (by simp)
        · rcases hi.lt_or_eq with hi | rfl
          · rw [Function.update_of_ne hi.ne, hlt i hi]
          · exact Function.update_self _ _ _

/-! ### Trees from the tree property -/

/-- The formula `φ(x; y)` has the **tree property with pairwise inconsistent children** in `M`:
there are tuples `cₛ` for all finite sequences `s` of natural numbers such that no tuple satisfies
two of the formulas `φ(x; cₛᵢ)` that belong to the children `si` of one node `s`, but for every `s`
some tuple satisfies the formulas `φ(x; cₜ)` for all nonempty initial segments `t` of `s`. -/
@[expose] def Formula.HasTwoTreePropertyIn {α β : Type*} (φ : L.Formula (α ⊕ β)) (M : Type*)
    [L.Structure M] : Prop :=
  ∃ c : List ℕ → β → M, (∀ (s : List ℕ) (i j : ℕ), i ≠ j → ¬ ∃ a : α → M,
      φ.Realize (Sum.elim a (c (s ++ [i]))) ∧ φ.Realize (Sum.elim a (c (s ++ [j])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (c t))

/-- The tree property with pairwise inconsistent children gives trees for every finite set of
levels. -/
theorem Formula.HasTwoTreePropertyIn.exists_isFormulaTree {l : ℕ} {φ : L.Formula (Fin n ⊕ Fin l)}
    {M : Type w} [L.Structure M] (h : φ.HasTwoTreePropertyIn M) {Θ : Type*} [LinearOrder Θ]
    (E : Finset Θ) : ∃ b : (Θ → ℕ) → ∀ _ : Θ, Fin l → M,
      IsFormulaTree (fun _ => φ) (fun _ => 2) ↑E b := by
  classical
  obtain ⟨c, hc, hc'⟩ := h
  let e : Fin E.card ↪o Θ := E.orderEmbOfFin rfl
  have he (j : Θ) (hj : j ∈ E) : ∃ (p : ℕ) (hp : p < E.card), e ⟨p, hp⟩ = j := by
    obtain ⟨p, hp⟩ : j ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact ⟨p, p.2, hp⟩
  choose! pos hlt hpos using he
  -- the values of a branch at the levels in `E`
  let val (η : Θ → ℕ) (i : ℕ) : ℕ := if h : i < E.card then η (e ⟨i, h⟩) else 0
  have hval (η η' : Θ → ℕ) (p : ℕ) (h : ∀ i : Fin E.card, i < p → η (e i) = η' (e i)) :
      (List.range p).map (val η) = (List.range p).map (val η') := by
    refine List.map_congr_left fun i hi => ?_
    by_cases hi' : i < E.card
    · simpa [val, hi'] using h ⟨i, hi'⟩ (List.mem_range.1 hi)
    · simp [val, hi']
  have hsucc (η : Θ → ℕ) (j : Θ) (hj : j ∈ E) (x : ℕ) :
      (List.range (pos j + 1)).map (val (Function.update η j x)) =
        (List.range (pos j)).map (val η) ++ [x] := by
    have h₁ : val (Function.update η j x) (pos j) = x := by
      simp [val, hlt j hj, hpos j hj]
    rw [List.range_succ, List.map_append, List.map_singleton, h₁,
      hval (Function.update η j x) η _ fun i hi => Function.update_of_ne (fun h => ?_) _ _]
    exact hi.ne (congrArg Fin.val (e.injective (h.trans (hpos j hj).symm)))
  refine ⟨fun η j => if j ∈ E then c ((List.range (pos j + 1)).map (val η)) else c [],
    ⟨fun η η' j h => ?_, fun η F hF => ?_, fun η j hj I hI => ?_⟩⟩
  · split_ifs with hj
    · rw [hval η η' _ fun i hi => h _ ?_]
      rw [← hpos j hj, e.le_iff_le, Fin.le_def]
      exact Nat.le_of_lt_succ hi
    · rfl
  · obtain ⟨a, ha⟩ := hc' ((List.range E.card).map (val η))
    refine ⟨a, fun j hj => ?_⟩
    rw [ite_eq_left (Finset.mem_coe.1 (hF hj))]
    refine ha _ (List.prefix_iff_eq_take.2 ?_) (by simp)
    rw [← List.map_take, List.take_range, List.length_map, List.length_range,
      min_eq_left (Nat.succ_le_of_lt (hlt j (hF hj)))]
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hI
    rintro ⟨a, ha⟩
    have h₁ := ha x (by simp)
    have h₂ := ha y (by simp)
    rw [ite_eq_left (Finset.mem_coe.1 hj), hsucc η j hj] at h₁ h₂
    exact hc _ x y hxy ⟨a, h₁, h₂⟩

end FirstOrder.Language
