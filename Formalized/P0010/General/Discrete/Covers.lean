module

public import Formalized.Common.DefinableSort

/-!
# Finite covers by images of definable maps

Let `M` be a sort of a structure `U` that is the union of the images of finitely many definable maps
from powers of a subset of `U`. We show two elementary facts.

* The subset can be replaced by another one that contains almost all of its elements
  (`P0010.exists_cover_of_finite_diff`).
* If the subset is the image of an infinite sort `F`, then there is a definable map from a power of
  `F` onto `M` (`P0010.exists_surjective_of_cover`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w} [PlotSpace L U F]
  [IsSort L U F] {M : Type w'} [PlotSpace L U M] [IsSort L U M]

/-- If `M` is covered by finitely many images of a power of `F` under definable maps, then `M` is
the image of a power of `F` under a single definable map. An additional coordinate says which of the
maps is used. -/
theorem exists_surjective_of_cover [Infinite F] [Nonempty M] {code : F → U}
    (hcode : L.DefinableOver (univ : Set U) code) {K m : ℕ} {c : Fin K → (Fin m → U) → M}
    (hc : ∀ k, L.DefinableOver (univ : Set U) (c k))
    (hcover : ∀ v, ∃ k x, (∀ i, x i ∈ range code) ∧ c k x = v) :
    ∃ π : (Fin (m + 1) → F) → M, L.DefinableOver (univ : Set U) π ∧ Function.Surjective π := by
  classical
  let p : Fin K → F := fun k => Infinite.natEmbedding F k
  have hp : Function.Injective p := fun k k' h =>
    Fin.ext ((Infinite.natEmbedding F).injective h)
  let π : (Fin (m + 1) → F) → M := fun x =>
    if h : ∃ k : Fin K, x 0 = p k then c h.choose fun i => code (x i.succ)
      else Classical.arbitrary M
  have hπ₀ : ∀ (k : Fin K) (x : Fin (m + 1) → F), x 0 = p k →
      π x = c k fun i => code (x i.succ) := by
    intro k x hk
    have h : ∃ k : Fin K, x 0 = p k := ⟨k, hk⟩
    have h₁ : h.choose = k := hp (h.choose_spec.symm.trans hk)
    have h₂ : π x = c h.choose fun i => code (x i.succ) := dite_eq_left h
    rw [h₂, h₁]
  refine ⟨π, ?_, fun v => ?_⟩
  · have h : L.DefinableOver (univ : Set U) fun q : (Fin (m + 1) → F) × M =>
        (∃ k : Fin K, q.1 0 = p k ∧ (c k fun i => code (q.1 i.succ)) = q.2) ∨
          ((∀ k : Fin K, q.1 0 ≠ p k) ∧ Classical.arbitrary M = q.2) := by
      refine .or (.exists_finite fun k => .and (.eq_sort (.comp (.apply 0) .fst) (.const_sort _))
        (.eq_sort ((hc k).comp (.pi fun i => hcode.comp (.comp (.apply i.succ) .fst))) .snd))
        (.and (.forall_finite fun k => .not (.eq_sort (.comp (.apply 0) .fst) (.const_sort _)))
          (.eq_sort (.const_sort _) .snd))
    refine .of_graph_sort ((congrArg _ (funext fun q => propext ?_)).mp h)
    by_cases hq : ∃ k : Fin K, q.1 0 = p k
    · obtain ⟨k, hk⟩ := hq
      rw [hπ₀ k q.1 hk]
      constructor
      · rintro (⟨k', hk', h⟩ | ⟨h, -⟩)
        · rwa [← hp (hk'.symm.trans hk)]
        · exact (h k hk).elim
      · exact fun h => .inl ⟨k, hk, h⟩
    · have h₁ : π q.1 = Classical.arbitrary M := dite_eq_right hq
      rw [h₁]
      constructor
      · rintro (⟨k, hk, -⟩ | ⟨-, h⟩)
        · exact (hq ⟨k, hk⟩).elim
        · exact h
      · exact fun h => .inr ⟨fun k hk => hq ⟨k, hk⟩, h⟩
  · obtain ⟨k, x, hx, rfl⟩ := hcover v
    choose y hy using hx
    refine ⟨Fin.cons (p k) y, ?_⟩
    rw [hπ₀ k _ rfl]
    exact congrArg (c k) (funext hy)

omit [IsSort L U M] in
/-- Suppose that `M` is covered by finitely many images of a power of the set `A` under definable
maps, and that almost all elements of `A` belong to the nonempty set `D`. Then `M` is covered by
finitely many images of a power of `D` under definable maps. -/
theorem exists_cover_of_finite_diff {A D : Set U} (hfin : (A \ D).Finite) (hD : D.Nonempty)
    {K m : ℕ} {c : Fin K → (Fin m → U) → M} (hc : ∀ k, L.DefinableOver (univ : Set U) (c k))
    (hcover : ∀ v, ∃ k x, (∀ i, x i ∈ A) ∧ c k x = v) :
    ∃ (K' : ℕ) (c' : Fin K' → (Fin m → U) → M), (∀ k, L.DefinableOver (univ : Set U) (c' k)) ∧
      ∀ v, ∃ k x, (∀ i, x i ∈ D) ∧ c' k x = v := by
  classical
  have := hfin.to_subtype
  obtain ⟨d, hd⟩ := hD
  have : Nonempty U := ⟨d⟩
  -- some of the coordinates are replaced by exceptional elements
  let merge : (Fin m → Option ↥(A \ D)) → (Fin m → U) → Fin m → U :=
    fun σ x i => (σ i).elim (x i) Subtype.val
  obtain ⟨K', ⟨φ⟩⟩ := Finite.exists_equiv_fin (Fin K × (Fin m → Option ↥(A \ D)))
  refine ⟨K', fun k x => c (φ.symm k).1 (merge (φ.symm k).2 x), fun k => (hc _).comp
    (.pi fun i => ?_), fun v => ?_⟩
  · cases h : (φ.symm k).2 i with
    | none =>
      simp only [merge, h, Option.elim_none]
      exact .apply i
    | some p =>
      simp only [merge, h, Option.elim_some]
      exact .const_sort _
  · obtain ⟨k, x, hx, rfl⟩ := hcover v
    let σ : Fin m → Option ↥(A \ D) := fun i =>
      if h : x i ∈ D then none else some ⟨x i, hx i, h⟩
    refine ⟨φ (k, σ), fun i => if x i ∈ D then x i else d, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact h
      · exact hd
    · change c (φ.symm (φ (k, σ))).1 (merge (φ.symm (φ (k, σ))).2 _) = c k x
      rw [φ.symm_apply_apply]
      refine congrArg (c k) (funext fun i => ?_)
      by_cases h : x i ∈ D
      · simp [merge, σ, h]
      · simp [merge, σ, h]

end P0010
