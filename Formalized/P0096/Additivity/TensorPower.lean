module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Algebra.BigOperators.Fin

/-! Products and powers of nonzero multilinear forms, including the zeroth power. -/

@[expose] public section

namespace P0096.ArcCover

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {d e : ℕ}
  {T : MultilinearMap (RingHom.id Ω) (fun _ : Fin d ↦ V) Ω}
  {T' : MultilinearMap (RingHom.id Ω) (fun _ : Fin e ↦ V) Ω}

/-- The tensor product on two disjoint blocks of arguments is nonzero. -/
theorem nonzero_product (h : T ≠ 0) (h' : T' ≠ 0) :
    ∃ U : MultilinearMap (RingHom.id Ω) (fun _ : Fin (d+e) ↦ V) Ω,
      U ≠ 0 ∧ ∀ f : Fin (d+e) → V, U f = T (f ∘ Fin.castAdd e) * T' (f ∘ Fin.natAdd d) := by
  let A := MultilinearMap.uncurrySum (σ := RingHom.id Ω) (M₂ := Ω)
    (N := fun _ : Fin d ⊕ Fin e ↦ V) (T.smulRight T')
  let U := A.domDomCongr finSumFinEquiv
  have hu : ∀ f : Fin (d+e) → V, U f = T (f ∘ Fin.castAdd e) * T' (f ∘ Fin.natAdd d) :=
    fun _ ↦ rfl
  refine ⟨U, ?_, hu⟩
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! hh
    exact h (MultilinearMap.ext hh)
  obtain ⟨y, hy⟩ : ∃ y, T' y ≠ 0 := by
    by_contra! hh
    exact h' (MultilinearMap.ext hh)
  intro h0
  have he := hu (Fin.append x y)
  rw [h0, show Fin.append x y ∘ Fin.castAdd e = x from funext fun i ↦ Fin.append_left _ _ i,
    show Fin.append x y ∘ Fin.natAdd d = y from funext fun i ↦ Fin.append_right _ _ i] at he
  exact mul_ne_zero hx hy he.symm

/-- Tensor powers, with the arguments of each copy explicitly reindexed. -/
theorem nonzero_pow (h : T ≠ 0) (m : ℕ) :
    ∃ r : ℕ, ∃ U : MultilinearMap (RingHom.id Ω) (fun _ : Fin r ↦ V) Ω,
      U ≠ 0 ∧ ∀ f : Fin r → V, ∃ j : Fin m → Fin d → Fin r,
        U f = ∏ i, T (f ∘ j i) := by
  induction m with
  | zero =>
    let U : MultilinearMap (RingHom.id Ω) (fun _ : Fin 0 ↦ V) Ω :=
      MultilinearMap.constOfIsEmpty _ _ 1
    refine ⟨0, U, fun h0 ↦ one_ne_zero (congrArg (fun W ↦ W (0 : Fin 0 → V)) h0),
      fun f ↦ ⟨Fin.elim0, ?_⟩⟩
    rw [Finset.prod_of_isEmpty]
    rfl
  | succ m ih =>
    obtain ⟨r, A, ha, hA⟩ := ih
    obtain ⟨U, hu, he⟩ := nonzero_product h ha
    refine ⟨d+r, U, hu, fun f ↦ ?_⟩
    obtain ⟨j, hj⟩ := hA (f ∘ Fin.natAdd d)
    refine ⟨Fin.cons (Fin.castAdd r) (fun i ↦ Fin.natAdd d ∘ j i), ?_⟩
    rw [he, hj, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_assoc]

end P0096.ArcCover
