module

public import Formalized.P0079.ActionSolve
import Mathlib.Algebra.BigOperators.Fin
import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# P0079: common solutions of patterns with different parameters

Let `V` be a space with an action of a group `G` that satisfies the schemes (D) and (O), and let
`π(x, y, z)` be a finite pattern. Let `b₀, b₁, …` be tuples of `V` such that every pattern
`π(x, bₗ, z)` has a solution. The main result `FormAction.exists_common_solution` says that the only
obstruction to a common solution `x` for many `l` is linear: if there is a tuple `a` such that, for
every `l`, the *linear equations* of the pattern `π(a, bₗ, z)` have a solution `z`, then for every
`n` there are `n` indices `l` for which the patterns `π(x, bₗ, z)` have a common solution `x`. This
is the reason why the model companion is simple.

## The proof

Let `(xₗ, zₗ)` be a solution of `π(x, bₗ, z)`, and let `z⁰ₗ` be a solution of the linear equations
of `π(a, bₗ, z)`. For indices `l` and `m` consider the tuple `ω(l, m) = (xₘ, bₗ, z⁰ₗ + z⁰ₘ + zₘ)`.
It is the sum of `(a, bₗ, z⁰ₗ)`, `(a, bₘ, z⁰ₘ)` and `(xₘ, bₘ, zₘ)`, because the characteristic is
two. So it satisfies the linear equations of `π`, and `ω(l, l)` satisfies the whole pattern. By
Ramsey's theorem for pairs we may assume that every value of the form that is prescribed by `π` is
the same at `ω(l, m)` for all `l < m`, and the same for all `l > m`.

Embed `V` diagonally into the orthogonal sum of `2n + 1` copies of `V`
(`FormAction.isEmbedding_diagonal`); this is an isometry because `2n + 1` is odd. The tuple
`x = (x₀, …, x₂ₙ)` of the sum satisfies `π(x, bₗ, z)` for `l = 0, 2, …, 2n - 2`, where the copy with
the number `m` of `z` is the last part of `ω(l, m)`: for each of these `l` the numbers of `m < l`
and of `m > l` are both even, so in the sum over `m` of the values at `ω(l, m)` only the term with
`m = l` remains. Finally, a finite pattern with parameters in `V` that is realized in the sum is
realized in `V` (`FormAction.exists_satisfies`).
-/

@[expose] public noncomputable section

open MonoidAlgebra

namespace P0079

namespace FormAction

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module k V]

/-! ### The sum of copies of one space -/

section Copies

variable (F : FormAction G V) (J : Type) [Fintype J]

/-- The orthogonal sum of finitely many copies of a space. -/
def copies : FormAction G (J → V) where
  B := ∑ j, F.B.compl₁₂ (LinearMap.proj j) (LinearMap.proj j)
  ρ :=
    { toFun := fun g => LinearMap.pi fun j => F.ρ g ∘ₗ LinearMap.proj j
      map_one' := by
        ext x j
        simp
      map_mul' := fun g h => by
        ext x j
        simp }
  alt x := by simp [LinearMap.sum_apply, F.alt]
  isometry g x y := by simp [LinearMap.sum_apply, F.isometry]

theorem copies_B (x y : J → V) : (F.copies J).B x y = ∑ j, F.B (x j) (y j) := by
  simp [copies, LinearMap.sum_apply]

theorem copies_form_apply {κ : Type} [Fintype κ] (ℓ : κ → k[G]) (x : κ → J → V) (j : J) :
    (F.copies J).form ℓ x j = F.form ℓ fun i => x i j :=
  map_form_of_comm (F := F.copies J) (H := F) (g := LinearMap.proj j) (fun _ _ => rfl) ℓ x

/-- The diagonal embedding into an odd number of copies is an isometry. -/
theorem isEmbedding_diagonal (hJ : (Fintype.card J : k) = 1) [Nonempty J] :
    IsEmbedding F (F.copies J) (LinearMap.pi fun _ => LinearMap.id) where
  injective v w h := congrFun h (Classical.arbitrary J)
  map_form v w := by
    rw [copies_B]
    simp [hJ]
  map_ρ _ _ := rfl

end Copies

/-- If `f` is constant below the number `2i` and above it, then in the sum over an odd number of
arguments only the term with the number `2i` remains. -/
private theorem sum_fin_eq {n i : ℕ} (hi : i < n) {f : ℕ → k} {α β : k} (h₁ : ∀ j < 2 * i, f j = α)
    (h₂ : ∀ j, 2 * i < j → f j = β) : ∑ j : Fin (2 * n + 1), f j = f (2 * i) := by
  have two : ∀ m : ℕ, ((2 * m : ℕ) : k) = 0 := fun m =>
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_right 2 m)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [Fin.sum_univ_eq_sum_range, show 2 * (i + m) + 1 = 2 * i + (1 + 2 * m) by ring,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_congr rfl fun j hj =>
      h₁ j (Finset.mem_range.1 hj), Finset.sum_range_one,
    Finset.sum_congr (g := fun _ => β) rfl fun j _ => h₂ _ (by omega)]
  simp [two]

variable {F : FormAction G V} {ι β κ : Type} [Fintype ι] [Fintype β] [Fintype κ]

/-- Let `π(x, y, z)` be a finite pattern, and let `b 0, b 1, …` be tuples such that every pattern
`π(x, b l, z)` has a solution. If there is a tuple `a` such that for every `l` the linear equations
of the pattern `π(a, b l, z)` have a solution, then for every `n` there are `n` indices `l` for
which the patterns `π(x, b l, z)` have a common solution `x`. -/
theorem exists_common_solution (hD : F.SchemeD) (hO : F.SchemeO) (π : Pattern G ((ι ⊕ β) ⊕ κ))
    (b : ℕ → β → V) (h : ∀ l, ∃ x z, F.Satisfies π (Sum.elim (Sum.elim x (b l)) z)) (a : ι → V)
    (ha : ∀ l, ∃ z, ∀ ℓ ∈ π.eqs, F.form ℓ (Sum.elim (Sum.elim a (b l)) z) = 0) (n : ℕ) :
    ∃ (s : Finset ℕ) (x : ι → V), s.card = n ∧
      ∀ l ∈ s, ∃ z, F.Satisfies π (Sum.elim (Sum.elim x (b l)) z) := by
  classical
  choose x z hz using h
  choose z₀ hz₀ using ha
  have := π.vals_finite.to_subtype
  -- the tuples `ω l m`, and the values of the form at them that are prescribed by the pattern
  obtain ⟨ω, hω⟩ : ∃ ω : ℕ → ℕ → (ι ⊕ β) ⊕ κ → V, ∀ l m, ω l m =
      Sum.elim (Sum.elim (x m) (b l)) (z₀ l + z₀ m + z m) := ⟨_, fun _ _ => rfl⟩
  have hω' : ∀ l m, ω l m = Sum.elim (Sum.elim a (b l)) (z₀ l) +
      Sum.elim (Sum.elim a (b m)) (z₀ m) + Sum.elim (Sum.elim (x m) (b m)) (z m) := by
    intro l m
    rw [hω]
    ext ((s | t) | u)
    · simp [ZModModule.add_self]
    · simp [add_assoc, ZModModule.add_self]
    · simp
  have hω0 : ∀ l m, ∀ ℓ ∈ π.eqs, F.form ℓ (ω l m) = 0 := fun l m ℓ hℓ => by
    rw [hω', form_add, form_add, hz₀ l ℓ hℓ, hz₀ m ℓ hℓ, (hz m).1 ℓ hℓ, add_zero, add_zero]
  have hωl : ∀ l, ω l l = Sum.elim (Sum.elim (x l) (b l)) (z l) := fun l => by
    rw [hω, ZModModule.add_self, zero_add]
  let Q : π.vals → ℕ → ℕ → k := fun c l m => F.B (F.form c.1.1 (ω l m)) (F.form c.1.2.1 (ω l m))
  -- make the values constant for `l < m` and for `l > m`
  obtain ⟨q, g, hg, hq⟩ := Set.exists_strictMono_tuple_color (n := 2)
    fun (v : Fin 2 → ℕ) (c : π.vals) => (Q c (v 0) (v 1), Q c (v 1) (v 0))
  have hQ : ∀ c l m, l < m → Q c (g l) (g m) = (q c).1 ∧ Q c (g m) (g l) = (q c).2 := by
    intro c l m hlm
    have := congrFun (hq ![l, m] (by simpa [Fin.strictMono_iff_lt_succ] using hlm)) c
    exact Prod.ext_iff.1 this
  -- a solution in the sum of `2 * n + 1` copies of the space
  let r : Fin n → (ι ⊕ β) ⊕ κ → (Fin n × β) ⊕ (ι ⊕ (Fin n × κ)) := fun i =>
    Sum.elim (Sum.elim (fun s => .inr (.inl s)) fun t => .inl (i, t)) fun u => .inr (.inr (i, u))
  let X : ι ⊕ (Fin n × κ) → Fin (2 * n + 1) → V :=
    Sum.elim (fun s j => x (g j) s) fun p j => ω (g (2 * p.1)) (g j) (Sum.inr p.2)
  have hX : ∀ i : Fin n, Sum.elim (fun p : Fin n × β =>
      (LinearMap.pi fun _ => LinearMap.id : V →ₗ[k] Fin (2 * n + 1) → V) (b (g (2 * p.1)) p.2)) X ∘
        r i = fun s (j : Fin (2 * n + 1)) => ω (g (2 * i)) (g j) s := by
    intro i
    ext ((s | t) | u) j
    · simp [r, X, hω]
    · simp [r, hω]
    · simp [r, X]
  have hcard : (Fintype.card (Fin (2 * n + 1)) : k) = 1 := by
    rw [Fintype.card_fin, Nat.cast_add, (ZMod.natCast_eq_zero_iff (2 * n) 2).2 (dvd_mul_right 2 n)]
    simp
  obtain ⟨x', hx'⟩ := exists_satisfies (F.isEmbedding_diagonal _ hcard) hD hO
    (Pattern.iUnion fun i => π.map (r i)) (fun p : Fin n × β => b (g (2 * p.1)) p.2) X <| by
    refine Pattern.satisfies_iUnion_iff.2 fun i => Pattern.satisfies_map_iff.2 ?_
    rw [hX]
    refine ⟨fun ℓ hℓ => funext fun j => ?_, fun c hc => ?_⟩
    · rw [copies_form_apply, hω0 _ _ ℓ hℓ, Pi.zero_apply]
    · rw [copies_B]
      simp only [copies_form_apply]
      refine (sum_fin_eq (f := fun j => Q ⟨c, hc⟩ (g (2 * i)) (g j)) i.2
        (fun j hj => (hQ _ _ _ hj).2) fun j hj => (hQ _ _ _ hj).1).trans ?_
      change F.B (F.form c.1 (ω _ _)) (F.form c.2.1 (ω _ _)) = _
      rw [hωl]
      exact (hz _).2 c hc
  -- the solution in the space itself
  refine ⟨Finset.univ.image fun i : Fin n => g (2 * i), fun s => x' (Sum.inl s), ?_, fun l hl => ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    have := hg.injective hij
    exact Fin.ext (by omega)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
    refine ⟨fun u => x' (Sum.inr (i, u)), ?_⟩
    have := Pattern.satisfies_map_iff.1 (Pattern.satisfies_iUnion_iff.1 hx' i)
    convert this using 1
    ext ((s | t) | u) <;> rfl

end FormAction

end P0079
