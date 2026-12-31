module

public import Formalized.Common.NSOP1.Basic
public import Formalized.P0091.StrictOrder
import Formalized.Common.IndiscernibleLimits
import Formalized.Common.Monster
import Formalized.P0091.TreeProperty
import Mathlib.Data.Rat.Encodable
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Simple theories do not have the strong order properties

A theory with the property SOPₙ, for some `n ≥ 3`, is not simple. This is due to S. Shelah, *Toward
classifying unstable theories*, Ann. Pure Appl. Logic 80 (1996), Claims 2.6 and 2.7.

Let `φ(x; y)` be a formula with an infinite forward chain and without closed walks of length `n`. In
a monster model there is a chain `(d q)`, for `q ∈ ℚ`. We consider the formula in the variables `x`
and `(y₁, y₂)` that says that there is a walk with `n - 2` edges from `y₁` to `x`, and that
`φ(x; y₂)` is true. For `p < q` it is true for `d r` and `(d p, d q)` if `p < r < q`. If
`p < q < p' < q'`, then it is not true for a tuple `x` and both `(d p, d q)` and `(d p', d q')`,
because then there is a walk with `n` edges from `x` to `d q`, to `d p'`, and back to `x`. So nested
intervals of rational numbers show that the formula has the tree property.

* `FirstOrder.Language.exists_elementaryEmbedding_bigMonster_max`: a monster model that is an
  elementary extension of a given model and lies in the same universe.
* `FirstOrder.Language.Formula.walk`: the formula that says that there is a walk with `r + 1` edges.
* `FirstOrder.Language.Theory.HasStrongOrderProperty.not_isSimple`: **the theorem**.
-/

@[expose] public section

universe u v w

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {m n r : ℕ}

/-- Every nonempty structure in the lowest universe that is large enough for the language has an
elementary extension in the same universe that is a monster model. -/
theorem exists_elementaryEmbedding_bigMonster_max (M : Type (max u v)) [L.Structure M]
    [Nonempty M] : ∃ (𝕄 : Type (max u v)) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄)
      (_ : M ↪ₑ[L] 𝕄) (κ : Cardinal.{max u v}), BigMonster L κ 𝕄 ∧ RegularUncountable κ := by
  let μ : Cardinal.{max u v} := max ℵ₀ L.card
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ := exists_isMonster.{u, v, max u v, 0} (L := L) M (Order.succ μ)
  have hμ : ℵ₀ ≤ μ := le_max_left _ _
  refine ⟨𝕄, inferInstance, Nonempty.map f inferInstance, f, Order.succ μ, ⟨h𝕄, ?_⟩,
    ⟨isRegular_succ hμ, Order.lt_succ_of_le hμ⟩⟩
  rw [lift_id, lift_id]
  exact Order.lt_succ_of_le (le_max_right _ _)

namespace Formula

variable {M : Type w} [L.Structure M] {φ : L.Formula (Fin m ⊕ Fin m)}

/-- The formula that says that there is a **walk** with `r + 1` edges from `x` to `y`: there are
tuples `x = c₀, c₁, …, cᵣ₊₁ = y` such that `φ(cⱼ; cⱼ₊₁)` is true for all `j ≤ r`. -/
noncomputable def walk (φ : L.Formula (Fin m ⊕ Fin m)) : ℕ → L.Formula (Fin m ⊕ Fin m)
  | 0 => φ
  | r + 1 => Formula.iExs (Fin m) (φ.relabel (Sum.elim (fun i => .inl (.inl i)) .inr) ⊓
      (φ.walk r).relabel (Sum.elim .inr fun i => .inl (.inr i)))

theorem realize_walk_succ {x y : Fin m → M} : (φ.walk (r + 1)).Realize (Sum.elim x y) ↔
    ∃ z : Fin m → M, φ.Realize (Sum.elim x z) ∧ (φ.walk r).Realize (Sum.elim z y) := by
  simp only [walk, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    Sum.comp_elim]
  rfl

theorem exists_of_realize_walk {x y : Fin m → M} (h : (φ.walk r).Realize (Sum.elim x y)) :
    ∃ c : ℕ → Fin m → M, c 0 = x ∧ c (r + 1) = y ∧
      ∀ j < r + 1, φ.Realize (Sum.elim (c j) (c (j + 1))) := by
  induction r generalizing x with
  | zero =>
    refine ⟨fun j => if j = 0 then x else y, by simp, by simp, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa [walk] using h
  | succ r ih =>
    obtain ⟨z, hz, h⟩ := realize_walk_succ.1 h
    obtain ⟨c, rfl, rfl, hc⟩ := ih h
    refine ⟨fun j => Nat.casesOn j x c, rfl, rfl, fun j hj => ?_⟩
    cases j with
    | zero => exact hz
    | succ j => exact hc j (by omega)

end Formula

/-- **Theories with a strong order property are not simple.** If a theory has the property SOPₙ for
some `n ≥ 3`, then it is not simple. -/
theorem Theory.HasStrongOrderProperty.not_isSimple {T : L.Theory}
    (h : T.HasStrongOrderProperty n) (hn : 3 ≤ n) : ¬ T.IsSimple := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨m, φ, M, _, _, _, ⟨c, hc⟩, hφ⟩ := h
  obtain ⟨𝕄, _, _, f, κ, _, _⟩ := exists_elementaryEmbedding_bigMonster_max (L := L) M
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  -- there is no closed walk in the monster model
  have hφ' (x : Fin m → 𝕄) : ¬ (φ.walk (r + 2)).Realize (Sum.elim x x) := by
    intro h
    let σ : L.Sentence := Formula.iExs (Fin m) ((φ.walk (r + 2)).relabel (Sum.elim .inr .inr))
    have h₁ : 𝕄 ⊨ σ := Formula.realize_iExs.2 ⟨x, by
      rwa [Formula.realize_relabel, Sum.comp_elim, Sum.elim_comp_inr]⟩
    obtain ⟨y, hy⟩ := Formula.realize_iExs.1 ((f.map_sentence σ).2 h₁)
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.elim_comp_inr] at hy
    obtain ⟨c, h₀, h₁, hc⟩ := Formula.exists_of_realize_walk hy
    exact hφ ⟨c, h₁.trans h₀.symm, hc⟩
  -- a chain that is indexed by the rational numbers
  obtain ⟨d, hd⟩ : ∃ d : ℚ → Fin m → 𝕄, ∀ p q, p < q → φ.Realize (Sum.elim (d p) (d q)) := by
    classical
    obtain ⟨d, 𝒱, -, h𝒱, hlim⟩ := exists_isIndiscernibleSeq_realizesLimit (L := L) (κ := κ)
      (fun _ j => f ∘ c j) ℚ
    refine ⟨d, fun p q hpq => ?_⟩
    have := (hlim.realize_formula_iff (φ.relabel (Sum.elim (Prod.mk p) (Prod.mk q)))).2
      (eventually_map.2 ((h𝒱 {p, q}).mono fun t ht => by
        have hp : p ∈ t.1 := ht.1 (by simp)
        have hq : q ∈ t.1 := ht.1 (by simp)
        have := (f.map_formula φ _).2 (hc _ _ (ht.2.1 hp hq hpq))
        rw [Sum.comp_elim] at this
        rwa [Formula.realize_relabel, Sum.comp_elim]))
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  have hd' (r : ℕ) (p q : ℚ) (hpq : p < q) : (φ.walk r).Realize (Sum.elim (d p) (d q)) := by
    induction r generalizing p with
    | zero => exact hd p q hpq
    | succ r ih =>
      obtain ⟨p', hp, hp'⟩ := exists_between hpq
      exact Formula.realize_walk_succ.2 ⟨d p', hd p p' hp, ih p' hp'⟩
  -- the formula with the tree property
  let ψ : L.Formula (Fin m ⊕ Fin (m + m)) :=
    (φ.walk r).relabel (Sum.elim (fun i => .inr (Fin.castAdd m i)) .inl) ⊓
      φ.relabel (Sum.map id (Fin.natAdd m))
  have hψ (x y z : Fin m → 𝕄) : ψ.Realize (Sum.elim x (Fin.append y z)) ↔
      (φ.walk r).Realize (Sum.elim y x) ∧ φ.Realize (Sum.elim x z) := by
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, Sum.comp_elim,
      Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl,
      show Fin.append y z ∘ Fin.natAdd m = z from funext (Fin.append_right y z)]
    refine and_congr_left' (iff_of_eq (congrArg _ (congrArg (Sum.elim · x) ?_)))
    exact funext (Fin.append_left y z)
  refine fun hT => hT m (m + m) ψ ⟨𝕄, inferInstance, inferInstance, inferInstance, 2, fun s =>
    Fin.append (d (P0091.interval s).1) (d (P0091.interval s).2), fun s I hI => ?_, fun s => ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hI
    -- the intervals of two successors of the same node give a closed walk
    have key {i j : ℕ} (hij : i < j)
        (hi : ψ.Realize (Sum.elim x (Fin.append (d (P0091.interval (s ++ [i])).1)
          (d (P0091.interval (s ++ [i])).2))))
        (hj : ψ.Realize (Sum.elim x (Fin.append (d (P0091.interval (s ++ [j])).1)
          (d (P0091.interval (s ++ [j])).2)))) : False := by
      refine hφ' x (Formula.realize_walk_succ.2 ⟨_, ((hψ _ _ _).1 hi).2,
        Formula.realize_walk_succ.2 ⟨_, hd _ _ ?_, ((hψ _ _ _).1 hj).1⟩⟩)
      rw [P0091.interval_append, P0091.interval_append]
      exact P0091.child_snd_lt_fst (P0091.interval_fst_lt_snd s) hij
    rcases hij.lt_or_gt with h | h
    exacts [key h (hx i (by simp)) (hx j (by simp)), key h (hx j (by simp)) (hx i (by simp))]
  · obtain ⟨q, hq₁, hq₂⟩ := exists_between (P0091.interval_fst_lt_snd s)
    refine ⟨d q, fun t ht _ => (hψ _ _ _).2 ⟨hd' r _ _ ?_, hd _ _ ?_⟩⟩
    exacts [(P0091.interval_subset ht).1.trans_lt hq₁, hq₂.trans_le (P0091.interval_subset ht).2]

end FirstOrder.Language
