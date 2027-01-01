module

public import Formalized.P0009.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import TauCeti.ModelTheory.Satisfiability

/-!
# SOP₃ implies SOP₂

This is a part of Claim 2.3 in M. Džamonja and S. Shelah, *On ◁\*-maximality*, Ann. Pure Appl. Logic
125 (2004), 119–158.

* `FirstOrder.Language.Theory.HasStrongOrderProperty.exists_hasSOPTwo`: the theorem.

Let `R(z; z')` have the property SOP₃. By compactness there are tuples `d q`, for the rational
numbers `q`, such that `R(d q; d q')` is true for all `q < q'`, in a model without directed cycles
of length three for `R`. Consider the formula `R(y₀; x) ∧ R(x; y₁)`, which says that `x` lies
between `y₀` and `y₁`. The nodes of the binary tree correspond to the intervals in the construction
of the Cantor set: the interval of a node contains the intervals of all nodes above it, and if two
nodes are not comparable, then there is a gap between their intervals. We give to every node the
pair of the tuples `d q` for the two end points `q` of its interval. If `t` runs through the initial
segments of `s`, then `d q` lies between the two tuples of `t`, where `q` is the middle of the
interval of `s`. If `s` and `t` are not comparable, and `q < q'` are the end points of the gap, then
a common solution `x` of the two formulas would give the cycle `x, d q, d q'`.
-/

@[expose] public section

universe u v

open Set

namespace P0009

/-- The left end point of the interval that belongs to the node `s` in the construction of the
Cantor set. -/
def left : List Bool → ℚ
  | [] => 0
  | x :: s => (left s + if x then 2 else 0) / 3

/-- The right end point of the interval that belongs to the node `s` in the construction of the
Cantor set. -/
def right : List Bool → ℚ
  | [] => 1
  | x :: s => (right s + if x then 2 else 0) / 3

theorem left_right (s : List Bool) : 0 ≤ left s ∧ left s < right s ∧ right s ≤ 1 := by
  induction s with
  | nil => simp [left, right]
  | cons x s ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    cases x <;> simp only [left, right, ite_true, Bool.false_eq_true, ite_false] <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The interval of a node contains the intervals of all nodes above it. -/
theorem left_le_and_right_le {t s : List Bool} (h : t <+: s) :
    left t ≤ left s ∧ right s ≤ right t := by
  induction t generalizing s with
  | nil => exact ⟨(left_right s).1, (left_right s).2.2⟩
  | cons x t ih =>
    obtain ⟨r, rfl⟩ := h
    have := ih (List.prefix_append t r)
    simp only [List.cons_append, left, right]
    constructor <;> linarith [this.1, this.2]

/-- If two nodes are not comparable, then there is a gap between their intervals. -/
theorem right_lt_left {s t : List Bool} (h : ¬ s <+: t) (h' : ¬ t <+: s) :
    right s < left t ∨ right t < left s := by
  induction s generalizing t with
  | nil => exact absurd List.nil_prefix h
  | cons x s ih => cases t with
    | nil => exact absurd List.nil_prefix h'
    | cons y t =>
      have hs := left_right s
      have ht := left_right t
      by_cases hxy : x = y
      · subst hxy
        rw [List.cons_prefix_cons] at h h'
        simp only [left, right]
        rcases ih (fun H => h ⟨rfl, H⟩) fun H => h' ⟨rfl, H⟩ with H | H
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      · cases x <;> cases y <;> simp only [left, right, ite_true, Bool.false_eq_true, ite_false,
          not_true_eq_false] at hxy ⊢
        · exact .inl (by linarith)
        · exact .inr (by linarith)

end P0009

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- A forward chain that is indexed by the rational numbers. Let `R(z; z')` be a formula for which a
model of `T` has an infinite forward chain and no closed walk `z₀, z₁, z₂`. Then another model of
`T` has no such closed walk, either, and a forward chain that is indexed by the rational numbers. -/
theorem exists_rat_chain {m : ℕ} (R : L.Formula (Fin m ⊕ Fin m)) {M : Type (max u v)}
    [L.Structure M] [Nonempty M] [M ⊨ T] {d : ℕ → Fin m → M}
    (hd : ∀ i j, i < j → R.Realize (Sum.elim (d i) (d j)))
    (hM : ¬ ∃ z₀ z₁ z₂ : Fin m → M, R.Realize (Sum.elim z₀ z₁) ∧ R.Realize (Sum.elim z₁ z₂) ∧
      R.Realize (Sum.elim z₂ z₀)) :
    ∃ (N : ModelType.{u, v, max u v} T) (e : ℚ → Fin m → N),
      (∀ q q', q < q' → R.Realize (Sum.elim (e q) (e q'))) ∧
      ¬ ∃ z₀ z₁ z₂ : Fin m → N, R.Realize (Sum.elim z₀ z₁) ∧ R.Realize (Sum.elim z₁ z₂) ∧
        R.Realize (Sum.elim z₂ z₀) := by
  classical
  -- the formula which says that there is no closed walk
  let σ : L.Formula (ℚ × Fin m) := ((R.relabel (Sum.elim (fun i => .inr (0, i))
    fun i => .inr (1, i)) ⊓ (R.relabel (Sum.elim (fun i => .inr (1, i)) fun i => .inr (2, i)) ⊓
      R.relabel (Sum.elim (fun i => .inr (2, i)) fun i => .inr (0, i)))).iExs (Fin 3 × Fin m)).not
  have hσ {N : Type (max u v)} [L.Structure N] (x : ℚ × Fin m → N) : σ.Realize x ↔
      ¬ ∃ z₀ z₁ z₂ : Fin m → N, R.Realize (Sum.elim z₀ z₁) ∧ R.Realize (Sum.elim z₁ z₂) ∧
        R.Realize (Sum.elim z₂ z₀) := by
    simp only [σ, Formula.realize_not, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel, Sum.comp_elim]
    refine not_congr ⟨fun ⟨z, hz⟩ => ⟨fun i => z (0, i), fun i => z (1, i), fun i => z (2, i), hz⟩,
      fun ⟨z₀, z₁, z₂, hz⟩ => ⟨fun p => ![z₀, z₁, z₂] p.1 p.2, hz⟩⟩
  -- the formulas
  let f : Option {p : ℚ × ℚ // p.1 < p.2} → L.Formula (ℚ × Fin m) := fun o =>
    o.elim σ fun p => R.relabel (Sum.elim (Prod.mk p.1.1) (Prod.mk p.1.2))
  obtain ⟨N, x, hx⟩ := exists_modelType_forall_realize_of_finset.{u, v, 0, max u v} (T := T)
    (Set.range f) fun s hs => by
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
    -- the finitely many rational numbers that occur are replaced by natural numbers
    let E : Finset ℚ := t.biUnion fun o => o.elim ∅ fun p => {p.1.1}
    let g (q : ℚ) : ℕ := (E.filter (· < q)).card
    refine ⟨ModelType.of T M, fun p => d (g p.1) p.2, fun χ hχ => ?_⟩
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hχ
    rcases o with _ | ⟨⟨q, q'⟩, hq⟩
    · exact (hσ (N := M) _).2 hM
    · have hg : g q < g q' := by
        refine Finset.card_lt_card ⟨fun y hy => ?_, fun H => ?_⟩
        · rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, hy.2.trans hq⟩
        · have hqE : q ∈ E := Finset.mem_biUnion.2 ⟨_, ho, by simp⟩
          exact (Finset.mem_filter.1 (H (Finset.mem_filter.2 ⟨hqE, hq⟩))).2.false
      have key := hd _ _ hg
      have e : (fun p : ℚ × Fin m => d (g p.1) p.2) ∘ Sum.elim (Prod.mk q) (Prod.mk q') =
          Sum.elim (d (g q)) (d (g q')) := Sum.comp_elim _ _ _
      exact Formula.realize_relabel.2 ((congrArg (fun z => R.Realize z) e).mpr key)
  refine ⟨N, fun q i => x (q, i), fun q q' hq => ?_, (hσ x).1 (hx _ ⟨none, rfl⟩)⟩
  have := hx _ ⟨some ⟨(q, q'), hq⟩, rfl⟩
  exact (congrArg (fun z => R.Realize z) (Sum.comp_elim _ _ _)).mp (Formula.realize_relabel.1 this)

/-- **SOP₃ implies SOP₂.** If some formula has the property SOP₃ in a model of `T`, then some other
formula has the property SOP₂ in a model of `T`. -/
theorem HasStrongOrderProperty.exists_hasSOPTwo (h : T.HasStrongOrderProperty 3) :
    ∃ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasSOPTwo φ := by
  obtain ⟨m, R, M, _, _, _, ⟨d, hd⟩, hM⟩ := h
  obtain ⟨N, e, he, hN⟩ := exists_rat_chain (T := T) R hd fun ⟨z₀, z₁, z₂, h₀, h₁, h₂⟩ =>
    hM ⟨fun i => if i % 3 = 0 then z₀ else if i % 3 = 1 then z₁ else z₂, by simp, fun i hi => by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      exacts [by simpa using h₀, by simpa using h₁, by simpa using h₂]⟩
  -- the formula `R(y₀; x) ∧ R(x; y₁)`
  let φ : L.Formula (Fin m ⊕ Fin (m + m)) :=
    R.relabel (Sum.elim (fun i => .inr (Fin.castAdd m i)) .inl) ⊓
      R.relabel (Sum.elim .inl fun i => .inr (Fin.natAdd m i))
  have hφ (a y₀ y₁ : Fin m → N) : φ.Realize (Sum.elim a (Fin.append y₀ y₁)) ↔
      R.Realize (Sum.elim y₀ a) ∧ R.Realize (Sum.elim a y₁) := by
    have h₀ : Fin.append y₀ y₁ ∘ Fin.castAdd m = y₀ := funext (Fin.append_left y₀ y₁)
    have h₁ : Fin.append y₀ y₁ ∘ Fin.natAdd m = y₁ := funext (Fin.append_right y₀ y₁)
    simp only [φ, Formula.realize_inf, Formula.realize_relabel, Sum.comp_elim]
    change R.Realize (Sum.elim (Fin.append y₀ y₁ ∘ Fin.castAdd m) a) ∧
      R.Realize (Sum.elim a (Fin.append y₀ y₁ ∘ Fin.natAdd m)) ↔ _
    rw [h₀, h₁]
  refine ⟨m, m + m, φ, N, inferInstance, inferInstance, inferInstance,
    fun s => Fin.append (e (P0009.left s)) (e (P0009.right s)), fun s => ?_, ?_⟩
  · refine ⟨e ((P0009.left s + P0009.right s) / 2), fun t ht => (hφ _ _ _).2 ?_⟩
    have h₁ := P0009.left_le_and_right_le ht
    have h₂ := P0009.left_right s
    exact ⟨he _ _ (by linarith [h₁.1, h₂.2.1]), he _ _ (by linarith [h₁.2, h₂.2.1])⟩
  · rintro s t hst hts ⟨a, ha, ha'⟩
    obtain ⟨h₁, h₂⟩ := (hφ _ _ _).1 ha
    obtain ⟨h₃, h₄⟩ := (hφ _ _ _).1 ha'
    rcases P0009.right_lt_left hst hts with H | H
    · exact hN ⟨_, _, _, h₂, he _ _ H, h₃⟩
    · exact hN ⟨_, _, _, h₄, he _ _ H, h₁⟩

end FirstOrder.Language.Theory
