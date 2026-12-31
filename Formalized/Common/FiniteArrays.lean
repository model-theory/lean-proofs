module

public import Formalized.Common.NTP2Models
import Mathlib.Data.Finset.Fin
import TauCeti.ModelTheory.Satisfiability

/-!
# Finite arrays for the tree property of the second kind

The tree property of the second kind (TP₂) is defined by infinite arrays of tuples. By compactness,
finite arrays of all sizes are enough.

* `FirstOrder.Language.Formula.IsArray`: an array for TP₂, with arbitrary sets of rows and columns.
* `FirstOrder.Language.Theory.hasTreePropertyTwo_of_forall_exists_isArray`: **finite arrays
  suffice.** A formula has TP₂ in the theory `T` if for one number `k` there are arrays of all
  finite sizes in models of `T`.
* `FirstOrder.Language.Theory.IsNTP2.not_hasTreePropertyTwo`: in an NTP₂ theory no formula in
  finitely many variables has TP₂, for any names of the variables.
* `FirstOrder.Language.Theory.IsNTP2.exists_forall_not_isArray`: in models of an NTP₂ theory the
  size of the arrays for a given formula and a given number `k` is bounded.
-/

@[expose] public section

universe u v w u₁ u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Finite arrays -/

section Arrays

variable {M : Type w} [L.Structure M] {I I' J J' : Type*}

/-- The tuples `b i j`, for `i ∈ I` and `j ∈ J`, are an **array** for the formula `φ(x; y)` and the
number `k`: no tuple satisfies `k` of the formulas `φ(x; b i j)` in one row `i`, but for every
choice of one formula in each row some tuple satisfies all chosen formulas. -/
def Formula.IsArray (φ : L.Formula (α ⊕ β)) (k : ℕ) (b : I → J → β → M) : Prop :=
  (∀ i (s : Finset J), s.card = k → ¬ ∃ a : α → M, ∀ j ∈ s, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ f : I → J, ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i (f i)))

/-- A part of an array that consists of some rows and some columns is an array. -/
theorem Formula.IsArray.comp [Nonempty M] {φ : L.Formula (α ⊕ β)} {k : ℕ} {b : I → J → β → M}
    (h : φ.IsArray k b) (r : I' ↪ I) (c : J' ↪ J) : φ.IsArray k fun i j => b (r i) (c j) := by
  refine ⟨fun i s hs => ?_, fun f => ?_⟩
  · simpa using h.1 (r i) (s.map c) (by rwa [Finset.card_map])
  · rcases isEmpty_or_nonempty I' with hI | ⟨⟨i₀⟩⟩
    · exact ⟨fun _ => Classical.arbitrary M, fun i => hI.elim i⟩
    · have : Nonempty J := ⟨c (f i₀)⟩
      obtain ⟨a, ha⟩ := h.2 (Function.extend r (c ∘ f) fun _ => Classical.arbitrary J)
      refine ⟨a, fun i => ?_⟩
      have := ha (r i)
      rwa [r.injective.extend_apply] at this

/-- If `φ(x; y)` has the tree property of the second kind in `M`, then there are arrays of all
finite sizes in `M`. -/
theorem Formula.HasTreePropertyTwoIn.exists_isArray {φ : L.Formula (α ⊕ β)}
    (h : φ.HasTreePropertyTwoIn M) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ b : Fin m → Fin m → β → M, φ.IsArray k b := by
  obtain ⟨k, b, h₁, h₂⟩ := h
  refine ⟨k, fun m => ⟨fun i j => b i j, fun i s hs => ?_, fun f => ?_⟩⟩
  · simpa using h₁ i (s.map Fin.valEmbedding) (by rwa [Finset.card_map])
  · obtain ⟨a, ha⟩ := h₂ (fun i => if hi : i < m then f ⟨i, hi⟩ else 0) m
    exact ⟨a, fun i => by simpa using ha i i.2⟩

/-- The formula that says that the tuples `yᵢⱼ`, for `i, j < m`, are an array for `φ(x; y)` and the
number `k`. -/
noncomputable def Formula.arrayFormula [Finite α] (φ : L.Formula (α ⊕ β)) (k m : ℕ) :
    L.Formula ((Fin m × Fin m) × β) :=
  Formula.iInf (fun p : Fin m × {s : Finset (Fin m) // s.card = k} =>
      ((φ.commonSolution p.2.1).relabel fun x => ((p.1, x.1.1), x.2)).not) ⊓
    Formula.iInf fun f : Fin m → Fin m =>
      (φ.commonSolution (Fin m)).relabel fun x => ((x.1, f x.1), x.2)

theorem Formula.realize_arrayFormula [Finite α] {φ : L.Formula (α ⊕ β)} {k m : ℕ}
    {b : (Fin m × Fin m) × β → M} :
    (φ.arrayFormula k m).Realize b ↔ φ.IsArray k fun i j y => b ((i, j), y) := by
  simp only [arrayFormula, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_relabel, Formula.realize_commonSolution, Function.comp_apply, Formula.IsArray,
    Prod.forall, Subtype.forall]

end Arrays

namespace Theory

variable {T : L.Theory}

/-- **Finite arrays suffice.** Let `k` be a number such that for all `m` there is an array with `m`
rows and `m` columns for `φ(x; y)` and `k`, in some model of `T`. Then the formula `φ(x; y)` has the
tree property of the second kind in `T`. -/
theorem hasTreePropertyTwo_of_forall_exists_isArray [Finite α] {φ : L.Formula (α ⊕ β)} {k : ℕ}
    (h : ∀ m : ℕ, ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (b : Fin m → Fin m → β → M), φ.IsArray k b) : T.HasTreePropertyTwo φ := by
  classical
  -- the formula that says that the first `n` rows and columns are an array
  let θ (n : ℕ) : L.Formula ((ℕ × ℕ) × β) :=
    (φ.arrayFormula k n).relabel fun p => ((p.1.1, p.1.2), p.2)
  obtain ⟨M, x, hx⟩ := exists_modelType_forall_realize_of_finset (T := T) (Set.range θ)
    fun s hs => by
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
      obtain ⟨M, _, _, _, b, hb⟩ := h (t.sup id + 1)
      refine ⟨ModelType.of T M, fun p => b (Fin.ofNat _ p.1.1) (Fin.ofNat _ p.1.2) p.2,
        fun χ hχ => ?_⟩
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hχ
      have hle : n ≤ t.sup id + 1 := (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
      have hcast (i : Fin n) : Fin.ofNat (t.sup id + 1) i = Fin.castLEEmb hle i :=
        Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le hle))
      refine Formula.realize_relabel.2 (Formula.realize_arrayFormula.2 ?_)
      change φ.IsArray k fun (i j : Fin n) => b (Fin.ofNat _ i) (Fin.ofNat _ j)
      simp only [hcast]
      exact hb.comp _ _
  have hx' (n : ℕ) : φ.IsArray k fun (i j : Fin n) y => x ((i, j), y) :=
    Formula.realize_arrayFormula.1 (Formula.realize_relabel.1 (hx _ ⟨n, rfl⟩))
  refine Formula.HasTreePropertyTwoIn.hasTreePropertyTwo (N := M)
    ⟨k, fun i j y => x ((i, j), y), fun i s hs => ?_, fun f m => ?_⟩
  · -- a row
    have hlt : ∀ j ∈ s, j < max i (s.sup id) + 1 := fun j hj =>
      Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans (le_max_right _ _))
    rintro ⟨a, ha⟩
    exact (hx' _).1 ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩ (s.attachFin hlt)
      ((s.card_attachFin hlt).trans hs) ⟨a, fun j hj => ha j (Finset.mem_attachFin hlt |>.1 hj)⟩
  · -- a choice of one formula in each row
    let n := max m ((Finset.range m).sup f) + 1
    have hf {i : ℕ} (hi : i < m) : f i < n :=
      Nat.lt_succ_of_le ((Finset.le_sup (f := f) (Finset.mem_range.2 hi)).trans (le_max_right _ _))
    obtain ⟨a, ha⟩ := (hx' n).2 fun i => if hi : f i < n then ⟨f i, hi⟩ else i
    refine ⟨a, fun i hi => ?_⟩
    have := ha ⟨i, hi.trans_le ((le_max_left _ _).trans (Nat.le_succ _))⟩
    simpa only [hf hi, dite_true] using this

/-- In an NTP₂ theory no formula `φ(x; y)`, for finite tuples `x` and `y` of variables, has the tree
property of the second kind. The definition says this for the variables `x₁, …, xₘ` and
`y₁, …, yₙ`. -/
theorem IsNTP2.not_hasTreePropertyTwo [Finite α] [Finite β] (hT : T.IsNTP2)
    (φ : L.Formula (α ⊕ β)) : ¬ T.HasTreePropertyTwo φ := by
  rintro ⟨M, _, _, _, k, b, h₁, h₂⟩
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨_, ⟨e'⟩⟩ := Finite.exists_equiv_fin β
  have key (a : Fin _ → M) (c : β → M) : (φ.relabel (Sum.map e e')).Realize
      (Sum.elim a (c ∘ e'.symm)) ↔ φ.Realize (Sum.elim (a ∘ e) c) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, e'.symm_comp_self,
      Function.comp_id]
  refine hT _ _ (φ.relabel (Sum.map e e')) (Formula.HasTreePropertyTwoIn.hasTreePropertyTwo
    (N := M) ⟨k, fun i j => b i j ∘ e'.symm, fun i s hs => ?_, fun f m => ?_⟩)
  · rintro ⟨a, ha⟩
    exact h₁ i s hs ⟨a ∘ e, fun j hj => (key _ _).1 (ha j hj)⟩
  · obtain ⟨a, ha⟩ := h₂ f m
    refine ⟨a ∘ e.symm, fun i hi => (key _ _).2 ?_⟩
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    exact ha i hi

/-- **The size of arrays is bounded.** Let `T` be an NTP₂ theory, let `φ(x; y)` be a formula in
finitely many variables, and let `k` be a number. Then there is a number `m` such that no model of
`T` contains an array with `m` rows and `m` columns for `φ(x; y)` and `k`. -/
theorem IsNTP2.exists_forall_not_isArray [Finite α] [Finite β] (hT : T.IsNTP2)
    (φ : L.Formula (α ⊕ β)) (k : ℕ) : ∃ m : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      (b : Fin m → Fin m → β → M), ¬ φ.IsArray k b := by
  by_contra! h
  refine hT.not_hasTreePropertyTwo φ
    (hasTreePropertyTwo_of_forall_exists_isArray (k := k) fun m => ?_)
  obtain ⟨M, _, h₁, h₂, hb⟩ := h m
  exact ⟨M, inferInstance, h₁, h₂, hb⟩

end Theory

end FirstOrder.Language
