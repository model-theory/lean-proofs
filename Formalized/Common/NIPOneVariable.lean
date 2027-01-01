module

public import Formalized.Common.IndiscerniblePairs
public import Formalized.Common.Monster.Saturated
public import Formalized.Common.Monster
public import Formalized.Common.IndependenceSentence

/-!
# The independence property is witnessed by a formula with a single variable

If no formula `φ(x; y)` in which `x` is a single variable has the independence property, then no
formula has it (S. Shelah; see P. Simon, *A guide to NIP theories*, Proposition 2.11, where the
single variable is on the other side).

The proof works in a saturated structure `𝕄`. Suppose that `φ(x₀, x'; y)` has the independence
property. Then there are an indiscernible sequence of tuples `c` and a tuple `(a₀, a')` such that
`φ(a₀, a'; c)` alternates along the sequence. Since formulas with a single variable do not have the
independence property, every formula with the parameter `a₀` has the same truth value on all
increasing tuples from some interval of the sequence. By compactness there is a sequence that is
indiscernible over `a₀` and along which `φ(a₀, a'; c)` still alternates. So the formula
`φ(x'; x₀, y)`, which has one variable less on the left, has the independence property.

* `FirstOrder.Language.Formula.hasIndependencePropertyAt_of_even`: a formula that alternates along
  an indiscernible sequence has the independence property.
* `FirstOrder.Language.exists_interval_realize_iff`: the intervals.
* `FirstOrder.Language.exists_even_of_pairs`: the step of the induction.
* `FirstOrder.Language.exists_not_hasIndependencePropertyAt`: the result in a saturated structure.
* `FirstOrder.Language.Theory.isNIP_of_forall_one`: the result for a complete theory.
-/

@[expose] public section

open Cardinal

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

/-- A formula `φ(x; y)` that is true for `(a, dₗ)` exactly for the even numbers `l`, where `d` is an
indiscernible sequence, has the independence property. -/
theorem Formula.hasIndependencePropertyAt_of_even {α γ : Type} [Finite α]
    {φ : L.Formula (α ⊕ γ)} {d : ℕ → γ → 𝕄} (hd : L.IsIndiscernibleSeq ∅ d) {a : α → 𝕄}
    (ha : ∀ l, φ.Realize (Sum.elim a (d l)) ↔ Even l) (n : ℕ) :
    φ.HasIndependencePropertyAt 𝕄 n := by
  classical
  refine ⟨fun i => d i, fun I => ?_⟩
  let g : Fin n → ℕ := fun i => 2 * (i : ℕ) + if i ∈ I then 0 else 1
  have hg : StrictMono g := by
    intro i j hij
    have : (i : ℕ) < j := hij
    simp only [g]
    split_ifs <;> omega
  have h := (isIndiscernibleSeq_empty_iff.1 hd n g (fun i => (i : ℕ)) hg
    (fun i j hij => hij)) (φ.pattern I)
  rw [Formula.realize_pattern, Formula.realize_pattern] at h
  refine h.1 ⟨a, fun i => ?_⟩
  refine (ha (g i)).trans ?_
  by_cases hi : i ∈ I <;> simp [g, hi]

/-- Tuples of indices that are taken from disjoint intervals in increasing order are ordered
lexicographically. -/
theorem lt_iff_of_intervals {k n : ℕ} {F : ℕ → Fin k → ℚ ×ₗ Bool} {t : ℕ → ℚ} (ht : Monotone t)
    (hF : ∀ l, StrictMono (F l))
    (hin : ∀ l i, t l < (ofLex (F l i)).1 ∧ (ofLex (F l i)).1 < t (l + 1)) {h : Fin n → ℕ}
    (hh : StrictMono h) (x x' : Fin n × Fin k) :
    F (h x.1) x.2 < F (h x'.1) x'.2 ↔ x.1 < x'.1 ∨ x.1 = x'.1 ∧ x.2 < x'.2 := by
  have key : ∀ y y' : Fin n × Fin k, y.1 < y'.1 → F (h y.1) y.2 < F (h y'.1) y'.2 := by
    intro y y' hy
    have h1 := (hin (h y.1) y.2).2
    have h2 := (hin (h y'.1) y'.2).1
    have h3 : t (h y.1 + 1) ≤ t (h y'.1) := ht (hh hy)
    exact Prod.Lex.lt_iff.2 (Or.inl (h1.trans_le h3 |>.trans h2))
  rcases lt_trichotomy x.1 x'.1 with hx | hx | hx
  · exact ⟨fun _ => Or.inl hx, fun _ => key x x' hx⟩
  · rw [hx, (hF (h x'.1)).lt_iff_lt]
    exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (lt_irrefl _)) And.right⟩
  · refine ⟨fun h' => absurd h' (key x' x hx).asymm, fun h' => ?_⟩
    rcases h' with h' | h'
    · exact absurd h' hx.asymm
    · exact absurd h'.1 hx.ne'

/-- Suppose that no formula with a single variable on the left has the independence property. Let
`c` be an indiscernible sequence indexed by the lexicographic product of `ℚ` and `{false, true}`,
let `a₀` be an element and `δ` a formula. Then every interval of `ℚ` contains an interval such
that `δ(a₀; c)` has the same truth value for all increasing tuples of members of `c` whose indices
belong to it. -/
theorem exists_interval_realize_iff
    (H : ∀ (γ : Type) [Finite γ] (δ : L.Formula (Fin 1 ⊕ γ)),
      ∃ n, ¬ δ.HasIndependencePropertyAt 𝕄 n)
    {β : Type} [Finite β] {c : ℚ ×ₗ Bool → β → 𝕄} (hc : L.IsIndiscernibleSeq ∅ c) (a₀ : Fin 1 → 𝕄)
    {k : ℕ} (δ : L.Formula (Fin 1 ⊕ (Fin k × β))) {p q : ℚ} (hpq : p < q) :
    ∃ p' q', p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ ∀ f g : Fin k → ℚ ×ₗ Bool, StrictMono f → StrictMono g →
      (∀ i, p' < (ofLex (f i)).1 ∧ (ofLex (f i)).1 < q') →
      (∀ i, p' < (ofLex (g i)).1 ∧ (ofLex (g i)).1 < q') →
      (δ.Realize (Sum.elim a₀ fun x => c (f x.1) x.2) ↔
        δ.Realize (Sum.elim a₀ fun x => c (g x.1) x.2)) := by
  classical
  by_contra hcon
  let P : (Fin k → ℚ ×ₗ Bool) → Prop := fun f => δ.Realize (Sum.elim a₀ fun x => c (f x.1) x.2)
  have both : ∀ p' q', p ≤ p' → p' < q' → q' ≤ q →
      (∃ f, StrictMono f ∧ (∀ i, p' < (ofLex (f i)).1 ∧ (ofLex (f i)).1 < q') ∧ P f) ∧
      ∃ g, StrictMono g ∧ (∀ i, p' < (ofLex (g i)).1 ∧ (ofLex (g i)).1 < q') ∧ ¬ P g := by
    intro p' q' h1 h2 h3
    by_contra hb
    refine hcon ⟨p', q', h1, h2, h3, fun f g hf hg hfi hgi => ?_⟩
    by_contra hne
    apply hb
    by_cases hPf : P f
    · have hPg : ¬ P g := fun hPg => hne ⟨fun _ => hPg, fun _ => hPf⟩
      exact ⟨⟨f, hf, hfi, hPf⟩, ⟨g, hg, hgi, hPg⟩⟩
    · have hPg : P g := by_contra fun hPg => hne ⟨fun h => absurd h hPf, fun h => absurd h hPg⟩
      exact ⟨⟨g, hg, hgi, hPg⟩, ⟨f, hf, hfi, hPf⟩⟩
  let t : ℕ → ℚ := fun l => q - (q - p) / (l + 1)
  have hqp : 0 < q - p := sub_pos.2 hpq
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun l => by
    have h1 : (q - p) / ((l + 1 : ℕ) + 1 : ℚ) < (q - p) / ((l : ℚ) + 1) :=
      div_lt_div_of_pos_left hqp (by positivity) (by push_cast; linarith)
    simp only [t]
    push_cast at h1 ⊢
    linarith
  have ht0 : ∀ l, p ≤ t l := fun l => by
    have : t 0 = p := by simp [t]
    exact this ▸ ht.monotone (Nat.zero_le l)
  have htq : ∀ l, t l < q := fun l => by
    have : 0 < (q - p) / ((l : ℚ) + 1) := by positivity
    simp only [t]
    linarith
  have ex : ∀ l, ∃ f, StrictMono f ∧
      (∀ i, t l < (ofLex (f i)).1 ∧ (ofLex (f i)).1 < t (l + 1)) ∧ (P f ↔ Even l) := by
    intro l
    obtain ⟨⟨f, hf, hfi, hPf⟩, ⟨g, hg, hgi, hPg⟩⟩ :=
      both (t l) (t (l + 1)) (ht0 l) (ht (Nat.lt_succ_self l)) (htq (l + 1)).le
    by_cases hl : Even l
    · exact ⟨f, hf, hfi, iff_of_true hPf hl⟩
    · exact ⟨g, hg, hgi, iff_of_false hPg hl⟩
  choose F hF hin hP using ex
  let D : ℕ → (Fin k × β) → 𝕄 := fun l x => c (F l x.1) x.2
  have hD : L.IsIndiscernibleSeq ∅ D := by
    rw [isIndiscernibleSeq_empty_iff]
    intro n h h' hh hh'
    have := hc.sameTypeOver (J := Fin n × Fin k) (e := fun x => F (h x.1) x.2)
      (e' := fun x => F (h' x.1) x.2) (fun x x' => by
        rw [lt_iff_of_intervals ht.monotone hF hin hh, lt_iff_of_intervals ht.monotone hF hin hh'])
    exact (sameTypeOver_empty_iff.1 this).comp
      (fun x : Fin n × (Fin k × β) => ((x.1, x.2.1), x.2.2))
  obtain ⟨n, hn⟩ := H (Fin k × β) δ
  exact hn (Formula.hasIndependencePropertyAt_of_even hD (a := a₀) hP n)

/-- The same for finitely many formulas at once. -/
theorem exists_interval_forall_realize_iff
    (H : ∀ (γ : Type) [Finite γ] (δ : L.Formula (Fin 1 ⊕ γ)),
      ∃ n, ¬ δ.HasIndependencePropertyAt 𝕄 n)
    {β : Type} [Finite β] {c : ℚ ×ₗ Bool → β → 𝕄} (hc : L.IsIndiscernibleSeq ∅ c) (a₀ : Fin 1 → 𝕄)
    (Δ : Finset (Σ k : ℕ, L.Formula (Fin 1 ⊕ (Fin k × β)))) {p q : ℚ} (hpq : p < q) :
    ∃ p' q', p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ ∀ σ ∈ Δ, ∀ f g : Fin σ.1 → ℚ ×ₗ Bool,
      StrictMono f → StrictMono g →
      (∀ i, p' < (ofLex (f i)).1 ∧ (ofLex (f i)).1 < q') →
      (∀ i, p' < (ofLex (g i)).1 ∧ (ofLex (g i)).1 < q') →
      (σ.2.Realize (Sum.elim a₀ fun x => c (f x.1) x.2) ↔
        σ.2.Realize (Sum.elim a₀ fun x => c (g x.1) x.2)) := by
  classical
  induction Δ using Finset.induction_on with
  | empty => exact ⟨p, q, le_rfl, hpq, le_rfl, fun σ hσ => absurd hσ (Finset.notMem_empty σ)⟩
  | insert σ Δ _ ih =>
    obtain ⟨p₁, q₁, hp₁, hpq₁, hq₁, h₁⟩ := ih
    obtain ⟨p₂, q₂, hp₂, hpq₂, hq₂, h₂⟩ := exists_interval_realize_iff H hc a₀ σ.2 hpq₁
    refine ⟨p₂, q₂, hp₁.trans hp₂, hpq₂, hq₂.trans hq₁, fun τ hτ f g hf hg hfi hgi => ?_⟩
    rcases Finset.mem_insert.1 hτ with rfl | hτ
    · exact h₂ f g hf hg hfi hgi
    · exact h₁ τ hτ f g hf hg
        (fun i => ⟨hp₂.trans_lt (hfi i).1, (hfi i).2.trans_le hq₂⟩)
        (fun i => ⟨hp₂.trans_lt (hgi i).1, (hgi i).2.trans_le hq₂⟩)

/-- The first variable on the left is moved to the right: from `φ(x₀, x'; y)` we get
`φ(x'; y, x₀)`. -/
def Formula.moveFirst {m : ℕ} {β : Type} (φ : L.Formula (Fin (m + 1) ⊕ β)) :
    L.Formula (Fin m ⊕ (β ⊕ Fin 1)) :=
  φ.relabel (Sum.elim (Fin.cases (.inr (.inr 0)) fun j => .inl j) fun y => .inr (.inl y))

theorem Formula.realize_moveFirst {m : ℕ} {β : Type} (φ : L.Formula (Fin (m + 1) ⊕ β))
    (a : Fin m → 𝕄) (y : β → 𝕄) (z : Fin 1 → 𝕄) :
    φ.moveFirst.Realize (Sum.elim a (Sum.elim y z)) ↔
      φ.Realize (Sum.elim (Fin.cons (z 0) a) y) := by
  rw [Formula.moveFirst, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext x
  rcases x with i | y
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp
  · simp

section Step

variable {κ : Cardinal.{w}} {β : Type} {m : ℕ}

/-- The variables of the set of formulas in the proof of `exists_even_of_pairs`: a sequence of
tuples, and the tuple `x'`. -/
private abbrev StepVar (β : Type) (m : ℕ) : Type := (ℕ × β) ⊕ Fin m

/-- The formulas of the set: the formula `φ` alternates along the sequence, and the sequence
together with the parameter `a₀` is indiscernible. -/
private noncomputable def stepFormula (φ : L.Formula (Fin (m + 1) ⊕ β)) :
    ℕ ⊕ (Σ n : ℕ, (Fin n ↪o ℕ) × (Fin n ↪o ℕ) × L.Formula (Fin n × (β ⊕ Fin 1))) →
      L.Formula (Fin 1 ⊕ StepVar β m)
  | .inl l => (if Even l then φ else φ.not).relabel
      (Sum.elim (Fin.cases (.inl 0) fun j => .inr (.inr j)) fun y => .inr (.inl (l, y)))
  | .inr ⟨_, f, g, ψ⟩ =>
      (ψ.relabel fun z =>
        Sum.elim (fun y => Sum.inr (Sum.inl (f z.1, y))) (fun _ => Sum.inl 0) z.2).iff
      (ψ.relabel fun z =>
        Sum.elim (fun y => Sum.inr (Sum.inl (g z.1, y))) (fun _ => Sum.inl 0) z.2)

private theorem realize_stepFormula_inl (φ : L.Formula (Fin (m + 1) ⊕ β)) (l : ℕ) (a₀ : Fin 1 → 𝕄)
    (x : StepVar β m → 𝕄) : (stepFormula φ (.inl l)).Realize (Sum.elim a₀ x) ↔
      (φ.Realize (Sum.elim (Fin.cons (a₀ 0) fun j => x (.inr j)) fun y => x (.inl (l, y))) ↔
        Even l) := by
  have h : (Sum.elim a₀ x ∘ Sum.elim (Fin.cases (Sum.inl 0) fun j => Sum.inr (Sum.inr j))
      fun y => Sum.inr (Sum.inl (l, y))) =
      Sum.elim (Fin.cons (a₀ 0) fun j => x (.inr j)) fun y => x (.inl (l, y)) := by
    funext z
    rcases z with i | y
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp
  rw [stepFormula, Formula.realize_relabel, h]
  by_cases hl : Even l <;> simp [hl]

private theorem realize_stepFormula_inr (φ : L.Formula (Fin (m + 1) ⊕ β)) {n : ℕ}
    (f g : Fin n ↪o ℕ) (ψ : L.Formula (Fin n × (β ⊕ Fin 1))) (a₀ : Fin 1 → 𝕄)
    (x : StepVar β m → 𝕄) : (stepFormula φ (.inr ⟨n, f, g, ψ⟩)).Realize (Sum.elim a₀ x) ↔
      (ψ.Realize (fun z => Sum.elim (fun y => x (.inl (f z.1, y))) (fun _ => a₀ 0) z.2) ↔
        ψ.Realize fun z => Sum.elim (fun y => x (.inl (g z.1, y))) (fun _ => a₀ 0) z.2) := by
  have h : ∀ f : Fin n ↪o ℕ, (Sum.elim a₀ x ∘ fun z : Fin n × (β ⊕ Fin 1) =>
      Sum.elim (fun y => Sum.inr (Sum.inl (f z.1, y))) (fun _ => Sum.inl 0) z.2) =
      fun z => Sum.elim (fun y => x (.inl (f z.1, y))) (fun _ => a₀ 0) z.2 := by
    intro f
    funext z
    rcases z with ⟨j, y | y⟩ <;> simp
  rw [stepFormula, Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel, h, h]

/-- A sequence of indices in a given interval that alternates between the two copies of `ℚ`. -/
private theorem exists_strictMono_index {p q : ℚ} (hpq : p < q) :
    ∃ idx : ℕ → ℚ ×ₗ Bool, StrictMono idx ∧
      (∀ l, p < (ofLex (idx l)).1 ∧ (ofLex (idx l)).1 < q) ∧
      ∀ l, (ofLex (idx l)).2 = decide (¬ Even l) := by
  let r : ℕ → ℚ := fun j => q - (q - p) / (j + 2)
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hr : ∀ j, r j < r (j + 1) := fun j => by
    have h1 : (q - p) / ((j + 1 : ℕ) + 2 : ℚ) < (q - p) / ((j : ℚ) + 2) :=
      div_lt_div_of_pos_left hqp (by positivity) (by push_cast; linarith)
    simp only [r]
    push_cast at h1 ⊢
    linarith
  refine ⟨fun l => toLex (r (l / 2), decide (¬ Even l)), strictMono_nat_of_lt_succ fun l => ?_,
    fun l => ⟨?_, ?_⟩, fun l => rfl⟩
  · refine Prod.Lex.lt_iff.2 ?_
    rcases Nat.even_or_odd l with hl | hl
    · refine Or.inr ⟨?_, ?_⟩
      · have : (l + 1) / 2 = l / 2 := by obtain ⟨k, rfl⟩ := hl; omega
        simp [this]
      · have h1 : ¬ Even (l + 1) := by simpa [Nat.even_add_one] using hl
        simp [hl, h1]
    · refine Or.inl ?_
      have : (l + 1) / 2 = l / 2 + 1 := by obtain ⟨k, rfl⟩ := hl; omega
      simpa [this] using hr (l / 2)
  · have : (q - p) / ((l / 2 : ℕ) + 2 : ℚ) < (q - p) / 1 :=
      div_lt_div_of_pos_left hqp one_pos (by
        have : (0 : ℚ) ≤ ((l / 2 : ℕ) : ℚ) := by positivity
        linarith)
    simp only [ofLex_toLex, r]
    linarith
  · have : 0 < (q - p) / ((l / 2 : ℕ) + 2 : ℚ) := by positivity
    simp only [ofLex_toLex, r]
    linarith

/-- **The step of the induction.** Suppose that no formula with a single variable on the left has
the independence property in the saturated structure `𝕄`. Let `φ(x₀, x'; y)` alternate along the
sequence `c` for the parameters `b = (a₀, a')`. Then there is a sequence `d` of tuples `(y, x₀)`
that is indiscernible and along which `φ(x'; y, x₀)` alternates for some parameters. -/
theorem exists_even_of_pairs [Finite β] (h𝕄 : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ)
    (H : ∀ (γ : Type) [Finite γ] (δ : L.Formula (Fin 1 ⊕ γ)),
      ∃ n, ¬ δ.HasIndependencePropertyAt 𝕄 n)
    (φ : L.Formula (Fin (m + 1) ⊕ β)) {c : ℚ ×ₗ Bool → β → 𝕄} (hc : L.IsIndiscernibleSeq ∅ c)
    {b : Fin (m + 1) → 𝕄} (hb : ∀ i : ℚ, φ.Realize (Sum.elim b (c (toLex (i, false)))) ∧
      ¬ φ.Realize (Sum.elim b (c (toLex (i, true))))) :
    ∃ (d : ℕ → (β ⊕ Fin 1) → 𝕄) (a' : Fin m → 𝕄), L.IsIndiscernibleSeq ∅ d ∧
      ∀ l, φ.moveFirst.Realize (Sum.elim a' (d l)) ↔ Even l := by
  classical
  let a₀ : Fin 1 → 𝕄 := fun _ => b 0
  obtain ⟨x, hx⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Fin 1) (J := StepVar β m)
    (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_countable hκ) a₀
    (Set.range (stepFormula φ)) (by
      intro s hs
      rw [← Set.image_univ] at hs
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 hs
      let e : ℕ ⊕ (Σ n : ℕ, (Fin n ↪o ℕ) × (Fin n ↪o ℕ) × L.Formula (Fin n × (β ⊕ Fin 1))) →
          Σ k : ℕ, L.Formula (Fin 1 ⊕ (Fin k × β)) := fun i =>
        match i with
        | .inl _ => ⟨0, ⊤⟩
        | .inr ⟨n, _, _, ψ⟩ => ⟨n, ψ.relabel fun z =>
            Sum.elim (fun y => Sum.inr (z.1, y)) (fun _ => Sum.inl 0) z.2⟩
      obtain ⟨p', q', -, hpq', -, hΔ⟩ :=
        exists_interval_forall_realize_iff H hc a₀ (t.image e) (zero_lt_one' ℚ)
      obtain ⟨idx, hidx, hin, hbool⟩ := exists_strictMono_index hpq'
      refine ⟨Sum.elim (fun z => c (idx z.1) z.2) (Fin.tail b), fun ψ hψ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      rcases i with l | ⟨n, f, g, ψ⟩
      · rw [realize_stepFormula_inl]
        have hcons : (Fin.cons (a₀ 0) fun j =>
            Sum.elim (fun z : ℕ × β => c (idx z.1) z.2) (Fin.tail b) (.inr j)) = b :=
          Fin.cons_self_tail b
        have hl : idx l = toLex ((ofLex (idx l)).1, decide (¬ Even l)) := by
          rw [← hbool l]
          rfl
        rw [hcons]
        simp only [Sum.elim_inl]
        rw [hl]
        by_cases hev : Even l
        · simpa [hev] using (hb _).1
        · simpa [hev] using (hb _).2
      · rw [realize_stepFormula_inr]
        have key : ∀ f : Fin n ↪o ℕ,
            (ψ.relabel fun z : Fin n × (β ⊕ Fin 1) =>
              Sum.elim (fun y => Sum.inr (z.1, y)) (fun _ => Sum.inl 0) z.2).Realize
              (Sum.elim a₀ fun x : Fin n × β => c ((idx ∘ f) x.1) x.2) ↔
            ψ.Realize (fun z => Sum.elim (fun y =>
              Sum.elim (fun z : ℕ × β => c (idx z.1) z.2) (Fin.tail b) (.inl (f z.1, y)))
              (fun _ => a₀ 0) z.2) := by
          intro f
          rw [Formula.realize_relabel]
          refine iff_of_eq (congrArg _ ?_)
          funext z
          rcases z with ⟨j, y | y⟩ <;> simp
        rw [← key f, ← key g]
        exact hΔ (e (.inr ⟨n, f, g, ψ⟩)) (Finset.mem_image_of_mem e hi) (idx ∘ f) (idx ∘ g)
          (hidx.comp f.strictMono) (hidx.comp g.strictMono) (fun i => hin _) (fun i => hin _))
  refine ⟨fun l => Sum.elim (fun y => x (.inl (l, y))) fun _ => b 0, fun j => x (.inr j), ?_,
    fun l => ?_⟩
  · rw [isIndiscernibleSeq_empty_iff]
    intro n f f' hf hf' ψ
    have := (realize_stepFormula_inr φ (OrderEmbedding.ofStrictMono f hf)
      (OrderEmbedding.ofStrictMono f' hf') ψ a₀ x).1 (hx _ ⟨_, rfl⟩)
    simpa using this
  · rw [Formula.realize_moveFirst]
    exact (realize_stepFormula_inl φ l a₀ x).1 (hx _ ⟨_, rfl⟩)

/-- **The independence property in a saturated structure.** If no formula with a single variable
on the left has the independence property in the saturated structure `𝕄`, then no formula has
it. -/
theorem exists_not_hasIndependencePropertyAt [Nonempty 𝕄] (h𝕄 : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ)
    (H : ∀ (γ : Type) [Finite γ] (δ : L.Formula (Fin 1 ⊕ γ)),
      ∃ n, ¬ δ.HasIndependencePropertyAt 𝕄 n) :
    ∀ (m : ℕ) (β : Type) [Finite β] (φ : L.Formula (Fin m ⊕ β)),
      ∃ n, ¬ φ.HasIndependencePropertyAt 𝕄 n := by
  intro m
  induction m with
  | zero =>
    intro β _ φ
    refine ⟨1, fun ⟨b, hb⟩ => ?_⟩
    obtain ⟨a, ha⟩ := hb ∅
    obtain ⟨a', ha'⟩ := hb Set.univ
    rw [Subsingleton.elim a a'] at ha
    exact (ha 0).1 ((ha' 0).2 (Set.mem_univ _))
  | succ m ih =>
    intro β _ φ
    by_contra hall
    push Not at hall
    obtain ⟨c, b, hc, -, hb⟩ := Formula.exists_isIndiscernibleSeq_pairs h𝕄 hκ hall
    obtain ⟨d, a', hd, hev⟩ := exists_even_of_pairs h𝕄 hκ H φ hc hb
    obtain ⟨n, hn⟩ := ih (β ⊕ Fin 1) φ.moveFirst
    exact hn (Formula.hasIndependencePropertyAt_of_even hd hev n)

end Step

/-- The independence property does not depend on the names of the variables on the right. -/
theorem Formula.HasIndependencePropertyAt.relabel {α β β' : Type} {φ : L.Formula (α ⊕ β)}
    {n : ℕ} (h : φ.HasIndependencePropertyAt 𝕄 n) (e : β ≃ β') :
    (φ.relabel (Sum.map id e)).HasIndependencePropertyAt 𝕄 n := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i => b i ∘ e.symm, fun I => ?_⟩
  obtain ⟨a, ha⟩ := hb I
  refine ⟨a, fun i => ?_⟩
  rw [Formula.realize_relabel, ← ha i]
  refine iff_of_eq (congrArg _ ?_)
  funext x
  rcases x with x | x <;> simp

/-- In a complete theory `T`, a formula that has the independence property in some models of `T`
has it in every model of `T`. -/
theorem Theory.IsComplete.hasIndependencePropertyAt {T : L.Theory} (hT : T.IsComplete)
    {α β : Type} [Finite α] [Finite β] {ψ : L.Formula (α ⊕ β)} {k : ℕ}
    {N : Type (max u v)} [L.Structure N] [Nonempty N] [N ⊨ T]
    (hN : ψ.HasIndependencePropertyAt N k) (𝕄 : Type (max u v)) [L.Structure 𝕄] [Nonempty 𝕄]
    [𝕄 ⊨ T] : ψ.HasIndependencePropertyAt 𝕄 k := by
  rw [← ψ.realize_independenceSentence] at hN ⊢
  exact (hT.realize_sentence_iff _ 𝕄).2 ((hT.realize_sentence_iff _ N).1 hN)

/-- **The independence property is witnessed by a formula with a single variable.** Let `T` be a
complete theory. If no formula `φ(x; y)` in which `x` is a single variable has the independence
property in `T`, then no formula has it. -/
theorem Theory.isNIP_of_forall_one {T : L.Theory} (hT : T.IsComplete)
    (h1 : ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), ¬ T.HasIndependenceProperty φ) : T.IsNIP := by
  intro m n φ hφ
  obtain ⟨M, _, _, _, -⟩ := hφ 0
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ :=
    FirstOrder.Language.exists_isMonster.{u, v, max u v, 0} (L := L) M (Cardinal.aleph 1)
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have hκ : ℵ₀ < Cardinal.aleph.{max u v} 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.2 zero_lt_one
  have H : ∀ (γ : Type) [Finite γ] (δ : L.Formula (Fin 1 ⊕ γ)),
      ∃ k, ¬ δ.HasIndependencePropertyAt 𝕄 k := by
    intro γ _ δ
    by_contra hall
    push Not at hall
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin γ
    exact h1 k (δ.relabel (Sum.map id e)) fun j => ⟨𝕄, inferInstance, inferInstance, inferInstance,
      (hall j).relabel e⟩
  obtain ⟨k, hk⟩ := exists_not_hasIndependencePropertyAt h𝕄.isSaturated hκ H m (Fin n) φ
  obtain ⟨N, _, _, _, hN⟩ := hφ k
  exact hk (hT.hasIndependencePropertyAt hN 𝕄)

end FirstOrder.Language
