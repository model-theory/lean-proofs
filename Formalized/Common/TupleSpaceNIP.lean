module

public import Formalized.Common.TupleSpace
public import Formalized.Common.IndependenceProperty
import Formalized.Common.IndependenceSentence
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# NIP theories and finite alternation in the calculus of definable maps

Let `U` be a model of an NIP theory. The points of the spaces `X` and `Y` can be written as tuples
of elements of `U`, in a way that is definable over a set `A` (`FirstOrder.Language.TupleSpace`).

* `Theory.IsNIP.exists_not_shattered`: if the relation `R ⊆ Y × X` is definable over `A`, then there
  is a number `d` such that the sets `{x | (y, x) ∈ R}` do not shatter any `d` points.
* `Alternates B x`: in the finite sequence `x` the property of belonging to the set `B` changes at
  every step.
* `IsIndiscernibleOver L A a`: the sequence `a` of points is indiscernible over `A`.
* `IsIndiscernibleOver.exists_forall_not_alternates`: if the sequence `a` is indiscernible over `A`,
  then there is a number `n` such that for no `y` the property `(y, a i) ∈ R` changes at every step
  in the sequence `a 0, …, a (n - 1)`.
-/

@[expose] public section

open Set

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {U : Type w} [L.Structure U] {A : Set U}
  {X Y : Type*} [PlotSpace L U X] [PlotSpace L U Y]

/-- In every model of an NIP theory, for every formula `φ(x; y)` there is a number `d` such that the
formula does not have the independence property for `d` tuples. -/
theorem Theory.IsNIP.exists_not_hasIndependencePropertyAt (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    {α β : Type} [Finite α] [Finite β] (φ : L.Formula (α ⊕ β)) :
    ∃ d, ¬ φ.HasIndependencePropertyAt U d := by
  by_contra! h
  let e := Finite.equivFin α
  let e' := Finite.equivFin β
  refine hT _ _ (φ.relabel (Sum.map e e')) fun d => ?_
  let ψ : L.Formula (Fin (Nat.card α) ⊕ Fin (Nat.card β)) := φ.relabel (Sum.map e e')
  have h₁ : U ⊨ ψ.independenceSentence d := by
    rw [Formula.realize_independenceSentence]
    obtain ⟨b, hb⟩ := h d
    refine ⟨fun i => b i ∘ e'.symm, fun I => ?_⟩
    obtain ⟨a, ha⟩ := hb I
    refine ⟨a ∘ e.symm, fun i => ?_⟩
    rw [← ha i, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc,
      Function.comp_assoc, _root_.Equiv.symm_comp_self, _root_.Equiv.symm_comp_self,
      Function.comp_id, Function.comp_id]
  have h₂ : U ⊨ T ∪ {ψ.independenceSentence d} := by
    rw [Theory.model_union_iff]
    exact ⟨inferInstance, by simpa [Theory.model_singleton_iff] using h₁⟩
  obtain ⟨N⟩ := Theory.Model.isSatisfiable (T := T ∪ {ψ.independenceSentence d}) U
  have h₃ : N ⊨ T ∪ {ψ.independenceSentence d} := inferInstance
  rw [Theory.model_union_iff] at h₃
  refine ⟨N, inferInstance, inferInstance, h₃.1, ?_⟩
  rw [← Formula.realize_independenceSentence]
  exact Theory.model_singleton_iff.1 h₃.2

/-- **NIP for definable relations.** Let `R ⊆ Y × X` be definable over `A`. Then there is a number
`d` such that no `d` points of `X` are shattered by the sets `{x | (y, x) ∈ R}`. -/
theorem Theory.IsNIP.exists_not_shattered (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    [hX : TupleSpace L A X] [hY : TupleSpace L A Y] {R : Set (Y × X)}
    (hR : L.IsDefinableSetOver A R) :
    ∃ d : ℕ, ¬ ∃ x : Fin d → X, ∀ I : Set (Fin d), ∃ y, ∀ t, (y, x t) ∈ R ↔ t ∈ I := by
  obtain ⟨ι, hι, π, hπ, hπd⟩ := hX.exists_cover
  obtain ⟨ι', hι', π', hπ', hπd'⟩ := hY.exists_cover
  have h₁ : L.IsDefinableSetOver A
      {w : ι' ⊕ ι → U | (π' fun i => w (.inl i), π fun i => w (.inr i)) ∈ R} :=
    hR.preimage (by fun_prop)
  obtain ⟨s, c, F, -, hF, hFc⟩ := h₁.exists_family
  have h₂ : L.DefinableOver (∅ : Set U) fun w : ι' ⊕ (Fin s ⊕ ι) → U =>
      (Sum.elim (fun i => w (.inl i)) fun i => w (.inr (.inr i)) : ι' ⊕ ι → U) ∈
        F fun i => w (.inr (.inl i)) := by fun_prop
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 (definableOver_iff_definable.1 h₂)
  obtain ⟨d, hd⟩ := hT.exists_not_hasIndependencePropertyAt (U := U) φ
  refine ⟨d, fun ⟨x, hx⟩ => hd ?_⟩
  choose a ha using fun t => hπ (x t)
  refine ⟨fun t => Sum.elim c (a t), fun I => ?_⟩
  obtain ⟨y, hy⟩ := hx I
  obtain ⟨b, rfl⟩ := hπ' y
  refine ⟨b, fun t => ?_⟩
  rw [← hy t, ← ha t]
  have h₃ := Set.ext_iff.1 hφ (Sum.elim b (Sum.elim c (a t)))
  simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at h₃
  rw [← h₃, show (fun i => c i) = c from rfl, hFc]
  simp

/-! ### Alternation -/

/-- In the finite sequence `x` the property of belonging to the set `B` **changes at every
step**. -/
def Alternates {X : Type*} (B : Set X) {n : ℕ} (x : Fin n → X) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n), x ⟨i, by omega⟩ ∈ B ↔ x ⟨i + 1, h⟩ ∉ B

theorem Alternates.congr {X : Type*} {B B' : Set X} {n : ℕ} {x : Fin n → X} (h : Alternates B x)
    (hB : ∀ i, x i ∈ B ↔ x i ∈ B') : Alternates B' x := fun i hi => by
  rw [← hB, ← hB]
  exact h i hi

theorem Alternates.compl {X : Type*} {B : Set X} {n : ℕ} {x : Fin n → X} (h : Alternates B x) :
    Alternates Bᶜ x := fun i hi => by
  have := h i hi
  simp only [mem_compl_iff]
  tauto

/-- If a sequence changes at every step, then this stays true if an entry is added that is not on
the side of the last one. -/
theorem Alternates.snoc {X : Type*} {B : Set X} {k : ℕ} {z : Fin (k + 1) → X}
    (hz : Alternates B z) {y : X}
    (h : z (Fin.last k) ∈ B ↔ y ∉ B) : Alternates B (Fin.snoc z y : Fin (k + 1 + 1) → X) := by
  intro i hi
  have h₁ (j : ℕ) (hj : j < k + 1) :
      (Fin.snoc z y : Fin (k + 1 + 1) → X) ⟨j, by omega⟩ = z ⟨j, hj⟩ :=
    Fin.snoc_castSucc (α := fun _ => X) y z ⟨j, hj⟩
  rw [h₁ i (by omega)]
  by_cases hik : i = k
  · subst hik
    have h₂ : (Fin.snoc z y : Fin (i + 1 + 1) → X) ⟨i + 1, hi⟩ = y :=
      Fin.snoc_last (α := fun _ => X) y z
    rw [h₂]
    exact h
  · rw [h₁ (i + 1) (by omega)]
    exact hz i (by omega)

/-- The set of the sequences that alternate for some member of a definable family is definable. -/
theorem DefinableOver.alternates [TupleSpace L A Y] {R : Set (Y × X)}
    (hR : L.IsDefinableSetOver A R) (n : ℕ) :
    L.DefinableOver A fun p : Y × (Fin n → X) => Alternates {x | (p.1, x) ∈ R} p.2 := by
  have h (i : ℕ) (hi : i < n) :
      L.DefinableOver A fun p : Y × (Fin n → X) => (p.1, p.2 ⟨i, hi⟩) ∈ R :=
    hR.preimage (by fun_prop)
  have h' (i : Fin n) : L.DefinableOver A fun p : Y × (Fin n → X) =>
      ∀ hi : (i : ℕ) + 1 < n, ((p.1, p.2 i) ∈ R ↔ ¬ (p.1, p.2 ⟨i + 1, hi⟩) ∈ R) := by
    by_cases hi : (i : ℕ) + 1 < n
    · simpa only [hi, forall_true_left] using (h i i.2).iff (h (i + 1) hi).not
    · simpa only [hi, IsEmpty.forall_iff] using .const_prop True
  refine (congrArg (L.DefinableOver A) (funext fun p => propext ?_)).mp (forall_finite h')
  exact ⟨fun h i hi => h ⟨i, by omega⟩ hi, fun h i => h i⟩

variable (L A) in
/-- The sequence `a` of points is **indiscernible over `A`**: for every `n`, all tuples
`(a (f 0), …, a (f (n - 1)))` with `f 0 < … < f (n - 1)` have the same type over `A`. -/
def IsIndiscernibleOver (a : ℕ → X) : Prop :=
  ∀ (n : ℕ) (f : Fin n → ℕ), StrictMono f →
    L.SameTypePt A (fun i : Fin n => a i) fun i => a (f i)

/-- **Finite alternation.** Let the sequence `a` be indiscernible over `A`, and let the relation `R`
be definable over `A`. Then for some `n` there is no `y` such that the property `(y, a i) ∈ R`
changes at every step in the sequence `a 0, …, a (n - 1)`. -/
theorem IsIndiscernibleOver.exists_forall_not_alternates (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    [TupleSpace L A X] [TupleSpace L A Y] {a : ℕ → X} (ha : L.IsIndiscernibleOver A a)
    {R : Set (Y × X)} (hR : L.IsDefinableSetOver A R) :
    ∃ n, ∀ y, ¬ Alternates {x | (y, x) ∈ R} fun i : Fin n => a i := by
  classical
  obtain ⟨d, hd⟩ := hT.exists_not_shattered hR
  refine ⟨2 * d, fun y hy => hd ⟨fun i => a i, fun I => ?_⟩⟩
  -- in each of the pairs `{2t, 2t + 1}` there is an index with the right truth value
  have h₁ (t : Fin d) : ∃ j : ℕ, (j = 2 * t ∨ j = 2 * t + 1) ∧ ((y, a j) ∈ R ↔ t ∈ I) := by
    have h₂ := hy (2 * t) (by omega)
    simp only [mem_ofPred_eq] at h₂
    by_cases ht : t ∈ I <;> by_cases h : (y, a (2 * t)) ∈ R
    · exact ⟨_, .inl rfl, by simp [h, ht]⟩
    · exact ⟨_, .inr rfl, by simpa [ht] using not_not.1 (mt h₂.2 h)⟩
    · exact ⟨_, .inr rfl, by simpa [ht] using h₂.1 h⟩
    · exact ⟨_, .inl rfl, by simp [h, ht]⟩
  choose j hj hj' using h₁
  have hmono : StrictMono j := fun s t hst => by
    have : (s : ℕ) < t := hst
    rcases hj s with h | h <;> rcases hj t with h' | h' <;> omega
  have hdef : L.IsDefinableSetOver A {x : Fin d → X | ∃ y, ∀ t, (y, x t) ∈ R ↔ t ∈ I} := by
    refine DefinableOver.exists_point (.forall_finite fun t => .iff ?_ (.const_prop _))
    exact hR.preimage (f := fun p : (Fin d → X) × Y => (p.2, p.1 t)) (by fun_prop)
  exact (ha d j hmono _ hdef).2 ⟨y, hj'⟩

end FirstOrder.Language
