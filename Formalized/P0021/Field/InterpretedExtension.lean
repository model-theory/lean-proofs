module

public import Formalized.Common.DefinableOver
public import Mathlib.ModelTheory.ElementaryMaps
import Formalized.Common.ElementaryTransfer

/-!
# Extensions of interpreted structures

Let `j : R → K` be an elementary embedding of structures, and suppose that a second structure `M`,
for a language `L'` without function symbols, is interpreted in `R` with parameters: its elements
are represented by the tuples in a definable set `C`, by means of a map `p` from `C` onto `M`, and
the equality and the relations of `M` are definable relations between the representatives. The
formulas that define them define the universe, the equality and the relations of a structure `M₁` in
`K` (`P0021.exists_interpreted_extension`), and `M₁` is an elementary extension of `M`
(`P0021.SameDefinition.exists_elementaryEmbedding`).

This is the analogue of `ElementaryEmbedding.exists_definable_extension` for structures whose
elements may have several representatives. The proof is the same. By induction on formulas we show
that every formula of `L'` is expressed by a definable relation between representatives, both in `M`
and in `M₁` (`P0021.SameDefinition.exists_forall_realize_iff`). For a quantifier we use that a
condition that is definable over `R` is true for all tuples from `K` if it is true for all tuples
from `R`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Structure

universe u v u' v' w w' w''

namespace P0021

variable {L : Language.{u, v}} {R : Type w} {K : Type w''} [L.Structure R] [L.Structure K]
  (j : R ↪ₑ[L] K) {n : ℕ}

/-- A condition on tuples of points that is definable over `R` is true for all tuples if it is true
for the tuples of points that come from `R`. -/
theorem forall_points {α : Type} [Finite α] {P : (α → Fin n → K) → Prop}
    (hP : L.DefinableOver (range j) P) (h : ∀ z : α → Fin n → R, P fun i => j ∘ z i)
    (y : α → Fin n → K) : P y :=
  j.forall_of_forall_comp (P := fun y : α × Fin n → K => P fun i l => y (i, l))
    (hP.comp (g := fun (y : α × Fin n → K) i l => y (i, l)) (by fun_prop))
      (fun z => h fun i l => z (i, l)) fun q => y q.1 q.2

/-- A definable set of tuples of points of the smaller structure comes from a set that is definable
in the larger structure by the same formula. -/
theorem exists_definable_points {k : ℕ} {S : Set (Fin k × Fin n → R)}
    (hS : L.IsDefinableSetOver (univ : Set R) S) : ∃ T : Set (Fin k → Fin n → K),
      L.IsDefinableSetOver (range j) T ∧
        ∀ z : Fin k → Fin n → R, (fun i => j ∘ z i) ∈ T ↔ (fun q => z q.1 q.2) ∈ S := by
  obtain ⟨T, hT, h⟩ := j.exists_isDefinableSetOver_comp hS
  rw [image_univ] at hT
  refine ⟨{y | (fun q : Fin k × Fin n => y q.1 q.2) ∈ T}, DefinableOver.comp hT
    (g := fun (y : Fin k → Fin n → K) (q : Fin k × Fin n) => y q.1 q.2) (by fun_prop),
      fun z => h fun q => z q.1 q.2⟩

/-- Add an entry in the last place. -/
def addLast {α : Type} {m : ℕ} {X : Type*} (z : α ⊕ Fin m → X) (y : X) : α ⊕ Fin (m + 1) → X :=
  Sum.elim (z ∘ Sum.inl) (Fin.snoc (z ∘ Sum.inr) y)

theorem comp_addLast {α : Type} {m : ℕ} {X Y : Type*} (f : X → Y) (z : α ⊕ Fin m → X) (y : X) :
    (fun b => f (addLast z y b)) = addLast (fun b => f (z b)) (f y) := by
  funext b
  rcases b with a | i
  · rfl
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [addLast]

theorem forall_addLast {α : Type} {m : ℕ} {X : Type*} {P : X → Prop} {z : α ⊕ Fin m → X} {y : X}
    (hz : ∀ b, P (z b)) (hy : P y) (b : α ⊕ Fin (m + 1)) : P (addLast z y b) := by
  rcases b with a | i
  · exact hz _
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [addLast] using hy
    · simpa [addLast] using hz _

theorem addLast_inr {α : Type} {m : ℕ} {X Y : Type*} (f : X → Y) (z : α ⊕ Fin m → X) (x : X) :
    (fun i => f (addLast z x (.inr i))) =
      (Fin.snoc (fun i => f (z (.inr i))) (f x) : Fin (m + 1) → Y) := by
  funext i
  exact congrFun (comp_addLast f z x) (.inr i)

theorem sumElim_comp_apply {α β : Type} {X Y : Type*} (f : X → Y) (z : α ⊕ β → X) (b : α ⊕ β) :
    Sum.elim (fun a => f (z (.inl a))) (fun i => f (z (.inr i))) b = f (z b) := by
  rcases b with a | i <;> rfl

/-- A structure `M` for a language without function symbols whose elements are represented by points
of `R ^ n`, and a structure `M₁` whose elements are represented by points of `K ^ n`, such that the
equality and the relations of both structures are given by the same definable sets. -/
structure SameDefinition (L' : Language.{u', v'}) {M : Type w'} [L'.Structure M] {M₁ : Type w''}
    [L'.Structure M₁] (C : Set (Fin n → R)) (p : (Fin n → R) → M) (C₁ : Set (Fin n → K))
    (p₁ : (Fin n → K) → M₁) : Prop where
  surjOn : SurjOn p C univ
  surjOn₁ : SurjOn p₁ C₁ univ
  definable : L.IsDefinableSetOver (range j) C₁
  mem_iff : ∀ z, j ∘ z ∈ C₁ ↔ z ∈ C
  eq : ∃ T : Set (Fin 2 → Fin n → K), L.IsDefinableSetOver (range j) T ∧
    (∀ z : Fin 2 → Fin n → R, (∀ i, z i ∈ C) →
      ((fun i => j ∘ z i) ∈ T ↔ p (z 0) = p (z 1))) ∧
    ∀ y : Fin 2 → Fin n → K, (∀ i, y i ∈ C₁) → (y ∈ T ↔ p₁ (y 0) = p₁ (y 1))
  rel : ∀ {k : ℕ} (r : L'.Relations k), ∃ T : Set (Fin k → Fin n → K),
    L.IsDefinableSetOver (range j) T ∧
    (∀ z : Fin k → Fin n → R, (∀ i, z i ∈ C) →
      ((fun i => j ∘ z i) ∈ T ↔ RelMap r fun i => p (z i))) ∧
    ∀ y : Fin k → Fin n → K, (∀ i, y i ∈ C₁) → (y ∈ T ↔ RelMap r fun i => p₁ (y i))

variable {j} {L' : Language.{u', v'}} [L'.IsRelational] {M : Type w'} [L'.Structure M]
  {M₁ : Type w''} [L'.Structure M₁] {C : Set (Fin n → R)} {p : (Fin n → R) → M}
  {C₁ : Set (Fin n → K)} {p₁ : (Fin n → K) → M₁}

/-- Then all formulas are given by the same definable sets. -/
theorem SameDefinition.exists_forall_realize_iff (h : SameDefinition j L' C p C₁ p₁)
    {α : Type} {m : ℕ} (φ : L'.BoundedFormula α m) :
    ∃ T : Set (α ⊕ Fin m → Fin n → K), L.IsDefinableSetOver (range j) T ∧
      (∀ z : α ⊕ Fin m → Fin n → R, (∀ b, z b ∈ C) → ((fun b => j ∘ z b) ∈ T ↔
        φ.Realize (fun a => p (z (.inl a))) fun i => p (z (.inr i)))) ∧
      ∀ y : α ⊕ Fin m → Fin n → K, (∀ b, y b ∈ C₁) → (y ∈ T ↔
        φ.Realize (fun a => p₁ (y (.inl a))) fun i => p₁ (y (.inr i))) := by
  -- there are no function symbols, and all terms are variables
  have hterm {β : Type} (t : L'.Term β) : ∃ b, t = .var b := by
    cases t with
    | var b => exact ⟨b, rfl⟩
    | func f ts => exact isEmptyElim f
  induction φ with
  | falsum => exact ⟨∅, .const_prop False, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨b₁, rfl⟩ := hterm t₁
    obtain ⟨b₂, rfl⟩ := hterm t₂
    obtain ⟨T, hT, h₁, h₂⟩ := h.eq
    refine ⟨{y | ![y b₁, y b₂] ∈ T}, DefinableOver.comp hT
      (g := fun y : _ → Fin n → K => ![y b₁, y b₂]) (by fun_prop), fun z hz => ?_, fun y hy => ?_⟩
    · have h₃ := h₁ ![z b₁, z b₂] (by simp [Fin.forall_fin_two, hz])
      have h₄ : (fun i => j ∘ (![z b₁, z b₂] : Fin 2 → Fin n → R) i) = ![j ∘ z b₁, j ∘ z b₂] :=
        funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      rw [h₄] at h₃
      refine h₃.trans ?_
      change _ ↔ Sum.elim _ _ b₁ = Sum.elim _ _ b₂
      rw [sumElim_comp_apply p, sumElim_comp_apply p]
      rfl
    · refine (h₂ ![y b₁, y b₂] (by simp [Fin.forall_fin_two, hy])).trans ?_
      change _ ↔ Sum.elim _ _ b₁ = Sum.elim _ _ b₂
      rw [sumElim_comp_apply p₁, sumElim_comp_apply p₁]
      rfl
  | @rel m k r ts =>
    choose b hb using fun i => hterm (ts i)
    obtain rfl : ts = fun i => .var (b i) := funext hb
    obtain ⟨T, hT, h₁, h₂⟩ := h.rel r
    refine ⟨{y | (fun i => y (b i)) ∈ T}, DefinableOver.comp hT
      (g := fun (y : _ → Fin n → K) i => y (b i)) (by fun_prop), fun z hz => ?_, fun y hy => ?_⟩
    · refine (h₁ (fun i => z (b i)) fun i => hz _).trans ?_
      change _ ↔ RelMap r fun i => Sum.elim _ _ (b i)
      simp only [sumElim_comp_apply p]
    · refine (h₂ (fun i => y (b i)) fun i => hy _).trans ?_
      change _ ↔ RelMap r fun i => Sum.elim _ _ (b i)
      simp only [sumElim_comp_apply p₁]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨T₁, hT₁, h₁, h₁'⟩ := ih₁
    obtain ⟨T₂, hT₂, h₂, h₂'⟩ := ih₂
    exact ⟨{z | z ∈ T₁ → z ∈ T₂}, DefinableOver.imp hT₁ hT₂,
      fun z hz => imp_congr (h₁ z hz) (h₂ z hz), fun y hy => imp_congr (h₁' y hy) (h₂' y hy)⟩
  | @all m φ ih =>
    obtain ⟨T, hT, h₁, h₂⟩ := ih
    have hadd : L.DefinableOver (range j) fun q : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
        addLast q.1 q.2 := by
      refine .pi (Sum.rec (fun a => ?_) (Fin.lastCases ?_ fun i => ?_))
      · have : L.DefinableOver (range j) fun q : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
          q.1 (Sum.inl a) := by fun_prop
        exact this
      · simpa [addLast] using DefinableOver.snd
      · have : L.DefinableOver (range j) fun q : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
          q.1 (Sum.inr i) := by fun_prop
        simpa [addLast] using this
    have hT₁ : L.DefinableOver (range j) fun q : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
        q.2 ∈ C₁ → addLast q.1 q.2 ∈ T :=
      (DefinableOver.comp h.definable .snd).imp (DefinableOver.comp hT hadd)
    refine ⟨{y | ∀ x : Fin n → K, x ∈ C₁ → addLast y x ∈ T}, hT₁.forall_tuple, fun z hz => ?_,
      fun y hy => ?_⟩
    · -- it is enough to consider the points that come from `R`
      rw [BoundedFormula.realize_all]
      constructor
      · intro H u
        obtain ⟨x, hx, rfl⟩ := h.surjOn (mem_univ u)
        have h₃ := (h₁ (addLast z x) (forall_addLast (P := (· ∈ C)) hz hx)).1 (by
          rw [comp_addLast fun x => j ∘ x]
          exact H _ ((h.mem_iff x).2 hx))
        rw [addLast_inr p] at h₃
        exact h₃
      · intro H
        have hz' : ∀ b i, (j ∘ z b) i ∈ L.dcl K (range j) := fun b i =>
          (L.dcl K).le_closure _ (mem_range_self _)
        have hP : L.DefinableOver (range j) fun x : Fin n → K => x ∈ C₁ →
            addLast (fun b => j ∘ z b) x ∈ T :=
          hT₁.comp (g := fun x => (fun b => j ∘ z b, x))
            (.prodMk (.pi fun b => .const_tuple (hz' b)) .id)
        refine j.forall_of_forall_comp hP fun x hx => ?_
        have hx' := (h.mem_iff x).1 hx
        rw [← comp_addLast fun x => j ∘ x]
        refine (h₁ (addLast z x) (forall_addLast (P := (· ∈ C)) hz hx')).2 ?_
        rw [addLast_inr p]
        exact H (p x)
    · rw [BoundedFormula.realize_all]
      constructor
      · intro H u
        obtain ⟨x, hx, rfl⟩ := h.surjOn₁ (mem_univ u)
        have h₃ := (h₂ (addLast y x) (forall_addLast (P := (· ∈ C₁)) hy hx)).1 (H x hx)
        rw [addLast_inr p₁] at h₃
        exact h₃
      · intro H x hx
        refine (h₂ (addLast y x) (forall_addLast (P := (· ∈ C₁)) hy hx)).2 ?_
        rw [addLast_inr p₁]
        exact H (p₁ x)

/-- So the smaller structure is an elementary substructure of the larger one. -/
theorem SameDefinition.exists_elementaryEmbedding (h : SameDefinition j L' C p C₁ p₁) :
    ∃ jM : M ↪ₑ[L'] M₁, ∀ z ∈ C, p₁ (j ∘ z) = jM (p z) := by
  choose ρ hρ hρ' using fun m : M => h.surjOn (mem_univ m)
  refine ⟨⟨fun m => p₁ (j ∘ ρ m), fun k φ x => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨T, -, h₁, h₂⟩ := h.exists_forall_realize_iff φ
    have h₃ := h₁ (Sum.elim (fun i => ρ (x i)) fun i => i.elim0)
      (Sum.rec (fun i => hρ _) fun i => i.elim0)
    have h₄ := h₂ (Sum.elim (fun i => j ∘ ρ (x i)) fun i => i.elim0)
      (Sum.rec (fun i => (h.mem_iff _).2 (hρ _)) fun i => i.elim0)
    have h₅ : (fun b => j ∘ (Sum.elim (fun i => ρ (x i)) fun i : Fin 0 => i.elim0 :
        Fin k ⊕ Fin 0 → Fin n → R) b) = Sum.elim (fun i => j ∘ ρ (x i)) fun i => i.elim0 := by
      funext b
      rcases b with i | i
      · rfl
      · exact i.elim0
    rw [h₅, h₄] at h₃
    have h₆ : (fun i => p (ρ (x i))) = x := funext fun i => hρ' _
    have h₇ : (fun i : Fin 0 => p₁ (Sum.elim (fun i => j ∘ ρ (x i)) (fun i => i.elim0)
        (Sum.inr i : Fin k ⊕ Fin 0))) = default := Subsingleton.elim _ _
    have h₈ : (fun i : Fin 0 => p (Sum.elim (fun i => ρ (x i)) (fun i => i.elim0)
        (Sum.inr i : Fin k ⊕ Fin 0))) = default := Subsingleton.elim _ _
    rw [h₇, h₈] at h₃
    exact h₃.trans (iff_of_eq (congrArg (fun v => BoundedFormula.Realize φ v default) h₆))
  · obtain ⟨T, -, h₁, h₂⟩ := h.eq
    have h₃ := h₁ ![z, ρ (p z)] (Fin.forall_fin_two.2 ⟨hz, hρ _⟩)
    have h₄ := h₂ ![j ∘ z, j ∘ ρ (p z)]
      (Fin.forall_fin_two.2 ⟨(h.mem_iff _).2 hz, (h.mem_iff _).2 (hρ _)⟩)
    have h₅ : (fun i => j ∘ (![z, ρ (p z)] : Fin 2 → Fin n → R) i) = ![j ∘ z, j ∘ ρ (p z)] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [h₅] at h₃
    exact h₄.1 (h₃.2 (hρ' _).symm)

/-- And the relations of the larger structure that are definable without parameters are definable
over the image of `R`. -/
theorem SameDefinition.isDefinableSetOver (h : SameDefinition j L' C p C₁ p₁) {k : ℕ}
    {S : Set (Fin k → M₁)} (hS : L'.IsDefinableSetOver (∅ : Set M₁) S) :
    L.IsDefinableSetOver (range j) {z : Fin k × Fin n → K |
      (∀ i, (fun l => z (i, l)) ∈ C₁) ∧ (fun i => p₁ fun l => z (i, l)) ∈ S} := by
  obtain ⟨φ, rfl⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1 hS)
  obtain ⟨T, hT, -, h₂⟩ := h.exists_forall_realize_iff φ
  have h₃ : L.DefinableOver (range j) fun z : Fin k × Fin n → K =>
      (∀ i, (fun l => z (i, l)) ∈ C₁) ∧
        (Sum.elim (fun i l => z (i, l)) (fun i => i.elim0) : Fin k ⊕ Fin 0 → Fin n → K) ∈ T := by
    refine .and (.forall_finite fun i => DefinableOver.comp h.definable
      (g := fun (z : Fin k × Fin n → K) l => z (i, l)) (by fun_prop)) (DefinableOver.comp hT
        (g := fun z : Fin k × Fin n → K => (Sum.elim (fun i l => z (i, l)) (fun i => i.elim0) :
          Fin k ⊕ Fin 0 → Fin n → K)) (.sumElim (by fun_prop) (.pi fun i => i.elim0)))
  refine (congrArg _ (funext fun z => propext (and_congr_right fun hz => ?_))).mp h₃
  refine (h₂ _ (Sum.rec hz fun i => i.elim0)).trans ?_
  exact iff_of_eq (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _))

/-- **Extensions of interpreted structures.** Let `j : R → K` be an elementary embedding, and let
`M` be a structure for a language without function symbols that is interpreted in `R` with
parameters, by means of the map `p` from the set `C` of tuples onto `M`. Then the same formulas
interpret a structure `M₁` in `K`, and `M₁` is an elementary extension of `M`. -/
theorem exists_interpreted_extension (j : R ↪ₑ[L] K) [Nonempty M] (hp : SurjOn p C univ)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
      L.IsDefinableSetOver (univ : Set R) {z : Fin k × Fin n → R |
        (∀ i, (fun l => z (i, l)) ∈ C) ∧ (fun i => p fun l => z (i, l)) ∈ S}) :
    ∃ (M₁ : Type w'') (_ : L'.Structure M₁) (C₁ : Set (Fin n → K)) (p₁ : (Fin n → K) → M₁),
      SameDefinition j L' C p C₁ p₁ := by
  classical
  -- the sets that define the universe, the equality and the relations
  obtain ⟨TC, hTC, hTCz⟩ := exists_definable_points j (hdef 1 univ (.const_prop True))
  obtain ⟨TE, hTE, hTEz⟩ := exists_definable_points j (hdef 2 {v | v 0 = v 1} (by
    change L'.DefinableOver (∅ : Set M) fun v : Fin 2 → M => v 0 = v 1
    fun_prop))
  have hrel (k : ℕ) (r : L'.Relations k) : L'.IsDefinableSetOver (∅ : Set M) {v | RelMap r v} :=
    isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨r.formula fun i => .var i, by
      ext v
      exact (Formula.realize_rel (R := r) (ts := fun i => .var i)).symm⟩)
  choose T hT hTz using fun k r => exists_definable_points j (hdef k _ (hrel k r))
  let C₁ : Set (Fin n → K) := {y | (fun _ => y) ∈ TC}
  have hC₁ : L.IsDefinableSetOver (range j) C₁ :=
    DefinableOver.comp hTC (g := fun (y : Fin n → K) _ => y) (by fun_prop)
  have hC₁z (z : Fin n → R) : j ∘ z ∈ C₁ ↔ z ∈ C :=
    (hTCz fun _ => z).trans ⟨fun h => h.1 0, fun h => ⟨fun _ => h, mem_univ _⟩⟩
  let E (x y : Fin n → K) : Prop := ![x, y] ∈ TE
  have hE : L.DefinableOver (range j) fun q : (Fin n → K) × (Fin n → K) => E q.1 q.2 :=
    DefinableOver.comp hTE (g := fun q : (Fin n → K) × (Fin n → K) => ![q.1, q.2]) (by fun_prop)
  have hEz (z z' : Fin n → R) : E (j ∘ z) (j ∘ z') ↔ (z ∈ C ∧ z' ∈ C) ∧ p z = p z' := by
    have h := hTEz ![z, z']
    have h₁ : (fun i => j ∘ (![z, z'] : Fin 2 → Fin n → R) i) = ![j ∘ z, j ∘ z'] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [h₁] at h
    exact h.trans (and_congr_left fun _ => Fin.forall_fin_two)
  -- the relation `E` is an equivalence relation, and the other relations are compatible with it
  have hrefl (y : Fin n → K) (hy : y ∈ C₁) : E y y :=
    forall_points j (α := Fin 1) (P := fun w => w 0 ∈ C₁ → E (w 0) (w 0))
      (.imp (DefinableOver.comp hC₁ (g := fun w : Fin 1 → Fin n → K => w 0) (by fun_prop))
        (hE.comp (g := fun w : Fin 1 → Fin n → K => (w 0, w 0)) (by fun_prop)))
        (fun z hz => (hEz _ _).2 ⟨⟨(hC₁z _).1 hz, (hC₁z _).1 hz⟩, rfl⟩) (fun _ => y) hy
  have hsymm (x y : Fin n → K) (h : E x y) : E y x :=
    forall_points j (α := Fin 2) (P := fun w => E (w 0) (w 1) → E (w 1) (w 0))
      (.imp (hE.comp (g := fun w : Fin 2 → Fin n → K => (w 0, w 1)) (by fun_prop))
        (hE.comp (g := fun w : Fin 2 → Fin n → K => (w 1, w 0)) (by fun_prop)))
        (fun z hz => by
          obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (hEz _ _).1 hz
          exact (hEz _ _).2 ⟨⟨h₂, h₁⟩, h₃.symm⟩) ![x, y] h
  have htrans (x y y' : Fin n → K) (h : E x y) (h' : E y y') : E x y' :=
    forall_points j (α := Fin 3) (P := fun w => E (w 0) (w 1) → E (w 1) (w 2) → E (w 0) (w 2))
      (.imp (hE.comp (g := fun w : Fin 3 → Fin n → K => (w 0, w 1)) (by fun_prop))
        (.imp (hE.comp (g := fun w : Fin 3 → Fin n → K => (w 1, w 2)) (by fun_prop))
          (hE.comp (g := fun w : Fin 3 → Fin n → K => (w 0, w 2)) (by fun_prop))))
        (fun z hz hz' => by
          obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (hEz _ _).1 hz
          obtain ⟨⟨h₄, h₅⟩, h₆⟩ := (hEz _ _).1 hz'
          exact (hEz _ _).2 ⟨⟨h₁, h₅⟩, h₃.trans h₆⟩) ![x, y, y'] h h'
  have hcongr {k : ℕ} (r : L'.Relations k) (x y : Fin k → Fin n → K) (h : ∀ i, E (x i) (y i)) :
      x ∈ T k r ↔ y ∈ T k r := by
    refine forall_points j (α := Fin k ⊕ Fin k) (P := fun w => (∀ i, E (w (.inl i)) (w (.inr i))) →
      ((fun i => w (.inl i)) ∈ T k r ↔ (fun i => w (.inr i)) ∈ T k r)) ?_ (fun z hz => ?_)
        (Sum.elim x y) h
    · refine .imp (.forall_finite fun i => hE.comp
        (g := fun w : Fin k ⊕ Fin k → Fin n → K => (w (.inl i), w (.inr i))) (by fun_prop))
          (.iff ?_ ?_)
      · exact DefinableOver.comp (hT k r)
          (g := fun (w : Fin k ⊕ Fin k → Fin n → K) i => w (.inl i)) (by fun_prop)
      · exact DefinableOver.comp (hT k r)
          (g := fun (w : Fin k ⊕ Fin k → Fin n → K) i => w (.inr i)) (by fun_prop)
    · have h₁ := fun i => (hEz _ _).1 (hz i)
      refine (hTz k r fun i => z (.inl i)).trans (Iff.trans ?_ (hTz k r fun i => z (.inr i)).symm)
      have h₂ : (fun i => p (z (.inl i))) = fun i => p (z (.inr i)) := funext fun i => (h₁ i).2
      change (∀ i, _) ∧ RelMap r (fun i => p (z (.inl i))) ↔
        (∀ i, _) ∧ RelMap r fun i => p (z (.inr i))
      rw [h₂]
      exact and_congr_left fun _ => ⟨fun _ i => (h₁ i).1.2, fun _ i => (h₁ i).1.1⟩
  -- the structure
  let s : Setoid C₁ := ⟨fun x y => E x y, fun x => hrefl _ x.2, hsymm _ _, htrans _ _ _⟩
  let : L'.Structure (Quotient s) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {k} r x => (fun i => ((x i).out : Fin n → K)) ∈ T k r }
  obtain ⟨z₀, hz₀, -⟩ := hp (mem_univ (Classical.arbitrary M))
  let p₁ (y : Fin n → K) : Quotient s :=
    if h : y ∈ C₁ then ⟦⟨y, h⟩⟧ else ⟦⟨j ∘ z₀, (hC₁z z₀).2 hz₀⟩⟧
  have hp₁ {y : Fin n → K} (hy : y ∈ C₁) : p₁ y = ⟦⟨y, hy⟩⟧ := by simp [p₁, hy]
  refine ⟨Quotient s, inferInstance, C₁, p₁, hp, fun q _ => ?_, hC₁, hC₁z, ⟨TE, hTE, fun z hz => ?_,
    fun y hy => ?_⟩, fun {k} r => ⟨T k r, hT k r, fun z hz => ?_, fun y hy => ?_⟩⟩
  · induction q using Quotient.inductionOn with
    | h y => exact ⟨y, y.2, hp₁ y.2⟩
  · exact (hTEz z).trans ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  · rw [hp₁ (hy 0), hp₁ (hy 1), Quotient.eq]
    have h₁ : y = ![y 0, y 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    exact iff_of_eq (congrArg (· ∈ TE) h₁)
  · exact (hTz k r z).trans ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  · refine hcongr r y _ fun i => ?_
    change E (y i) ((p₁ (y i)).out : Fin n → K)
    rw [hp₁ (hy i)]
    exact hsymm _ _ (Quotient.mk_out (⟨y i, hy i⟩ : C₁))

end P0021
