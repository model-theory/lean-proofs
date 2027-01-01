module

public import Formalized.Common.DefinableOver
public import Mathlib.ModelTheory.ElementaryMaps
import Formalized.Common.ElementaryTransfer

/-!
# Extensions of definable structures

Let `j : R → K` be an elementary embedding of structures. Suppose that a second structure `M`, for a
language `L'` without function symbols, is definable in `R` without parameters: its elements are
represented by tuples from `R`, by means of an injective map `inc₀`, and the images of the definable
relations of `M` are definable in `R`. The formulas that define `M` in `R` define a structure `M₁`
in `K`. We prove that `M₁` is an elementary extension of `M`
(`ElementaryEmbedding.exists_definable_extension`).

The proof is by induction on formulas: for every formula `φ` of `L'` there is a formula of `L` that
expresses `φ` both in `M` and in `M₁`, in terms of the representing tuples. For a quantifier we use
that a nonempty set of tuples from `K` that is definable over `R` has a point in `R`.
-/

@[expose] public section

open Set

universe u v u' v' w w' w''

namespace FirstOrder.Language.ElementaryEmbedding

open Structure

variable {L : Language.{u, v}} {R : Type w} {K : Type w''} [L.Structure R] [L.Structure K]
  (j : R ↪ₑ[L] K) {L' : Language.{u', v'}} [L'.IsRelational] {M : Type w'} [L'.Structure M] {n : ℕ}

/-- Add an entry in the last place. -/
private def addLast {α : Type} {m : ℕ} {X : Type*} (z : α ⊕ Fin m → X) (y : X) :
    α ⊕ Fin (m + 1) → X :=
  Sum.elim (z ∘ Sum.inl) (Fin.snoc (z ∘ Sum.inr) y)

private theorem comp_addLast {α : Type} {m : ℕ} {X Y : Type*} (f : X → Y) (z : α ⊕ Fin m → X)
    (y : X) : (fun b => f (addLast z y b)) = addLast (fun b => f (z b)) (f y) := by
  funext b
  rcases b with a | i
  · rfl
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [addLast]

/-- Let `T₀` be a set of tuples from `K`, and suppose that `T₀` is a structure for `L'`. The formula
`φ` of `L'` is *expressed* by a set `T` of tuples from `K` that is definable without parameters, if
`T` consists of the tuples for which `φ` is true, both for the elements of `M`, which are
represented by the map `inc₀`, and for the elements of `T₀`. We prove that every formula has this
property if this is true for the relation symbols. -/
private theorem exists_forall_realize_iff {inc₀ : M → Fin n → R} (h₀ : Function.Injective inc₀)
    {T₀ : Set (Fin n → K)} [L'.Structure T₀] (hT₀ : L.IsDefinableSetOver (∅ : Set K) T₀)
    (hT₀' : ∀ y : Fin n → R, j ∘ y ∈ T₀ ↔ y ∈ Set.range inc₀)
    (hrel : ∀ {k : ℕ} (r : L'.Relations k), ∃ T : Set (Fin k → Fin n → K),
      L.IsDefinableSetOver (∅ : Set K) T ∧ (∀ v, (fun i => j ∘ inc₀ (v i)) ∈ T ↔ RelMap r v) ∧
        ∀ x : Fin k → T₀, (fun i => (x i).1) ∈ T ↔ RelMap r x)
    {α : Type} {m : ℕ} (φ : L'.BoundedFormula α m) :
    ∃ T : Set (α ⊕ Fin m → Fin n → K), L.IsDefinableSetOver (∅ : Set K) T ∧
      (∀ v : α ⊕ Fin m → M, (fun b => j ∘ inc₀ (v b)) ∈ T ↔
        φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr)) ∧
      ∀ x : α ⊕ Fin m → T₀, (fun b => (x b).1) ∈ T ↔ φ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  -- there are no function symbols, and all terms are variables
  have hterm {β : Type} (t : L'.Term β) : ∃ b, t = .var b := by
    cases t with
    | var b => exact ⟨b, rfl⟩
    | func f ts => exact isEmptyElim f
  induction φ with
  | falsum => exact ⟨∅, .const_prop False, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨b₁, rfl⟩ := hterm t₁
    obtain ⟨b₂, rfl⟩ := hterm t₂
    refine ⟨{z | z b₁ = z b₂}, ?_, fun v => ?_, fun x => ?_⟩
    · change L.DefinableOver (∅ : Set K) fun z : _ → Fin n → K => z b₁ = z b₂
      fun_prop
    · refine (j.injective.comp_left.eq_iff.trans h₀.eq_iff).trans ?_
      change _ ↔ Sum.elim _ _ b₁ = Sum.elim _ _ b₂
      rw [Sum.elim_comp_inl_inr]
    · refine Subtype.ext_iff.symm.trans ?_
      change _ ↔ Sum.elim _ _ b₁ = Sum.elim _ _ b₂
      rw [Sum.elim_comp_inl_inr]
  | @rel m k r ts =>
    choose b hb using fun i => hterm (ts i)
    obtain rfl : ts = fun i => .var (b i) := funext hb
    obtain ⟨T, hT, h, h'⟩ := hrel r
    refine ⟨{z | (fun i => z (b i)) ∈ T}, ?_, fun v => ?_, fun x => ?_⟩
    · exact DefinableOver.comp hT (g := fun (z : _ → Fin n → K) i => z (b i)) (by fun_prop)
    · refine (h fun i => v (b i)).trans ?_
      change _ ↔ RelMap r fun i => Sum.elim _ _ (b i)
      rw [Sum.elim_comp_inl_inr]
    · refine (h' fun i => x (b i)).trans ?_
      change _ ↔ RelMap r fun i => Sum.elim _ _ (b i)
      rw [Sum.elim_comp_inl_inr]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨T₁, hT₁, h₁, h₁'⟩ := ih₁
    obtain ⟨T₂, hT₂, h₂, h₂'⟩ := ih₂
    exact ⟨{z | z ∈ T₁ → z ∈ T₂}, DefinableOver.imp hT₁ hT₂,
      fun v => imp_congr (h₁ v) (h₂ v), fun x => imp_congr (h₁' x) (h₂' x)⟩
  | @all m φ ih =>
    obtain ⟨T, hT, h, h'⟩ := ih
    have hadd : L.DefinableOver (∅ : Set K) fun p : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
        addLast p.1 p.2 := by
      refine .pi (Sum.rec (fun a => ?_) (Fin.lastCases ?_ fun i => ?_))
      · have : L.DefinableOver (∅ : Set K) fun p : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
          p.1 (Sum.inl a) := by fun_prop
        exact this
      · simpa [addLast] using DefinableOver.snd
      · have : L.DefinableOver (∅ : Set K) fun p : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
          p.1 (Sum.inr i) := by fun_prop
        simpa [addLast] using this
    have hT₁ : L.DefinableOver (∅ : Set K) fun p : (α ⊕ Fin m → Fin n → K) × (Fin n → K) =>
        p.2 ∈ T₀ → addLast p.1 p.2 ∈ T :=
      (DefinableOver.comp hT₀ .snd).imp (DefinableOver.comp hT hadd)
    refine ⟨{z | ∀ y : Fin n → K, y ∈ T₀ → addLast z y ∈ T}, hT₁.forall_tuple, fun v => ?_,
      fun x => ?_⟩
    · -- it is enough to consider the points in `R`
      rw [BoundedFormula.realize_all]
      constructor
      · intro H u
        refine (h (addLast v u)).1 ?_
        rw [comp_addLast fun u => j ∘ inc₀ u]
        exact H _ ((hT₀' _).2 (mem_range_self u))
      · intro H
        have hz : ∀ b i, (j ∘ inc₀ (v b)) i ∈ L.dcl K (Set.range j) := fun b i =>
          (L.dcl K).le_closure _ (mem_range_self _)
        have hP : L.DefinableOver (Set.range j) fun y : Fin n → K => y ∈ T₀ →
            addLast (fun b => j ∘ inc₀ (v b)) y ∈ T :=
          (hT₁.mono (empty_subset _)).comp (g := fun y => (fun b => j ∘ inc₀ (v b), y))
            (.prodMk (.pi fun b => .const_tuple (hz b)) .id)
        refine j.forall_of_forall_comp hP fun y hy => ?_
        obtain ⟨u, rfl⟩ := (hT₀' y).1 hy
        rw [← comp_addLast fun u => j ∘ inc₀ u]
        exact (h (addLast v u)).2 (H u)
    · rw [BoundedFormula.realize_all]
      constructor
      · intro H y
        refine (h' (addLast x y)).1 ?_
        rw [comp_addLast fun y : T₀ => y.1]
        exact H _ y.2
      · intro H y hy
        have := (h' (addLast x ⟨y, hy⟩)).2 (H ⟨y, hy⟩)
        rwa [comp_addLast fun y : T₀ => y.1] at this

/-- **Extensions of definable structures.** Let `j : R → K` be an elementary embedding, and let `M`
be a structure for a language `L'` without function symbols. Suppose that `M` is definable in `R`
without parameters, by means of the injective map `inc₀` from `M` to the tuples from `R`: the images
of the relations on `M` that are definable without parameters are definable in `R` without
parameters. Then there is an elementary extension `M₁` of `M` that is definable in `K` in the same
way, by means of a map `inc` that extends `inc₀`. The points in `R` of the image of `inc` are the
points of the image of `inc₀`. -/
theorem exists_definable_extension (inc₀ : M → Fin n → R) (h₀ : Function.Injective inc₀)
    (hdef : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
      L.IsDefinableSetOver (∅ : Set R) {z : Fin k × Fin n → R | ∃ x ∈ S, ∀ i l, z (i, l) =
        inc₀ (x i) l}) :
    ∃ (M₁ : Type w'') (_ : L'.Structure M₁) (jM : M ↪ₑ[L'] M₁) (inc : M₁ → Fin n → K),
      Function.Injective inc ∧ (∀ x i, inc (jM x) i = j (inc₀ x i)) ∧
      (∀ y : Fin n → R, (fun i => j (y i)) ∈ Set.range inc → ∃ x, inc₀ x = y) ∧
      ∀ (k : ℕ) (S : Set (Fin k → M₁)), L'.IsDefinableSetOver (∅ : Set M₁) S →
        L.IsDefinableSetOver (∅ : Set K) {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i l, z (i, l) =
          inc (x i) l} := by
  -- the set `T₀` of the new structure is defined by the formula that defines the image of `inc₀`
  obtain ⟨T₀, hT₀, hT₀'⟩ := j.exists_isDefinableSetOver_comp (A := ∅) (S := Set.range inc₀) (by
    have h := hdef 1 Set.univ (.const_prop True)
    refine (congrArg (L.DefinableOver (∅ : Set R)) (funext fun y => propext ?_)).mp
      (DefinableOver.comp h (g := fun (y : Fin n → R) (p : Fin 1 × Fin n) => y p.2) (by fun_prop))
    exact ⟨fun ⟨x, _, hx⟩ => ⟨x 0, funext fun l => (hx 0 l).symm⟩,
      fun ⟨x, hx⟩ => ⟨fun _ => x, mem_univ _, fun i l => (congrFun hx l).symm⟩⟩)
  rw [image_empty] at hT₀
  -- the relations are defined by the formulas that define the images of the relations of `M`
  have hrel (k : ℕ) (r : L'.Relations k) : ∃ T : Set (Fin k × Fin n → K),
      L.IsDefinableSetOver (∅ : Set K) T ∧
        ∀ v : Fin k → M, (fun p => j (inc₀ (v p.1) p.2)) ∈ T ↔ RelMap r v := by
    obtain ⟨T, hT, hT'⟩ := j.exists_isDefinableSetOver_comp (hdef k {x | RelMap r x}
      (isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨r.formula fun i => .var i, by
        ext v
        exact (Formula.realize_rel (R := r) (ts := fun i => .var i)).symm⟩)))
    rw [image_empty] at hT
    refine ⟨T, hT, fun v => (hT' fun p => inc₀ (v p.1) p.2).trans ?_⟩
    constructor
    · rintro ⟨x, hx, h⟩
      obtain rfl : v = x := funext fun i => h₀ (funext (h i))
      exact hx
    · exact fun h => ⟨v, h, fun _ _ => rfl⟩
  choose T hT hT' using hrel
  let : L'.Structure T₀ :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {k} r x => (fun p : Fin k × Fin n => (x p.1).1 p.2) ∈ T k r }
  -- every formula is expressed by a definable set of tuples
  have key {k : ℕ} (φ : L'.Formula (Fin k)) : ∃ T : Set (Fin k → Fin n → K),
      L.IsDefinableSetOver (∅ : Set K) T ∧
        (∀ v : Fin k → M, (fun a => j ∘ inc₀ (v a)) ∈ T ↔ φ.Realize v) ∧
          ∀ x : Fin k → T₀, (fun a => (x a).1) ∈ T ↔ φ.Realize x := by
    obtain ⟨T, hT, h, h'⟩ := j.exists_forall_realize_iff h₀ hT₀ hT₀' (fun {k} r =>
      ⟨{z | (fun p : Fin k × Fin n => z p.1 p.2) ∈ T k r},
        DefinableOver.comp (hT k r) (g := fun (z : Fin k → Fin n → K) (p : Fin k × Fin n) =>
          z p.1 p.2) (by fun_prop), hT' k r, fun x => Iff.rfl⟩) φ
    refine ⟨{z | (fun b => z (Sum.elim id Fin.elim0 b)) ∈ T},
      DefinableOver.comp hT (g := fun (z : Fin k → Fin n → K) b => z (Sum.elim id Fin.elim0 b))
        (by fun_prop), fun v => ?_, fun x => ?_⟩
    · refine (h fun b => v (Sum.elim id Fin.elim0 b)).trans (iff_of_eq ?_)
      exact congrArg (BoundedFormula.Realize φ v) (Subsingleton.elim _ _)
    · refine (h' fun b => x (Sum.elim id Fin.elim0 b)).trans (iff_of_eq ?_)
      exact congrArg (BoundedFormula.Realize φ x) (Subsingleton.elim _ _)
  refine ⟨T₀, inferInstance, ⟨fun x => ⟨j ∘ inc₀ x, (hT₀' _).2 (mem_range_self x)⟩,
    fun k φ v => ?_⟩, Subtype.val, Subtype.val_injective, fun x i => rfl, fun y hy => ?_,
    fun k S hS => ?_⟩
  · obtain ⟨T, -, h, h'⟩ := key φ
    exact (h' _).symm.trans (h v)
  · rw [Subtype.range_coe] at hy
    exact (hT₀' y).1 hy
  · obtain ⟨φ, rfl⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1 hS)
    obtain ⟨T, hT, -, h⟩ := key φ
    have hdef₁ : L.DefinableOver (∅ : Set K) fun z : Fin k × Fin n → K =>
        (∀ i, (fun l => z (i, l)) ∈ T₀) ∧ (fun i l => z (i, l)) ∈ T := by
      have hT : L.DefinableOver (∅ : Set K) fun z => z ∈ T := hT
      have hT₀ : L.DefinableOver (∅ : Set K) fun z => z ∈ T₀ := hT₀
      exact .and (.forall_finite fun i =>
          hT₀.comp (g := fun (z : Fin k × Fin n → K) l => z (i, l)) (by fun_prop))
        (hT.comp (g := fun (z : Fin k × Fin n → K) i l => z (i, l)) (by fun_prop))
    refine (congrArg (L.DefinableOver (∅ : Set K)) (funext fun z => propext ?_)).mp hdef₁
    constructor
    · rintro ⟨hz, hz'⟩
      exact ⟨fun i => ⟨_, hz i⟩, (h fun i => ⟨_, hz i⟩).1 hz', fun i l => rfl⟩
    · rintro ⟨x, hx, hzx⟩
      obtain rfl : z = fun p => (x p.1).1 p.2 := funext fun p => hzx p.1 p.2
      exact ⟨fun i => (x i).2, (h x).2 hx⟩

end FirstOrder.Language.ElementaryEmbedding
