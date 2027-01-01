module

public import Formalized.P0021.Description
public import Formalized.P0021.Field.MinimalSort
import Formalized.P0021.ResidueField

/-!
# Families that are uniformly definable in a field

Let `K` be a field. We consider families of subsets of a power of `K` whose index set is an
arbitrary type. Such a family is *uniformly definable in the field* `K` if all its members belong to
one family of sets that is definable in the field, with parameters from a power of `K`
(`P0021.FieldUniform`). Nothing is said about the dependence of the parameters on the index. So we
may choose the parameters for every index as we like, and distinguish cases.

* `FieldUniform.compl`, `union`, `inter`, `piecewise`, `iInter`, `preimage`: closure properties.
* `FieldUniform.of_encard_le`: families of finite sets with a bounded number of elements.
* `P0021.definable_of_ring`: if the field `K` is a sort of a structure `M` and its operations are
  definable in `M`, then the sets that are definable in the field `K` are definable in `M`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring

namespace P0021

/-! ### From the field to the structure -/

section Ring

variable {L : Language} {M : Type*} [L.Structure M] {K : Type*} [Field K] [CompatibleRing K]
  [PlotSpace L M K] [DefinableFieldSort L M K]

/-- The values of terms of the language of rings are definable in `M`. -/
theorem definableOver_realize_term {β X : Type*} [PlotSpace L M X] {v : X → β → K}
    (hv : ∀ b, L.DefinableOver (univ : Set M) fun x => v x b) (t : Language.ring.Term β) :
    L.DefinableOver (univ : Set M) fun x => t.realize (v x) := by
  induction t with
  | var b => exact hv b
  | func f ts ih =>
    cases f with
    | add =>
      refine (congrArg _ (funext fun x => ?_)).mp ((ih 0).field_add (ih 1))
      exact (CompatibleRing.funMap_add fun i => (ts i).realize (v x)).symm
    | mul =>
      refine (congrArg _ (funext fun x => ?_)).mp ((ih 0).field_mul (ih 1))
      exact (CompatibleRing.funMap_mul fun i => (ts i).realize (v x)).symm
    | neg =>
      refine (congrArg _ (funext fun x => ?_)).mp (ih 0).field_neg
      exact (CompatibleRing.funMap_neg fun i => (ts i).realize (v x)).symm
    | zero =>
      refine (congrArg _ (funext fun x => ?_)).mp (DefinableOver.const_sort (0 : K))
      exact (CompatibleRing.funMap_zero fun i => (ts i).realize (v x)).symm
    | one =>
      refine (congrArg _ (funext fun x => ?_)).mp (DefinableOver.const_sort (1 : K))
      exact (CompatibleRing.funMap_one fun i => (ts i).realize (v x)).symm

/-- Formulas of the language of rings define relations on `K` that are definable in `M`. -/
theorem definableOver_realize_ring {γ α : Type*} (c : γ → K) {n : ℕ}
    (φ : Language.ring.BoundedFormula (γ ⊕ α) n) : L.DefinableOver (univ : Set M)
      fun p : (α → K) × (Fin n → K) => φ.Realize (Sum.elim c p.1) p.2 := by
  have hterm {n : ℕ} (t : Language.ring.Term ((γ ⊕ α) ⊕ Fin n)) : L.DefinableOver (univ : Set M)
      fun p : (α → K) × (Fin n → K) => t.realize (Sum.elim (Sum.elim c p.1) p.2) := by
    refine definableOver_realize_term (fun b => ?_) t
    rcases b with (b | b) | b
    · exact .const_sort (c b)
    · exact (DefinableOver.apply b).comp .fst
    · exact (DefinableOver.apply b).comp .snd
  induction φ with
  | falsum => exact .const_prop False
  | equal t₁ t₂ => exact (hterm t₁).eq_sort (hterm t₂)
  | rel r ts => exact r.elim
  | imp φ₁ φ₂ ih₁ ih₂ => exact ih₁.imp ih₂
  | @all n φ ih =>
    simp only [BoundedFormula.realize_all]
    refine .forall_sort (ih.comp (g := fun p : ((α → K) × (Fin n → K)) × K =>
      (p.1.1, (Fin.snoc p.1.2 p.2 : Fin (n + 1) → K))) (.prodMk (by fun_prop) (.pi fun i => ?_)))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      fun_prop

/-- **From the field to the structure.** Let the field `K` be a sort of the structure `M`, with
operations that are definable in `M`. Then the subsets of powers of `K` that are definable in the
field `K` are definable in `M`. -/
theorem definable_of_ring {α : Type} [Finite α] {S : Set (α → K)}
    (hS : Language.ring.IsDefinableSetOver (univ : Set K) S) :
    L.IsDefinableSetOver (univ : Set M) S := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 (isDefinableSetOver_iff_definable.1 hS)
  exact (definableOver_realize_ring (L := L) (M := M) (fun a : (univ : Set K) => (a : K)) φ).comp
    (g := fun x : α → K => (x, default)) (.prodMk .id (.pi fun i => i.elim0))

/-- The same for families of sets. -/
theorem definableOver_of_ring {α β : Type} [Finite α] [Finite β] {Φ : (β → K) → Set (α → K)}
    (hΦ : Language.ring.DefinableOver (univ : Set K) Φ) :
    L.DefinableOver (univ : Set M) Φ := by
  have h : Language.ring.IsDefinableSetOver (univ : Set K)
      {w : β ⊕ α → K | (fun a => w (.inr a)) ∈ Φ fun b => w (.inl b)} :=
    DefinableOver.mem (E := fun w : β ⊕ α → K => Φ fun b => w (.inl b))
      (f := fun w a => w (.inr a)) (hΦ.comp (by fun_prop)) (by fun_prop)
  exact .set_iff.2 (DefinableOver.comp (definable_of_ring (L := L) (M := M) h)
    (g := fun p : (β → K) × (α → K) => Sum.elim p.1 p.2) (by fun_prop))

end Ring

/-! ### Uniformly definable families -/

section Uniform

variable {K : Type*} [Field K] [CompatibleRing K] {X X' : Type*} {α α' : Type}

/-- The family `S` of subsets of a power of `K` is *uniformly definable in the field* `K`: there is
a family `Φ` of sets that is definable in the field `K`, with parameters from a power of `K`, such
that every member of the family `S` is a member of the family `Φ`. -/
def FieldUniform (S : X → Set (α → K)) : Prop :=
  ∃ (s : ℕ) (Φ : (Fin s → K) → Set (α → K)), Language.ring.DefinableOver (univ : Set K) Φ ∧
    ∀ x, ∃ c, S x = Φ c

namespace FieldUniform

variable {S T U : X → Set (α → K)}

/-- The parameters may be indexed by any finite set. -/
theorem of_finite {β : Type} [Finite β] {Φ : (β → K) → Set (α → K)}
    (hΦ : Language.ring.DefinableOver (univ : Set K) Φ) (h : ∀ x, ∃ c, S x = Φ c) :
    FieldUniform S := by
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  refine ⟨s, fun c => Φ fun b => c (e b), hΦ.comp (by fun_prop), fun x => ?_⟩
  obtain ⟨c, hc⟩ := h x
  exact ⟨fun i => c (e.symm i), by simpa using hc⟩

/-- Every member of the family is definable in the field. -/
theorem isDefinableSetOver (hS : FieldUniform S) (x : X) :
    Language.ring.IsDefinableSetOver (univ : Set K) (S x) := by
  obtain ⟨s, Φ, hΦ, h⟩ := hS
  obtain ⟨c, hc⟩ := h x
  rw [hc]
  exact hΦ.isDefinableSetOver (.const_univ c)

theorem const {S : Set (α → K)} (hS : Language.ring.IsDefinableSetOver (univ : Set K) S) :
    FieldUniform fun _ : X => S :=
  ⟨0, fun _ => S, .const_set hS, fun _ => ⟨default, rfl⟩⟩

theorem comp (hS : FieldUniform S) (g : X' → X) : FieldUniform fun x => S (g x) := by
  obtain ⟨s, Φ, hΦ, h⟩ := hS
  exact ⟨s, Φ, hΦ, fun x => h (g x)⟩

theorem compl (hS : FieldUniform S) : FieldUniform fun x => (S x)ᶜ := by
  obtain ⟨s, Φ, hΦ, h⟩ := hS
  refine ⟨s, fun c => (Φ c)ᶜ, .set_iff.2 (DefinableOver.set_iff.1 hΦ).not, fun x => ?_⟩
  obtain ⟨c, hc⟩ := h x
  exact ⟨c, congrArg (fun E : Set (α → K) => Eᶜ) hc⟩

theorem inter (hS : FieldUniform S) (hT : FieldUniform T) : FieldUniform fun x => S x ∩ T x := by
  obtain ⟨s, Φ, hΦ, h⟩ := hS
  obtain ⟨t, Ψ, hΨ, h'⟩ := hT
  refine of_finite (β := Fin s ⊕ Fin t)
    (Φ := fun c => {z | z ∈ Φ (fun i => c (.inl i)) ∧ z ∈ Ψ fun i => c (.inr i)})
    (.ofPred (.and (.mem (hΦ.comp (by fun_prop)) .snd) (.mem (hΨ.comp (by fun_prop)) .snd)))
    fun x => ?_
  obtain ⟨c, hc⟩ := h x
  obtain ⟨d, hd⟩ := h' x
  exact ⟨Sum.elim c d, by rw [hc, hd]; rfl⟩

theorem union (hS : FieldUniform S) (hT : FieldUniform T) : FieldUniform fun x => S x ∪ T x := by
  have h := (hS.compl.inter hT.compl).compl
  simpa only [compl_inter, compl_compl] using h

theorem preimage {f : (α' → K) → α → K} (hf : Language.ring.DefinableOver (univ : Set K) f)
    (hS : FieldUniform S) : FieldUniform fun x => f ⁻¹' S x := by
  obtain ⟨s, Φ, hΦ, h⟩ := hS
  refine ⟨s, fun c => {z | f z ∈ Φ c}, .ofPred (.mem (hΦ.comp .fst) (hf.comp .snd)), fun x => ?_⟩
  obtain ⟨c, hc⟩ := h x
  exact ⟨c, congrArg (f ⁻¹' ·) hc⟩

/-- Distinction of cases. The condition that separates the cases need not be definable. -/
theorem of_eq_or_eq (hS : FieldUniform S) (hT : FieldUniform T) (h : ∀ x, U x = S x ∨ U x = T x) :
    FieldUniform U := by
  obtain ⟨s, Φ, hΦ, h₁⟩ := hS
  obtain ⟨t, Ψ, hΨ, h₂⟩ := hT
  have := definableField_ring (F := K)
  refine of_finite (β := (Fin s ⊕ Fin t) ⊕ Fin 1) (Φ := fun c =>
    {z | (c (.inr 0) = 0 ∧ z ∈ Φ fun i => c (.inl (.inl i))) ∨
      (c (.inr 0) ≠ 0 ∧ z ∈ Ψ fun i => c (.inl (.inr i)))})
    (.ofPred (.or (.and (by fun_prop) (.mem (hΦ.comp (by fun_prop)) .snd))
      (.and (by fun_prop) (.mem (hΨ.comp (by fun_prop)) .snd)))) fun x => ?_
  rcases h x with hx | hx
  · obtain ⟨c, hc⟩ := h₁ x
    exact ⟨Sum.elim (Sum.elim c 0) 0, by simp [hx, hc]⟩
  · obtain ⟨c, hc⟩ := h₂ x
    exact ⟨Sum.elim (Sum.elim 0 c) 1, by simp [hx, hc]⟩

theorem iInter {I : Type*} (s : Finset I) {S : I → X → Set (α → K)}
    (h : ∀ i ∈ s, FieldUniform (S i)) : FieldUniform fun x => ⋂ i ∈ s, S i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) (α := α) (K := K) (S := univ) (.const_prop True)
  | insert i s hi ih =>
    simpa only [Finset.set_biInter_insert] using (h i (Finset.mem_insert_self i s)).inter
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem singleton [Finite α] (e : X → α → K) : FieldUniform fun x => {e x} :=
  of_finite (β := α) (Φ := fun c => {z | z = c}) (.ofPred (by fun_prop)) fun x => ⟨e x, rfl⟩

/-- Every family of finite sets with a bounded number of elements is uniformly definable. -/
theorem of_encard_le [Finite α] {N : ℕ} (h : ∀ x, (S x).encard ≤ N) : FieldUniform S := by
  classical
  have h₀ : FieldUniform fun _ : X => (∅ : Set (α → K)) := const (.const_prop False)
  induction N generalizing S with
  | zero =>
    refine h₀.of_eq_or_eq h₀ fun x => .inl ?_
    simpa using h x
  | succ N ih =>
    -- remove one element from every set that is not empty
    let e (x : X) : α → K := if hx : (S x).Nonempty then hx.choose else 0
    have he (x : X) (hx : (S x).Nonempty) : e x ∈ S x := by
      simp only [e, hx, dite_true]
      exact hx.choose_spec
    have h₁ := ih (S := fun x => S x \ {e x}) fun x => ?_
    · refine h₀.of_eq_or_eq ((singleton e).union h₁) fun x => ?_
      rcases (S x).eq_empty_or_nonempty with hx | hx
      · exact .inl hx
      · refine .inr ?_
        rw [union_sdiff_self, eq_comm, union_eq_right, singleton_subset_iff]
        exact he x hx
    · rcases (S x).eq_empty_or_nonempty with hx | hx
      · simp [hx]
      · have h₂ := (encard_sdiff_singleton_add_one (he x hx)).trans_le (h x)
        rw [Nat.cast_add, Nat.cast_one] at h₂
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h₂

end FieldUniform

end Uniform

end P0021
