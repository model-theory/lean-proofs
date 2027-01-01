module

public import Formalized.Common.DefinableSort
public import Formalized.Common.InterpGroupOver

/-!
# Interpretable groups from parametrizations, and finite sorts

Let `M` be a structure. This file has two constructions for the calculus of definable maps
(`Formalized.Common.DefinableSort`). *Definable* means definable with parameters.

* `PlotSpace.discrete`: a type `Γ` as a space with plots such that a map to `Γ` is definable if and
  only if all its fibres are definable (`DefinableOver.discrete_iff`). If `Γ` is finite and nonempty
  and `M` is infinite, then `Γ` is a sort (`isSort_discrete`), and a condition on the elements of
  `Γ × X` is definable if it is definable for every fixed element of `Γ`
  (`DefinableOver.of_discrete`).
* `InterpGroup.ofParam`: let `f` be a map from a definable subset `A` of a sort onto a group `P`. If
  the multiplication of `P` is definable in terms of the parameters, then `P` is an interpretable
  group. A condition on the elements of `P` is definable if and only if it is definable in terms of
  the parameters (`InterpGroup.definableOver_ofParam_iff`).
-/

@[expose] public section

open Set

universe u v w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

open PlotSpace

/-! ### Finite sorts -/

section Discrete

variable (L M) in
/-- The plots on a type `Γ` that is regarded as discrete: a map to `Γ` is a plot if all its fibres
are definable. -/
@[reducible] def PlotSpace.discrete (Γ : Type*) : PlotSpace L M Γ where
  IsPlot A _ _ p := ∀ γ, A.Definable L {v | p v = γ}
  mono_dcl h hp γ := (hp γ).of_subset_dcl h
  isPlot_comp hp hg γ := (hp γ).preimage_map hg

variable {Γ X : Type*} [PlotSpace L M X]

/-- A map to a discrete type is definable if and only if all its fibres are definable. -/
theorem DefinableOver.discrete_iff {f : X → Γ} :
    (letI := PlotSpace.discrete L M Γ; L.DefinableOver (univ : Set M) f) ↔
      ∀ γ, L.DefinableOver (univ : Set M) fun x => f x = γ := by
  let := PlotSpace.discrete L M Γ
  simp only [definableOver_univ_iff]
  exact ⟨fun h γ ι _ p hp => h ι p hp γ, fun h ι _ p hp γ => h γ ι p hp⟩

/-- A condition on the elements of `Γ × X` is definable if it is definable for every element of the
finite type `Γ`. -/
theorem DefinableOver.of_discrete [Finite Γ] {P : Γ × X → Prop}
    (h : ∀ γ, L.DefinableOver (univ : Set M) fun x => P (γ, x)) :
    letI := PlotSpace.discrete L M Γ; L.DefinableOver (univ : Set M) P := by
  let := PlotSpace.discrete L M Γ
  refine (congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : Γ × X => ∃ γ, p.1 = γ ∧ P (γ, p.2))
  · refine ⟨fun ⟨γ, h₁, h₂⟩ => ?_, fun h => ⟨p.1, rfl, h⟩⟩
    rwa [show p = (γ, p.2) from Prod.ext h₁ rfl]
  · exact .exists_finite fun γ => .and (discrete_iff.1 .fst γ) ((h γ).comp .snd)

/-- All conditions on the elements of a finite type are definable. -/
theorem DefinableOver.discrete_prop [Finite Γ] (P : Γ → Prop) :
    letI := PlotSpace.discrete L M Γ; L.DefinableOver (univ : Set M) P := by
  let := PlotSpace.discrete L M Γ
  refine (congrArg _ (funext fun γ => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun γ : Γ => ∃ γ', γ = γ' ∧ P γ')
  · exact ⟨fun ⟨γ', h₁, h₂⟩ => h₁ ▸ h₂, fun h => ⟨γ, rfl, h⟩⟩
  · exact .exists_finite fun γ' => .and (discrete_iff.1 .id γ') (.const_prop _)

/-- All maps from a finite type to a sort are definable. -/
theorem DefinableOver.discrete_map [Finite Γ] {Y : Type*} [PlotSpace L M Y] [IsSort L M Y]
    (f : Γ → Y) : letI := PlotSpace.discrete L M Γ; L.DefinableOver (univ : Set M) f := by
  let := PlotSpace.discrete L M Γ
  exact .of_graph_sort (.of_discrete (P := fun p : Γ × Y => f p.1 = p.2) fun γ =>
    .eq_sort (f := fun _ : Y => f γ) (.const_sort (f γ)) .id)

/-- If the fibres of two maps to a finite type are definable, then it is definable whether they have
the same value. -/
theorem DefinableOver.eq_of_fibres [Finite Γ] {Y Z : Type*} [PlotSpace L M Y] [PlotSpace L M Z]
    {p : Y → Γ} {q : Z → Γ} (hp : ∀ γ, L.DefinableOver (univ : Set M) fun x => p x = γ)
    (hq : ∀ γ, L.DefinableOver (univ : Set M) fun x => q x = γ) :
    L.DefinableOver (univ : Set M) fun z : Y × Z => p z.1 = q z.2 := by
  refine (congrArg _ (funext fun z => propext ?_)).mp (.exists_finite fun γ : Γ =>
    .and ((hp γ).comp .fst) ((hq γ).comp .snd))
  exact ⟨fun ⟨γ, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨_, h, rfl⟩⟩

variable (L M Γ) in
/-- A finite nonempty type is a sort, if the structure is infinite. -/
theorem isSort_discrete [Infinite M] [Finite Γ] [Nonempty Γ] :
    letI := PlotSpace.discrete L M Γ; IsSort L M Γ := by
  classical
  let := PlotSpace.discrete L M Γ
  obtain ⟨e⟩ : Nonempty (Γ ↪ M) := by
    have := Fintype.ofFinite Γ
    exact ⟨(Fintype.equivFin Γ).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding M))⟩
  let π (u : Unit → M) : Γ := Function.invFun e (u ())
  have hπ (γ : Γ) : π (fun _ => e γ) = γ := Function.leftInverse_invFun e.injective γ
  -- The fibres of `π` are finite or have finite complements.
  have hπD (γ : Γ) : L.DefinableOver (univ : Set M) fun u : Unit → M => π u = γ := by
    refine (congrArg _ (funext fun u => propext ?_)).mp (?_ : L.DefinableOver (univ : Set M)
      fun u : Unit → M => u () = e γ ∨ (¬ ∃ γ', u () = e γ') ∧ Classical.arbitrary Γ = γ)
    · by_cases h : ∃ γ', e γ' = u ()
      · obtain ⟨γ', h'⟩ := h
        have h₁ : π u = γ' := by
          change Function.invFun e (u ()) = γ'
          rw [← h']
          exact Function.leftInverse_invFun e.injective γ'
        rw [h₁, ← h']
        constructor
        · rintro (h₂ | ⟨h₂, -⟩)
          · exact e.injective h₂
          · exact (h₂ ⟨γ', rfl⟩).elim
        · rintro rfl
          exact .inl rfl
      · have h₁ : π u = Classical.arbitrary Γ := Function.invFun_neg h
        rw [h₁]
        constructor
        · rintro (h₂ | ⟨-, h₂⟩)
          · exact (h ⟨γ, h₂.symm⟩).elim
          · exact h₂
        · exact fun h₂ => .inr ⟨fun ⟨γ', h'⟩ => h ⟨γ', h'.symm⟩, h₂⟩
    · have h₁ (γ : Γ) : L.DefinableOver (univ : Set M) fun u : Unit → M => u () = e γ :=
        .eq (.apply _) (.const_sort _)
      exact .or (h₁ γ) (.and (.not (.exists_finite h₁)) (.const_prop _))
  refine .of_finite π (fun γ => ⟨fun _ => e γ, hπ γ⟩) (.eq_of_fibres hπD hπD) fun {ι} _ p => ?_
  constructor
  · exact fun h => .eq_of_fibres (fun γ => definableOver_iff_definable.2 (h γ)) hπD
  · intro h γ
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun v => ?_)).mp (h.comp
      (g := fun v : ι → M => (v, fun _ : Unit => e γ)) (.prodMk .id (.const_sort _))))
    simp only [hπ]

end Discrete

/-! ### Parametrizations of groups -/

namespace InterpGroup

variable {X : Type*} [PlotSpace L M X] [IsSort L M X] {P : Type w'} [Group P] {A : Set X}
  {f : X → P}

/-- Let `f` be a map from a subset `A` of a sort onto a group. If the multiplication of the group is
definable in terms of the parameters, then the equality is definable, too. -/
theorem definableOver_param_eq (hf : ∀ y, ∃ x ∈ A, f x = y)
    (h : L.DefinableOver (univ : Set M) fun p : (X × X) × X =>
      (p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A) ∧ f p.1.1 * f p.1.2 = f p.2) :
    L.DefinableOver (univ : Set M) fun p : X × X => (p.1 ∈ A ∧ p.2 ∈ A) ∧ f p.1 = f p.2 := by
  obtain ⟨x₁, hx₁, h₁⟩ := hf 1
  refine (congrArg _ (funext fun p => propext ?_)).mp (h.comp
    (g := fun p : X × X => ((p.1, x₁), p.2)) (by fun_prop))
  simp only [h₁, mul_one, hx₁, true_and]

/-- A group with a parametrization by a definable subset of a sort, such that the multiplication is
definable in terms of the parameters, is an interpretable group. -/
noncomputable def ofParam (hf : ∀ y, ∃ x ∈ A, f x = y)
    (h : L.DefinableOver (univ : Set M) fun p : (X × X) × X =>
      (p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A) ∧ f p.1.1 * f p.1.2 = f p.2) : L.InterpGroup M P where
  n := (IsSort.exists_param L M X).choose
  carrier := {u | (IsSort.exists_param L M X).choose_spec.choose u ∈ A}
  proj u := f ((IsSort.exists_param L M X).choose_spec.choose u)
  surjOn y _ := by
    obtain ⟨x, hx, rfl⟩ := hf y
    obtain ⟨u, rfl⟩ := (IsSort.exists_param L M X).choose_spec.choose_spec.1 x
    exact ⟨u, hx, rfl⟩
  definable_carrier := by
    have hπ := (IsSort.exists_param L M X).choose_spec.choose_spec.2
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun u => propext ?_)).mp
      ((definableOver_param_eq hf h).comp (hπ.prodMk hπ)))
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, h⟩, rfl⟩⟩
  definable_eq := by
    have hπ := (IsSort.exists_param L M X).choose_spec.choose_spec.2
    exact definableOver_iff_definable.1 ((definableOver_param_eq hf h).comp
      (.prodMk (hπ.comp (g := fun z : _ ⊕ _ → M => z ∘ Sum.inl) (by fun_prop))
        (hπ.comp (g := fun z : _ ⊕ _ → M => z ∘ Sum.inr) (by fun_prop))))
  definable_mul := by
    have hπ := (IsSort.exists_param L M X).choose_spec.choose_spec.2
    exact definableOver_iff_definable.1 (h.comp (.prodMk (.prodMk
      (hπ.comp (g := fun z : (_ ⊕ _) ⊕ _ → M => z ∘ Sum.inl ∘ Sum.inl) (by fun_prop))
      (hπ.comp (g := fun z : (_ ⊕ _) ⊕ _ → M => z ∘ Sum.inl ∘ Sum.inr) (by fun_prop)))
      (hπ.comp (g := fun z : (_ ⊕ _) ⊕ _ → M => z ∘ Sum.inr) (by fun_prop))))

/-- A condition on the elements of a group with a parametrization is definable if and only if it is
definable in terms of the parameters. -/
theorem definableOver_ofParam_iff (hf : ∀ y, ∃ x ∈ A, f x = y)
    (h : L.DefinableOver (univ : Set M) fun p : (X × X) × X =>
      (p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A) ∧ f p.1.1 * f p.1.2 = f p.2)
    {Y : Type*} [PlotSpace L M Y] {R : Y → P → Prop} :
    (letI := ((ofParam hf h).toSort (ofParam hf h).isOver_univ).plotSpace;
      L.DefinableOver (univ : Set M) fun p : Y × P => R p.1 p.2) ↔
      L.DefinableOver (univ : Set M) fun p : Y × X => p.2 ∈ A ∧ R p.1 (f p.2) := by
  rw [(ofParam hf h).isOver_univ.definableOver_iff subset_rfl]
  have hπ' := (IsSort.exists_param L M X).choose_spec.choose_spec.1
  have hπ := (IsSort.exists_param L M X).choose_spec.choose_spec.2
  constructor
  · intro h₁
    refine (congrArg _ (funext fun p => propext ?_)).mp (.exists_tuple
      (P := fun (p : Y × X) u => (u ∈ (ofParam hf h).carrier ∧ R p.1 ((ofParam hf h).proj u)) ∧
        (IsSort.exists_param L M X).choose_spec.choose u = p.2) (.and
      (h₁.comp (g := fun q : (Y × X) × (Fin _ → M) => (q.1.1, q.2)) (by fun_prop))
      (.eq_sort (hπ.comp .snd) (.comp .snd .fst))))
    constructor
    · rintro ⟨u, ⟨hu, hR⟩, h₂⟩
      exact h₂ ▸ ⟨hu, hR⟩
    · rintro ⟨hx, hR⟩
      obtain ⟨u, hu⟩ := hπ' p.2
      exact ⟨u, ⟨by rw [← hu] at hx; exact hx, by rw [← hu] at hR; exact hR⟩, hu⟩
  · exact fun h₁ => h₁.comp (.prodMk .fst (hπ.comp .snd))

end InterpGroup

end FirstOrder.Language
