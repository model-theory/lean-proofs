module

public import Formalized.Common.CentralExtension
public import Formalized.Common.InterpGroupParam
public import Formalized.P0109.General.OMinimal.Sorts
import Formalized.Common.OMinimalChoice
import Mathlib.Order.Interval.Set.Infinite

/-!
# Definable structures on central extensions

Let `Q` be an interpretable group in an o-minimal structure, and let `1 → Γ → E → Q → 1` be a
central extension by a finite group. We show several criteria for the definability of the extension.

* `isDefinableExt_of_interpGroup`: it is enough that `E` is an interpretable group such that the
  map `E → Q` is definable.
* `isDefinableExt_of_param`: it is enough that `E` has a parametrization by a sort such that the map
  `E → Q` and the multiplication are definable in terms of the parameters.
* `isDefinableExt_of_charts`: it is enough that there are finitely many sections over definable sets
  that cover `Q` such that the multiplication is definable in terms of these sections.

`IsStructureOn D S H s` says that `s` is a *definable structure* on the preimage of the subgroup
`H`: it is a section over `H` with a definable cocycle. If every subgroup of finite index of a
finite extension of `H` is definable, then the definable structure is unique
(`IsStructureOn.isDefinable_eq`).
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}
  {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E Q}

/-! ### The empty structure -/

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- If the structure is empty, then all sets of tuples are definable. -/
theorem definable_of_isEmpty [IsEmpty M] {α : Type*} (A : Set (α → M)) :
    (univ : Set M).Definable L A := by
  have : Subsingleton (α → M) := ⟨fun a b => funext fun i => (IsEmpty.false (a i)).elim⟩
  exact Subsingleton.set_cases (p := fun A => (univ : Set M).Definable L A) definable_empty
    definable_univ A

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
variable (L M) in
/-- The multiplication of a finite group is definable. -/
theorem definableMul_discrete (Γ : Type*) [Group Γ] [Finite Γ] :
    letI := PlotSpace.discrete L M Γ; DefinableMul L M Γ := by
  let := PlotSpace.discrete L M Γ
  exact ⟨DefinableOver.discrete_iff.2 fun γ => .of_discrete fun γ₁ =>
    .discrete_prop fun γ₂ => γ₁ * γ₂ = γ⟩

/-! ### Extensions that are interpretable groups -/

/-- Two elements of `E` with the same image differ by an element of `Γ`. -/
theorem exists_eq_inl_mul {Γ : Type*} [Group Γ] (S : GroupExtension Γ E Q) {e e' : E}
    (h : S.rightHom e = S.rightHom e') : ∃ γ, e = S.inl γ * e' := by
  have h : e * e'⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, by rw [hγ, inv_mul_cancel_right]⟩

theorem finite_fibre {Γ : Type*} [Group Γ] [Finite Γ] (S : GroupExtension Γ E Q) (q : Q) :
    {e | S.rightHom e = q}.Finite := by
  obtain ⟨e₀, rfl⟩ := S.rightHom_surjective q
  refine (Set.finite_range fun γ => S.inl γ * e₀).subset fun e he => ?_
  obtain ⟨γ, hγ⟩ := exists_eq_inl_mul S he
  exact ⟨γ, hγ.symm⟩

/-- If `E` is an interpretable group such that the map `E → Q` is definable, then the extension has
a definable cocycle. -/
theorem isDefinableExt_of_interpGroup {DE : L.InterpGroup M E}
    (h : IsDefinableHom DE D S.rightHom) : IsDefinableExt D S := by
  let := plots D
  let := plots DE
  have := isSort_plots D
  have := isSort_plots DE
  have := definableMul_plots D
  have := definableMul_plots DE
  have hπ : L.DefinableOver (univ : Set M) S.rightHom := isDefinableHom_iff_plots.1 h
  obtain ⟨s, hs, hs', -⟩ := DefinableOver.exists_choice_of_finite (L := L) (M := M) (X := Q)
    (Y := E) (E := fun q => {e | S.rightHom e = q})
    (.ofPred (.eq_sort (hπ.comp .snd) .fst)) (finite_fibre S) S.rightHom_surjective
  have hs' (q : Q) : S.rightHom (s q) = q := hs' q
  let σ : S.Section := ⟨fun q => s q * (s 1)⁻¹, fun q => by
    rw [map_mul, map_inv, hs', hs', inv_one, mul_one]⟩
  refine ⟨σ, mul_inv_cancel _, fun γ => isDefinableRel_iff_plots.2 ?_⟩
  change L.DefinableOver (univ : Set M) fun p : Q × Q =>
    s p.1 * (s 1)⁻¹ * (s p.2 * (s 1)⁻¹) = S.inl γ * (s (p.1 * p.2) * (s 1)⁻¹)
  fun_prop

/-- If the structure is empty, then every extension is definable. -/
theorem isDefinableExt_of_isEmpty [IsEmpty M] : IsDefinableExt D S := by
  obtain ⟨σ₀⟩ : Nonempty S.Section := ⟨⟨_, Function.surjInv_eq S.rightHom_surjective⟩⟩
  refine ⟨⟨fun q => σ₀.toFun q * (σ₀.toFun 1)⁻¹, fun q => ?_⟩, mul_inv_cancel _, fun γ =>
    definable_of_isEmpty _⟩
  have h₁ (q : Q) : S.rightHom (σ₀.toFun q) = q := σ₀.rightInverse_rightHom q
  rw [map_mul, map_inv, h₁, h₁, inv_one, mul_one]

section Param

variable {X : Type*} [PlotSpace L M X] {A : Set X} {f : X → E}

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- If the multiplication of the elements `f x` is definable up to elements of `Γ`, then the
multiplication of the elements `γ * f x` is definable. -/
theorem definableOver_inl_mul [Infinite M] (hS : S.inl.range ≤ Subgroup.center E)
    (h : ∀ γ : Γ, L.DefinableOver (univ : Set M) fun p : (X × X) × X =>
      (p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A) ∧ f p.1.1 * f p.1.2 = S.inl γ * f p.2) :
    letI := PlotSpace.discrete L M Γ
    L.DefinableOver (univ : Set M) fun p : ((Γ × X) × (Γ × X)) × (Γ × X) =>
      (p.1.1.2 ∈ A ∧ p.1.2.2 ∈ A ∧ p.2.2 ∈ A) ∧
        S.inl p.1.1.1 * f p.1.1.2 * (S.inl p.1.2.1 * f p.1.2.2) = S.inl p.2.1 * f p.2.2 := by
  let := PlotSpace.discrete L M Γ
  have := isSort_discrete L M Γ
  have := definableMul_discrete L M Γ
  refine (congrArg _ (funext fun p => propext ?_)).mp (.exists_finite fun γ : Γ => .and
    ((h γ).comp (g := fun p : ((Γ × X) × (Γ × X)) × (Γ × X) => ((p.1.1.2, p.1.2.2), p.2.2))
      (by fun_prop)) (?_ : L.DefinableOver (univ : Set M)
        fun p : ((Γ × X) × (Γ × X)) × (Γ × X) => p.1.1.1 * p.1.2.1 * γ = p.2.1))
  · obtain ⟨⟨⟨γ₁, x⟩, ⟨γ₂, y⟩⟩, ⟨γ₃, z⟩⟩ := p
    have h₀ (γ : Γ) (hγ : f x * f y = S.inl γ * f z) :
        S.inl γ₁ * f x * (S.inl γ₂ * f y) = S.inl (γ₁ * γ₂ * γ) * f z := by
      rw [mul_assoc, ← mul_assoc (f x),
        (GroupExtension.commute_inl hS (f x) γ₂).eq, mul_assoc (S.inl γ₂), hγ]
      simp only [map_mul, mul_assoc]
    constructor
    · rintro ⟨γ, ⟨hA, hγ⟩, h₁⟩
      have h₁ : γ₁ * γ₂ * γ = γ₃ := h₁
      exact ⟨hA, h₁ ▸ h₀ γ hγ⟩
    · rintro ⟨⟨hx, hy, hz⟩, h₁⟩
      have h₂ : S.rightHom (f x * f y) = S.rightHom (f z) := by
        have := congrArg S.rightHom (show S.inl γ₁ * f x * (S.inl γ₂ * f y) =
          S.inl γ₃ * f z from h₁)
        simpa using this
      obtain ⟨γ, hγ⟩ := exists_eq_inl_mul S h₂
      exact ⟨γ, ⟨⟨hx, hy, hz⟩, hγ⟩,
        S.inl_injective (mul_right_cancel ((h₀ γ hγ).symm.trans h₁))⟩
  · fun_prop

/-- **Definability by a parametrization.** Let `f` be a map from a definable subset `A` of a sort to
the extension `E` whose image meets every fibre of `E → Q`, such that `E → Q` and the multiplication
are definable in terms of the parameters. Then the extension is definable. -/
theorem isDefinableExt_of_param [IsSort L M X] (hS : S.inl.range ≤ Subgroup.center E)
    (hf : ∀ g, ∃ x ∈ A, S.rightHom (f x) = g)
    (hπ : letI := plots D; L.DefinableOver (univ : Set M) fun p : X × Q =>
      p.1 ∈ A ∧ S.rightHom (f p.1) = p.2)
    (h : ∀ γ : Γ, L.DefinableOver (univ : Set M) fun p : (X × X) × X =>
      (p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A) ∧ f p.1.1 * f p.1.2 = S.inl γ * f p.2) :
    IsDefinableExt D S := by
  cases isEmpty_or_nonempty M with
  | inl hM => exact isDefinableExt_of_isEmpty
  | inr hM =>
    have : Infinite M := NoMaxOrder.infinite
    let := PlotSpace.discrete L M Γ
    have := isSort_discrete L M Γ
    let := plots D
    -- The elements `γ * f x` form a parametrization of `E` by `Γ × A`.
    let A' : Set (Γ × X) := {p | p.2 ∈ A}
    let f' (p : Γ × X) : E := S.inl p.1 * f p.2
    have hf' (e : E) : ∃ p ∈ A', f' p = e := by
      obtain ⟨x, hx, hxe⟩ := hf (S.rightHom e)
      obtain ⟨γ, hγ⟩ := exists_eq_inl_mul S hxe.symm
      exact ⟨(γ, x), hx, hγ.symm⟩
    have h' : L.DefinableOver (univ : Set M) fun p : ((Γ × X) × (Γ × X)) × (Γ × X) =>
        (p.1.1 ∈ A' ∧ p.1.2 ∈ A' ∧ p.2 ∈ A') ∧ f' p.1.1 * f' p.1.2 = f' p.2 :=
      definableOver_inl_mul hS h
    let DE := InterpGroup.ofParam hf' h'
    refine isDefinableExt_of_interpGroup (DE := DE) (isDefinableHom_iff_plots.2 ?_)
    let := plots DE
    have := isSort_plots D
    have h₁ : L.DefinableOver (univ : Set M) fun p : Q × E => S.rightHom p.2 = p.1 := by
      refine (InterpGroup.definableOver_ofParam_iff hf' h' (Y := Q)
        (R := fun q e => S.rightHom e = q)).2 ?_
      simp only [f', map_mul, S.rightHom_inl, one_mul]
      exact hπ.comp (g := fun p : Q × (Γ × X) => (p.2.2, p.1)) (by fun_prop)
    exact .of_graph_sort (h₁.comp (g := fun p : E × Q => (p.2, p.1)) (by fun_prop))

end Param

/-- **Definability by charts.** Let `Q` be covered by finitely many definable sets `V i`, and let
`s i` be a section over `V i`. If the multiplication of `E` is definable in terms of these sections,
then the extension is definable. -/
theorem isDefinableExt_of_charts (hS : S.inl.range ≤ Subgroup.center E) {ι : Type*} [Finite ι]
    {V : ι → Set Q} (hV : ∀ i, D.IsDefinable (V i)) (hcov : ∀ g, ∃ i, g ∈ V i) {s : ι → Q → E}
    (hs : ∀ i, ∀ g ∈ V i, S.rightHom (s i g) = g)
    (h : ∀ i j k, ∀ γ : Γ, IsDefinableRel D D fun g h =>
      (g ∈ V i ∧ h ∈ V j ∧ g * h ∈ V k) ∧ s i g * s j h = S.inl γ * s k (g * h)) :
    IsDefinableExt D S := by
  cases isEmpty_or_nonempty M with
  | inl hM => exact isDefinableExt_of_isEmpty
  | inr hM =>
    have : Infinite M := NoMaxOrder.infinite
    have : Nonempty ι := ⟨(hcov 1).choose⟩
    let := PlotSpace.discrete L M ι
    have := isSort_discrete L M ι
    let := plots D
    have := isSort_plots D
    have := definableMul_plots D
    have hV' (i : ι) : L.DefinableOver (univ : Set M) fun g => g ∈ V i :=
      isDefinable_iff_plots.1 (hV i)
    refine isDefinableExt_of_param hS (X := ι × Q) (A := {p | p.2 ∈ V p.1})
      (f := fun p => s p.1 p.2) (fun g => ?_) ?_ fun γ => ?_
    · obtain ⟨i, hi⟩ := hcov g
      exact ⟨(i, g), hi, hs i g hi⟩
    · refine (congrArg _ (funext fun p => propext ?_)).mp (?_ : L.DefinableOver (univ : Set M)
        fun p : (ι × Q) × Q => p.1.2 ∈ V p.1.1 ∧ p.1.2 = p.2)
      · exact and_congr_right fun hp => by rw [hs _ _ hp]
      · have h₁ : L.DefinableOver (univ : Set M) fun p : ι × (Q × Q) =>
            p.2.1 ∈ V p.1 ∧ p.2.1 = p.2.2 :=
          .of_discrete fun i => .and ((hV' i).comp .fst) (by fun_prop)
        exact h₁.comp (g := fun p : (ι × Q) × Q => (p.1.1, (p.1.2, p.2))) (by fun_prop)
    · have h₁ : L.DefinableOver (univ : Set M) fun p : ι × (ι × (ι × ((Q × Q) × Q))) =>
          ((p.2.2.2.1.1 ∈ V p.1 ∧ p.2.2.2.1.2 ∈ V p.2.1 ∧ p.2.2.2.1.1 * p.2.2.2.1.2 ∈ V p.2.2.1) ∧
            s p.1 p.2.2.2.1.1 * s p.2.1 p.2.2.2.1.2 =
              S.inl γ * s p.2.2.1 (p.2.2.2.1.1 * p.2.2.2.1.2)) ∧
          p.2.2.2.1.1 * p.2.2.2.1.2 = p.2.2.2.2 :=
        .of_discrete fun i => .of_discrete fun j => .of_discrete fun k =>
          .and ((isDefinableRel_iff_plots.1 (h i j k γ)).comp .fst) (by fun_prop)
      refine (congrArg _ (funext fun p => propext ?_)).mp (h₁.comp
        (g := fun p : ((ι × Q) × (ι × Q)) × (ι × Q) =>
          (p.1.1.1, (p.1.2.1, (p.2.1, ((p.1.1.2, p.1.2.2), p.2.2))))) (by fun_prop))
      obtain ⟨⟨⟨i, x⟩, ⟨j, y⟩⟩, ⟨k, z⟩⟩ := p
      constructor
      · rintro ⟨⟨⟨h₁, h₂, h₃⟩, h₄⟩, h₅⟩
        have h₅ : x * y = z := h₅
        subst h₅
        exact ⟨⟨h₁, h₂, h₃⟩, h₄⟩
      · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
        have h₅ : x * y = z := by
          have := congrArg S.rightHom (show s i x * s j y = S.inl γ * s k z from h₄)
          rwa [map_mul, map_mul, S.rightHom_inl, one_mul, hs i x h₁, hs j y h₂, hs k z h₃] at this
        subst h₅
        exact ⟨⟨⟨h₁, h₂, h₃⟩, h₄⟩, rfl⟩

/-! ### Definable structures on the preimages of subgroups -/

variable (D S) in
/-- The function `s` gives a *definable structure* on the preimage of the subgroup `H` in `E`: it is
a section over `H`, and for every `γ ∈ Γ` the relation `s g * s h = γ * s (g * h)` between elements
`g` and `h` of `H` is definable. The values of `s` outside of `H` do not matter. -/
structure IsStructureOn (H : Subgroup Q) (s : Q → E) : Prop where
  rightHom_eq : ∀ g ∈ H, S.rightHom (s g) = g
  definable : ∀ γ : Γ, IsDefinableRel D D fun g h =>
    (g ∈ H ∧ h ∈ H) ∧ s g * s h = S.inl γ * s (g * h)

/-- A definable structure can be restricted to a definable subgroup. -/
theorem IsStructureOn.mono {H H' : Subgroup Q} {s : Q → E} (h : IsStructureOn D S H s)
    (hH' : D.IsDefinable (H' : Set Q)) (hle : H' ≤ H) : IsStructureOn D S H' s := by
  refine ⟨fun g hg => h.rightHom_eq g (hle hg), fun γ => isDefinableRel_iff_plots.2 ?_⟩
  let := plots D
  have h₁ : L.DefinableOver (univ : Set M) fun g => g ∈ H' := isDefinable_iff_plots.1 hH'
  refine (congrArg _ (funext fun p => propext ?_)).mp (.and (.and (h₁.comp .fst) (h₁.comp .snd))
    (isDefinableRel_iff_plots.1 (h.definable γ)))
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨hle h.1.1, hle h.1.2⟩, h.2⟩⟩

/-- A definable structure on the whole group is a definable cocycle. -/
theorem isDefinableExt_of_isStructureOn (hS : S.inl.range ≤ Subgroup.center E) {s : Q → E}
    (h : IsStructureOn D S ⊤ s) : IsDefinableExt D S := by
  refine isDefinableExt_of_charts hS (ι := Unit) (V := fun _ => univ) (s := fun _ => s)
    (fun _ => isDefinable_univ) (fun _ => ⟨(), mem_univ _⟩)
    (fun _ g _ => h.rightHom_eq g (Subgroup.mem_top g)) fun _ _ _ γ => ?_
  convert h.definable γ using 3
  simp

/-- The inclusion of a definable subgroup is definable. -/
theorem definableOver_val {H : Subgroup Q} (hH : D.IsDefinable (H : Set Q)) :
    letI := plots D; letI := plots (D.subgroup H hH)
    L.DefinableOver (univ : Set M) (Subtype.val : H → Q) :=
  isDefinableHom_iff_plots.1 (isDefinableHom_subtype hH)

/-- A definable relation on a definable subgroup is a definable relation on the group. -/
theorem IsDefinableRel.of_subgroup {H : Subgroup Q} {hH : D.IsDefinable (H : Set Q)}
    {R : H → H → Prop} (hR : IsDefinableRel (D.subgroup H hH) (D.subgroup H hH) R) :
    IsDefinableRel D D fun g h => ∃ (hg : g ∈ H) (hh : h ∈ H), R ⟨g, hg⟩ ⟨h, hh⟩ := by
  let := plots D
  let := plots (D.subgroup H hH)
  have := isSort_plots D
  have := isSort_plots (D.subgroup H hH)
  have hval := definableOver_val hH
  have hR' : L.DefinableOver (univ : Set M) fun p : H × H => R p.1 p.2 :=
    isDefinableRel_iff_plots.1 hR
  refine isDefinableRel_iff_plots.2 ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : Q × Q => ∃ q : H × H,
      ((q.1 : Q) = p.1 ∧ (q.2 : Q) = p.2) ∧ R q.1 q.2))
  · constructor
    · rintro ⟨⟨g, h⟩, ⟨h₁, h₂⟩, h₃⟩
      obtain ⟨p₁, p₂⟩ := p
      obtain rfl : (g : Q) = p₁ := h₁
      obtain rfl : (h : Q) = p₂ := h₂
      exact ⟨g.2, h.2, h₃⟩
    · rintro ⟨hg, hh, h₃⟩
      exact ⟨(⟨p.1, hg⟩, ⟨p.2, hh⟩), ⟨rfl, rfl⟩, h₃⟩
  · exact .exists_sort (.and (.and (.eq_sort (hval.comp (.comp .fst .snd)) (.comp .fst .fst))
      (.eq_sort (hval.comp (.comp .snd .snd)) (.comp .snd .fst))) (hR'.comp .snd))

/-- If a definable subgroup is `Nice`, then its preimage has a definable structure. -/
theorem exists_isStructureOn (hS : S.inl.range ≤ Subgroup.center E) {H : Subgroup Q}
    {hH : D.IsDefinable (H : Set Q)} (h : Nice (D.subgroup H hH)) :
    ∃ s : Q → E, IsStructureOn D S H s := by
  classical
  obtain ⟨σ, -, hσ⟩ := h.isDefinableExt Γ _ (S.pullback H.subtype)
    (S.range_pullback_inl_le_center H.subtype hS)
  let s (g : Q) : E := if hg : g ∈ H then (σ ⟨g, hg⟩ : H × E).2 else 1
  have hs (g : H) : s g = (σ g : H × E).2 := dite_eq_left g.2
  have h₁ (g : H) : (σ g : H × E).1 = g :=
    (S.pullback_rightHom_apply H.subtype _).symm.trans (σ.rightInverse_rightHom g)
  refine ⟨s, fun g hg => ?_, fun γ => ?_⟩
  · have h₂ := (S.mem_pullbackSubgroup H.subtype).1 (σ ⟨g, hg⟩).2
    rw [h₁] at h₂
    rw [hs ⟨g, hg⟩]
    exact h₂.symm
  · convert (hσ γ).of_subgroup using 3 with g h
    have h₂ (g h : H) : σ g * σ h = (S.pullback H.subtype).inl γ * σ (g * h) ↔
        s g * s h = S.inl γ * s (g * h : H) := by
      rw [hs, hs, hs]
      constructor
      · intro h₃
        have := congrArg (fun x : S.pullbackSubgroup H.subtype => (x : H × E).2) h₃
        simpa using this
      · intro h₃
        refine Subtype.ext (Prod.ext ?_ ?_)
        · have h₄ : (σ g : H × E).1 * (σ h : H × E).1 =
              1 * (σ (g * h) : H × E).1 := by rw [h₁, h₁, h₁, one_mul]
          simpa using h₄
        · simpa using h₃
    constructor
    · rintro ⟨⟨hg, hh⟩, h₃⟩
      exact ⟨hg, hh, (h₂ ⟨g, hg⟩ ⟨h, hh⟩).2 h₃⟩
    · rintro ⟨hg, hh, h₃⟩
      exact ⟨⟨hg, hh⟩, (h₂ ⟨g, hg⟩ ⟨h, hh⟩).1 h₃⟩

/-! ### Uniqueness of the definable structure -/

/-- The multiplication of `E` in terms of a definable structure. -/
theorem IsStructureOn.definableOver_mul {H : Subgroup Q} {s : Q → E} (h : IsStructureOn D S H s)
    (γ : Γ) : letI := plots D; L.DefinableOver (univ : Set M) fun p : (Q × Q) × Q =>
      (p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ p.2 ∈ H) ∧ s p.1.1 * s p.1.2 = S.inl γ * s p.2 := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  refine (congrArg _ (funext fun p => propext ?_)).mp (.and
    ((isDefinableRel_iff_plots.1 (h.definable γ)).comp (g := fun p : (Q × Q) × Q => p.1)
      (by fun_prop)) (?_ : L.DefinableOver (univ : Set M)
        fun p : (Q × Q) × Q => p.1.1 * p.1.2 = p.2))
  · obtain ⟨⟨x, y⟩, z⟩ := p
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, h₁⟩, h₂⟩
      have h₂ : x * y = z := h₂
      subst h₂
      exact ⟨⟨hx, hy, H.mul_mem hx hy⟩, h₁⟩
    · rintro ⟨⟨hx, hy, hz⟩, h₁⟩
      have h₂ : x * y = z := by
        have := congrArg S.rightHom (show s x * s y = S.inl γ * s z from h₁)
        rwa [map_mul, map_mul, S.rightHom_inl, one_mul, h.rightHom_eq x hx, h.rightHom_eq y hy,
          h.rightHom_eq z hz] at this
      subst h₂
      exact ⟨⟨⟨hx, hy⟩, h₁⟩, rfl⟩
  · fun_prop

variable (S) in
/-- The group of all pairs of elements of `E` that have the same image in `Q`, and this image
belongs to `H`. -/
def pairs (H : Subgroup Q) : Subgroup (E × E) :=
  (S.rightHom.comp (MonoidHom.fst E E)).eqLocus (S.rightHom.comp (MonoidHom.snd E E)) ⊓
    H.comap (S.rightHom.comp (MonoidHom.fst E E))

omit [Finite Γ] in
theorem mem_pairs {H : Subgroup Q} {p : E × E} :
    p ∈ pairs S H ↔ S.rightHom p.1 = S.rightHom p.2 ∧ S.rightHom p.1 ∈ H := Iff.rfl

/-- **Uniqueness of the definable structure.** Two definable structures on the preimage of `H`
differ by a definable function from `H` to `Γ`, if every subgroup of finite index of a finite
extension of `H` is definable. -/
theorem IsStructureOn.isDefinable_eq (hS : S.inl.range ≤ Subgroup.center E) {H : Subgroup Q}
    {hH : D.IsDefinable (H : Set Q)} (hU : FiniteIndexDefinable (D.subgroup H hH)) {s s' : Q → E}
    (h : IsStructureOn D S H s) (h' : IsStructureOn D S H s') (γ : Γ) :
    D.IsDefinable {g | g ∈ H ∧ s g = S.inl γ * s' g} := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM => exact definable_of_isEmpty _
  | inr hM =>
    have : Infinite M := NoMaxOrder.infinite
    let := PlotSpace.discrete L M Γ
    have := isSort_discrete L M Γ
    let := plots D
    have := isSort_plots D
    have hH' : L.DefinableOver (univ : Set M) fun g => g ∈ H := isDefinable_iff_plots.1 hH
    -- A parametrization of the group of pairs.
    let A : Set ((Γ × Γ) × Q) := {x | x.2 ∈ H}
    let f₀ (x : (Γ × Γ) × Q) : E × E := (S.inl x.1.1 * s x.2, S.inl x.1.2 * s' x.2)
    have hf₀ (x : (Γ × Γ) × Q) (hx : x ∈ A) : f₀ x ∈ pairs S H := by
      have h₁ : S.rightHom (s x.2) = x.2 := h.rightHom_eq _ hx
      have h₂ : S.rightHom (s' x.2) = x.2 := h'.rightHom_eq _ hx
      refine mem_pairs.2 ⟨?_, ?_⟩
      · simp [f₀, h₁, h₂]
      · have : S.rightHom (f₀ x).1 = x.2 := by simp [f₀, h₁]
        rw [this]
        exact hx
    let f (x : (Γ × Γ) × Q) : pairs S H := if hx : x ∈ A then ⟨f₀ x, hf₀ x hx⟩ else 1
    have hfval (x : (Γ × Γ) × Q) (hx : x ∈ A) : (f x : E × E) = f₀ x :=
      congrArg Subtype.val (dite_eq_left hx)
    have hf (y : pairs S H) : ∃ x ∈ A, f x = y := by
      obtain ⟨⟨e, e'⟩, he⟩ := y
      obtain ⟨h₁, h₂⟩ := mem_pairs.1 he
      obtain ⟨γ₁, h₃⟩ := exists_eq_inl_mul S (h.rightHom_eq _ h₂).symm
      obtain ⟨γ₂, h₄⟩ := exists_eq_inl_mul S (h₁.symm.trans (h'.rightHom_eq _ h₂).symm)
      refine ⟨((γ₁, γ₂), S.rightHom e), h₂, Subtype.ext ((hfval _ h₂).trans ?_)⟩
      exact Prod.ext h₃.symm h₄.symm
    have hmul : L.DefinableOver (univ : Set M) fun p : (((Γ × Γ) × Q) × ((Γ × Γ) × Q)) ×
        ((Γ × Γ) × Q) => (p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A) ∧ f p.1.1 * f p.1.2 = f p.2 := by
      have h₁ := definableOver_inl_mul (A := (H : Set Q)) hS h.definableOver_mul
      have h₂ := definableOver_inl_mul (A := (H : Set Q)) hS h'.definableOver_mul
      refine (congrArg _ (funext fun p => propext ?_)).mp (.and
        (h₁.comp (g := fun p : (((Γ × Γ) × Q) × ((Γ × Γ) × Q)) × ((Γ × Γ) × Q) =>
          (((p.1.1.1.1, p.1.1.2), (p.1.2.1.1, p.1.2.2)), (p.2.1.1, p.2.2))) (by fun_prop))
        (h₂.comp (g := fun p : (((Γ × Γ) × Q) × ((Γ × Γ) × Q)) × ((Γ × Γ) × Q) =>
          (((p.1.1.1.2, p.1.1.2), (p.1.2.1.2, p.1.2.2)), (p.2.1.2, p.2.2))) (by fun_prop)))
      obtain ⟨⟨x, y⟩, z⟩ := p
      constructor
      · rintro ⟨⟨⟨hx, hy, hz⟩, h₃⟩, -, h₄⟩
        refine ⟨⟨hx, hy, hz⟩, Subtype.ext ?_⟩
        rw [Subgroup.coe_mul, hfval x hx, hfval y hy, hfval z hz]
        exact Prod.ext h₃ h₄
      · rintro ⟨⟨hx, hy, hz⟩, h₃⟩
        have h₃ : (f x : E × E) * f y = f z := congrArg Subtype.val h₃
        rw [hfval x hx, hfval y hy, hfval z hz] at h₃
        exact ⟨⟨⟨hx, hy, hz⟩, congrArg Prod.fst h₃⟩, ⟨hx, hy, hz⟩, congrArg Prod.snd h₃⟩
    let DP := InterpGroup.ofParam hf hmul
    -- The projection to `H`.
    let ψ : pairs S H →* H :=
      ((S.rightHom.comp (MonoidHom.fst E E)).comp (pairs S H).subtype).codRestrict H
        fun p => (mem_pairs.1 p.2).2
    have hψ (p : pairs S H) : (ψ p : Q) = S.rightHom (p : E × E).1 := rfl
    have hψs : Function.Surjective ψ := fun g => by
      refine ⟨f ((1, 1), g), Subtype.ext ?_⟩
      rw [hψ, hfval _ g.2]
      simp [f₀, h.rightHom_eq g g.2]
    have hψD : IsDefinableHom DP (D.subgroup H hH) ψ := by
      let := plots DP
      let := plots (D.subgroup H hH)
      have := isSort_plots (D.subgroup H hH)
      have hval := definableOver_val hH
      refine isDefinableHom_iff_plots.2 (.of_graph_sort ?_)
      have h₁ : L.DefinableOver (univ : Set M) fun p : H × pairs S H => ψ p.2 = p.1 := by
        refine (InterpGroup.definableOver_ofParam_iff hf hmul (Y := H)
          (R := fun q p => ψ p = q)).2 ?_
        refine (congrArg _ (funext fun p => propext ?_)).mp (.eq_sort
          (.comp .snd .snd) (hval.comp .fst) : L.DefinableOver (univ : Set M)
            fun p : H × ((Γ × Γ) × Q) => p.2.2 = p.1)
        have h₂ (hp : p.2 ∈ A) : (ψ (f p.2) : Q) = p.2.2 := by
          rw [hψ, hfval _ hp]
          simp [f₀, h.rightHom_eq _ hp]
        constructor
        · intro hp
          have hpA : p.2 ∈ A := by
            change p.2.2 ∈ H
            rw [hp]
            exact p.1.2
          exact ⟨hpA, Subtype.ext ((h₂ hpA).trans hp)⟩
        · rintro ⟨hpA, hp⟩
          rw [← h₂ hpA, hp]
      exact h₁.comp (g := fun p : pairs S H × H => (p.2, p.1)) (by fun_prop)
    have hψf : Finite ψ.ker := by
      have h₁ : ((ψ.ker.map (pairs S H).subtype : Subgroup (E × E)) : Set (E × E)).Finite := by
        refine ((finite_fibre S 1).prod (finite_fibre S 1)).subset ?_
        rintro _ ⟨p, hp, rfl⟩
        have h₂ : S.rightHom (p : E × E).1 = 1 := congrArg Subtype.val hp
        exact ⟨h₂, (mem_pairs.1 p.2).1.symm.trans h₂⟩
      have := h₁.to_subtype
      exact Finite.of_injective (fun p : ψ.ker => (⟨((p : pairs S H) : E × E), ⟨p, p.2, rfl⟩⟩ :
        ((ψ.ker.map (pairs S H).subtype : Subgroup (E × E)) : Set (E × E))))
          fun p q hpq => Subtype.ext (Subtype.ext (congrArg (fun x :
            ((ψ.ker.map (pairs S H).subtype : Subgroup (E × E)) : Set (E × E)) => (x : E × E)) hpq))
    -- The diagonal has finite index.
    have hδ (p : pairs S H) : ∃ γ, (p : E × E).1 * (p : E × E).2⁻¹ = S.inl γ := by
      obtain ⟨γ, hγ⟩ := exists_eq_inl_mul S (mem_pairs.1 p.2).1
      exact ⟨γ, by rw [hγ, mul_inv_cancel_right]⟩
    let δ : pairs S H →* E := MonoidHom.mk' (fun p => (p : E × E).1 * (p : E × E).2⁻¹)
      fun p q => by
        obtain ⟨γ, hγ⟩ := hδ q
        have h₁ : ((p * q : pairs S H) : E × E).1 * ((p * q : pairs S H) : E × E).2⁻¹ =
            (p : E × E).1 * ((q : E × E).1 * (q : E × E).2⁻¹) * (p : E × E).2⁻¹ := by
          simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_assoc]
        rw [h₁, hγ, mul_assoc, ← (GroupExtension.commute_inl hS (p : E × E).2⁻¹ γ).eq, mul_assoc]
    have hδker (p : pairs S H) : p ∈ δ.ker ↔ (p : E × E).1 = (p : E × E).2 := mul_inv_eq_one
    have hδr : Finite δ.range := by
      refine ((Set.finite_range S.inl).subset ?_).to_subtype
      rintro _ ⟨p, rfl⟩
      obtain ⟨γ, hγ⟩ := hδ p
      exact ⟨γ, hγ.symm⟩
    have hΔD : DP.IsDefinable (δ.ker : Set (pairs S H)) :=
      hU _ DP ψ hψs hψD hψf δ.ker (Subgroup.finiteIndex_ker δ)
    let := plots DP
    have h₁ : L.DefinableOver (univ : Set M) fun p : Q × pairs S H => p.2 ∈ δ.ker :=
      (isDefinable_iff_plots.1 hΔD).comp .snd
    have h₂ := (InterpGroup.definableOver_ofParam_iff hf hmul (Y := Q)
      (R := fun _ p => p ∈ δ.ker)).1 h₁
    refine isDefinable_iff_plots.2 ((congrArg _ (funext fun g => propext ?_)).mp (h₂.comp
      (g := fun g : Q => (g, (((1 : Γ), γ), g))) (by fun_prop)))
    refine and_congr_right fun hg => ?_
    rw [hδker, hfval _ hg]
    simp [f₀]

end P0109.General
