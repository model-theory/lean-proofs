module

public import Formalized.P0112.GraphData

/-!
# The composed function

Let a function in a family with `k` degrees of freedom be given (`FirstOrder.Language.GraphData`):
at the generic argument `y` it has the value `z`, and it is determined by its values `t₁, …, tₖ` at
fixed arguments. We let the values `tᵢ` and the coordinates of `y` be functions of a new argument
`x`. All these functions are copies of the given one: they have the parameters `τᵢ(B)`, where `τᵢ`
is an automorphism over `C` that maps the graph point `(y, z)` to `(x, sᵢ)`, and `s` consists of the
`tᵢ` and the coordinates of `y`. Then `z` becomes a function of `x`.

* `FirstOrder.Language.Columns`: these data, and the independences between them.
* `FirstOrder.Language.GraphData.exists_arg`: the new argument. This uses the independence theorem
  over the model `C`. The new graph point `(x, z)` has the same type over `C` as `(y, z)`.
* `FirstOrder.Language.GraphData.exists_columns`: the new argument and the new functions exist.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {C : Set 𝕄} {ρ : Type u₁}
  {x₀ : ρ → 𝕄} {σ : Type u₂} {z₀ : σ} {k : ℕ} {κ : Cardinal.{w}}

/-- The first values of a function and the coordinates of the generic argument. -/
def GraphData.s (G : L.GraphData κ C x₀ z₀ k) : Fin k ⊕ {s // s ≠ z₀} → ρ → 𝕄 :=
  Sum.elim G.t fun s => G.q s

/-- The set of the parameters of the composed function. -/
def GraphData.params (G : L.GraphData κ C x₀ z₀ k) (τ : Fin k ⊕ {s // s ≠ z₀} → 𝕄 ≃[L] 𝕄) :
    Set 𝕄 :=
  C ∪ G.F ∪ ⋃ i, τ i '' G.B

/-- The new argument and the new functions. -/
structure Columns (G : L.GraphData κ C x₀ z₀ k) where
  /-- The new graph point. Its coordinates with index different from `z₀` form the new argument. -/
  x : σ → ρ → 𝕄
  /-- The automorphisms that give the new functions. -/
  τ : Fin k ⊕ {s // s ≠ z₀} → 𝕄 ≃[L] 𝕄
  x_value : x z₀ = G.q z₀
  /-- The new graph point has the same type over `C` as the old one. -/
  conjOver : L.ConjOver C (fun p : σ × ρ => G.q p.1 p.2) fun p => x p.1 p.2
  fixes (i : Fin k ⊕ {s // s ≠ z₀}) : (τ i).Fixes C
  comp_arg (i : Fin k ⊕ {s // s ≠ z₀}) (s : σ) (hs : s ≠ z₀) : τ i ∘ G.q s = x s
  comp_value (i : Fin k ⊕ {s // s ≠ z₀}) : τ i ∘ G.q z₀ = G.s i
  /-- The new argument is independent from the parameters of the composed function. -/
  forkIndep_args : L.ForkIndep C (argsOf z₀ x) (G.params τ)
  /-- The parameters of the new functions are independent. -/
  indepFam : L.IndepFam C fun o : Option (Fin k ⊕ {s // s ≠ z₀}) =>
    o.elim G.F fun i => τ i '' G.B
  /-- The value of a new function depends only on its own parameters and the argument. -/
  forkIndep_row (i : Fin k ⊕ {s // s ≠ z₀}) :
    L.ForkIndep (τ i '' G.B) (argsOf z₀ x ∪ range (G.s i)) (G.params τ)
  /-- The value of the given function depends only on its parameters and its argument. -/
  forkIndep_value : L.ForkIndep (G.B ∪ argsOf z₀ G.q) (range (G.q z₀)) (G.params τ ∪ argsOf z₀ x)

theorem GraphData.conjOver_s (G : L.GraphData κ C x₀ z₀ k) (i : Fin k ⊕ {s // s ≠ z₀}) :
    L.ConjOver C x₀ (G.s i) := by
  rcases i with i | s
  exacts [G.conjOver_t i, G.conjOver_q s]

theorem GraphData.range_s_subset (G : L.GraphData κ C x₀ z₀ k) (i : Fin k ⊕ {s // s ≠ z₀}) :
    range (G.s i) ⊆ G.B ∪ argsOf z₀ G.q := by
  rcases i with i | s
  · exact (G.t_subset i).trans subset_union_left
  · exact (subset_biUnion_of_mem (u := fun s => range (G.q s)) s.2).trans subset_union_right

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C]
  [SmallerThan κ ρ] [Finite σ]

/-- The first values and the coordinates of the generic argument are free over the fixed
arguments. -/
theorem GraphData.isFree_s (G : L.GraphData κ C x₀ z₀ k) : L.IsFree C G.F G.s := by
  have := G.smallerThan_B
  have : SmallerThan κ G.F := .of_subset G.F_subset
  have hF := G.F_subset
  have h₁ := G.isFree_t.forkIndep_iUnion
  have h₂ := G.isFree_args.forkIndep_iUnion
  have hT : (⋃ i, range (G.t i)) ⊆ G.B := iUnion_subset G.t_subset
  have h₃ : L.IndepFam C fun i => range (G.s i) := by
    convert G.isFree_t.indepFam.sum G.isFree_args.indepFam (by indep only [h₂, hT]) with i
    cases i <;> rfl
  refine h₃.isFree ?_
  have h₄ : (⋃ i, range (G.s i)) = (⋃ i, range (G.t i)) ∪
      ⋃ s : {s // s ≠ z₀}, range (G.q s) := by
    rw [iUnion_sum]
    rfl
  rw [h₄]
  indep only [h₁, h₂, hT, hF]

variable [IsModelSet L C]

/-- **The new argument.** There is one argument `x` such that each `sᵢ` is the value at `x` of a
copy of the given function, and such that `x` together with the old value `z` has the same type as
the old graph point. -/
theorem GraphData.exists_arg (G : L.GraphData κ C x₀ z₀ k) :
    ∃ x : σ → ρ → 𝕄, x z₀ = G.q z₀ ∧
      L.ForkIndep C (argsOf z₀ x) (G.B ∪ ⋃ s, range (G.q s)) ∧
      (∃ ν : 𝕄 ≃[L] 𝕄, ν.Fixes C ∧ (∀ s ≠ z₀, ν ∘ G.q s = x s) ∧ ν ∘ G.q z₀ = G.q z₀) ∧
      ∀ i, ∃ ν : 𝕄 ≃[L] 𝕄, ν.Fixes C ∧ (∀ s ≠ z₀, ν ∘ G.q s = x s) ∧ ν ∘ G.q z₀ = G.s i := by
  classical
  have := G.smallerThan_B
  -- conjugates of `z`
  have hz (i : Fin k ⊕ {s // s ≠ z₀}) : ∃ ν : 𝕄 ≃[L] 𝕄, ν.Fixes C ∧ ν ∘ G.q z₀ = G.s i :=
    (G.conjOver_q z₀).symm.trans (G.conjOver_s i)
  by_cases hσ : ∃ s, s ≠ z₀
  swap
  · -- if there are no arguments, there is nothing to do
    have hs (s : σ) : s = z₀ := by_contra fun h => hσ ⟨s, h⟩
    refine ⟨G.q, rfl, ?_, ⟨.refl L 𝕄, .refl C, fun s _ => rfl, rfl⟩, fun i => ?_⟩
    · have : argsOf z₀ G.q = ∅ := by simp [argsOf, hs]
      rw [this]
      exact forkIndep_of_subset (empty_subset _) _
    · obtain ⟨ν, hν, h⟩ := hz i
      exact ⟨ν, hν, fun s h => absurd (hs s) h, h⟩
  choose ν hν hνz using hz
  -- the points `sᵢ` and `z` are independent over `C`
  have hq := G.isFree_sum hσ
  let u : Option (Fin k ⊕ {s // s ≠ z₀}) → Set 𝕄 := fun o =>
    o.elim (range (G.q z₀)) fun i => range (G.s i)
  have hu : L.IndepFam C u := by
    have := hq.indepFam.comp_injective
      (f := fun o : Option (Fin k ⊕ {s // s ≠ z₀}) => o.elim (Sum.inr z₀) (Sum.map id Subtype.val))
      (by
        rintro (_ | i | s) (_ | i' | s') h
        all_goals simp_all [Subtype.ext_iff, eq_comm]
        exacts [absurd h.symm s'.2, absurd h s.2.symm])
    refine this.mono ?_
    rintro (_ | i | s) <;> exact Subset.rfl
  have hsmall : ∀ o, SmallerThan κ ↥(u o) := by
    rintro (_ | i) <;> dsimp only [u, Option.elim] <;> infer_instance
  -- the argument `y` is independent from `z`
  let y₀ : {s // s ≠ z₀} × ρ → 𝕄 := fun p => G.q p.1 p.2
  have hyz : L.ForkIndep C (range y₀) (range (G.q z₀)) := by
    rw [range_args]
    refine (hq.indepFam.comp_injective (f := Sum.inr) Sum.inr_injective).forkIndep
      (s := {z₀}ᶜ) (t := {z₀}) disjoint_compl_left Subset.rfl ?_
    rw [biUnion_singleton]
    exact subset_union_right
  -- the independence theorem
  obtain ⟨y', -, hy', hind⟩ := hu.exists_conjOver (x₀ := y₀)
    (x := fun o => o.elim y₀ fun i => ν i ∘ y₀) (by
      rintro (_ | i)
      exacts [.refl _ _, ⟨ν i, hν i, rfl⟩]) (by
      rintro (_ | i)
      · exact hyz
      · have := hyz.image_of_fixes forkSmall_isInvariant (hν i)
        rwa [← range_comp, ← range_comp, hνz i] at this)
  -- a copy of the new argument that is independent from everything
  obtain ⟨ω, hω, hext⟩ := IndepOf.exists_fixes (forkSmall_isIdealAt C) hind
    (G.B ∪ ⋃ s, range (G.q s))
  let x (s : σ) : ρ → 𝕄 := if h : s = z₀ then G.q z₀ else fun r => ω (y' (⟨s, h⟩, r))
  have hx (s : σ) (h : s ≠ z₀) (r : ρ) : x s r = ω (y' (⟨s, h⟩, r)) := by simp [x, h]
  have hxargs : argsOf z₀ x = ω '' range y' := by
    rw [← range_args, ← range_comp]
    exact congrArg range (funext fun p => hx p.1 p.1.2 p.2)
  have hω' (o : Option (Fin k ⊕ {s // s ≠ z₀})) : ω.Fixes (C ∪ u o) :=
    hω.mono (union_subset_union_right C (subset_iUnion u o))
  refine ⟨x, by simp [x], ?_, ?_, fun i => ?_⟩
  · rw [hxargs]
    exact hext.mono_right subset_union_right
  · obtain ⟨μ, hμ, hμy⟩ := hy' none
    have h : (ω.comp μ).Fixes (C ∪ u none) := (hω' none).comp hμ
    refine ⟨ω.comp μ, h.mono subset_union_left, fun s hs => funext fun r => ?_,
      h.comp_eq fun r => .inr ⟨r, rfl⟩⟩
    rw [hx s hs]
    exact congrArg ω (congr_fun hμy (⟨s, hs⟩, r))
  · obtain ⟨μ, hμ, hμy⟩ := hy' (some i)
    have h : (ω.comp μ).Fixes (C ∪ u (some i)) := (hω' (some i)).comp hμ
    refine ⟨(ω.comp μ).comp (ν i), (h.mono subset_union_left).comp (hν i),
      fun s hs => funext fun r => ?_, ?_⟩
    · rw [hx s hs]
      exact congrArg ω (congr_fun hμy (⟨s, hs⟩, r))
    · rw [Equiv.comp_comp, hνz i]
      exact h.comp_eq fun r => .inr ⟨r, rfl⟩

/-- The new argument and the new functions exist if `C` is a model. -/
theorem GraphData.exists_columns (G : L.GraphData κ C x₀ z₀ k) : Nonempty (Columns G) := by
  classical
  have := G.smallerThan_B
  have hF : SmallerThan κ G.F := .of_subset G.F_subset
  have hFB := G.F_subset
  have hCB := G.base_subset
  obtain ⟨x, hxz, hX, ⟨μ, hμ, hμx, hμz⟩, hν⟩ := G.exists_arg
  choose ν hν hνx hνz using hν
  -- `X` is the set of entries of the new argument, and `Y` and `Z` are those of `y` and `z`
  set X : Set 𝕄 := argsOf z₀ x with hX_def
  set Y : Set 𝕄 := argsOf z₀ G.q with hY_def
  set Z : Set 𝕄 := range (G.q z₀) with hZ_def
  have hXsmall : SmallerThan κ X := inferInstance
  have hYsmall : SmallerThan κ Y := inferInstance
  rw [iUnion_range_eq (z₀ := z₀)] at hX
  have hsBY (i : Fin k ⊕ {s // s ≠ z₀}) : range (G.s i) ⊆ G.B ∪ Y := G.range_s_subset i
  -- the parameters of the new functions, independent from everything
  obtain ⟨τ, hτ, hatt⟩ := exists_attached (L := L) (C := C ∪ X) (W := G.B ∪ X ∪ Y ∪ Z)
    (u := fun i => range (G.s i)) (v := fun i => ν i '' G.B) fun i => (hsBY i).trans (by
      rintro a (ha | ha)
      exacts [.inl (.inl (.inl ha)), .inl (.inr ha)])
  let β (i : Fin k ⊕ {s // s ≠ z₀}) : 𝕄 ≃[L] 𝕄 := (τ i).comp (ν i)
  let P (i : Fin k ⊕ {s // s ≠ z₀}) : Set 𝕄 := β i '' G.B
  have hPsmall (i : Fin k ⊕ {s // s ≠ z₀}) : SmallerThan κ ↥(P i) := inferInstance
  have hβ (i : Fin k ⊕ {s // s ≠ z₀}) : (β i).Fixes C :=
    ((hτ i).mono (subset_union_left.trans subset_union_left)).comp (hν i)
  have hβx (i : Fin k ⊕ {s // s ≠ z₀}) (s : σ) (hs : s ≠ z₀) : β i ∘ G.q s = x s := by
    rw [Equiv.comp_comp, hνx i s hs]
    exact ((hτ i).mono (subset_union_right.trans subset_union_left)).comp_eq
      fun r => mem_iUnion₂.2 ⟨s, hs, r, rfl⟩
  have hβz (i : Fin k ⊕ {s // s ≠ z₀}) : β i ∘ G.q z₀ = G.s i := by
    rw [Equiv.comp_comp, hνz i]
    exact ((hτ i).mono subset_union_right).comp_eq fun r => ⟨r, rfl⟩
  have hCP (i : Fin k ⊕ {s // s ≠ z₀}) : C ⊆ P i := by
    rw [← (hβ i).image_eq (C := C)]
    exact image_mono hCB
  replace hatt (i : Fin k ⊕ {s // s ≠ z₀}) : L.ForkIndep (C ∪ X ∪ range (G.s i)) (P i)
      (G.B ∪ X ∪ Y ∪ Z ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin k ⊕ {s // s ≠ z₀})), P j) := by
    have := hatt i
    simp only [← Equiv.image_comp] at this
    exact this
  -- the fixed arguments and the values with their functions are independent over the new argument
  let u : Option (Fin k ⊕ {s // s ≠ z₀}) → Set 𝕄 := fun o => o.elim G.F fun i => range (G.s i)
  let v : Option (Fin k ⊕ {s // s ≠ z₀}) → Set 𝕄 := fun o => o.elim ∅ P
  let w : Option (Fin k ⊕ {s // s ≠ z₀}) → Set 𝕄 := fun o => o.elim G.F P
  have hu : ∀ o, SmallerThan κ ↥(u o) := by
    rintro (_ | i) <;> dsimp only [u, Option.elim] <;> infer_instance
  have hv : ∀ o, SmallerThan κ ↥(v o) := by
    rintro (_ | i) <;> dsimp only [v, Option.elim] <;> infer_instance
  have hw : ∀ o, SmallerThan κ ↥(w o) := by
    rintro (_ | i) <;> dsimp only [w, Option.elim] <;> infer_instance
  have huBY (o : Option (Fin k ⊕ {s // s ≠ z₀})) : u o ⊆ G.B ∪ Y := by
    rcases o with _ | i
    exacts [hFB.trans subset_union_left, hsBY i]
  have h₁ : L.IndepFam (C ∪ X) u := by
    refine IndepFam.ascend G.isFree_s (ForkIndep.symm (hX.mono_right (iUnion_subset fun o =>
      (huBY o).trans ?_)))
    exact union_subset_union_right _ subset_union_right
  have h₂ : L.IndepFam (C ∪ X) fun o => u o ∪ v o := by
    refine h₁.attach ?_
    rintro (_ | i)
    · exact forkIndep_of_subset (empty_subset _) _
    · refine (hatt i).mono_right (iUnion₂_subset ?_)
      rintro o ho
      refine union_subset ((huBY o).trans ?_) ?_
      · rintro a (ha | ha)
        exacts [.inl (.inl (.inl (.inl ha))), .inl (.inl (.inr ha))]
      · rcases o with _ | j
        · exact empty_subset _
        · exact (subset_biUnion_of_mem (u := P) (show j ∈ ({i}ᶜ : Set _) from
            fun h => ho (congrArg some h))).trans subset_union_right
  -- they are also independent over `C`, and independent from the new argument
  have h₃ : L.IndepFam C w ∧ L.ForkIndep C (⋃ o, w o) X := by
    refine IndepFam.descend (h₂.mono ?_) ?_
    · rintro (_ | i)
      exacts [subset_union_left, subset_union_right]
    · rintro (_ | i)
      · exact ForkIndep.symm (hX.mono_right (hFB.trans subset_union_left))
      · have h := G.isFree_args.forkIndep_iUnion.image_of_fixes forkSmall_isInvariant (hβ i)
        rw [← argsOf_eq_iUnion, image_argsOf, argsOf_congr (hβx i)] at h
        exact ForkIndep.symm h
  have hparams : G.params β ⊆ C ∪ ⋃ o, w o := by
    refine union_subset (union_subset_union_right C (subset_iUnion w none)) ?_
    exact (iUnion_subset fun i => subset_iUnion w (some i)).trans subset_union_right
  refine ⟨{
    x := x
    τ := β
    x_value := hxz
    conjOver := ⟨μ, hμ, funext fun p => ?_⟩
    fixes := hβ
    comp_arg := hβx
    comp_value := hβz
    forkIndep_args := (ForkIndep.symm h₃.2).mono Subset.rfl hparams
    indepFam := h₃.1
    forkIndep_row := fun i => ?_
    forkIndep_value := ?_ }⟩
  · by_cases hp : p.1 = z₀
    · have := congr_fun hμz p.2
      simp only [Function.comp_apply] at this ⊢
      rw [hp, hxz]
      exact this
    · exact congr_fun (hμx p.1 hp) p.2
  · -- a row is independent from the other rows
    have hi : Disjoint {some i} ({some i}ᶜ : Set (Option (Fin k ⊕ {s // s ≠ z₀}))) :=
      disjoint_compl_right
    have a₁ : L.ForkIndep (C ∪ X) (range (G.s i) ∪ P i) (⋃ o ∈ ({some i}ᶜ : Set _), w o) := by
      refine h₂.forkIndep hi (by simp [u, v]) (Subset.trans ?_ subset_union_right)
      refine iUnion₂_mono fun o _ => ?_
      rcases o with _ | j
      exacts [subset_union_left, subset_union_right]
    have a₂ : L.ForkIndep C X (⋃ o ∈ ({some i}ᶜ : Set _), w o) :=
      (ForkIndep.symm h₃.2).mono_right (iUnion₂_subset fun o _ => subset_iUnion w o)
    have hCi := hCP i
    have a₃ : L.ForkIndep (P i) (X ∪ range (G.s i)) (⋃ o ∈ ({some i}ᶜ : Set _), w o) := by
      indep only [a₁, a₂, hCi]
    refine a₃.mono Subset.rfl (hparams.trans (union_subset (hCi.trans subset_union_left) ?_))
    refine iUnion_subset fun o => ?_
    by_cases ho : o = some i
    · subst ho
      exact subset_union_left
    · exact (subset_biUnion_of_mem (u := w) ho).trans subset_union_right
  · -- we add the new functions one after the other
    have key (F : Finset (Fin k ⊕ {s // s ≠ z₀})) :
        L.ForkIndep (G.B ∪ Y) Z (X ∪ ⋃ i ∈ (F : Set (Fin k ⊕ {s // s ≠ z₀})), P i) := by
      induction F using Finset.induction_on with
      | empty =>
        have : L.ForkIndep (G.B ∪ Y) Z X := by indep only [hX, hCB]
        simpa using this
      | insert m F hm ih =>
        have hm' : L.ForkIndep (C ∪ X ∪ range (G.s m)) (P m)
            (G.B ∪ X ∪ Y ∪ Z ∪ ⋃ i ∈ (F : Set (Fin k ⊕ {s // s ≠ z₀})), P i) :=
          (hatt m).mono_right (union_subset_union_right _ (biUnion_subset_biUnion_left
            fun i hi => ne_of_mem_of_not_mem hi hm))
        have hsm := hsBY m
        rw [Finset.coe_insert, biUnion_insert]
        indep only [ih, hm', hsm, hCB]
    obtain ⟨_⟩ := nonempty_fintype σ
    refine (key Finset.univ).mono Subset.rfl (union_subset (union_subset (union_subset ?_ ?_) ?_)
      ?_)
    · exact (hCB.trans subset_union_left).trans subset_union_left
    · exact (hFB.trans subset_union_left).trans subset_union_left
    · refine iUnion_subset fun i => Subset.trans ?_ (subset_union_right.trans subset_union_right)
      exact subset_biUnion_of_mem (u := P) (Finset.mem_coe.2 (Finset.mem_univ i))
    · exact subset_union_left.trans subset_union_right

end FirstOrder.Language
