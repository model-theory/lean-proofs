module

public import Formalized.Common.InterpGroupParam
public import Formalized.P0109.General.OMinimal.Sorts
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Order.Filter.Tendsto

/-!
# Groups with a definable piece

Let `π : E → Q` be a homomorphism from an abstract group to a group that is a sort of the structure
`M`. Let `F` be a proper filter on `Q` that is invariant under right translations, and let `W ∈ F`.
Suppose that `f : Z₀ → E` is a parametrization of the preimage of `W` by a sort `Z₀`.

We consider maps `g` from a sort `Z` to `E`. Such a map is *good* (`IsGood`), if the multiplication
by elements `g z` from the right is definable in terms of the parametrization `f`, for the points of
a set that depends definably on `z` and belongs to `F`.

* Products of good maps are good (`IsGood.mul`).
* If `g₁` and `g₂` are good, then the relation `g₁ z₁ = g₂ z₂` is definable
  (`IsGood.definableOver_eq`), because two elements of `E` are equal if they have the same product
  with one element from the left.
* So if every element of `E` is a product of a bounded number of values of finitely many good maps,
  then `E` is an interpretable group (`exists_interpGroup_of_isGood`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

universe u v w w'

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {Q : Type w} [Group Q]
  [PlotSpace L M Q] [IsSort L M Q] [DefinableMul L M Q] {E : Type w} [Group E] (π : E →* Q)
  (F : Filter Q) (W : Set Q) {Z₀ : Type w} [PlotSpace L M Z₀] [IsSort L M Z₀] (f : Z₀ → E)

variable (L M) in
/-- A map `g` from a sort to `E` is good if the multiplication by elements `g z` from the right is
definable in terms of the parametrization `f`, over a definable family of sets that belong to `F`.
-/
structure IsGood {Z : Type w'} [PlotSpace L M Z] (g : Z → E) : Prop where
  definable_proj : L.DefinableOver (univ : Set M) fun z => π (g z)
  exists_domain : ∃ V : Set (Q × Z), L.IsDefinableSetOver (univ : Set M) V ∧
    (∀ z, {v | (v, z) ∈ V} ∈ F) ∧ (∀ v z, (v, z) ∈ V → v ∈ W ∧ v * π (g z) ∈ W) ∧
      L.DefinableOver (univ : Set M) fun p : (Z₀ × Z) × Z₀ =>
        (π (f p.1.1), p.1.2) ∈ V ∧ f p.1.1 * g p.1.2 = f p.2

variable {π F W f} {Z : Type w'} [PlotSpace L M Z] {Z' : Type w'} [PlotSpace L M Z']

omit [IsSort L M Q] [DefinableMul L M Q] [IsSort L M Z₀] in
theorem IsGood.comp {g : Z → E} (hg : IsGood L M π F W f g) {h : Z' → Z}
    (hh : L.DefinableOver (univ : Set M) h) : IsGood L M π F W f fun z => g (h z) := by
  obtain ⟨V, hV, hVF, hVW, hVf⟩ := hg.exists_domain
  refine ⟨hg.definable_proj.comp hh, {p | (p.1, h p.2) ∈ V}, ?_, fun z => hVF (h z),
    fun v z => hVW v (h z), ?_⟩
  · exact DefinableOver.comp (g := fun p : Q × Z' => (p.1, h p.2)) hV
      (.prodMk .fst (hh.comp .snd))
  · exact hVf.comp (.prodMk (.prodMk (.comp .fst .fst) (hh.comp (.comp .snd .fst))) .snd)

omit [IsSort L M Q] in
/-- Products of good maps are good. -/
theorem IsGood.mul (hF : ∀ g : Q, Filter.Tendsto (· * g) F F) (hf : ∀ e, π e ∈ W → ∃ z, f z = e)
    {g : Z → E} {g' : Z' → E} (hg : IsGood L M π F W f g) (hg' : IsGood L M π F W f g') :
    IsGood L M π F W f fun p : Z × Z' => g p.1 * g' p.2 := by
  obtain ⟨V, hV, hVF, hVW, hVf⟩ := hg.exists_domain
  obtain ⟨V', hV', hVF', hVW', hVf'⟩ := hg'.exists_domain
  have hπ := hg.definable_proj
  have hπ' := hg'.definable_proj
  refine ⟨?_, {p | (p.1, p.2.1) ∈ V ∧ (p.1 * π (g p.2.1), p.2.2) ∈ V'}, ?_, fun z => ?_,
    fun v z hz => ?_, ?_⟩
  · simp only [map_mul]
    exact .mul_group (hπ.comp .fst) (hπ'.comp .snd)
  · exact .and (DefinableOver.comp hV (.prodMk .fst (.comp .fst .snd)))
      (DefinableOver.comp hV' (.prodMk (.mul_group .fst (hπ.comp (.comp .fst .snd)))
        (.comp .snd .snd)))
  · exact Filter.inter_mem (hVF z.1) (hF (π (g z.1)) (hVF' z.2))
  · refine ⟨(hVW _ _ hz.1).1, ?_⟩
    rw [map_mul, ← mul_assoc]
    exact (hVW' _ _ hz.2).2
  · have h₁ : L.DefinableOver (univ : Set M) fun p : (Z₀ × (Z × Z')) × Z₀ => ∃ z : Z₀,
        ((π (f p.1.1), p.1.2.1) ∈ V ∧ f p.1.1 * g p.1.2.1 = f z) ∧
          (π (f z), p.1.2.2) ∈ V' ∧ f z * g' p.1.2.2 = f p.2 :=
      .exists_sort (.and
        (hVf.comp (.prodMk (.prodMk (.comp .fst (.comp .fst .fst))
          (.comp .fst (.comp .snd (.comp .fst .fst)))) .snd))
        (hVf'.comp (.prodMk (.prodMk .snd (.comp .snd (.comp .snd (.comp .fst .fst))))
          (.comp .snd .fst))))
    refine (congrArg _ (funext fun p => propext ?_)).mp h₁
    obtain ⟨⟨z₁, z, z'⟩, z₂⟩ := p
    constructor
    · rintro ⟨z₃, ⟨h₂, h₃⟩, h₄, h₅⟩
      have h₃ : f z₁ * g z = f z₃ := h₃
      refine ⟨⟨h₂, ?_⟩, ?_⟩
      · rw [← h₃, map_mul] at h₄
        exact h₄
      · change f z₁ * (g z * g' z') = f z₂
        rw [← mul_assoc, h₃]
        exact h₅
    · rintro ⟨⟨h₂, h₃⟩, h₄⟩
      have h₄ : f z₁ * (g z * g' z') = f z₂ := h₄
      obtain ⟨z₃, h₅⟩ := hf (f z₁ * g z) (by
        rw [map_mul]
        exact (hVW _ _ h₂).2)
      refine ⟨z₃, ⟨h₂, h₅.symm⟩, ?_, ?_⟩
      · rw [h₅, map_mul]
        exact h₃
      · rw [h₅, mul_assoc]
        exact h₄

omit [IsSort L M Q] [DefinableMul L M Q] in
/-- The equality of the values of good maps is definable. -/
theorem IsGood.definableOver_eq [F.NeBot] (hπ : Function.Surjective π)
    (hf : ∀ e, π e ∈ W → ∃ z, f z = e) {g : Z → E} {g' : Z' → E}
    (hg : IsGood L M π F W f g) (hg' : IsGood L M π F W f g') :
    L.DefinableOver (univ : Set M) fun p : Z × Z' => g p.1 = g' p.2 := by
  obtain ⟨V, hV, hVF, hVW, hVf⟩ := hg.exists_domain
  obtain ⟨V', hV', hVF', hVW', hVf'⟩ := hg'.exists_domain
  have h₁ : L.DefinableOver (univ : Set M) fun p : Z × Z' => ∃ z : Z₀ × Z₀,
      ((π (f z.1), p.1) ∈ V ∧ f z.1 * g p.1 = f z.2) ∧
        (π (f z.1), p.2) ∈ V' ∧ f z.1 * g' p.2 = f z.2 :=
    .exists_sort (.and
      (hVf.comp (.prodMk (.prodMk (.comp .fst .snd) (.comp .fst .fst)) (.comp .snd .snd)))
      (hVf'.comp (.prodMk (.prodMk (.comp .fst .snd) (.comp .snd .fst)) (.comp .snd .snd))))
  refine (congrArg _ (funext fun p => propext ?_)).mp h₁
  constructor
  · rintro ⟨z, ⟨-, h₂⟩, -, h₃⟩
    exact mul_left_cancel (h₂.trans h₃.symm)
  · intro h₂
    obtain ⟨v, hv, hv'⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hVF p.1) (hVF' p.2))
    obtain ⟨e, rfl⟩ := hπ v
    obtain ⟨z₁, rfl⟩ := hf e (hVW _ _ hv).1
    obtain ⟨z₂, hz₂⟩ := hf (f z₁ * g p.1) (by
      rw [map_mul]
      exact (hVW _ _ hv).2)
    exact ⟨(z₁, z₂), ⟨hv, hz₂.symm⟩, hv', by rw [hz₂, h₂]⟩

omit [DefinableMul L M Q] [IsSort L M Z₀] in
/-- Finitely many good maps can be combined into one good map. -/
theorem exists_isGood_iUnion [Infinite M] {ι : Type*} [Finite ι] [Nonempty ι] {Z : ι → Type w}
    [∀ i, PlotSpace L M (Z i)] [∀ i, IsSort L M (Z i)] {g : ∀ i, Z i → E}
    (hg : ∀ i, IsGood L M π F W f (g i)) :
    ∃ (Z' : Type w) (_ : PlotSpace L M Z') (_ : IsSort L M Z') (g' : Z' → E),
      IsGood L M π F W f g' ∧ ∀ i z, ∃ z', g' z' = g i z := by
  choose n ρ hρ hρD using fun i => IsSort.exists_param L M (Z i)
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have : Nonempty (Fin k) := e.nonempty_congr.1 inferInstance
  have := Fintype.ofFinite ι
  -- All sorts `Z i` are images of the same power of `M`.
  let N := Finset.univ.sup n
  have hN (i : ι) : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  let h (i : ι) (u : Fin N → M) : Z i := ρ i fun j => u (Fin.castLE (hN i) j)
  have hh (i : ι) : L.DefinableOver (univ : Set M) (h i) := (hρD i).comp (by fun_prop)
  have hhs (i : ι) : Function.Surjective (h i) := by
    intro z
    obtain ⟨u, rfl⟩ := hρ i z
    obtain ⟨m⟩ : Nonempty M := inferInstance
    refine ⟨fun j => if hj : (j : ℕ) < n i then u ⟨j, hj⟩ else m, congrArg (ρ i) (funext ?_)⟩
    exact fun j => dite_eq_left j.2
  let := PlotSpace.discrete L M (Fin k)
  have := isSort_discrete L M (Fin k)
  choose V hV hVF hVW hVf using fun i => (hg i).exists_domain
  have hπ (i : ι) := (hg i).definable_proj
  refine ⟨Fin k × (Fin N → M), inferInstance, inferInstance,
    fun x => g (e.symm x.1) (h (e.symm x.1) x.2), ⟨?_,
      {p | (p.1, h (e.symm p.2.1) p.2.2) ∈ V (e.symm p.2.1)}, ?_,
        fun z => hVF (e.symm z.1) (h (e.symm z.1) z.2),
          fun v z => hVW (e.symm z.1) v (h (e.symm z.1) z.2), ?_⟩, fun i z => ?_⟩
  · refine .of_graph_sort ?_
    have h₁ : L.DefinableOver (univ : Set M) fun p : Fin k × ((Fin N → M) × Q) =>
        π (g (e.symm p.1) (h (e.symm p.1) p.2.1)) = p.2.2 :=
      .of_discrete fun i => .eq_sort ((hπ (e.symm i)).comp ((hh (e.symm i)).comp .fst)) .snd
    exact h₁.comp (g := fun p : (Fin k × (Fin N → M)) × Q => (p.1.1, (p.1.2, p.2)))
      (by fun_prop)
  · have h₁ : L.DefinableOver (univ : Set M) fun p : Fin k × (Q × (Fin N → M)) =>
        (p.2.1, h (e.symm p.1) p.2.2) ∈ V (e.symm p.1) :=
      .of_discrete fun i => DefinableOver.comp (g := fun p : Q × (Fin N → M) =>
        (p.1, h (e.symm i) p.2)) (hV (e.symm i)) (.prodMk .fst ((hh _).comp .snd))
    exact h₁.comp (g := fun p : Q × (Fin k × (Fin N → M)) => (p.2.1, (p.1, p.2.2)))
      (by fun_prop)
  · have h₁ : L.DefinableOver (univ : Set M) fun p : Fin k × ((Z₀ × (Fin N → M)) × Z₀) =>
        (π (f p.2.1.1), h (e.symm p.1) p.2.1.2) ∈ V (e.symm p.1) ∧
          f p.2.1.1 * g (e.symm p.1) (h (e.symm p.1) p.2.1.2) = f p.2.2 :=
      .of_discrete fun i => (hVf (e.symm i)).comp (g := fun p : (Z₀ × (Fin N → M)) × Z₀ =>
        ((p.1.1, h (e.symm i) p.1.2), p.2)) (.prodMk (.prodMk (.comp .fst .fst)
          ((hh _).comp (.comp .snd .fst))) .snd)
    exact h₁.comp (g := fun p : (Z₀ × (Fin k × (Fin N → M))) × Z₀ =>
      (p.1.2.1, ((p.1.1, p.1.2.2), p.2))) (by fun_prop)
  · obtain ⟨u, rfl⟩ := hhs i z
    refine ⟨(e i, u), ?_⟩
    change g (e.symm (e i)) (h (e.symm (e i)) u) = g i (h i u)
    rw [e.symm_apply_apply]

omit [IsSort L M Q] in
/-- If a set `T` is contained in the set of values of a good map, then the same is true for its
powers. -/
theorem IsGood.exists_pow (hF : ∀ g : Q, Filter.Tendsto (· * g) F F)
    (hf : ∀ e, π e ∈ W → ∃ z, f z = e) {Z : Type w} [PlotSpace L M Z] [IsSort L M Z] {g : Z → E}
    (hg : IsGood L M π F W f g) {T : Set E} (hT : T ⊆ range g) (l : ℕ) :
    ∃ (Z' : Type w) (_ : PlotSpace L M Z') (_ : IsSort L M Z') (g' : Z' → E),
      IsGood L M π F W f g' ∧ T ^ (l + 1) ⊆ range g' := by
  induction l with
  | zero => exact ⟨Z, inferInstance, inferInstance, g, hg, by simpa using hT⟩
  | succ l ih =>
    obtain ⟨Z', _, _, g', hg', hT'⟩ := ih
    refine ⟨Z' × Z, inferInstance, inferInstance, fun p => g' p.1 * g p.2, hg'.mul hF hf hg, ?_⟩
    rw [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨z', rfl⟩ := hT' ha
    obtain ⟨z, rfl⟩ := hT hb
    exact ⟨(z', z), rfl⟩

/-- If a good map is onto, then `E` is an interpretable group, and `π` is definable. -/
theorem exists_interpGroup_of_isGood [F.NeBot] (hF : ∀ g : Q, Filter.Tendsto (· * g) F F)
    (hπ : Function.Surjective π) (hf : ∀ e, π e ∈ W → ∃ z, f z = e) [IsSort L M Z] {g : Z → E}
    (hg : IsGood L M π F W f g) (hgs : Function.Surjective g) :
    ∃ DE : L.InterpGroup M E, letI := plots DE; L.DefinableOver (univ : Set M) π := by
  have h₁ := IsGood.definableOver_eq hπ hf (hg.mul hF hf hg) hg
  have hmul : L.DefinableOver (univ : Set M) fun p : (Z × Z) × Z =>
      (p.1.1 ∈ univ ∧ p.1.2 ∈ univ ∧ p.2 ∈ univ) ∧ g p.1.1 * g p.1.2 = g p.2 := by
    simpa only [mem_univ, true_and] using h₁
  have hgs' (e : E) : ∃ z ∈ univ, g z = e := by simpa using hgs e
  refine ⟨InterpGroup.ofParam hgs' hmul, ?_⟩
  let := plots (InterpGroup.ofParam hgs' hmul)
  refine .of_graph_sort ?_
  have h₂ := (InterpGroup.definableOver_ofParam_iff hgs' hmul (Y := Q)
    (R := fun q e => π e = q)).2 (.and (.const_prop _)
      (.eq_sort (hg.definable_proj.comp .snd) .fst))
  exact h₂.comp (g := fun p : E × Q => (p.2, p.1)) (by fun_prop)

end P0109.General
