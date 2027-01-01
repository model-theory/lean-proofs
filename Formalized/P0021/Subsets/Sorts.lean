module

public import Formalized.P0021.Basic

/-!
# Sorts of a structure that is definable in a valued field

Let `M` be a structure that is a sort of the valued field `K`, such that all relations that are
definable in `M` are definable in `K` (`P0021.IsInduced`). In this file we show that the sorts of
`M`, for example the groups that are interpretable in `M`, are sorts of `K` as well, and that what
is definable in `M` is definable in `K`.

* `P0021.CommonSort K L' M X`: the type `X` is a sort of `M` and of `K` at the same time: there is a
  surjective map from a power of `M` to `X` that is definable in `M` and in `K`. This property is
  closed under finite products (`P0021.CommonSort.prod`, `P0021.CommonSort.pi`).
* `P0021.exists_sortK`: every quotient of a power of `M` by an equivalence relation that is
  definable in `M` is a sort of `K`, such that the projection is definable in `K`. So it is a common
  sort.
* `P0021.def_of_definable`, `P0021.def_map_of_definable`: a relation on a common sort, or a map
  between common sorts, that is definable in `M` is definable in `K`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace FirstOrder.Language.SortOver

variable {L : Language} {M : Type*} [L.Structure M] {A : Set M} {Y : Type*}

/-- A sort over a set `A` of parameters is a sort. -/
theorem isSort' (π : SortOver L A Y) : letI := π.plotSpace; IsSort L M Y :=
  letI := π.plotSpace
  ⟨π.n, π.proj, π.surjective, π.definable_eq.mono (subset_univ A), fun _ => Iff.rfl⟩

end FirstOrder.Language.SortOver

namespace P0021

variable (K : Type u) [Field K] [ValuedField K] (L' : Language.{u', v'}) (M : Type w')
  [L'.Structure M] [PlotSpace valLang K M]

/-- The relations that are definable in the structure `M`, with parameters, are definable in the
valued field `K`. -/
class IsInduced : Prop where
  defSet : ∀ {k : ℕ} {S : Set (Fin k → M)}, L'.IsDefinableSetOver (univ : Set M) S → DefSet[K] S

/-- The type `X` is a sort of the structure `M` and of the valued field `K` at the same time: there
is a surjective map from a power of `M` to `X` that is definable in `M` and in `K`. -/
class CommonSort (X : Type*) [PlotSpace L' M X] [PlotSpace valLang K X] : Prop where
  exists_proj : ∃ (n : ℕ) (π : (Fin n → M) → X), Function.Surjective π ∧
    L'.DefinableOver (univ : Set M) π ∧ Def[K] π

variable {K L' M} {X Y Z : Type*} [PlotSpace L' M X] [PlotSpace valLang K X] [PlotSpace L' M Y]
  [PlotSpace valLang K Y] [PlotSpace L' M Z] [PlotSpace valLang K Z]

namespace CommonSort

instance self : CommonSort K L' M M :=
  ⟨1, fun u => u 0, fun m => ⟨fun _ => m, rfl⟩, by fun_prop, by fun_prop⟩

instance prod [CommonSort K L' M X] [CommonSort K L' M Y] : CommonSort K L' M (X × Y) := by
  obtain ⟨n, π, hπ, h₁, h₂⟩ := exists_proj (K := K) (L' := L') (M := M) (X := X)
  obtain ⟨m, ρ, hρ, h₃, h₄⟩ := exists_proj (K := K) (L' := L') (M := M) (X := Y)
  refine ⟨n + m, fun u => (π fun i => u (Fin.castAdd m i), ρ fun i => u (Fin.natAdd n i)),
    fun ⟨x, y⟩ => ?_, by fun_prop, by fun_prop⟩
  obtain ⟨u, rfl⟩ := hπ x
  obtain ⟨w, rfl⟩ := hρ y
  exact ⟨Fin.append u w, by simp⟩

instance pi [CommonSort K L' M X] {I : Type} [Finite I] : CommonSort K L' M (I → X) := by
  obtain ⟨n, π, hπ, h₁, h₂⟩ := exists_proj (K := K) (L' := L') (M := M) (X := X)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨m * n, fun u i => π fun j => u (finProdFinEquiv (e i, j)), fun x => ?_, by fun_prop,
    by fun_prop⟩
  choose u hu using fun i => hπ (x i)
  exact ⟨fun p => u (e.symm (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2,
    funext fun i => by simp [hu]⟩

end CommonSort

variable [IsInduced K L' M]

/-- A condition on tuples of elements of `M` that is definable in `M` is definable in `K`. -/
theorem def_of_definable_pi {I : Type} [Finite I] {P : (I → M) → Prop}
    (hP : L'.DefinableOver (univ : Set M) P) : Def[K] P := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have h : DefSet[K] {u : Fin m → M | P (u ∘ e)} :=
    IsInduced.defSet (L' := L') (hP.comp (g := fun (u : Fin m → M) i => u (e i)) (by fun_prop))
  have h₁ := DefinableOver.comp h (g := fun (u : I → M) i => u (e.symm i)) (by fun_prop)
  refine (congrArg Def[K] (funext fun u => propext ?_)).mp h₁
  simp [Function.comp_def]

variable [IsSort valLang K M]

/-- **Definable in `M` implies definable in `K`**, for conditions on the elements of common sorts.
-/
theorem def_of_definable [CommonSort K L' M X] [IsSort valLang K X] {P : X → Prop}
    (hP : L'.DefinableOver (univ : Set M) P) : Def[K] P := by
  obtain ⟨n, π, hπ, h₁, h₂⟩ := CommonSort.exists_proj (K := K) (L' := L') (M := M) (X := X)
  exact .of_comp_surjective hπ h₂ (def_of_definable_pi (hP.comp h₁))

/-- **Definable in `M` implies definable in `K`**, for maps between common sorts. -/
theorem def_map_of_definable [CommonSort K L' M X] [IsSort valLang K X] [CommonSort K L' M Y]
    [IsSort valLang K Y] [IsSort L' M Y] {f : X → Y} (hf : L'.DefinableOver (univ : Set M) f) :
    Def[K] f :=
  .of_graph_sort (def_of_definable (L' := L') (M := M) (P := fun p : X × Y => f p.1 = p.2)
    (.eq_sort (hf.comp .fst) .snd))

/-- A quotient of a power of `M` by an equivalence relation that is definable in `M` is a sort of
`K`. -/
theorem exists_sortK {A : Set M} {W : Type*} (π : SortOver L' A W) :
    ∃ π' : SortOver valLang (univ : Set K) W, letI := π'.plotSpace; Def[K] π.proj := by
  obtain ⟨n, ρ, hρ, h⟩ := IsSort.exists_param valLang K M
  have h₁ : Def[K] fun p : (Fin π.n → M) × (Fin π.n → M) => π.proj p.1 = π.proj p.2 := by
    have h₂ : L'.DefinableOver (univ : Set M)
        fun z : Fin π.n ⊕ Fin π.n → M => π.proj (z ∘ Sum.inl) = π.proj (z ∘ Sum.inr) :=
      definableOver_iff_definable.2 (π.definable_eq.mono (subset_univ A))
    exact (def_of_definable_pi h₂).comp (g := fun p : (Fin π.n → M) × (Fin π.n → M) =>
      Sum.elim p.1 p.2) (by fun_prop)
  let q (u : Fin (π.n * n) → K) (i : Fin π.n) : M := ρ fun j => u (finProdFinEquiv (i, j))
  have hq : Def[K] q := by fun_prop
  have hq' : Function.Surjective q := fun x => by
    choose u hu using fun i => hρ (x i)
    refine ⟨fun p => u (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2, funext fun i => ?_⟩
    exact (congrArg ρ (funext fun j => by
      beta_reduce; rw [Equiv.symm_apply_apply])).trans (hu i)
  let π' : SortOver valLang (univ : Set K) W :=
    { n := π.n * n
      proj := fun u => π.proj (q u)
      surjective := π.surjective.comp hq'
      definable_eq := (definableOver_iff_definable
        (P := fun z : Fin (π.n * n) ⊕ Fin (π.n * n) → K =>
          π.proj (q (z ∘ Sum.inl)) = π.proj (q (z ∘ Sum.inr)))).1
        (h₁.comp (g := fun z : Fin (π.n * n) ⊕ Fin (π.n * n) → K =>
          (q (z ∘ Sum.inl), q (z ∘ Sum.inr))) (by fun_prop)) }
  let := π'.plotSpace
  have := π'.isSort
  exact ⟨π', .of_comp_surjective hq' hq (π'.definableOver_proj subset_rfl)⟩

end P0021
