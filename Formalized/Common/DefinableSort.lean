module

public import Formalized.Common.SortOver

/-!
# Sorts of a structure as a class

Let `M` be an `L`-structure. A *sort* of `M` is a type `Y` that is the quotient of a power of `M` by
an equivalence relation that is definable with parameters, together with the plots in the sense of
`Formalized.Common.DefinableOver`: a map to `Y` is a plot if its graph is definable. In this file
*definable* means definable with parameters.

`FirstOrder.Language.IsSort L M Y` is a property of a type `Y` with plots. So the elements of `Y`
can be used in the calculus of definable maps like the elements of `M`: constants, equality and
quantifiers over `Y` are definable, and a map with a definable graph is definable. The tactic
`fun_prop` knows these rules. The structure `M` itself, finite powers and products of sorts are
sorts. (`Formalized.Common.SortOver` treats one sort at a time, with an explicit set of parameters.)

* `SortOver.isSort`: a type with a surjection from a power of `M` whose kernel is definable, given
  as in `Formalized.Common.SortOver`, is a sort.
* `IsSort.exists_param`: every sort is the image of a power of `M` under a definable map.
* `IsSort.isSort_comap`: a type with an injective map to a sort whose image is definable is a sort.
* `DefinableOver.encard_le`: for a definable family of subsets of a sort, the condition that the
  set has at most `n` elements is definable.
-/

@[expose] public section

open Set

namespace FirstOrder.Language

variable {L : Language} {M : Type*} [L.Structure M]

open PlotSpace

attribute [fun_prop] DefinableOver.finCons

variable (L M) in
/-- The type `Y` is a sort of `M`: there is a surjection `π` from a power of `M` to `Y` such that
the equality `π u = π u'` is definable with parameters, and a map to `Y` is a plot (over the set of
all parameters) if and only if its graph is definable. -/
class IsSort (Y : Type*) [PlotSpace L M Y] : Prop where
  exists_proj : ∃ (n : ℕ) (π : (Fin n → M) → Y), Function.Surjective π ∧
    (univ : Set M).Definable L {z : Fin n ⊕ Fin n → M | π (z ∘ Sum.inl) = π (z ∘ Sum.inr)} ∧
    ∀ {ι : Type} [Finite ι] (p : (ι → M) → Y), IsPlot (L := L) (univ : Set M) p ↔
      (univ : Set M).Definable L {z : ι ⊕ Fin n → M | p (z ∘ Sum.inl) = π (z ∘ Sum.inr)}

variable {X Y Z : Type*} [PlotSpace L M X] [PlotSpace L M Y] [PlotSpace L M Z]

/-- Over the set of all parameters, a map is definable if it sends plots to plots. -/
theorem definableOver_univ_iff {f : X → Y} : L.DefinableOver (univ : Set M) f ↔
    ∀ (ι : Type) [Finite ι] (p : (ι → M) → X), IsPlot (L := L) (univ : Set M) p →
      IsPlot (L := L) (univ : Set M) fun v => f (p v) := by
  constructor
  · intro h ι _ p hp
    exact h univ subset_rfl ι p hp
  · intro h B hB ι _ p hp
    obtain rfl := univ_subset_iff.1 hB
    exact h ι p hp

variable (L M) in
/-- Every sort is the image of a power of `M` under a definable map. -/
theorem IsSort.exists_param (Y : Type*) [PlotSpace L M Y] [IsSort L M Y] :
    ∃ (n : ℕ) (π : (Fin n → M) → Y), Function.Surjective π ∧
      L.DefinableOver (univ : Set M) π := by
  obtain ⟨n, π, hπ, h, hp⟩ := IsSort.exists_proj (L := L) (M := M) (Y := Y)
  refine ⟨n, π, hπ, definableOver_univ_iff.2 fun ι _ p h' => (hp _).2 ?_⟩
  have := h.preimage_map (F := fun z : ι ⊕ Fin n → M => Sum.elim (p (z ∘ Sum.inl)) (z ∘ Sum.inr))
    (by
      rintro (i | i)
      · exact (h' i).comp fun k => DefinableFun.proj L
      · exact DefinableFun.proj L)
  simpa using this

namespace DefinableOver

/-- Constants from a sort are definable with parameters. -/
@[fun_prop]
theorem const_sort [IsSort L M Y] (y : Y) : L.DefinableOver (univ : Set M) fun _ : X => y := by
  obtain ⟨n, π, hπ, h⟩ := IsSort.exists_param L M Y
  obtain ⟨u, rfl⟩ := hπ y
  exact h.comp (const_tuple fun i => (L.dcl M).le_closure _ (mem_univ (u i)))

/-- Quantification over the elements of a sort. -/
@[fun_prop]
theorem exists_sort [IsSort L M Y] {P : X → Y → Prop}
    (hP : L.DefinableOver (univ : Set M) fun x : X × Y => P x.1 x.2) :
    L.DefinableOver (univ : Set M) fun x => ∃ y, P x y := by
  obtain ⟨n, π, hπ, h⟩ := IsSort.exists_param L M Y
  have h₁ : L.DefinableOver (univ : Set M) fun x => ∃ u, P x (π u) :=
    exists_tuple (hP.comp (fst.prodMk (h.comp snd)))
  simpa [hπ.exists] using h₁

@[fun_prop]
theorem forall_sort [IsSort L M Y] {P : X → Y → Prop}
    (hP : L.DefinableOver (univ : Set M) fun x : X × Y => P x.1 x.2) :
    L.DefinableOver (univ : Set M) fun x => ∀ y, P x y := by
  simpa using (exists_sort (P := fun x y => ¬ P x y) hP.not).not

/-- Equality in a sort is definable. -/
@[fun_prop]
theorem eq_sort [IsSort L M Y] {f g : X → Y} (hf : L.DefinableOver (univ : Set M) f)
    (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x = g x := by
  obtain ⟨n, π, hπ, h, hp⟩ := IsSort.exists_proj (L := L) (M := M) (Y := Y)
  refine definableOver_univ_iff.2 fun ι _ p hx => ?_
  have h₁ := (hp _).1 (definableOver_univ_iff.1 hf ι p hx)
  have h₂ := (hp _).1 (definableOver_univ_iff.1 hg ι p hx)
  refine (congrArg ((univ : Set M).Definable L) ?_).mp (h₁.inter h₂).exists_of_finite
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨u, h₃, h₄⟩
    exact h₃.trans h₄.symm
  · intro h₃
    obtain ⟨u, hu⟩ := hπ (f (p v))
    exact ⟨u, hu.symm, by rw [← h₃, hu]⟩

/-- A map to a sort is definable if its graph is definable. -/
theorem of_graph_sort [IsSort L M Y] {f : X → Y}
    (hf : L.DefinableOver (univ : Set M) fun p : X × Y => f p.1 = p.2) :
    L.DefinableOver (univ : Set M) f := by
  obtain ⟨n, π, hπ, h, hp⟩ := IsSort.exists_proj (L := L) (M := M) (Y := Y)
  refine definableOver_univ_iff.2 fun ι _ p hx => (hp _).2 ?_
  refine definableOver_univ_iff.1 hf (ι ⊕ Fin n) (fun z => (p (z ∘ Sum.inl), π (z ∘ Sum.inr)))
    ⟨isPlot_comp hx fun _ => DefinableFun.proj L, ?_⟩
  obtain ⟨m, ρ, hρ, h', hp'⟩ := IsSort.exists_proj (L := L) (M := M) (Y := Y)
  refine (hp _).2 ?_
  have := h.preimage_map (F := fun z : (ι ⊕ Fin n) ⊕ Fin n → M =>
    Sum.elim (fun i => z (.inl (.inr i))) fun i => z (.inr i)) (by
      rintro (i | i) <;> exact DefinableFun.proj L)
  simpa [Function.comp_def] using this

/-- Case distinctions. -/
@[fun_prop]
theorem ite_sort [IsSort L M Y] {P : X → Prop} [∀ x, Decidable (P x)] {f g : X → Y}
    (hP : L.DefinableOver (univ : Set M) P) (hf : L.DefinableOver (univ : Set M) f)
    (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => if P x then f x else g x :=
  of_graph_sort <| (congrArg (L.DefinableOver univ) (funext fun p : X × Y => propext <| by
    by_cases h : P p.1 <;> simp [h])).mp
    (((hP.comp fst).and ((hf.comp fst).eq_sort snd)).or
      ((hP.comp fst).not.and ((hg.comp fst).eq_sort snd)) :
      L.DefinableOver (univ : Set M) fun p : X × Y =>
        (P p.1 ∧ f p.1 = p.2) ∨ (¬ P p.1 ∧ g p.1 = p.2))

/-- A map from a sort is definable if its composition with a definable surjection is. -/
theorem of_comp_surjective [IsSort L M X] [IsSort L M Y] [IsSort L M Z] {π : X → Y} {f : Y → Z}
    (hπ : Function.Surjective π) (h : L.DefinableOver (univ : Set M) π)
    (hf : L.DefinableOver (univ : Set M) fun x => f (π x)) : L.DefinableOver (univ : Set M) f := by
  refine of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : Y × Z => ∃ x, π x = p.1 ∧ f (π x) = p.2))
  · constructor
    · rintro ⟨x, h₁, h₂⟩
      rw [← h₂, h₁]
    · intro h₁
      obtain ⟨x, hx⟩ := hπ p.1
      exact ⟨x, hx, by rw [hx, h₁]⟩
  · exact .exists_sort (.and (.eq_sort (h.comp .snd) (.comp .fst .fst))
      (.eq_sort (hf.comp .snd) (.comp .snd .fst)))

end DefinableOver

namespace IsSort

/-- The definition of a sort with an arbitrary finite type in place of `Fin n`. -/
theorem of_finite {β : Type} [Finite β] (π : (β → M) → Y) (hπ : Function.Surjective π)
    (h : L.DefinableOver (univ : Set M) fun p : (β → M) × (β → M) => π p.1 = π p.2)
    (hp : ∀ {ι : Type} [Finite ι] (p : (ι → M) → Y), IsPlot (L := L) (univ : Set M) p ↔
      L.DefinableOver (univ : Set M) fun z : (ι → M) × (β → M) => p z.1 = π z.2) :
    IsSort L M Y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  refine ⟨n, fun u => π (u ∘ e), fun y => ?_, ?_, fun {ι} _ p => ?_⟩
  · obtain ⟨u, rfl⟩ := hπ y
    exact ⟨u ∘ e.symm, by simp [Function.comp_def]⟩
  · exact definableOver_iff_definable.1 (h.comp (g := fun z : Fin n ⊕ Fin n → M =>
      (fun b => z (.inl (e b)), fun b => z (.inr (e b)))) (by fun_prop))
  · rw [hp]
    constructor
    · intro h₁
      exact definableOver_iff_definable.1 (h₁.comp (g := fun z : ι ⊕ Fin n → M =>
        (fun b => z (.inl b), fun b => z (.inr (e b)))) (by fun_prop))
    · intro h₁
      refine (congrArg _ (funext fun z => ?_)).mp ((definableOver_iff_definable.2 h₁).comp
        (g := fun z : (ι → M) × (β → M) => Sum.elim z.1 (fun i => z.2 (e.symm i))) (by fun_prop))
      simp [Function.comp_def]

/-- A sort in the sense of `Formalized.Common.SortOver` over the set of all parameters. -/
theorem _root_.FirstOrder.Language.SortOver.isSort {W : Type*} (π : SortOver L (univ : Set M) W) :
    letI := π.plotSpace; IsSort L M W := by
  let := π.plotSpace
  exact ⟨π.n, π.proj, π.surjective, π.definable_eq, fun p => Iff.rfl⟩

/-- A map from a power of `M` to a space with plots is definable if and only if it is a plot. -/
theorem definableOver_iff_isPlot {ι : Type} [Finite ι] {p : (ι → M) → Y} :
    L.DefinableOver (univ : Set M) p ↔ IsPlot (L := L) (univ : Set M) p := by
  refine ⟨fun h => definableOver_univ_iff.1 h ι id fun i => DefinableFun.proj L, fun h => ?_⟩
  exact definableOver_univ_iff.2 fun κ _ q hq => isPlot_comp h hq

/-- The plots of a type `W` with a map `e` to a space with plots: a map to `W` is a plot if its
composition with `e` is a plot. -/
@[reducible] def _root_.FirstOrder.Language.PlotSpace.comap {W : Type*} (e : W → Y) :
    PlotSpace L M W where
  IsPlot A _ _ p := IsPlot (L := L) A fun v => e (p v)
  mono_dcl h hp := mono_dcl h hp
  isPlot_comp hp hg := isPlot_comp hp hg

theorem definableOver_comap {W : Type*} (e : W → Y) :
    letI := PlotSpace.comap (L := L) (M := M) e; L.DefinableOver (univ : Set M) e :=
  letI := PlotSpace.comap (L := L) (M := M) e
  definableOver_univ_iff.2 fun _ _ _ hp => hp

/-- A type `W` with an injective map to a sort whose image is definable is a sort. -/
theorem isSort_comap [IsSort L M Y] {W : Type*} [Nonempty W] {e : W → Y}
    (he : Function.Injective e) (hr : L.IsDefinableSetOver (univ : Set M) (range e)) :
    letI := PlotSpace.comap (L := L) (M := M) e; IsSort L M W := by
  classical
  let := PlotSpace.comap (L := L) (M := M) e
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param L M Y
  have hinv := Function.leftInverse_invFun he
  -- the elements outside of the image are sent to a fixed element
  have hg : L.DefinableOver (univ : Set M) fun u => e (Function.invFun e (π u)) := by
    have h₁ : (fun u => e (Function.invFun e (π u))) = fun u =>
        if π u ∈ range e then π u else e (Classical.arbitrary W) := by
      ext u
      split_ifs with h
      · obtain ⟨w, hw⟩ := h
        rw [← hw, hinv w]
      · rw [Function.invFun_neg (by simpa using h)]
    rw [h₁]
    fun_prop (disch := assumption)
  refine of_finite (fun u => Function.invFun e (π u)) (fun w => ?_) ?_ fun p => ?_
  · obtain ⟨u, hu⟩ := hπ (e w)
    exact ⟨u, (congrArg _ hu).trans (hinv w)⟩
  · refine (congrArg _ (funext fun p => propext he.eq_iff)).mp (?_ : L.DefinableOver univ
      fun p : (Fin n → M) × (Fin n → M) => e (Function.invFun e (π p.1)) =
        e (Function.invFun e (π p.2)))
    exact .eq_sort (hg.comp .fst) (hg.comp .snd)
  · rw [← definableOver_iff_isPlot]
    have h₁ : L.DefinableOver (univ : Set M) p ↔
        L.DefinableOver (univ : Set M) fun v => e (p v) := by
      rw [definableOver_iff_isPlot, definableOver_iff_isPlot]
      exact Iff.rfl
    rw [h₁]
    constructor
    · intro h
      refine (congrArg _ (funext fun z => propext he.eq_iff)).mp (?_ : L.DefinableOver univ
        fun z : (_ → M) × (Fin n → M) => e (p z.1) = e (Function.invFun e (π z.2)))
      exact .eq_sort (h.comp .fst) (hg.comp .snd)
    · intro h
      refine .of_graph_sort ((congrArg _ (funext fun q => propext ?_)).mp
        (?_ : L.DefinableOver univ fun q : (_ → M) × Y => ∃ u, p q.1 = Function.invFun e (π u) ∧
          π u = q.2 ∧ q.2 ∈ range e))
      · constructor
        · rintro ⟨u, h₂, h₃, w, hw⟩
          rw [h₂, h₃, ← hw, hinv w]
        · intro h₂
          obtain ⟨u, hu⟩ := hπ q.2
          exact ⟨u, by rw [hu, ← h₂, hinv], hu, p q.1, h₂⟩
      · refine .exists_tuple (.and (h.comp (g := fun x : ((_ → M) × Y) × (Fin n → M) =>
          (x.1.1, x.2)) (by fun_prop)) (.and (.eq_sort (hπ'.comp .snd) (by fun_prop))
            (by fun_prop (disch := assumption))))

/-- The structure itself is a sort. -/
instance instSelf : IsSort L M M := by
  refine ⟨1, fun v => v 0, fun m => ⟨fun _ => m, rfl⟩, ?_, fun p => ?_⟩
  · exact (definableOver_iff_definable (P := fun z : Fin 1 ⊕ Fin 1 → M =>
      z (.inl 0) = z (.inr 0))).1 (by fun_prop)
  · exact (SortOver.isPlot_self_iff (L := L) (A := (univ : Set M)) (p := p)).symm

/-- Finite powers of a sort are sorts. -/
instance instPi {I : Type*} [Finite I] [IsSort L M Y] : IsSort L M (I → Y) := by
  obtain ⟨n, π, hπ, h, hp⟩ := IsSort.exists_proj (L := L) (M := M) (Y := Y)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have h' : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × (Fin n → M) => π p.1 = π p.2 :=
    (definableOver_iff_definable.2 h).comp
      (g := fun p : (Fin n → M) × (Fin n → M) => Sum.elim p.1 p.2) (by fun_prop)
  refine of_finite (β := Fin m × Fin n) (fun u i => π fun j => u (e i, j)) (fun y => ?_) ?_
    fun {ι} _ p => ?_
  · choose u hu using fun i => hπ (y i)
    exact ⟨fun q => u (e.symm q.1) q.2, funext fun i => by simp [hu]⟩
  · simp only [funext_iff]
    exact .forall_finite fun i => h'.comp (g := fun p : (Fin m × Fin n → M) × (Fin m × Fin n → M) =>
      (fun j => p.1 (e i, j), fun j => p.2 (e i, j))) (by fun_prop)
  · have h₁ : IsPlot (L := L) (univ : Set M) p ↔ ∀ i, L.DefinableOver (univ : Set M)
        fun z : (ι → M) × (Fin n → M) => p z.1 i = π z.2 := by
      refine forall_congr' fun i => (hp fun v => p v i).trans ⟨fun h₁ => ?_, fun h₁ => ?_⟩
      · exact (definableOver_iff_definable.2 h₁).comp
          (g := fun z : (ι → M) × (Fin n → M) => Sum.elim z.1 z.2) (by fun_prop)
      · exact definableOver_iff_definable.1 (h₁.comp
          (g := fun z : ι ⊕ Fin n → M => (fun i => z (.inl i), fun i => z (.inr i)))
          (by fun_prop))
    rw [h₁]
    constructor
    · intro h₂
      simp only [funext_iff]
      exact .forall_finite fun i => (h₂ i).comp (g := fun z : (ι → M) × (Fin m × Fin n → M) =>
        (z.1, fun j => z.2 (e i, j))) (by fun_prop)
    · intro h₂ i
      refine (congrArg _ (funext fun z => propext ?_)).mp (.exists_tuple (α := Fin m × Fin n)
        (P := fun (z : (ι → M) × (Fin n → M)) (w : Fin m × Fin n → M) =>
          (p z.1 = fun i => π fun j => w (e i, j)) ∧ ∀ j, w (e i, j) = z.2 j) (.and ?_ ?_))
      · constructor
        · rintro ⟨w, hw, hw'⟩
          rw [hw, ← funext hw']
        · intro h₃
          choose u hu using fun i => hπ (p z.1 i)
          classical
          refine ⟨fun q => if q.1 = e i then z.2 q.2 else u (e.symm q.1) q.2, ?_, by simp⟩
          funext i'
          by_cases hi : i' = i
          · simp [hi, h₃]
          · simp [hi, hu]
      · exact h₂.comp (g := fun x : ((ι → M) × (Fin n → M)) × (Fin m × Fin n → M) =>
          (x.1.1, x.2)) (by fun_prop)
      · fun_prop

/-- Products of sorts are sorts. -/
instance instProd [IsSort L M Y] [IsSort L M Z] : IsSort L M (Y × Z) := by
  obtain ⟨n, π, hπ, h, hp⟩ := IsSort.exists_proj (L := L) (M := M) (Y := Y)
  obtain ⟨m, ρ, hρ, h', hq⟩ := IsSort.exists_proj (L := L) (M := M) (Y := Z)
  have h₁ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × (Fin n → M) => π p.1 = π p.2 :=
    (definableOver_iff_definable.2 h).comp
      (g := fun p : (Fin n → M) × (Fin n → M) => Sum.elim p.1 p.2) (by fun_prop)
  have h₂ : L.DefinableOver (univ : Set M) fun p : (Fin m → M) × (Fin m → M) => ρ p.1 = ρ p.2 :=
    (definableOver_iff_definable.2 h').comp
      (g := fun p : (Fin m → M) × (Fin m → M) => Sum.elim p.1 p.2) (by fun_prop)
  refine of_finite (β := Fin n ⊕ Fin m) (fun u => (π fun i => u (.inl i), ρ fun i => u (.inr i)))
    (fun y => ?_) ?_ fun {ι} _ p => ?_
  · obtain ⟨u, hu⟩ := hπ y.1
    obtain ⟨w, hw⟩ := hρ y.2
    exact ⟨Sum.elim u w, by simp [hu, hw]⟩
  · simp only [Prod.mk.injEq]
    refine .and ?_ ?_
    · exact h₁.comp (g := fun p : (Fin n ⊕ Fin m → M) × (Fin n ⊕ Fin m → M) =>
        (fun i => p.1 (.inl i), fun i => p.2 (.inl i))) (by fun_prop)
    · exact h₂.comp (g := fun p : (Fin n ⊕ Fin m → M) × (Fin n ⊕ Fin m → M) =>
        (fun i => p.1 (.inr i), fun i => p.2 (.inr i))) (by fun_prop)
  · have h₃ : IsPlot (L := L) (univ : Set M) p ↔
        (L.DefinableOver (univ : Set M) fun z : (ι → M) × (Fin n → M) => (p z.1).1 = π z.2) ∧
        L.DefinableOver (univ : Set M) fun z : (ι → M) × (Fin m → M) => (p z.1).2 = ρ z.2 := by
      refine and_congr ((hp fun v => (p v).1).trans ⟨fun h₁ => ?_, fun h₁ => ?_⟩)
        ((hq fun v => (p v).2).trans ⟨fun h₁ => ?_, fun h₁ => ?_⟩)
      · exact (definableOver_iff_definable.2 h₁).comp
          (g := fun z : (ι → M) × (Fin n → M) => Sum.elim z.1 z.2) (by fun_prop)
      · exact definableOver_iff_definable.1 (h₁.comp
          (g := fun z : ι ⊕ Fin n → M => (fun i => z (.inl i), fun i => z (.inr i)))
          (by fun_prop))
      · exact (definableOver_iff_definable.2 h₁).comp
          (g := fun z : (ι → M) × (Fin m → M) => Sum.elim z.1 z.2) (by fun_prop)
      · exact definableOver_iff_definable.1 (h₁.comp
          (g := fun z : ι ⊕ Fin m → M => (fun i => z (.inl i), fun i => z (.inr i)))
          (by fun_prop))
    rw [h₃]
    simp only [Prod.ext_iff]
    constructor
    · rintro ⟨h₄, h₅⟩
      refine .and ?_ ?_
      · exact h₄.comp (g := fun z : (ι → M) × (Fin n ⊕ Fin m → M) =>
          (z.1, fun i => z.2 (.inl i))) (by fun_prop)
      · exact h₅.comp (g := fun z : (ι → M) × (Fin n ⊕ Fin m → M) =>
          (z.1, fun i => z.2 (.inr i))) (by fun_prop)
    · intro h₄
      constructor
      · refine (congrArg _ (funext fun z => propext ?_)).mp (.exists_tuple (α := Fin m)
          (P := fun (z : (ι → M) × (Fin n → M)) (w : Fin m → M) => (p z.1).1 = π z.2 ∧
            (p z.1).2 = ρ w) (h₄.comp (g := fun x : ((ι → M) × (Fin n → M)) × (Fin m → M) =>
              (x.1.1, Sum.elim x.1.2 x.2)) (by fun_prop)))
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => (hρ (p z.1).2).imp fun w hw => ⟨h, hw.symm⟩⟩
      · refine (congrArg _ (funext fun z => propext ?_)).mp (.exists_tuple (α := Fin n)
          (P := fun (z : (ι → M) × (Fin m → M)) (w : Fin n → M) => (p z.1).1 = π w ∧
            (p z.1).2 = ρ z.2) (h₄.comp (g := fun x : ((ι → M) × (Fin m → M)) × (Fin n → M) =>
              (x.1.1, Sum.elim x.2 x.1.2)) (by fun_prop)))
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => (hπ (p z.1).1).imp fun w hw => ⟨hw.symm, h⟩⟩

/-- The two truth values form a sort, if the structure has more than one element. So a condition on
the elements of a sort can be regarded as a map to a sort. -/
instance instProp [Nontrivial M] : IsSort L M Prop := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  refine of_finite (β := Fin 2) (fun u => u 0 = u 1) (fun P => ?_) ?_ fun {ι} _ p => ?_
  · by_cases hP : P
    · exact ⟨fun _ => a, by simp [hP]⟩
    · exact ⟨![a, b], by simp [hP, hab]⟩
  · simp only [eq_iff_iff]
    fun_prop
  · have h₁ : IsPlot (L := L) (univ : Set M) p ↔ L.DefinableOver (univ : Set M) p :=
      definableOver_iff_definable.symm
    rw [h₁]
    simp only [eq_iff_iff]
    constructor
    · intro h
      exact (h.comp .fst).iff (by fun_prop)
    · intro h
      refine (congrArg _ (funext fun z => ?_)).mp (h.comp
        (g := fun z : ι → M => (z, fun _ : Fin 2 => a)) (.prodMk .id (.const_sort _)))
      simp

end IsSort

/-- For a definable family of subsets of a sort, the condition that the set has at most `n` elements
is definable. -/
@[fun_prop]
theorem DefinableOver.encard_le [IsSort L M Y] {n : ℕ} {S : X → Set Y}
    (hS : L.DefinableOver (univ : Set M) S) :
    L.DefinableOver (univ : Set M) fun x => (S x).encard ≤ n := by
  refine (congrArg _ (funext fun x => ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun x => ¬ ∃ y : Fin (n + 1) → Y,
      (∀ i j, i ≠ j → y i ≠ y j) ∧ ∀ i, y i ∈ S x)
  · rw [← Set.encard_gt_iff_exists_fin, not_not]
  · fun_prop

end FirstOrder.Language
